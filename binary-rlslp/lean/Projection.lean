import Marker

namespace Round15

abbrev Tokens := List (Option Bool)

def copies (y : Tokens) : Nat → Tokens
  | 0 => []
  | k+1 => y ++ copies y k

theorem copies_count (y : Tokens) (k) : (copies y k).count none = k*y.count none := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Variables are positions, newest first. The list index on Program records
    the expansions in the environment. Finite references always point back. -/
inductive Program : List Tokens → Type where
  | nil : Program []
  | atom (prev : Program env) (a : Option Bool) : Program ([a] :: env)
  | join (prev : Program env) (i j : Fin env.length) : Program ((env[i] ++ env[j]) :: env)
  | power (prev : Program env) (i : Fin env.length) (extra : Nat) :
      Program (copies env[i] (extra+3) :: env)

abbrev Demand := Nat → Bool

def joinDemand (d : Demand) (i j k : Nat) :=
  d (k+1) || (d 0 && (k == i || k == j))

def powerDemand (d : Demand) (i k : Nat) := d (k+1) || (d 0 && k == i)

def charge (x y : Tokens) := if 0 < x.count none ∧ 0 < y.count none then 1 else 0

/-- Sweep backwards from the demanded indices. Each definition is visited
    once, even if both references or several later parents demand it. -/
def charged : {env : List Tokens} → Program env → Demand → Nat
  | _, .nil, _ => 0
  | _, .atom g _, d => charged g (fun k => d (k+1))
  | _, @Program.join env g i j, d =>
      charged g (joinDemand d i j) + (if d 0 then charge env[i] env[j] else 0)
  | _, .power g i _, d => charged g (powerDemand d i)

theorem charged_le_rules (g : Program env) (d : Demand) : charged g d ≤ env.length := by
  induction g generalizing d with
  | nil => exact Nat.le_refl 0
  | atom prev a ih => exact Nat.le_succ_of_le (ih _)
  | power prev i k ih => exact Nat.le_succ_of_le (ih _)
  | @join ctx prev i j ih =>
    have bound := ih (joinDemand d i j)
    simp only [charged, List.length_cons]
    unfold charge
    split <;> (try split) <;> omega

/-- A bank lists the yields of join definitions, newest first. A nonempty
    available word is either a free literal or an earlier definition. The
    empty word denotes an omitted operand and cannot be supplied to a join. -/
def Available (bank : List (List α)) (v : List α) := v.length ≤ 1 ∨ v ∈ bank

inductive Built : List (List α) → Prop where
  | nil : Built []
  | join {bank : List (List α)} {x y : List α} (prev : Built bank)
      (hx : Available bank x) (hy : Available bank y) (nx : x ≠ []) (ny : y ≠ []) :
      Built ((x++y)::bank)

theorem available_cons (h : Available bank x) : Available (v::bank) x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The output syntax has free literal references and numbered back-references.
    Exactly one ordinary binary join is stored at each position. -/
inductive Reference (bank : List (List α)) : List α → Type where
  | literal (a : α) : Reference bank [a]
  | earlier (i : Fin bank.length) : Reference bank bank[i]

inductive Joins : List (List α) → Type where
  | nil : Joins []
  | add (prev : Joins bank) (left : Reference bank x) (right : Reference bank y) :
      Joins ((x++y)::bank)

private theorem realize_ref (h : Available bank v) (hv : v ≠ []) :
    Nonempty (Reference bank v) := by
  rcases h with one | member
  · have pos := List.length_pos_iff.mpr hv
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by omega : v.length = 1)
    exact ⟨.literal a⟩
  · obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp member
    exact e ▸ Nonempty.intro (Reference.earlier ⟨i,hi⟩)

private theorem realize_joins (h : Built bank) : Nonempty (Joins bank) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | join _ hx hy nx ny ih =>
    obtain ⟨prev⟩ := ih
    obtain ⟨l⟩ := realize_ref hx nx
    obtain ⟨r⟩ := realize_ref hy ny
    exact ⟨.add prev l r⟩

namespace Code
variable (C : Code α) (w : Nat → α) (n : Nat)

def Ready (bank : List (List α)) (x : Tokens) :=
  ∀ s, C.Occ w n s x → Available bank (C.project w s x.length)

private theorem projected_size (h : C.Occ w n s x) :
    (C.project w s x.length).length = x.count none := by
  rw [C.project_length, h.2]

private theorem join_step (built : Built bank) (hx : C.Ready w n bank x)
    (hy : C.Ready w n bank y) :
    ∃ out, Built out ∧ out.length ≤ bank.length + charge x y ∧
      (∀ v, Available bank v → Available out v) ∧ C.Ready w n out (x++y) := by
  classical
  by_cases used : ∃ s, C.Occ w n s (x++y)
  · obtain ⟨s,hs⟩ := used
    by_cases marked : 0 < x.count none ∧ 0 < y.count none
    · obtain ⟨ox,oy⟩ := C.occ_split hs
      let l := C.project w s x.length
      let r := C.project w (s+x.length) y.length
      have nl : l ≠ [] := by
        intro e
        have h : l.length = x.count none := C.projected_size w n ox
        simp [e] at h
        omega
      have nr : r ≠ [] := by
        intro e
        have h : r.length = y.count none := C.projected_size w n oy
        simp [e] at h
        omega
      refine ⟨(l++r)::bank, .join built (hx _ ox) (hy _ oy) nl nr, ?_,
        fun _ h => available_cons h, ?_⟩
      · simp [charge, marked]
      · intro t ht
        rw [C.shared_projection ht hs (by rw [List.count_append]; omega),
          List.length_append, C.project_add]
        exact Or.inr List.mem_cons_self
    · refine ⟨bank, built, by simp, fun _ h => h, ?_⟩
      intro t ht
      obtain ⟨ox,oy⟩ := C.occ_split ht
      rw [List.length_append, C.project_add]
      by_cases empty : x.count none = 0
      · have e := List.length_eq_zero_iff.mp ((C.projected_size w n ox).trans empty)
        simpa [e] using hy _ oy
      · have e := List.length_eq_zero_iff.mp ((C.projected_size w n oy).trans (by omega))
        simpa [e] using hx _ ox
  · exact ⟨bank,built,by omega,fun _ h => h,fun s hs => False.elim (used ⟨s,hs⟩)⟩

theorem power_marker_free (cf : CubeFree (window w 0 n))
    (h : C.Occ w n s (copies y (k+3))) : (copies y (k+3)).count none = 0 := by
  have operand : y.count none = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact C.marked_cube_impossible cf (rest := copies y k) h
  simp [copies_count, operand]

private def AllReady (bank : List (List α)) (env : List Tokens) (d : Demand) :=
  ∀ i : Fin env.length, d i = true → C.Ready w n bank env[i]

private theorem push_ready
    (front : d 0 = true → C.Ready w n bank x)
    (tail : ∀ i : Fin env.length, d (i.val+1) = true → C.Ready w n bank env[i]) :
    C.AllReady w n bank (x::env) d := by
  intro i
  cases i using Fin.cases with
  | zero => exact front
  | succ i => exact tail i

private theorem compile (cf : CubeFree (window w 0 n)) (g : Program env) (d : Demand) :
    ∃ bank, Built bank ∧ bank.length ≤ charged g d ∧ C.AllReady w n bank env d := by
  induction g generalizing d with
  | nil => exact ⟨[], .nil, Nat.le_refl 0, fun i => Fin.elim0 i⟩
  | atom prev a ih =>
    obtain ⟨bank,hb,hs,hr⟩ := ih (fun k => d (k+1))
    refine ⟨bank,hb,hs,C.push_ready w n ?_ hr⟩
    intro _ s ho
    apply Or.inl
    rw [C.projected_size w n ho]
    cases a <;> simp
  | @join env prev i j ih =>
    obtain ⟨bank,hb,hs,hr⟩ := ih (joinDemand d i j)
    have old (u : Fin env.length) (hu : d (u.val+1) = true) :=
      hr u (by simp [joinDemand, hu])
    cases hd : d 0 with
    | false =>
      refine ⟨bank,hb,by simpa [charged,hd] using hs,
        C.push_ready w n (by simp [hd]) old⟩
    | true =>
      have ri := hr i (by simp [joinDemand, hd])
      have rj := hr j (by simp [joinDemand, hd])
      obtain ⟨out,bo,size,keep,fresh⟩ := C.join_step w n hb ri rj
      refine ⟨out,bo,?_,C.push_ready w n (fun _ => fresh) ?_⟩
      · simp only [charged, hd, ite_true]
        omega
      · intro u hu s ho
        exact keep _ (old u hu s ho)
  | power prev i k ih =>
    obtain ⟨bank,hb,hs,hr⟩ := ih (powerDemand d i)
    refine ⟨bank,hb,hs,C.push_ready w n ?_ ?_⟩
    · intro _ s ho
      exact Or.inl (by rw [C.projected_size w n ho, C.power_marker_free w n cf ho]; decide)
    · intro u hu
      exact hr u (by simp [powerDemand,hu])

/-- The ternary projection theorem. An arbitrary start rule is allowed.
    The bank witnesses an ordinary straight-line grammar with free literals. -/
theorem ternary_projection (g : Program env) (root : Fin env.length) (hn : 0 < n)
    (expands : env[root] = C.raw w 0 (C.stride*n)) (cf : CubeFree (window w 0 n)) :
    ∃ bank, Built bank ∧ bank.length ≤ charged g (fun i => i == root.val) ∧
      (window w 0 n).length > 0 ∧ Available bank (window w 0 n) := by
  obtain ⟨bank,hb,hs,hr⟩ := C.compile w n cf g (fun i => i == root.val)
  refine ⟨bank,hb,hs,by simpa using hn,?_⟩
  have result := hr root (by simp)
  rw [expands] at result
  have occ : C.Occ w n 0 (C.raw w 0 (C.stride*n)) := by simp [Occ]
  simpa [C.project_full] using result 0 occ

/-- List interface. Both the input root and the output are literal finite
    words; the charged joins are bounded by the total number of input definitions. -/
theorem project_grammar (word : List α) (nonempty : word ≠ []) (cf : CubeFree word)
    (g : Program env) (root : Fin env.length) (expands : env[root] = C.encode word) :
    ∃ bank, Nonempty (Joins bank × Reference bank word) ∧
      bank.length ≤ charged g (fun i => i == root.val) ∧
      charged g (fun i => i == root.val) ≤ env.length := by
  have pos : 0 < word.length := List.length_pos_iff.mpr nonempty
  let seq := fun i : Nat => word[i]?.getD word[0]
  have finite : window seq 0 word.length = word := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [seq, window]
  have encoded := (C.raw_full seq word.length).trans (congrArg C.encode finite)
  obtain ⟨bank, hb, size, _, ref⟩ :=
    C.ternary_projection seq word.length g root pos (expands.trans encoded.symm) (by rwa [finite])
  obtain ⟨rules⟩ := realize_joins hb
  obtain ⟨start⟩ := realize_ref (finite ▸ ref) nonempty
  exact ⟨bank, ⟨(rules, start)⟩, size, charged_le_rules g _⟩

end Code
end Round15
