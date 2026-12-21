import Std
/-!
A cut has an operand, a starting offset and a positive width.
V is the input table of words. The noncut operations need only their arity
bound for the slot argument. We keep the original identifiers after pruning.
-/
namespace Round31.Normalize

structure Cut where
  src : Nat
  pos : Nat
  len : Nat

def part {α : Type} (x : List α) (b n : Nat) := (x.drop b).take n

theorem nested {α : Type} (x : List α) (b n d k : Nat) (ok : d+k ≤ n) :
    part (part x b n) d k = part x (b+d) k := by
  unfold part
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

variable {α : Type} (V : Nat → List α) (C : Nat → Option Cut)

structure Valid (i : Nat) (q : Cut) : Prop where
  earlier : q.src < i
  nonempty : 0 < q.len
  bound : q.pos + q.len ≤ (V q.src).length
  value : V i = part (V q.src) q.pos q.len

def through (q p : Cut) : Cut := ⟨p.src, p.pos + q.pos, q.len⟩

theorem compose {i : Nat} {q p : Cut} (u : Valid V i q) (v : Valid V q.src p) :
    Valid V i (through q p) := by
  have b := u.bound
  rw [v.value, part, List.length_take] at b
  refine ⟨Nat.lt_trans v.earlier u.earlier, u.nonempty, ?_, ?_⟩
  · have := v.bound
    simp only [through]
    omega
  · rw [u.value, v.value]
    exact nested _ _ _ _ _ (by omega)

def flatten (C : Nat → Option Cut) : Nat → Cut → Cut
  | 0, q => q
  | t+1, q =>
    match C q.src with
    | none => q
    | some p => flatten C t (through q p)

theorem normalized (ok : ∀ i q, C i = some q → Valid V i q)
    {i : Nat} (t : Nat) (q : Cut) (h : Valid V i q) (fuel : q.src ≤ t) :
    Valid V i (flatten C t q) ∧ C (flatten C t q).src = none := by
  induction t generalizing q with
  | zero =>
    simp only [flatten]
    refine ⟨h, ?_⟩
    cases e : C q.src with
    | none => rfl
    | some p => have := (ok _ _ e).earlier; omega
  | succ t ih =>
    rw [flatten]
    cases e : C q.src with
    | none => exact ⟨h, e⟩
    | some p =>
      have hp := ok _ _ e
      exact ih _ (compose V h hp) (by simp only [through]; have := hp.earlier; omega)

-- A normalized graph. Ordinary children are stored only for noncuts.
structure Graph where
  root : Nat
  cut : Nat → Bool
  slots : Nat → List Nat
  edge : Nat → Nat → Prop
  down : ∀ i j, edge i j → j < i
  structural : ∀ i j, j ∈ slots i → edge i j
  arity : ∀ i, (slots i).length ≤ 2
  leaf : ∀ i, cut i = true → slots i = []
  operand : ∀ i, cut i = true → ∃ j, edge i j
  flat : ∀ i j, edge i j → cut j = true → j ∈ slots i

variable (g : Graph)

inductive Live : Nat → Prop
  | start : Live g.root
  | child {i j} : Live i → g.edge i j → Live j

theorem below {i} (h : Live g i) : i ≤ g.root := by
  induction h with
  | start => exact Nat.le_refl _
  | child _ e ih => have := g.down _ _ e; omega

theorem terminal {i} (h : Live g i) :
    ∃ j, Live g j ∧ g.cut j = false ∧ g.slots j = [] := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ex : ∃ j, g.edge i j
    · obtain ⟨j,e⟩ := ex
      exact ih j (g.down _ _ e) (.child h e)
    · refine ⟨i,h,?_,?_⟩
      · cases hc : g.cut i with
        | false => rfl
        | true => exact (ex (g.operand i hc)).elim
      · cases hs : g.slots i with
        | nil => rfl
        | cons j js => exact (ex ⟨j,g.structural i j (by simp [hs])⟩).elim

open Classical in
noncomputable def kept : List Nat :=
  (List.range (g.root + 1)).filter (fun i => decide (Live g i))

theorem mem {i} : i ∈ kept g ↔ Live g i := by
  classical
  simp only [kept, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (below g h), h⟩⟩

theorem room (l : List Nat) :
    (l.flatMap g.slots).length + 2*(l.filter g.cut).length ≤ 2*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases hc : g.cut i
    · have := g.arity i
      simp [-List.length_flatMap, hc]
      omega
    · simp [-List.length_flatMap, hc, g.leaf i hc]
      omega

theorem spare (l : List Nat) (j : Nat) (hj : j ∈ l)
    (a : g.cut j = false) (b : g.slots j = []) :
    (l.flatMap g.slots).length + 2*(l.filter g.cut).length + 2 ≤ 2*l.length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rcases List.mem_cons.mp hj with eq | m
    · subst i
      have := room g l
      simp [-List.length_flatMap, a,b]
      omega
    · specialize ih m
      cases hc : g.cut i
      · have := g.arity i
        simp [-List.length_flatMap, hc]
        omega
      · simp [-List.length_flatMap, hc,g.leaf i hc]
        omega

theorem count :
    3*((kept g).filter g.cut).length + 1 ≤ 2*(kept g).length := by
  have d : ((kept g).filter g.cut).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.Nodup.sublist List.filter_sublist
      (List.nodup_range (n := g.root+1)))
  have sub : (kept g).filter g.cut ⊆ g.root :: (kept g).flatMap g.slots := by
    intro i hi
    obtain ⟨m,cut⟩ := List.mem_filter.mp hi
    cases (mem g).mp m with
    | start => exact List.mem_cons_self
    | child live e =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨_,(mem g).mpr live,g.flat _ _ e cut⟩)
  have size := d.length_le_of_subset sub
  rw [List.length_cons] at size
  obtain ⟨j,h,a,b⟩ := terminal g .start
  have := spare g (kept g) j ((mem g).mpr h) a b
  omega

-- Explicit external size hypothesis from Faro, Theorem 22, dropping the breaker discount.
theorem corollary (out : Nat)
    (external : out ≤ 4*(kept g).length + ((kept g).filter g.cut).length) :
    3*out + 1 ≤ 14*(g.root+1) := by
  have n : (kept g).length ≤ g.root + 1 := by
    unfold kept
    exact Nat.le_trans List.filter_sublist.length_le (Nat.le_of_eq List.length_range)
  have := count g
  omega

-- Optional recount of the published algorithm, under its event bounds.
-- r live originals, b breakers, s generating splits, h activating powers,
-- v structurally reached original joins or powers, l original letters.
theorem activated {m r b s h v l helpers generated tainted deleted out : Nat}
    (disjoint : r+b+s+h+v+l ≤ m) (letter : 0 < l)
    (slots : r ≤ 1+2*v+h)
    (rate : helpers ≤ 4*r+2*generated+2*tainted)
    (gen : generated ≤ 2*s) (taint : tainted ≤ 2*b)
    (gone : s+b+h ≤ deleted) (balance : out+deleted = m+helpers) :
    out + v + 3*h + 2 ≤ 4*m := by omega

#print axioms activated
#print axioms nested
#print axioms normalized
#print axioms terminal
#print axioms count
#print axioms corollary
end Round31.Normalize
