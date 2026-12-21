import Numbers

open Round15
namespace Round19

/-- All binary strings of a given positive width. Build by prepending
    one bit to each shorter string. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | b+1 => (patterns b).map (false :: ·) ++ (patterns b).map (true :: ·)

theorem count_patterns (b : Nat) : (patterns b).length = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [patterns,ih,Nat.pow_succ]; omega

theorem mem_patterns (xs : List Bool) : xs ∈ patterns xs.length := by
  induction xs with
  | nil => simp [patterns]
  | cons a xs ih => cases a <;> simp [patterns,ih]

theorem pattern_size {xs : List Bool} (h : xs ∈ patterns b) : xs.length = b := by
  induction b generalizing xs with
  | zero => simp [patterns] at h; simp [h]
  | succ b ih =>
    rw [patterns] at h
    rcases List.mem_append.mp h with h|h <;> obtain ⟨_,ht,rfl⟩ := List.mem_map.mp h <;>
      rw [List.length_cons,ih ht]

namespace Ext
variable {env : List Tokens}

theorem pairs {α : Type} (h : HasRules env) (xs : List α) (f : α → Tokens)
    (can : ∀ a ∈ xs, ∃ l r, f a = l ++ r ∧ l ∈ env ∧ r ∈ env) :
    ∃ out, Ext env out xs.length ∧ ∀ x ∈ xs, f x ∈ out := by
  induction xs with
  | nil => exact ⟨env,Ext.stay h,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,step,prev⟩ := ih (fun _ hx => can _ (List.mem_cons_of_mem _ hx))
    obtain ⟨l,r,eq,hl,hr⟩ := can x List.mem_cons_self
    have more := join step.valid (step.keep hl) (step.keep hr)
    refine ⟨_,step.chain more (by simp),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|old
    · rw [eq]; exact List.mem_cons_self
    · exact more.keep (prev _ old)

theorem bits (n : Nat) (h : HasRules env) (lits : ∀ a, [a] ∈ env) :
    ∃ out, Ext env out (2*2^(n+1)-4) ∧
      ∀ xs : List Bool, 0 < xs.length → xs.length ≤ n+1 → xs.map some ∈ out := by
  induction n with
  | zero =>
    refine ⟨env,stay h,?_⟩
    intro xs pos size
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    exact lits _
  | succ n ih =>
    obtain ⟨a,step,all⟩ := ih
    have can : ∀ xs ∈ patterns (n+1+1), ∃ l r : Tokens, xs.map some = l++r ∧ l ∈ a ∧ r ∈ a := by
      intro xs hx
      have size := pattern_size hx
      cases xs with
      | nil => simp at size
      | cons x t => exact ⟨[some x],t.map some,rfl,step.keep (lits _),
          all _ (by simp at size; omega) (by simp at size; omega)⟩
    obtain ⟨b,more,new⟩ := pairs step.valid _ _ can
    refine ⟨b,step.chain more ?_,?_⟩
    · rw [count_patterns,Nat.pow_succ _ (n+1)]
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ n+1 by omega)
      simp only [Nat.pow_one] at this
      omega
    · intro xs pos size
      by_cases last : xs.length = n+1+1
      · exact new _ (by rw [← last]; exact mem_patterns xs)
      · exact more.keep (all _ pos (by omega))

def u (C : Code α) (a : α) : Tokens := (window (C.bits a) 0 C.width).map some

/-- Three joins per identifier after sharing all strings up to half width. -/
theorem shared_book (C : Code α) (ids : List α) (wide : 2 ≤ C.width) :
    ∃ env, HasRules env ∧ env.length ≤ 2*2^((C.width+1)/2)+3*ids.length-1 ∧
      ∀ a ∈ ids, C.encode [a] ∈ env := by
  let g := ((Program.nil.atom none).atom (some false)).atom (some true)
  have every (a : Option Bool) : [a] ∈ [[some true],[some false],[none]] := by
    cases a with
    | none => simp
    | some b => cases b <;> simp
  let half := (C.width+1)/2
  have pos : 1 ≤ half := by unfold half; omega
  obtain ⟨env,step,ready⟩ := bits (half-1) ⟨g⟩ every
  rw [Nat.sub_add_cancel pos] at step ready
  have split (a : α) : ∃ l r, u C a = l ++ r ∧ l ∈ env ∧ r ∈ env := by
    let bits := window (C.bits a) 0 C.width
    have length : bits.length = C.width := window_length
    have lengths : 0 < (bits.take (C.width/2)).length ∧
        (bits.take (C.width/2)).length ≤ half ∧
        0 < (bits.drop (C.width/2)).length ∧ (bits.drop (C.width/2)).length ≤ half := by
      simp only [List.length_take,List.length_drop,length,half]
      omega
    exact ⟨_,_,by rw [← List.map_append,List.take_append_drop]; rfl,
      ready _ lengths.1 lengths.2.1,ready _ lengths.2.2.1 lengths.2.2.2⟩
  obtain ⟨full,make,avail⟩ := pairs step.valid ids (u C) (fun x _ => split x)
  obtain ⟨a,more,marked⟩ := pairs make.valid ids (fun x => u C x ++ [none])
    (fun x hx => ⟨_,_,rfl,avail x hx,make.keep (step.keep (every none))⟩)
  obtain ⟨b,last,all⟩ := pairs more.valid ids (fun x => C.encode [x])
    (fun x hx => ⟨_,_,by simp [Code.encode,u],marked x hx,more.keep (avail x hx)⟩)
  refine ⟨b,last.valid,?_,all⟩
  have bound := step.cost
  have high := Nat.pow_le_pow_right (n:=2) (by decide) pos
  simp only [Nat.pow_one] at high
  simp only [List.length_cons,List.length_nil] at bound
  have := make.cost
  have := more.cost
  have := last.cost
  change b.length ≤ 2*2^half+3*ids.length-1
  omega

end Ext

def sharedCost (b Q : Nat) := 2*2^((b+1)/2)+3*Q-1

theorem cost_lt_four {b Q : Nat} (wide : 4 ≤ b) (minimal : 2^b < 2*Q) :
    sharedCost b Q < 4*Q := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show (b+1)/2+1+1 ≤ b by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at this
  unfold sharedCost
  omega

namespace Layout
variable (G : Layout) {i k budget q b : Nat}

theorem shared_upper (C : Code α) (name : Letter → α) (ids : List α)
    (listed : ∀ a, name a ∈ ids) (wide : 2 ≤ C.width) (complete : G.Complete)
    (yes : ∃ vs, Covers G.items vs ∧ vs.length ≤ budget) :
    Small (C.encode ((G.word i k).map name))
      ((k+1)*(G.base+budget)-1 + sharedCost C.width ids.length) := by
  obtain ⟨vs,cover,size⟩ := yes
  obtain ⟨env,valid,book,ready⟩ := Ext.shared_book C ids wide
  have lits (a : Letter) : (spelling C name).text [a] ∈ env := ready _ (listed a)
  obtain ⟨out,ext,mem⟩ := G.make_word (spelling C name) i k complete cover valid lits
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨g⟩ := ext.valid
  have le := Nat.mul_le_mul_left (k+1) (Nat.add_le_add_left size G.base)
  have := ext.cost
  exact ⟨out,g,⟨j,hj⟩,eq,by unfold sharedCost; omega⟩

theorem shared_threshold (nonempty : G.items ≠ []) (complete : G.Complete)
    (endpt : i+k < G.p*G.p) (C : Code α) (name : Letter → α) (decode : α → Letter)
    (rename : ((G.word i k).map name).map decode = G.word i k)
    (ids : List α) (listed : ∀ a, name a ∈ ids) (wide : 2 ≤ C.width)
    (gap : sharedCost C.width ids.length < k+1) :
    Small (C.encode ((G.word i k).map name))
        ((k+1)*(G.base+budget)-1 + sharedCost C.width ids.length) ↔
      ∃ vs, Covers G.items vs ∧ vs.length ≤ budget := by
  constructor
  · rintro ⟨env,g,root,expands,size⟩
    exact G.below_threshold nonempty endpt C decode rename g root expands gap size
  · exact G.shared_upper C name ids listed wide complete

end Layout
end Round19
