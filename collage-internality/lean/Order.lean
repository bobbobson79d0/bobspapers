import Std
/-! Reconstruction from ordered sample ranks. A nonempty word with final
    index n is a function on 0..n. Its values elsewhere are immaterial. -/
namespace Round28

structure Row (α : Type) where
  last : Nat
  letter : Nat → α
  tight : Nat → Prop

structure Word (α : Type) where
  last : Nat
  read : Nat → α

variable {α : Type} {r : Row α} {w : Word α} {f : Nat → Nat}

structure Maps (r : Row α) (w : Word α) (f : Nat → Nat) : Prop where
  inside : ∀ i, i ≤ r.last → f i ≤ w.last
  labels : ∀ i, i ≤ r.last → w.read (f i) = r.letter i
  step : ∀ i, i < r.last → f i < f (i+1)
  unit : ∀ i, i < r.last → r.tight i → f (i+1) = f i+1

structure Realizes (r : Row α) (w : Word α) (f : Nat → Nat)
    : Prop extends Maps r w f where
  first : f 0 = 0
  final : f r.last = w.last

theorem Maps.strict (h : Maps r w f) {i j : Nat} (lt : i < j)
    (hi : j ≤ r.last) : f i < f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := h.step j hi
    by_cases e : i = j
    · exact e.symm ▸ step
    · have := ih (by omega) (by omega)
      omega

-- One retained interval for the entire definition, regardless of fanout.
def retain (w : Word α) (a b : Nat) : Word α :=
  ⟨b-a, fun j => w.read (a+j)⟩

theorem cut (h : Maps r w f) (two : 0 < r.last) :
    f 0 < f r.last ∧ f r.last ≤ w.last ∧
    Realizes r (retain w (f 0) (f r.last)) (fun i => f i - f 0) := by
  have lower (i) (hi : i ≤ r.last) : f 0 ≤ f i := by
    by_cases e : i = 0
    · exact e.symm ▸ Nat.le_refl _
    · exact Nat.le_of_lt (h.strict (by omega) hi)
  refine ⟨h.strict two (Nat.le_refl _), h.inside _ (Nat.le_refl _),
    ⟨⟨?_,?_,?_,?_⟩, Nat.sub_self _, rfl⟩⟩
  · intro i hi
    apply Nat.sub_le_sub_right
    by_cases e : i = r.last
    · simp [e]
    · exact Nat.le_of_lt (h.strict (by omega) (Nat.le_refl _))
  · intro i hi
    change w.read (f 0 + (f i - f 0)) = _
    rw [Nat.add_sub_of_le (lower i hi), h.labels i hi]
  · intro i hi
    have := lower i (by omega)
    have := h.step i hi
    omega
  · intro i hi tight
    have := lower i (by omega)
    have := h.unit i hi tight
    omega

-- A sequence of instances. Two instances can be different children of
-- a join, many can be copies of the very same child, one suffices for a cut.
structure Layout (α : Type) where
  row : Nat → Row α
  word : Nat → Word α
  pos : Nat → Nat → Nat
  off : Nat → Nat
  full : Word α
  last : Nat
  child : ∀ j, j ≤ last → Realizes (row j) (word j) (pos j)
  start : off 0 = 0
  boundary : ∀ j, j < last → off (j+1) = off j + (word j).last + 1
  finish : off last + (word last).last = full.last
  contents : ∀ j, j ≤ last → ∀ k, k ≤ (word j).last →
    full.read (off j + k) = (word j).read k

variable {a : Layout α}

theorem ahead (a : Layout α) {j k : Nat} (lt : j < k) (hi : k ≤ a.last) :
    a.off j + (a.word j).last < a.off k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [a.boundary k hi]
    by_cases e : k = j
    · subst k
      omega
    · have := ih (by omega) (by omega)
      omega

structure Route (r : Row α) (a : Layout α) where
  copy : Nat → Nat
  rank : Nat → Nat
  live : ∀ i, i ≤ r.last → copy i ≤ a.last
  valid : ∀ i, i ≤ r.last → rank i ≤ (a.row (copy i)).last
  labels : ∀ i, i ≤ r.last → (a.row (copy i)).letter (rank i) = r.letter i
  order : ∀ i, i < r.last → copy i ≤ copy (i+1)
  withinBlock : ∀ i, i < r.last → copy i = copy (i+1) →
    rank i < rank (i+1) ∧ (r.tight i →
      rank (i+1) = rank i+1 ∧ (a.row (copy i)).tight (rank i))
  across : ∀ i, i < r.last → copy i < copy (i+1) → r.tight i →
    copy (i+1) = copy i+1 ∧ rank i = (a.row (copy i)).last ∧ rank (i+1) = 0

def Route.loc (u : Route r a) (i : Nat) := a.off (u.copy i) + a.pos (u.copy i) (u.rank i)

theorem mapped (u : Route r a) : Maps r a.full u.loc := by
  have fit (i) (hi : i ≤ r.last) :=
    (a.child _ (u.live i hi)).inside _ (u.valid i hi)
  constructor
  · intro i hi
    have lim := u.live i hi
    have b := fit i hi
    unfold Route.loc
    rw [←a.finish]
    rcases Nat.eq_or_lt_of_le lim with eq|lt
    · rw [eq] at b ⊢
      omega
    · have := ahead a lt (Nat.le_refl _)
      omega
  · intro i hi
    unfold Route.loc
    exact (a.contents _ (u.live i hi) _ (fit i hi)).trans
      (((a.child _ (u.live i hi)).labels _ (u.valid i hi)).trans (u.labels i hi))
  · intro i hi
    have h := u.live (i+1) hi
    unfold Route.loc
    rcases Nat.eq_or_lt_of_le (u.order i hi) with eq|lt
    · rw [eq]
      exact Nat.add_lt_add_left
        ((a.child _ h).toMaps.strict (u.withinBlock i hi eq).1 (u.valid _ hi)) _
    · have := ahead a lt h
      have := fit i (by omega)
      omega
  · intro i hi tight
    have h := u.live i (Nat.le_of_lt hi)
    have h' := u.live (i+1) hi
    unfold Route.loc
    rcases Nat.eq_or_lt_of_le (u.order i hi) with eq|lt
    · obtain ⟨next, adj⟩ := (u.withinBlock i hi eq).2 tight
      have v := u.valid (i+1) hi
      rw [←eq, next] at v ⊢
      rw [(a.child _ h).unit _ v adj, Nat.add_assoc]
    · obtain ⟨next, endRank, beginRank⟩ := u.across i hi lt tight
      rw [beginRank,(a.child _ h').first,endRank,(a.child _ h).final,next,
          a.boundary _ (by omega),Nat.add_zero]

theorem anchored (u : Route r a)
    (lo : u.copy 0 = 0) (lr : u.rank 0 = 0)
    (hi : u.copy r.last = a.last) (hr : u.rank r.last = (a.row a.last).last) :
    Realizes r a.full u.loc := by
  refine ⟨mapped u,?_,?_⟩
  · unfold Route.loc
    rw [lo,lr,a.start,(a.child 0 (Nat.zero_le _)).first]
  · unfold Route.loc
    rw [hi,hr,(a.child _ (Nat.le_refl _)).final,a.finish]

theorem root (h : Realizes r w f) (dense : ∀ i, i < r.last → r.tight i) :
    w.last = r.last ∧ ∀ i, i ≤ r.last → w.read i = r.letter i := by
  have exactPos (i) (hi : i ≤ r.last) : f i = i := by
    induction i with
    | zero => exact h.first
    | succ i ih => rw [h.unit i hi (dense i hi),ih (by omega)]
  constructor
  · exact h.final.symm.trans (exactPos _ (Nat.le_refl _))
  · intro i hi
    simpa only [exactPos i hi] using h.labels i hi

#print axioms cut
#print axioms ahead
#print axioms mapped
#print axioms anchored
#print axioms root
end Round28
