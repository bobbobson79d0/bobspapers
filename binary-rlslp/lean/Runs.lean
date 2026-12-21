import Ledger

/-! Run-level transitions. A pure run is the entire gap list.
    Contextual runs may use a tag on an adjacent boundary x.
    Windows is hereditary under all substring cuts. -/
namespace Ledger39
def Special (w : Word) := w.length = 1 ∨ (w.length = 4 ∧ w.Nodup)
def Windows (b : Bank) (w : Word) :=
  ∀ v : Word, v <:+: w → v.length = 4 → Hit b v
def Pure (b : Bank) (w : Word) :=
  Windows b w ∧ (2 ≤ w.length → w.length ≤ 3 → Hit b w) ∧
  (Special w → w ∈ b.direct)
def Anchored (b : Bank) (w : Word) (x : Nat) :=
  Windows b w ∧ (Special w → w ∈ b.direct ∨ tagged b w x)

variable {a b : Bank} {r s w : Word} {x c : Nat}

theorem winGrow (p : Step a b) (h : Windows a w) : Windows b w :=
  fun v i n => grow p (h v i n)

theorem subwin (p : r <:+: w) (h : Windows a w) : Windows a r :=
  fun v i n => h v (i.trans p) n

theorem oldPure (p : Step a b) (h : Pure a w) : Pure b w := by
  refine ⟨winGrow p h.1,fun l u => grow p (h.2.1 l u),?_⟩
  intro z
  have t := h.2.2 z
  cases p <;> simp [t]

theorem attach (p : Pure a w) : Anchored a w x :=
  ⟨p.1,fun z => Or.inl (p.2.2 z)⟩

theorem oldTag (p : Step a b) (h : Anchored a w x) : Anchored b w x := by
  refine ⟨winGrow p h.1,?_⟩
  intro z
  rcases h.2 z with l | (l|l) <;> cases p <;> simp [tagged,l]

theorem empty (b : Bank) : Pure b [] := by
  refine ⟨?_,by simp [Special]⟩
  intro v i l
  have := i.length_le
  simp [l] at this

private theorem prefix_mem {v : Word} (h : v <+: c::r) (z : v ≠ []) : c ∈ v := by
  obtain ⟨u,e⟩ := h
  cases v with
  | nil => contradiction
  | cons y ys =>
    simp at e
    simp [e.1]

-- Every new length-four window passing through the common bridge is hit.
theorem bridge (l : Windows a r) (u : Windows a s) (paid : c ∈ a.hits) :
    Windows a (r ++ c::s) := by
  intro v i n
  rcases List.infix_append_iff.mp i with left|right|⟨v₁,v₂,e,f,g⟩
  · exact l _ left n
  · rcases List.infix_cons_iff.mp right with p|p
    · exact ⟨c,prefix_mem p (by intro h; simp [h] at n),paid⟩
    exact u _ p n
  by_cases z : v₂ = []
  · simp [z] at e
    subst v
    exact l _ f.isInfix n
  exact ⟨c,by rw [e]; exact List.mem_append_right _ (prefix_mem g z),paid⟩

theorem shortWindow (h : w.length < 4) : Windows a w := by
  intro v i n
  have := i.length_le
  omega

theorem fullWindow (h : w.length = 4) (hit : Hit a w) : Windows a w := by
  intro v i n
  rw [i.eq_of_length (n.trans h.symm)]
  exact hit

-- With three old entries around the seam one side supplies the hit.
theorem inheritHit (l : Pure a r) (u : Pure a s)
    (len : (r ++ c::s).length = 4) : Hit a (r ++ c::s) := by
  simp at len
  by_cases k : 2 ≤ r.length
  · obtain ⟨v,i,h⟩ := l.2.1 k (by omega)
    exact ⟨v,by simp [i],h⟩
  obtain ⟨v,i,h⟩ := u.2.1 (by omega) (by omega)
  exact ⟨v,by simp [i],h⟩

theorem pureJoin (l : Pure a r) (u : Pure a s) (c : Nat) :
    ∃ b, Step a b ∧ Pure b (r ++ c::s) := by
  by_cases spec : Special (r ++ c::s)
  · refine ⟨_,.whole (r ++ c::s),?_,?_,by simp⟩
    · apply winGrow (.whole _)
      rcases spec with h | ⟨h,_⟩
      · exact shortWindow (by omega)
      exact fullWindow h (inheritHit l u h)
    · unfold Special at spec
      omega
  exact ⟨_,.hit c,bridge (winGrow (.hit c) l.1) (winGrow (.hit c) u.1)
    List.mem_cons_self,fun _ _ => ⟨c,by simp,List.mem_cons_self⟩,fun h => False.elim (spec h)⟩

theorem anchoredJoin (l : Windows a r) (u : Windows a s) (c x : Nat) :
    ∃ b, Step a b ∧ Anchored b (r ++ c::s) x := by
  let v := r ++ c::s
  by_cases spec : Special v
  · by_cases old : Windows a v
    · refine ⟨_,.tags [(v,x)] (by simp),winGrow (.tags _ (by simp)) old,?_⟩
      exact fun _ => Or.inr (Or.inl List.mem_cons_self)
    have h : v.length = 4 := by
      rcases spec with h | ⟨h,_⟩
      · exact False.elim (old (shortWindow (by omega)))
      exact h
    have mem : c ∈ v := by simp [v]
    have fresh : ¬Hit a v := fun f => old (fullWindow h f)
    refine ⟨_,.both v x c h mem fresh,fullWindow h ⟨c,mem,List.mem_cons_self⟩,?_⟩
    exact fun _ => Or.inr (Or.inr List.mem_cons_self)
  exact ⟨_,.hit c,bridge (winGrow (.hit c) l) (winGrow (.hit c) u)
    List.mem_cons_self,fun f => False.elim (spec f)⟩

theorem pureClip (h : Windows a r) (i : w <:+: r) :
    ∃ b, Step a b ∧ Pure b w := by
  have p := subwin i h
  by_cases spec : Special w
  · refine ⟨_,.whole w,winGrow (.whole w) p,?_,by simp⟩
    unfold Special at spec
    omega
  cases w with
  | nil => exact ⟨_,.keep,empty _⟩
  | cons c w =>
    exact ⟨_,.hit c,winGrow (.hit c) p,fun _ _ => ⟨c,by simp,List.mem_cons_self⟩,
      fun f => False.elim (spec f)⟩

-- The two exposed contextual ends of ONE cut, even from unrelated runs.
theorem ends (l : Windows a r) (u : Windows a s) (x y : Nat) :
    ∃ b, Step a b ∧ Anchored b r x ∧ Anchored b s y := by
  let step := Step.tags (b := a) [(r,x),(s,y)] (by simp)
  refine ⟨_,step,⟨winGrow step l,?_⟩,⟨winGrow step u,?_⟩⟩ <;> simp [tagged]

-- All-clean powers have at least two seam occurrences, so no direct
-- entry is needed. A single hit serves every copy.
def repeated (r : Word) (c : Nat) : Nat → Word
  | 0 => r
  | j+1 => r ++ c::repeated r c j

theorem power (l : Windows a r) (c j : Nat) :
    ∃ b, Step a b ∧ Pure b (repeated r c (j+2)) := by
  have w (i : Nat) : Windows {a with hits := c::a.hits} (repeated r c i) := by
    induction i with
    | zero => exact winGrow (.hit _) l
    | succ i ih => exact bridge (winGrow (.hit _) l) ih List.mem_cons_self
  refine ⟨_,.hit c,w _,fun _ _ => ⟨c,by simp [repeated],List.mem_cons_self⟩,?_⟩
  intro spec
  simp [Special,repeated,List.nodup_append] at spec
  omega

#print axioms bridge
#print axioms inheritHit
#print axioms oldPure
#print axioms oldTag
#print axioms pureJoin
#print axioms anchoredJoin
#print axioms pureClip
#print axioms ends
#print axioms power
end Ledger39
