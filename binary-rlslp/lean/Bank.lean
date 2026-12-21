import Std

/-! A charged object is either a list (a whole run), a selected label or
    a boundary label. Empty runs are free. -/
namespace Round23
variable {α : Type}

structure Bank (α : Type) where
  whole : List (List α)
  hits : List α
  marks : List α

def Bank.cost (a : Bank α) := a.whole.length + a.hits.length + a.marks.length
def Ext (a b : Bank α) := a.whole ⊆ b.whole ∧ a.hits ⊆ b.hits ∧ a.marks ⊆ b.marks
def Hit (a : Bank α) (x : List α) := ∃ h ∈ x.take 4, h ∈ a.hits
def Four (x : List α) := x.length = 4 ∧ x.Nodup
def Paid (a : Bank α) (x : List α) :=
  ((x.length = 1 ∨ Four x) → x ∈ a.whole) ∧
  (2 ≤ x.length → Hit a x ∧ Hit a x.reverse)

variable {a b : Bank α} {x y z : List α} {c : α}

theorem Ext.refl (a : Bank α) : Ext a a := ⟨List.Subset.refl _,List.Subset.refl _,List.Subset.refl _⟩
theorem Hit.grow (h : Hit a x) (le : Ext a b) : Hit b x := by
  obtain ⟨v,hv,mem⟩ := h
  exact ⟨v,hv,le.2.1 mem⟩

theorem Paid.grow (h : Paid a x) (le : Ext a b) : Paid b x :=
  ⟨fun p => le.1 (h.1 p),fun l => ⟨(h.2 l).1.grow le,(h.2 l).2.grow le⟩⟩

theorem nil_paid (a : Bank α) : Paid a [] := by simp [Paid,Four]

-- Each rule creates at most one new nonempty maximal run. With at least
-- two identical bridges, the repeated-body case has a repeated label.
inductive Make (a : Bank α) : List α → Prop
  | join {x y : List α} (c : α) (l : Paid a x) (r : Paid a y) : Make a (x ++ c :: y)
  | left {x y : List α} (p : Paid a (x ++ y)) : Make a x
  | right {x y : List α} (p : Paid a (x ++ y)) : Make a y
  | periodic {x : List α} (c : α) (w : List α) (p : Paid a x) :
      Make a (x ++ [c] ++ w ++ [c] ++ x)

private theorem take4 {w : List α} (size : 4 ≤ x.length) :
    (x++w).take 4 = x.take 4 := by
  rw [List.take_append_of_le_length size]

private theorem hasBridge (l : 4 ≤ x.length → Hit a x) (m : c ∈ a.hits) :
    Hit a (x ++ c :: y) := by
  by_cases len : 4 ≤ x.length
  · unfold Hit
    rw [take4 len]
    exact l len
  · refine ⟨c,?_,m⟩
    rw [List.take_append]
    have h : 0 < 4 - x.length := by omega
    obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rw [e]
    simp

private theorem both_short (h : x.length ≤ 4) (m : c ∈ x) (t : c ∈ a.hits) :
    Hit a x ∧ Hit a x.reverse := by
  exact ⟨⟨c,by rwa [List.take_of_length_le h],t⟩,
    ⟨c,by rwa [List.take_of_length_le (by simpa using h), List.mem_reverse],t⟩⟩

private theorem from_end (l : 4 ≤ x.length → Hit a (x++y))
    (p : c ∈ x) (m : c ∈ a.hits) (q : c ∈ x.reverse.take 4) :
    Hit a x ∧ Hit a x.reverse := by
  by_cases h : 4 ≤ x.length
  · have u := l h
    unfold Hit at u
    rw [take4 h] at u
    exact ⟨u,⟨c,q,m⟩⟩
  · exact both_short (by omega) p m

theorem make_hit (h : Make a z) (ne : z ≠ []) :
    ∃ c, ∀ b, Ext a b → c ∈ b.hits → Hit b z ∧ Hit b z.reverse := by
  cases h with
  | @join x y c l r =>
    refine ⟨c,fun b e m => ⟨hasBridge (fun len => ((l.grow e).2 (by omega)).1) m,?_⟩⟩
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact hasBridge (fun len => ((r.grow e).2 (by simp at len; omega)).2) m
  | @left x y p =>
    obtain ⟨c,cs,eq⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr ne)
    refine ⟨c,fun b e m => from_end (y:=y) (fun len => ((p.grow e).2
      (by simp; omega)).1) ?_ m (by simp [eq])⟩
    rw [← List.mem_reverse,eq]; simp
  | @right x y p =>
    obtain ⟨c,cs,eq⟩ := List.exists_cons_of_ne_nil ne
    refine ⟨c,fun b e m => ?_⟩
    have r := from_end (x:=z.reverse) (y:=x.reverse) (c:=c)
      (fun len => by
        rw [← List.reverse_append]
        exact ((p.grow e).2 (by simp at len; simp; omega)).2)
      (by simp [eq]) m (by simp [eq])
    simpa using And.symm r
  | @periodic x c w p =>
    refine ⟨c,fun b e m => ?_⟩
    simp only [List.reverse_append, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    exact ⟨hasBridge (fun len => ((p.grow e).2 (by omega)).1) m,
      hasBridge (fun len => ((p.grow e).2 (by simp at len; omega)).2) m⟩

theorem four_hit (h : Make a z) (f : Four z) : Hit a z ∧ Hit a z.reverse := by
  obtain ⟨len,nd⟩ := f
  suffices Hit a z ∨ Hit a z.reverse by
    rcases this with ⟨c,hc,m⟩|⟨c,hc,m⟩
    · exact both_short (by omega) (List.mem_of_mem_take hc) m
    · exact both_short (by omega) (List.mem_reverse.mp (List.mem_of_mem_take hc)) m
  cases h with
  | @join x y c l r =>
    simp at len
    left
    by_cases q : 2 ≤ x.length
    · obtain ⟨d,u,v⟩ := (l.2 q).1
      refine ⟨d, ?_,v⟩
      rw [List.take_of_length_le (by simp; omega)]
      exact List.mem_append_left _ (List.mem_of_mem_take u)
    · obtain ⟨d,u,v⟩ := (r.2 (by omega)).1
      refine ⟨d, ?_,v⟩
      rw [List.take_of_length_le (by simp; omega)]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_take u))
  | left p =>
    left
    have g := (p.2 (by simp; omega)).1
    unfold Hit at *
    rwa [take4 (Nat.le_of_eq len.symm)] at g
  | right p =>
    right
    have g := (p.2 (by simp; omega)).2
    unfold Hit at *
    rwa [List.reverse_append,take4 (by simp;omega)] at g
  | periodic _ _ _ =>
    simp only [List.append_assoc,List.cons_append,List.nil_append] at nd
    have h := (List.nodup_append.mp nd).2.1
    simp at h

theorem pay (h : Make a z) :
    ∃ b, Ext a b ∧ b.cost ≤ a.cost + 1 ∧ Paid b z := by
  by_cases ne : z = []
  · subst z
    exact ⟨a,.refl a,by omega,nil_paid a⟩
  by_cases whole : z.length = 1 ∨ Four z
  · let b := {a with whole := z :: a.whole}
    have le : Ext a b := ⟨List.subset_cons_of_subset _ (List.Subset.refl _),
      List.Subset.refl _,List.Subset.refl _⟩
    refine ⟨b,le,by simp [b,Bank.cost]; omega,fun _ => by simp [b],fun len => ?_⟩
    have old := four_hit h (whole.resolve_left (by omega))
    exact ⟨old.1.grow le,old.2.grow le⟩
  · obtain ⟨c,ok⟩ := make_hit h ne
    let b := {a with hits := c :: a.hits}
    have le : Ext a b := ⟨List.Subset.refl _,List.subset_cons_of_subset _ (List.Subset.refl _),
      List.Subset.refl _⟩
    exact ⟨b,le,by simp [b,Bank.cost]; omega,fun u => (whole u).elim,
      fun _ => ok b le (by simp [b])⟩

#print axioms pay
end Round23
