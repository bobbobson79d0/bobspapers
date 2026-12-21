import Ranges
open Round19
namespace Round23
variable {α : Type} {a b : Bank α} {g : α → Bool} {x y : List α} {c : α}

def Step (g : α → Bool) (a : Bank α) (w : List α) :=
  ∃ b, Ext a b ∧ b.cost ≤ a.cost + 1 ∧ Live g b w

theorem Live.stay (h : Live g a x) : Step g a x := ⟨a,.refl a,by omega,h⟩

theorem prepare (l : Live g a x) (r : Live g a y) (c : α) :
    ∃ b, Ext a b ∧ b.cost ≤ a.cost+1 ∧ (g c = false → c ∈ b.marks) ∧
        (g c = true → Paid b (tailRun g x ++ c :: y.takeWhile g)) := by
  cases h : g c with
  | false =>
    let b := {a with marks := c::a.marks}
    exact ⟨b,⟨List.Subset.refl _,List.Subset.refl _,
      List.subset_cons_of_subset _ (List.Subset.refl _)⟩,
      by simp [Bank.cost,b];omega,fun _ => by simp [b],by simp⟩
  | true =>
    obtain ⟨b,e,u,p⟩ := pay (Make.join c (live_tail l) (live_front r))
    exact ⟨b,e,u,by simp,fun _ => p⟩

theorem join_step (l : Live g a x) (r : Live g a y) (c : α) :
    Step g a (x ++ c :: y) := by
  obtain ⟨b,e,u,m,p⟩ := prepare l r c
  exact ⟨b,e,u,bridge (l.grow e) (r.grow e) m p⟩

def copies (x : List α) (c : α) : Nat → List α
  | 0 => x
  | k+1 => copies x c k ++ c :: x

theorem copies_left (x : List α) (c : α) (k : Nat) :
    copies x c (k+1) = x ++ c :: copies x c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,ih]; simp; exact ih

theorem live_clean (p : Paid a x) (cl : Clean g x) : Live g a x := by
  refine ⟨fun i hi f => by have := cl i hi; grind,?_⟩
  rintro z ⟨l,r,rfl,sl,_,sr⟩
  have le : l = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv⟩ := last_of_ne ne
    obtain ⟨w,hw⟩ := List.getLast?_eq_some_iff.mp hv
    have yes := cl v (by simp [hw])
    have := sl v hv
    grind
  have re : r = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv⟩ := head_of_ne ne
    obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp hv
    have yes := cl v (by simp [hw])
    have := sr v hv
    grind
  simpa [le,re] using p

theorem tail_same (h : ¬ (Clean g x ∧ g c = true)) (k : Nat) :
    tailRun g (copies x c k) = tailRun g x := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨l,ex,sl,fx⟩ := back g x
    have stop : StopL g (copies x c k ++ c :: l) := by
      intro i eq
      by_cases empty : l = []
      · have clean : Clean g x := by
          simp [empty] at ex
          simpa [← ex] using fx
        simp [empty] at eq
        subst i
        cases f : g c with
        | false => rfl
        | true => exact (h ⟨clean,f⟩).elim
      · obtain ⟨v,hv⟩ := last_of_ne empty
        simp [List.getLast?_append,List.getLast?_cons,hv] at eq
        exact eq ▸ sl v hv
    have decomp : copies x c (k+1) = (copies x c k ++ c :: l) ++ tailRun g x := by
      simp only [copies,List.append_assoc,List.cons_append]
      rw [← ex]
    rw [decomp,trimL stop fx]

theorem power_step (l : Live g a x) (c : α) (k : Nat) :
    Step g a (copies x c k) := by
  by_cases all : Clean g x ∧ g c = true
  · have full : Clean g (copies x c k) := by
      induction k with
      | zero => exact all.1
      | succ k ih =>
        simp only [Clean,copies,List.mem_append,List.mem_cons] at *
        grind
    cases k with
    | zero => exact l.stay
    | succ k =>
      cases k with
      | zero => exact join_step l l c
      | succ k =>
        have p := l.2 x ⟨[],[],by simp,by simp [StopL],all.1,by simp [StopR]⟩
        obtain ⟨b,e,u,m⟩ := pay (Make.periodic c (copies x c k) p)
        refine ⟨b,e,u,live_clean ?_ full⟩
        rw [copies,copies_left]
        simpa using m
  · obtain ⟨b,e,u,m,p⟩ := prepare l l c
    refine ⟨b,e,u,?_⟩
    induction k with
    | zero => exact l.grow e
    | succ k ih =>
      rw [copies]
      apply bridge ih (l.grow e) m
      rwa [tail_same all k]

#print axioms power_step
end Round23
