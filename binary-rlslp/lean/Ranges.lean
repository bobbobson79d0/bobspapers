import Bank
import Cuts

open Round19
namespace Round23
variable {α : Type} {a b : Bank α} {g : α → Bool} {x y z : List α} {c : α}

def Live (g : α → Bool) (a : Bank α) (x : List α) :=
  (∀ c ∈ x, g c = false → c ∈ a.marks) ∧ (∀ z, Run g x z → Paid a z)

theorem Live.grow (h : Live g a x) (le : Ext a b) : Live g b x :=
  ⟨fun _ m e => le.2.2 (h.1 _ m e),fun z r => (h.2 z r).grow le⟩

theorem Live.empty : Live g a [] := by
  refine ⟨by simp,?_⟩
  rintro z ⟨l,r,h,_⟩
  simp at h
  rw [h.2.1]
  exact nil_paid a

theorem front (g : α → Bool) (x : List α) :
    ∃ r, x = x.takeWhile g ++ r ∧ Clean g (x.takeWhile g) ∧ StopR g r := by
  induction x with
  | nil => exact ⟨[],rfl,by simp [Clean],by simp [StopR]⟩
  | cons c x ih =>
    cases hc : g c with
    | false => exact ⟨c::x,by simp [hc],by simp [hc,Clean],by simp [StopR,hc]⟩
    | true =>
      obtain ⟨r,h,u,v⟩ := ih
      refine ⟨r,by simpa [hc] using h,?_,v⟩
      simp only [Clean,List.takeWhile_cons,hc,ite_true,List.mem_cons] at u ⊢
      rintro d (rfl|m)
      · exact hc
      · exact u d m

theorem back (g : α → Bool) (x : List α) :
    ∃ l, x = l ++ tailRun g x ∧ StopL g l ∧ Clean g (tailRun g x) := by
  obtain ⟨r,h,u,v⟩ := front g x.reverse
  refine ⟨r.reverse,by simpa [tailRun] using congrArg List.reverse h,?_,?_⟩
  · simpa [StopL,StopR] using v
  · simpa [Clean,tailRun] using u

theorem live_tail (h : Live g a x) : Paid a (tailRun g x) := by
  obtain ⟨l,e,s,f⟩ := back g x
  exact h.2 _ ⟨l,[],by simpa using e,s,f,by simp [StopR]⟩

theorem live_front (h : Live g a x) : Paid a (x.takeWhile g) := by
  obtain ⟨r,e,f,s⟩ := front g x
  exact h.2 _ ⟨[],r,by simpa using e,by simp [StopL],f,s⟩

theorem middle (h : Live g a (x++y)) : Paid a (tailRun g x ++ y.takeWhile g) := by
  obtain ⟨l,ex,sl,fx⟩ := back g x
  obtain ⟨r,ey,fy,sr⟩ := front g y
  refine h.2 _ ⟨l,r,?_,sl,?_,sr⟩
  · calc
      x ++ y = (l ++ tailRun g x) ++ (y.takeWhile g ++ r) := congr (congrArg List.append ex) ey
      _ = _ := by simp
  · simp [Clean] at fx fy ⊢
    grind

theorem left_live (h : Live g a (x++y)) :
    ∃ b, Ext a b ∧ b.cost ≤ a.cost+1 ∧ Live g b x := by
  obtain ⟨b,e,sz,p⟩ := pay (Make.left (middle h))
  refine ⟨b,e,sz,fun _ m f => e.2.2 (h.1 _ (List.mem_append_left _ m) f),?_⟩
  rintro z ⟨l,r,eq,sl,f,sr⟩
  by_cases er : r = []
  · rw [eq,er,List.append_nil,trimL sl f] at p
    exact p
  · refine (h.2 z ⟨l,r++y,by simp [eq],sl,f,?_⟩).grow e
    obtain ⟨c,hc⟩ := head_of_ne er
    simp [StopR,List.head?_append,hc,sr c hc]

theorem right_live (h : Live g a (x++y)) :
    ∃ b, Ext a b ∧ b.cost ≤ a.cost+1 ∧ Live g b y := by
  obtain ⟨b,e,sz,p⟩ := pay (Make.right (middle h))
  refine ⟨b,e,sz,fun _ m f => e.2.2 (h.1 _ (List.mem_append_right _ m) f),?_⟩
  rintro z ⟨l,r,eq,sl,f,sr⟩
  by_cases el : l = []
  · rw [eq,el,List.nil_append,trimR sr f] at p
    exact p
  · refine (h.2 z ⟨x++l,r,by simp [eq],?_,f,sr⟩).grow e
    obtain ⟨c,hc⟩ := last_of_ne el
    simp [StopL,List.getLast?_append,hc,sl c hc]

-- A single new label between two old lists can affect only its own run.
theorem bridge (l : Live g a x) (r : Live g a y)
    (mark : g c = false → c ∈ a.marks)
    (run : g c = true → Paid a (tailRun g x ++ c :: y.takeWhile g)) :
    Live g a (x ++ c :: y) := by
  constructor
  · intro d m f
    simp only [List.mem_append,List.mem_cons] at m
    rcases m with m|rfl|m
    · exact l.1 _ m f
    · exact mark f
    · exact r.1 _ m f
  · rintro w ⟨s,t,eq,sl,f,sr⟩
    rcases cleave eq with ⟨u,hx,ht⟩|⟨u,hs,hy⟩|⟨u,v,hx,hy,rfl,_,nv⟩
    · exact l.2 _ ⟨s,u,hx,sl,f,fun b hb => sr b (by simp [ht,List.head?_append,hb])⟩
    · cases u with
      | cons d u =>
        simp only [List.cons_append,List.cons.injEq] at hy
        refine r.2 _ ⟨u,t,hy.2,?_,f,sr⟩
        intro i hi
        exact sl i (by simp [hs,List.getLast?_append,List.getLast?_cons,hi])
      | nil =>
        rw [List.append_nil] at hs
        subst s
        cases w with
        | nil => exact nil_paid _
        | cons d w =>
          simp only [List.nil_append,List.cons_append,List.cons.injEq] at hy
          obtain ⟨rfl,rfl⟩ := hy
          have emp : tailRun g x = [] := by
            simpa using trimL sl (z:=[]) (by simp [Clean])
          have pp := run (f _ List.mem_cons_self)
          rw [emp,List.nil_append,trimR sr (z:=w) (fun d hd => f _ (List.mem_cons_of_mem _ hd))] at pp
          exact pp
    · obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil nv
      simp only [List.cons_append,List.cons.injEq] at hy
      obtain ⟨rfl,rfl⟩ := hy
      have pp := run (f _ (List.mem_append_right _ List.mem_cons_self))
      rw [hx,trimL sl (fun i hi => f _ (List.mem_append_left _ hi)),
        trimR sr (z:=v) (fun i hi => f _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi)))] at pp
      exact pp

end Round23
