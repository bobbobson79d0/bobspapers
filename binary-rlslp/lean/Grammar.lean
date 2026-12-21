import Runs
import Scan

/-! Simultaneous accounting for a grammar over actual strings.
    Round 19 supplies run decompositions. Round 23 supplies marker scans.
    Heads of environments are the most recent rows. -/
open Round19
namespace Ledger39
variable {a b : Bank} {g : Nat → Bool} {x y w l r : Word} {c : Nat}

def Site (a : Bank) (w : Word) (u v : Option Nat) :=
  Pure a w ∨ ∃ z, (u = some z ∨ v = some z) ∧ Anchored a w z

def Live (g : Nat → Bool) (a : Bank) (x : Word) :=
  (∀ c ∈ x, g c = false → c ∈ a.boundaries) ∧
  ∀ l w r, x = l ++ w ++ r → StopL g l → Clean g w → StopR g r →
    Site a w l.getLast? r.head?

theorem Site.win {u v} (h : Site a w u v) : Windows a w := by
  rcases h with p | ⟨_,_,p⟩ <;> exact p.1

theorem Site.pure (h : Site a w none none) : Pure a w := by simpa [Site] using h

theorem Site.extend {u v u' v'} (h : Site a w u v)
    (hu : ∀ i, u = some i → u' = some i) (hv : ∀ i, v = some i → v' = some i) :
    Site a w u' v' := by
  rcases h with p | ⟨z,e,t⟩
  · exact .inl p
  exact .inr ⟨z,e.imp (hu z) (hv z),t⟩

theorem Live.grow (h : Live g a x) (p : Step a b) : Live g b x := by
  constructor
  · intro c m hc
    have old := h.1 c m hc
    cases p <;> simp [old]
  · intro l w r e sl f sr
    rcases h.2 l w r e sl f sr with q | ⟨z,ne,q⟩
    · exact .inl (oldPure p q)
    exact .inr ⟨z,ne,oldTag p q⟩

theorem Live.asPure (h : Live g a x) (cl : Clean g x) : Pure a x :=
  (h.2 [] x [] (by simp) (by simp [StopL]) cl (by simp [StopR])).pure

theorem pureLive (h : Pure a x) (cl : Clean g x) : Live g a x := by
  refine ⟨fun i m f => by have := cl i m; grind,?_⟩
  rintro l w r rfl sl _ sr
  have le : l = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv⟩ := last_of_ne ne
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hv
    have := cl v (by simp [hu])
    have := sl v hv
    grind
  have re : r = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,hv⟩ := head_of_ne ne
    obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp hv
    have := cl v (by simp [hu])
    have := sr v hv
    grind
  exact .inl (by simpa [le,re] using h)

def frontTag (g : Nat → Bool) (x : Word) := (x.drop (x.takeWhile g).length).head?
def backTag (g : Nat → Bool) (x : Word) := frontTag g x.reverse

theorem frontEq (sr : StopR g r) (cl : Clean g w) :
    frontTag g (w++r) = r.head? := by simp [frontTag,trimR sr cl]

theorem backEq (sl : StopL g l) (cl : Clean g w) :
    backTag g (l++w) = l.getLast? := by
  have rev : StopR g l.reverse := by simpa [StopL,StopR] using sl
  unfold backTag
  rw [List.reverse_append,frontEq rev (by simpa [Clean] using cl)]
  simp

-- Any clean substring lies within a maximal clean run.
theorem Live.inside (h : Live g a x) (i : w <:+: x) (f : Clean g w) : Windows a w := by
  obtain ⟨l,r,rfl⟩ := i
  obtain ⟨u,el,sl,fl⟩ := Round23.back g l
  obtain ⟨v,er,fr,sr⟩ := Round23.front g r
  let z := tailRun g l ++ w ++ r.takeWhile g
  have e : l ++ w ++ r = u ++ z ++ v := by
    simp only [z, List.append_assoc]
    rw [← er]
    rw [← List.append_assoc u,← el]
  have clean : Clean g z := by simp [z,Clean] at fl f fr ⊢; grind
  exact subwin ⟨_,_,rfl⟩ (h.2 u z v e sl clean sr).win

def Advance (g : Nat → Bool) (a : Bank) (w : Word) := ∃ b, Step a b ∧ Live g b w

theorem clip (h : Live g a x) (i : w <:+: x) : Advance g a w := by
  by_cases cl : Clean g w
  · obtain ⟨b,e,q⟩ := pureClip (h.inside i cl) (List.infix_refl w)
    exact ⟨b,e,pureLive q cl⟩
  obtain ⟨s,t,eq⟩ := i
  obtain ⟨u,eu,sl,fl⟩ := Round23.back g w
  obtain ⟨v,ev,fr,sr⟩ := Round23.front g w
  have nu : u ≠ [] := by
    intro bad
    rw [bad,List.nil_append] at eu
    exact cl (eu.symm ▸ fl : Clean g w)
  have nv : v ≠ [] := by
    intro bad
    rw [bad,List.append_nil] at ev
    exact cl (ev.symm ▸ fr : Clean g w)
  obtain ⟨p,hp⟩ := last_of_ne nu
  obtain ⟨q,hq⟩ := head_of_ne nv
  have sub : w <:+: x := ⟨s,t,eq⟩
  obtain ⟨b,e,left,right⟩ := ends (h.inside ((show w.takeWhile g <+: w from ⟨v,ev.symm⟩).isInfix.trans sub) fr)
    (h.inside ((show tailRun g w <:+ w from ⟨u,eu.symm⟩).isInfix.trans sub) fl) q p
  have old := h.grow e
  refine ⟨b,e,fun c m => old.1 c (sub.subset m),?_⟩
  intro l z r dec ls f rs
  by_cases le : l = []
  · rw [le,List.nil_append] at dec
    have same := List.append_inj (ev.symm.trans dec)
      (by rw [dec,trimR rs f])
    exact .inr ⟨q,.inr (by rw [← same.2,hq]),by rw [← same.1]; exact left⟩
  by_cases re : r = []
  · rw [re,List.append_nil] at dec
    have same := List.append_inj' (eu.symm.trans dec)
      (by rw [dec,trimL ls f])
    exact .inr ⟨p,.inl (by rw [← same.1,hp]),by rw [← same.2]; exact right⟩
  obtain ⟨d,hd⟩ := last_of_ne le
  obtain ⟨k,hk⟩ := head_of_ne re
  have last : (s ++ l).getLast? = l.getLast? := by simp [List.getLast?_append,hd]
  have first : (r ++ t).head? = r.head? := by simp [List.head?_append,hk]
  rw [← last,← first]
  exact old.2 (s++l) z (r++t) (by rw [← eq,dec]; simp)
    (by simpa only [StopL,last] using ls) f (by simpa only [StopR,first] using rs)

def Seam (g : Nat → Bool) (a : Bank) (x y : Word) (c : Nat) :=
  (g c = false → c ∈ a.boundaries) ∧
  (g c = true → Site a (tailRun g x ++ c :: y.takeWhile g) (backTag g x) (frontTag g y))

theorem prepare (hx : Live g a x) (hy : Live g a y) (c : Nat) :
    ∃ b, Step a b ∧ Seam g b x y c := by
  cases hc : g c with
  | false => exact ⟨_,.boundary c,by simp [Seam,hc]⟩
  | true =>
    obtain ⟨u,eu,sl,fl⟩ := Round23.back g x
    obtain ⟨v,ev,fr,sr⟩ := Round23.front g y
    have L := hx.2 u _ [] (by simpa using eu) sl fl (by simp [StopR])
    have R := hy.2 [] _ v (by simpa using ev) (by simp [StopL]) fr sr
    have le : backTag g x = u.getLast? := (congrArg (backTag g) eu).trans (backEq sl fl)
    have re : frontTag g y = v.head? := (congrArg (frontTag g) ev).trans (frontEq sr fr)
    simp only [Seam,hc,le,re,Bool.true_eq_false, false_implies, true_implies,true_and]
    by_cases tagged : ∃ z, u.getLast? = some z ∨ v.head? = some z
    · obtain ⟨z,hz⟩ := tagged
      obtain ⟨b,e,p⟩ := anchoredJoin L.win R.win c z
      exact ⟨b,e,.inr ⟨z,hz,p⟩⟩
    have lu : u.getLast? = none := by cases h : u.getLast? <;> grind
    have rv : v.head? = none := by cases h : v.head? <;> grind
    rw [lu] at L
    rw [rv] at R
    obtain ⟨b,e,p⟩ := pureJoin L.pure R.pure c
    exact ⟨b,e,.inl p⟩

theorem assemble (hx : Live g a x) (hy : Live g a y) (h : Seam g a x y c) :
    Live g a (x ++ c :: y) := by
  constructor
  · intro d m f
    simp only [List.mem_append,List.mem_cons] at m
    rcases m with m|rfl|m
    · exact hx.1 _ m f
    · exact h.1 f
    · exact hy.1 _ m f
  intro s w t eq sl f sr
  rcases cleave eq with ⟨u,ex,et⟩|⟨u,es,ey⟩|⟨u,v,ex,ey,rfl,_,nv⟩
  · have front : ∀ i, u.head? = some i → t.head? = some i :=
      fun i hi => by simp [et,List.head?_append,hi]
    exact (hx.2 s w u ex sl f (fun i hi => sr i (front i hi))).extend (fun _ m => m) front
  · cases u with
    | cons d u =>
      simp only [List.cons_append,List.cons.injEq] at ey
      have back : ∀ i, u.getLast? = some i → s.getLast? = some i :=
        fun i hi => by simp [es,List.getLast?_append,List.getLast?_cons,hi]
      exact (hy.2 u w t ey.2 (fun i hi => sl i (back i hi)) f sr).extend back (fun _ m => m)
    | nil =>
      rw [List.append_nil] at es
      subst s
      cases w with
      | nil => exact .inl (empty _)
      | cons d w =>
        simp only [List.nil_append,List.cons_append,List.cons.injEq] at ey
        obtain ⟨rfl,rfl⟩ := ey
        have emp : tailRun g x = [] := by simpa using trimL sl (z:=[]) (by simp [Clean])
        have tag : backTag g x = x.getLast? := by simpa using backEq sl (w:=[]) (by simp [Clean])
        have fw : Clean g w := fun i m => f i (List.mem_cons_of_mem _ m)
        have p := h.2 (f _ List.mem_cons_self)
        rwa [emp,List.nil_append,trimR sr fw,tag,frontEq sr fw] at p
  · obtain ⟨d,v,rfl⟩ := List.exists_cons_of_ne_nil nv
    simp only [List.cons_append,List.cons.injEq] at ey
    obtain ⟨rfl,rfl⟩ := ey
    have fu : Clean g u := fun i m => f i (List.mem_append_left _ m)
    have fv : Clean g v := fun i m => f i (List.mem_append_right _ (List.mem_cons_of_mem _ m))
    have p := h.2 (f _ (List.mem_append_right _ List.mem_cons_self))
    rwa [ex,trimL sl fu,trimR sr fv,backEq sl fu,frontEq sr fv] at p

theorem combine (hx : Live g a x) (hy : Live g a y) (c : Nat) : Advance g a (x ++ c :: y) := by
  obtain ⟨b,e,p⟩ := prepare hx hy c
  exact ⟨b,e,assemble (hx.grow e) (hy.grow e) p⟩

theorem sameTag (nx : ¬Clean g x) (c k : Nat) :
    backTag g (Round23.copies x c k) = backTag g x := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨l,e,s,f⟩ := Round23.back g x
    have ne : l ≠ [] := by
      intro q
      rw [q,List.nil_append] at e
      exact nx (e.symm ▸ f : Clean g x)
    obtain ⟨v,hv⟩ := last_of_ne ne
    have last : (Round23.copies x c k ++ c :: l).getLast? = l.getLast? := by
      simp [List.getLast?_append,List.getLast?_cons,hv]
    have stop : StopL g (Round23.copies x c k ++ c :: l) := by
      simpa only [StopL,last] using s
    have d : Round23.copies x c (k+1) =
        (Round23.copies x c k ++ c :: l) ++ tailRun g x := by
      simp only [Round23.copies,List.append_assoc,List.cons_append]
      rw [← e]
    rw [d,backEq stop f,last,← backEq s f,← e]

theorem times (hx : Live g a x) (c k : Nat) : Advance g a (Round23.copies x c k) := by
  by_cases cl : Clean g x ∧ g c = true
  · have full : Clean g (Round23.copies x c k) := by
      induction k with
      | zero => exact cl.1
      | succ k ih =>
        simp only [Round23.copies,Clean,List.mem_append,List.mem_cons] at *
        grind
    have form (i : Nat) : Round23.copies x c i = repeated x c i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Round23.copies_left,ih,repeated]
    match k with
    | 0 => exact ⟨_,.keep,hx⟩
    | 1 => exact combine hx hx c
    | j+2 =>
      obtain ⟨b,e,p⟩ := power (hx.asPure cl.1).1 c j
      exact ⟨b,e,pureLive (by rwa [form]) full⟩
  obtain ⟨b,e,p⟩ := prepare hx hx c
  refine ⟨b,e,?_⟩
  induction k with
  | zero => exact hx.grow e
  | succ k ih =>
    refine assemble ih (hx.grow e) ⟨p.1,fun hc => ?_⟩
    rw [Round23.tail_same cl,sameTag (fun nx => cl ⟨nx,hc⟩)]
    exact p.2 hc

open Round23 (Text gaps rep append_gap rep_gap)
variable {β : Type} {env : List (Text β)} {T : Text β}

inductive Rule (env : List (Text β)) : Text β → Prop
  | lit (c : Option β) : Rule env [c]
  | cat {x y : Text β} : x ∈ env → y ∈ env → Rule env (x++y)
  | power {x : Text β} (n) : x ∈ env → Rule env (rep x n)
  | cut {l w r : Text β} : l++w++r ∈ env → Rule env w

inductive Program : List (Text β) → Prop
  | empty : Program []
  | add {env : List (Text β)} {w : Text β} : Program env → Rule env w → Program (w :: env)

theorem subGaps (f : List β → Nat) (l w r : Text β) :
    gaps f w <:+: gaps f (l++w++r) := by
  have i : gaps f w <:+: gaps f (l++w) := by
    rcases append_gap f l w with ⟨_,h⟩|⟨h,_⟩|⟨c,h⟩
    · simp [h]
    · simp [h]
    exact ⟨gaps f l ++ [c],[],by simp [h]⟩
  apply i.trans
  rcases append_gap f (l++w) r with ⟨h,_⟩|⟨_,h⟩|⟨c,h⟩
  · rw [h]; simp
  · simp [h]
  exact ⟨[],c :: gaps f r,by rw [h]; simp⟩

theorem charge (f : List β → Nat) (g : Nat → Bool) (sys : Program env) :
    ∃ b, Valid b env.length ∧ ∀ x ∈ env, Live g b (gaps f x) := by
  induction sys with
  | empty => exact ⟨{},init,by simp⟩
  | @add env w sys rule ih =>
    obtain ⟨a,ok,old⟩ := ih
    have adv : Advance g a (gaps f w) := by
      cases rule with
      | lit c =>
        have e : gaps f [c] = [] := by cases c <;> rfl
        rw [e]
        exact ⟨_,.keep,pureLive (empty _) (by simp [Clean])⟩
      | @cat x y hx hy =>
        rcases append_gap f x y with ⟨h,_⟩|⟨h,_⟩|⟨c,h⟩
        · rw [h]; exact ⟨_,.keep,old _ hx⟩
        · rw [h]; exact ⟨_,.keep,old _ hy⟩
        · rw [h]; exact combine (old _ hx) (old _ hy) c
      | @power x n hx =>
        rcases rep_gap f x n with h|⟨c,h⟩
        · rw [h]; exact ⟨_,.keep,old _ hx⟩
        · rw [h]; exact times (old _ hx) c n
      | @cut l _ r h => exact clip (old _ h) (subGaps f l w r)
    obtain ⟨b,e,new⟩ := adv
    refine ⟨b,validStep ok e,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|m
    · exact new
    · exact (old _ m).grow e

-- D may contain just the two boundary labels neighboring this run.
def Occurs (g : Nat → Bool) (x w D : Word) :=
  ∃ l r, x = l ++ w ++ r ∧ StopL g l ∧ Clean g w ∧ StopR g r ∧
    ∀ z, l.getLast? = some z ∨ r.head? = some z → z ∈ D

def Required (g : Nat → Bool) (x w : Word) :=
  Special w ∧ ∃ D E, Occurs g x w D ∧ Occurs g x w E ∧
    (∀ i ∈ D, i ∉ E) ∧ (w.length = 4 → ∃ F, Occurs g x w F ∧ ∀ i ∈ F, i ∉ D ∧ i ∉ E)

theorem see (live : Live g a x) (need : Required g x w) : observed a w := by
  by_cases d : w ∈ a.direct
  · exact .inl d
  have witness : ∀ D, Occurs g x w D → ∃ i ∈ D, tagged a w i := by
    rintro D ⟨l,r,eq,sl,f,sr,within⟩
    rcases live.2 l w r eq sl f sr with p | ⟨z,hz,p⟩
    · exact False.elim (d (p.2.2 need.1))
    exact ⟨z,within z hz,(p.2 need.1).resolve_left d⟩
  obtain ⟨D,E,ld,le,ne,more⟩ := need.2
  obtain ⟨i,hi,ti⟩ := witness D ld
  obtain ⟨j,hj,tj⟩ := witness E le
  refine .inr ⟨i,j,fun e => ne i hi (e.symm ▸ hj),ti,tj,?_⟩
  intro size
  obtain ⟨F,lf,away⟩ := more size
  obtain ⟨k,hk,tk⟩ := witness F lf
  exact ⟨k,fun e => (away k hk).1 (e.symm ▸ hi),fun e => (away k hk).2 (e.symm ▸ hj),tk⟩

-- The graph application supplies the lists of boundaries and distinct payloads.
-- Any hit list meeting every clean four-window satisfies the last conjunct.
theorem grammarLower (f : List β → Nat) (g : Nat → Bool)
    (sys : Program env) (root : T ∈ env)
    (bs : Word) (bd : bs.Nodup) (labels : ∀ i ∈ bs, i ∈ gaps f T ∧ g i = false)
    (rs : List Word) (nd : rs.Nodup) (req : ∀ w ∈ rs, Required g (gaps f T) w) :
    ∃ hits : Word, bs.length + rs.length + hits.length ≤ env.length ∧
      ∀ w, w <:+: gaps f T → Clean g w → w.length = 4 → ∃ i ∈ w, i ∈ hits := by
  obtain ⟨b,v,all⟩ := charge f g sys
  have live := all _ root
  have subset : bs ⊆ b.boundaries := fun i m => live.1 i (labels _ m).1 (labels _ m).2
  refine ⟨b.hits,lower v rs nd (fun w h => see live (req w h))
    (bd.length_le_of_subset subset) (Nat.le_refl _),?_⟩
  intro w i c n
  exact live.inside i c w (List.infix_refl _) n

#print axioms clip
#print axioms assemble
#print axioms times
#print axioms subGaps
#print axioms charge
#print axioms see
#print axioms grammarLower
end Ledger39
