import Lines

open Round15
namespace Round19
variable {α : Type} {good : α → Bool} {x y z : List α} {a b : α}

theorem Run.extend_left (h : Run good y z) (s : StopL good x) : Run good (x++y) z := by
  obtain ⟨l,r,rfl,sl,c,sr⟩ := h
  refine ⟨x++l,r,by simp,?_,c,sr⟩
  by_cases e : l = []
  · simpa [e] using s
  obtain ⟨i,hi⟩ := last_of_ne e
  simp [StopL,List.getLast?_append,hi,sl i hi]

theorem Run.extend_right (h : Run good x z) (s : StopR good y) : Run good (x++y) z := by
  obtain ⟨l,r,rfl,sl,c,sr⟩ := h
  refine ⟨l,r++y,by simp,sl,c,?_⟩
  by_cases e : r = []
  · simpa [e] using s
  obtain ⟨i,hi⟩ := head_of_ne e
  simp [StopR,List.head?_append,hi,sr i hi]

theorem safe_short (len : x.length ≤ 2) : Safe good x := by
  intro l z r nz _ eq
  have := List.length_pos_iff.mpr nz
  have size := congrArg List.length eq
  simp at size
  omega

def Item.first : Item → Sym
  | .finish v => .vertex v
  | _ => .bar
def Item.last : Item → Sym
  | .start v => .vertex v
  | _ => .bar

theorem Item.first_mem (e : Item) : e.first ∈ e.raw := by cases e <;> simp [first,raw]
theorem Item.last_mem (e : Item) : e.last ∈ e.raw := by cases e <;> simp [last,raw]
theorem Item.first_ne (e f : Item) : e.first ≠ .sep f := by cases e <;> simp [first]
theorem Item.last_ne (e f : Item) : e.last ≠ .sep f := by cases e <;> simp [last]

namespace Layout
variable (G : Layout) {i j : Nat} {e f : Item} {es : List Item} {u : Letter × Letter}

theorem first_active (he : e ∈ G.items) : Active G.items e.first :=
  Or.inr ⟨e,he,Or.inl e.first_mem⟩
theorem last_active (he : e ∈ G.items) : Active G.items e.last :=
  Or.inr ⟨e,he,Or.inl e.last_mem⟩
theorem sep_active (he : e ∈ G.items) : Active G.items (.sep e) :=
  Or.inr ⟨e,he,Or.inr rfl⟩

theorem payload_head (i e) : (G.payload i e).head? = some (G.pt i e.first) := by
  cases e <;> rfl
theorem payload_end (i e) : (G.payload i e).getLast? = some (G.pt i e.last) := by
  cases e <;> rfl
theorem payload_clean (i e) : Clean ok (G.payload i e) := by
  cases e <;> simp [Clean,payload,Item.raw,pt,ok]
theorem payload_cuts (i e) : cuts ok (G.payload i e) = [] := by
  cases e <;> rfl
theorem payload_safe (i e) : Safe ok (G.payload i e) := by
  cases e with
  | start v | finish v => exact safe_short (by simp [payload,Item.raw])
  | edge u v =>
    intro l z r nz _ eq
    have := List.length_pos_iff.mpr nz
    have size := congrArg List.length eq
    simp [payload,Item.raw] at size
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by omega : z.length = 1)
    have small : l.length ≤ 2 := by simp at size; omega
    match l with
    | [] | [_] | [_,_] => simp [payload,Item.raw,pt] at eq; grind
    | _::_::_::_ => simp at small

/-- All cuts from the first payload through the right guard. -/
inductive Inside (G : Layout) (i : Nat) (es : List Item) : Letter × Letter → Prop
  | before {e : Item} (he : e ∈ es) : Inside G i es (G.pt i e.last, G.pt i (.sep e))
  | after {e f : Item} (he : e ∈ es) (hf : f ∈ es) : Inside G i es (G.pt i (.sep e), G.pt i f.first)
  | close {e : Item} (he : e ∈ es) : Inside G i es (G.pt i (.sep e), G.R i)

theorem Inside.weaken (h : G.Inside i es u) : G.Inside i (e::es) u := by
  cases h with
  | before he => exact .before (List.mem_cons_of_mem _ he)
  | after he hf => exact .after (List.mem_cons_of_mem _ he) (List.mem_cons_of_mem _ hf)
  | close he => exact .close (List.mem_cons_of_mem _ he)

theorem Inside.fresh (h : G.Inside i es u) (absent : e ∉ es) :
    u.1 ≠ G.pt i (.sep e) ∧ u.2 ≠ G.pt i (.sep e) := by
  cases h with
  | before he => simp [pt, Item.last_ne]; grind
  | after he _ => simp [pt, Item.first_ne]; grind
  | close he => simp [pt,R]; grind

def body (i : Nat) : List Item → List Letter
  | [] => [G.R i]
  | e::es => G.payload i e ++ [G.pt i (.sep e)] ++ body i es

theorem body_head (i e es) : (G.body i (e::es)).head? = some (G.pt i e.first) := by
  simp [body,List.head?_append,G.payload_head]
theorem body_end (i es) : (G.body i es).getLast? = some (G.R i) := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [body,List.getLast?_append,ih]; rfl

theorem sep_end (i e) :
    (G.payload i e ++ [G.pt i (.sep e)]).getLast? = some (G.pt i (.sep e)) := by simp

theorem body_safe (i es) : Safe ok (G.body i es) := by
  induction es with
  | nil => exact safe_short (by simp [body])
  | cons e es ih =>
    have nonempty : G.body i es ≠ [] := by
      intro h; have := G.body_end i es; simp [h] at this
    obtain ⟨b,hb⟩ := head_of_ne nonempty
    refine safe_join (G.sep_end i e) hb (by simp [pt,ok]) ?_ ih
    exact safe_join (G.payload_end i e) (b:=G.pt i (.sep e)) rfl (by simp [pt,ok])
      (G.payload_safe i e) (safe_short (by simp))

theorem body_run (i) (he : e ∈ es) : Run ok (G.body i es) (G.payload i e) := by
  induction es with
  | nil => simp at he
  | cons f es ih =>
    rcases List.mem_cons.mp he with rfl|h
    · refine ⟨[],[G.pt i (.sep e)] ++ G.body i es,by simp [body],by simp [StopL],
        G.payload_clean _ _,by simp [StopR,pt,ok]⟩
    · exact (ih h).extend_left (x:=G.payload i f ++ [G.pt i (.sep f)]) (by simp [StopL,pt,ok])

theorem body_cuts (i) (nd : es.Nodup) :
    (cuts ok (G.body i es)).Nodup ∧ (cuts ok (G.body i es)).length = 2*es.length ∧
    ∀ u ∈ cuts ok (G.body i es), G.Inside i es u := by
  induction es with
  | nil => simp [body,cuts]
  | cons e es ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨unique,len,all⟩ := ih nd
    have next : ∃ b, (G.body i es).head? = some b ∧
        G.Inside i (e::es) (G.pt i (.sep e),b) := by
      cases es with
      | nil => exact ⟨_,rfl,.close List.mem_cons_self⟩
      | cons f es => exact ⟨_,G.body_head _ _ _,.after List.mem_cons_self (by simp)⟩
    obtain ⟨b,hb,hit⟩ := next
    rw [body, cuts_join (G.sep_end i e) hb,
       cuts_join (G.payload_end i e) (y:=[G.pt i (.sep e)]) (b:=G.pt i (.sep e)) rfl,
       G.payload_cuts]
    have first : link ok (G.pt i e.last) (G.pt i (.sep e)) =
        [(G.pt i e.last,G.pt i (.sep e))] := by simp [link,pt,ok]
    have second : link ok (G.pt i (.sep e)) b = [(G.pt i (.sep e),b)] := rfl
    simp only [first,second,cuts,List.nil_append,List.cons_append,List.append_nil]
    refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,unique⟩⟩,
      by simp only [List.length_cons]; omega,?_⟩
    · intro h
      rcases List.mem_cons.mp h with eq|old
      · exact e.last_ne e (Letter.point.inj (Prod.mk.inj eq).1).1
      · exact ((all _ old).fresh G fresh).2 rfl
    · intro old; exact ((all _ old).fresh G fresh).1 rfl
    · intro p h
      rcases List.mem_cons.mp h with rfl|h
      · exact .before List.mem_cons_self
      rcases List.mem_cons.mp h with rfl|h
      · exact hit
      exact (all _ h).weaken G

/-- The gap to the next copy is assigned to its predecessor. -/
inductive Place (G : Layout) (i : Nat) : Letter × Letter → Prop
  | start (s : Sym) : Place G i (G.L i, G.pt i s)
  | middle {s t : Sym} (hs : Active G.items s) (ht : Active G.items t) (diff : s ≠ t) :
      Place G i (G.pt i s, G.pt i t)
  | stop {e : Item} (he : e ∈ G.items) : Place G i (G.pt i (.sep e), G.R i)
  | gap : Place G i (G.R i, G.L (i+1))

theorem Place.unique {v : Letter × Letter}
    (hi : i < G.p*G.p) (hj : j < G.p*G.p) (hu : G.Place i u) (hv : G.Place j v)
    (eq : u = v) : i = j := by
  cases hu <;> cases hv <;> obtain ⟨h,k⟩ := Prod.mk.inj eq <;> try contradiction
  · exact G.at_left h k
  · exact G.two_points hi hj (by assumption) (by assumption) (by assumption) h k
  · exact G.at_right hi hj (by assumption) h k
  · exact G.between h k

theorem Inside.place (h : G.Inside i G.items u) : G.Place i u := by
  cases h with
  | @before e he => exact .middle (G.last_active he) (G.sep_active he) (e.last_ne e)
  | @after e f he hf => exact .middle (G.sep_active he) (G.first_active hf) (Ne.symm (f.first_ne e))
  | close he => exact .stop he

def copy (i : Nat) := [G.L i] ++ G.body i G.items

theorem copy_head (i) : (G.copy i).head? = some (G.L i) := rfl
theorem copy_end (i) : (G.copy i).getLast? = some (G.R i) := by
  rw [copy,List.getLast?_append,G.body_end]; rfl

theorem copy_safe (i) : Safe ok (G.copy i) := by
  obtain ⟨b,hb⟩ := head_of_ne (show G.body i G.items ≠ [] from by
    intro h; have := G.body_end i G.items; simp [h] at this)
  exact safe_join (x:=[G.L i]) (a:=G.L i) rfl hb (by simp [L,ok])
    (safe_short (by simp)) (G.body_safe _ _)

theorem copy_run (i) (he : e ∈ G.items) : Run ok (G.copy i) (G.payload i e) :=
  (G.body_run i he).extend_left (x:=[G.L i]) (by simp [StopL,L,ok])

theorem copy_cuts (nonempty : G.items ≠ []) (i) :
    (cuts ok (G.copy i)).Nodup ∧ (cuts ok (G.copy i)).length = 2*G.items.length+1 ∧
      ∀ u ∈ cuts ok (G.copy i), G.Place i u ∧ u.1 ≠ G.R i := by
  obtain ⟨nd,len,all⟩ := G.body_cuts i G.unique
  obtain ⟨e,es,h⟩ := List.exists_cons_of_ne_nil nonempty
  have hb : (G.body i G.items).head? = some (G.pt i e.first) := by
    rw [h]; exact G.body_head _ _ _
  rw [copy,cuts_join (a:=G.L i) (x:=[G.L i]) rfl hb]
  change ((G.L i,G.pt i e.first)::cuts ok (G.body i G.items)).Nodup ∧
    ((G.L i,G.pt i e.first)::cuts ok (G.body i G.items)).length = _ ∧
      ∀ u ∈ (G.L i,G.pt i e.first)::cuts ok (G.body i G.items), _
  refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,by rw [List.length_cons,len],?_⟩
  · intro hm
    cases all _ hm
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨.start _,by simp [L,R]⟩
    exact ⟨(all _ hu).place G,by cases all _ hu <;> simp [pt,R]⟩

/-- k counts additional copies, so even k = 0 gives one full copy. -/
def word (i : Nat) : Nat → List Letter
  | 0 => G.copy i
  | k+1 => G.copy i ++ word (i+1) k

theorem word_head (i k) : (G.word i k).head? = some (G.L i) := by cases k <;> rfl
theorem word_ne (i k) : G.word i k ≠ [] := by
  intro h; have := G.word_head i k; simp [h] at this

theorem word_safe (i k) : Safe ok (G.word i k) := by
  induction k generalizing i with
  | zero => exact G.copy_safe i
  | succ k ih =>
    exact safe_join (G.copy_end i) (G.word_head (i+1) k) (by simp [R,ok])
      (G.copy_safe _) (ih _)

theorem word_run {k : Nat} (lo : i ≤ j) (hi : j ≤ i+k) (he : e ∈ G.items) :
    Run ok (G.word i k) (G.payload j e) := by
  induction k generalizing i with
  | zero => rw [show j = i by omega]; exact G.copy_run _ he
  | succ k ih =>
    by_cases h : j = i
    · subst j
      exact (G.copy_run i he).extend_right (y:=G.word (i+1) k)
        (by simp [StopR,G.word_head,L,ok])
    · exact (ih (i:=i+1) (by omega) (by omega)).extend_left (x:=G.copy i)
        (by simp [StopL,G.copy_end,R,ok])

/-- Every boundary pair in the actual guarded word occurs exactly once.
    Covers partial rows and the final wrap to the next slope. -/
theorem word_cuts (nonempty : G.items ≠ []) {k : Nat} (endpt : i+k < G.p*G.p) :
    (cuts ok (G.word i k)).Nodup ∧
    (cuts ok (G.word i k)).length + 1 = (k+1)*(2*G.items.length+2) ∧
    ∀ u ∈ cuts ok (G.word i k), ∃ j, i ≤ j ∧ j ≤ i+k ∧ G.Place j u := by
  induction k generalizing i with
  | zero =>
    obtain ⟨nd,len,all⟩ := G.copy_cuts nonempty i
    exact ⟨nd,by rw [word,len]; simp,fun _ h => ⟨i,by omega,by omega,(all _ h).1⟩⟩
  | succ k ih =>
    obtain ⟨nd,len,all⟩ := G.copy_cuts nonempty i
    obtain ⟨nd',len',all'⟩ := ih (i:=i+1) (by omega)
    rw [word,cuts_join (G.copy_end i) (G.word_head _ _)]
    let gap := (G.R i,G.L (i+1))
    have step : link ok (G.R i) (G.L (i+1)) = [gap] := rfl
    rw [step]
    have place : ∀ u ∈ (cuts ok (G.copy i) ++ [gap]), G.Place i u := by
      intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact (all _ hu).1
      · rw [List.mem_singleton.mp hu]; exact .gap
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,nd',?_⟩,?_,?_⟩
    · intro u hu v hv eq
      rw [List.mem_singleton.mp hv] at eq
      exact (all _ hu).2 (congrArg Prod.fst eq)
    · intro u hu v hv eq
      obtain ⟨j,lo,hi,hj⟩ := all' _ hv
      have := Place.unique G (by omega) (by omega) (place _ hu) hj eq
      omega
    · rw [List.length_append,List.length_append,len,Nat.succ_mul (k+1)]
      simp only [List.length_cons,List.length_nil]
      omega
    · intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact ⟨i,by omega,by omega,place _ hu⟩
      obtain ⟨j,lo,hi,hj⟩ := all' _ hu
      exact ⟨j,by omega,by omega,hj⟩

theorem guarded_cube_free (nonempty : G.items ≠ []) {k : Nat} (endpt : i+k < G.p*G.p) :
    Code.CubeFree (G.word i k) :=
  cube_free (G.word_cuts nonempty endpt).1 (G.word_safe _ _)

end Layout
end Round19
