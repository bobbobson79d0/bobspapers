import Scan
import Cover

open Round19
namespace Round23
abbrev Pair := Letter × Letter

def good (p : Pair) : Bool := ok p.1 && ok p.2
def adj : List Letter → List Pair
  | i::j::w => (i,j)::adj (j::w)
  | _ => []

variable {l w r : List Letter} {a b : Letter}

theorem adj_split (ha : l.getLast? = some a) (hb : r.head? = some b) :
    adj (l++r) = adj l ++ (a,b) :: adj r := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hb
  clear ha
  induction u with
  | nil => rfl
  | cons c u ih =>
    cases u with
    | nil => rfl
    | cons d u => simp only [List.cons_append,adj,List.cons.injEq] at ih ⊢; grind

theorem boundaries {a : Bank Pair} (h : Live good a (adj w)) :
    cuts ok w ⊆ a.marks := by
  suffices ∀ c ∈ cuts ok w, c ∈ adj w ∧ good c = false from
    fun _ m => h.1 _ (this _ m).1 (this _ m).2
  clear h
  induction w with
  | nil => simp [cuts]
  | cons i w ih =>
    cases w with
    | nil => simp [cuts]
    | cons j w =>
      simp only [cuts,link,adj,List.mem_append,List.mem_cons] at *
      split
      · simp; grind
      · grind [good]

theorem runs {z : List Letter} (ne : z ≠ []) (clean : Clean good (adj z))
    (h : Run ok w z) : Run good (adj w) (adj z) := by
  obtain ⟨l,r,rfl,sl,_,sr⟩ := h
  obtain ⟨b,hb⟩ := head_of_ne ne
  obtain ⟨c,hc⟩ := last_of_ne ne
  have left : ∃ t, adj (l++z) = t ++ adj z ∧ StopL good t := by
    by_cases empty : l = []
    · exact ⟨[],by simp [empty],by simp [StopL]⟩
    obtain ⟨a,ha⟩ := last_of_ne empty
    exact ⟨adj l ++ [(a,b)],by simp [adj_split ha hb],by simp [StopL,good,sl a ha]⟩
  obtain ⟨t,eq,stop⟩ := left
  by_cases empty : r = []
  · exact ⟨t,[],by simp [empty,eq],stop,clean,by simp [StopR]⟩
  obtain ⟨d,hd⟩ := head_of_ne empty
  have last : (l++z).getLast? = some c := by simp [List.getLast?_append,hc]
  exact ⟨t,(c,d)::adj r,by rw [adj_split last hd,eq],stop,clean,by simp [StopR,good,sr d hd]⟩

def expand : List Pair → List Letter
  | [] => []
  | (x,y)::ps => x::y::ps.map Prod.snd

def triple (p : Pair) := [p.1,p.2,p.1]
def pool (b : Bank Pair) := b.whole.map expand ++ b.hits.map triple

variable (G : Layout) {i j k : Nat} {b : Bank Pair} {e : Item}

def Supplied (G : Layout) (i : Nat) (b : Bank Pair) :=
  ∀ e ∈ G.items, Paid b (adj (G.payload i e))

theorem supplies (lo : i ≤ j) (hi : j ≤ i+k)
    (live : Live good b (adj (G.word i k))) : Supplied G j b := by
  intro e he
  apply live.2
  apply runs _ _ (G.word_run lo hi he)
  · cases e <;> simp [Layout.payload,Item.raw]
  · cases e <;> simp [Clean,Layout.payload,Item.raw,adj,good,ok,Layout.pt]

theorem whole_mem (diff : ∀ u v, Item.edge u v ∈ G.items → u ≠ v)
    (ss : Supplied G i b) (he : e ∈ G.items) : G.payload i e ∈ pool b := by
  have h := (ss e he).1
  have mem : adj (G.payload i e) ∈ b.whole := by
    apply h
    cases e with
    | start v | finish v => exact Or.inl rfl
    | edge u v =>
      have ne := diff u v he
      simp [Four,Layout.payload,Item.raw,adj,Layout.pt,ne]
  have eq : expand (adj (G.payload i e)) = G.payload i e := by cases e <;> rfl
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,eq⟩)

theorem covered (ss : Supplied G i b) (he : Item.edge u v ∈ G.items) :
    ∃ w ∈ pool b, G.Own i w ∧ w.length = 3 ∧ (pays w = u ∨ pays w = v) := by
  have h := ((ss _ he).2 (by simp [Layout.payload,Item.raw,adj])).1
  have hu : Active G.items (.vertex u) := Or.inr ⟨_,he,Or.inl (by simp [Item.raw])⟩
  have hv : Active G.items (.vertex v) := Or.inr ⟨_,he,Or.inl (by simp [Item.raw])⟩
  obtain ⟨p,hp,m⟩ := h
  refine ⟨triple p,List.mem_append_right _ (List.mem_map_of_mem m),?_,rfl,?_⟩
  · simp [Layout.payload,Item.raw,adj] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨_,_,_,Or.inl rfl,hu,by simp,rfl⟩
    · exact ⟨_,_,_,hu,Or.inl rfl,by simp,rfl⟩
    · exact ⟨_,_,_,Or.inl rfl,hv,by simp,rfl⟩
    · exact ⟨_,_,_,hv,Or.inl rfl,by simp,rfl⟩
  · simp [Layout.payload,Item.raw,adj] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [pays,triple,Layout.pt]

end Round23
