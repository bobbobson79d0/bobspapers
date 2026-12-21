import Reduction

namespace Round19

/-- The nontrivial branch of the reduction. Undirected edges may be
    supplied in either orientation, with a single entry for each pair. -/
structure Graph where
  vs : List Nat
  es : List (Nat × Nat)
  vertices : vs.Nodup
  edges : es.Nodup
  nonempty : es ≠ []
  endpoints : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs

private theorem nodup_image {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → β) (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih nd⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    exact absent (inj _ _ eq ▸ hy)

namespace Graph
variable (H : Graph)

def items := graphItems H.vs H.es
def q := 1 + 3*H.vs.length + H.es.length

theorem unique : H.items.Nodup := by
  unfold items graphItems
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨nodup_image H.vertices _ (by simp),nodup_image H.vertices _ (by simp),?_⟩,
    nodup_image H.edges _ (by intro a b; cases a; cases b; simp),?_⟩
  · simp
  · simp; grind

/-- A deterministic choice of residues. The final separator gets index 1. -/
def alphabet := Sym.bar :: (H.items.reverse.map Sym.sep ++ H.vs.map Sym.vertex)

theorem alphabet_length : H.alphabet.length = H.q := by
  simp [alphabet,items,graphItems,q]
  omega

theorem listed {s : Sym} (hs : Active H.items s) : s ∈ H.alphabet := by
  have bar : Sym.bar ∈ H.alphabet := List.mem_cons_self
  have vertex (v) (hv : v ∈ H.vs) : Sym.vertex v ∈ H.alphabet := by simp [alphabet,hv]
  rcases hs with rfl|⟨e,he,hs|rfl⟩
  · exact bar
  · cases e with
    | start v | finish v =>
      simp [items,graphItems] at he
      simp [Item.raw] at hs
      grind
    | edge u v =>
      simp [items,graphItems] at he
      obtain ⟨hu,hv⟩ := H.endpoints _ _ he
      simp [Item.raw] at hs
      grind
  · simp [alphabet,he]

theorem index_lt {s : Sym} (hs : Active H.items s) : H.alphabet.idxOf s < H.q :=
  H.alphabet_length ▸ List.idxOf_lt_length_of_mem (H.listed hs)

def layout (p : Nat) (large : 1 < p) (prime : ∀ d, d ∣ p → d = 1 ∨ d = p) (room : H.q ≤ p) :
    Layout where
  p := p
  large := large
  prime := prime
  items := H.items
  unique := H.unique
  idx := fun s => H.alphabet.idxOf s
  zero := by simp [alphabet]
  small s hs := Nat.lt_of_lt_of_le (H.index_lt hs) room
  distinct s t hs ht eq := by
    have left := List.getElem_idxOf (List.idxOf_lt_length_of_mem (H.listed hs))
    have right := List.getElem_idxOf (List.idxOf_lt_length_of_mem (H.listed ht))
    exact left.symm.trans (by simpa only [eq] using right)

/-- The input now supplies just graph data, a prime and a bit width.
    The layout, letter numbering and codebook are determined. -/
theorem reduction {p b budget : Nat} (large : 1 < p)
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p) (room : H.q ≤ p)
    (wide : 2 ≤ b) (fits : p*(H.q+2) ≤ 2^b)
    (gap : sharedCost b (p*(H.q+2)) < p*p) :
    Small ((H.layout p large prime room).target (q:=H.q) (b:=b) (by omega) fits)
      (p*p*(6*H.vs.length+3*H.es.length+2+budget)-1 + sharedCost b (p*(H.q+2))) ↔
      ∃ vs : List Nat, (∀ u v, (u,v) ∈ H.es → u ∈ vs ∨ v ∈ vs) ∧ vs.length ≤ budget := by
  exact (H.layout p large prime room).concrete (q:=H.q) (b:=b) rfl H.nonempty H.endpoints
    (fun _ hs => H.index_lt hs) (by omega) fits wide _ gap (Or.inr rfl)

end Graph
end Round19
