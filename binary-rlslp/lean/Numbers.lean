import Threshold

open Round15
namespace Round19

/-- Big-endian fixed-width identifiers, including leading zeros. -/
def binary {Q b : Nat} (positive : 0 < b) (fits : Q ≤ 2^b) : Code (Fin Q) where
  width := b
  positive := positive
  bits a i := a.val.testBit (b-1-i)
  distinct := by
    intro a c same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < b
    · have h := same (b-1-i) (by omega)
      rwa [show b-1-(b-1-i) = i by omega] at h
    · have := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (by omega : a.val < 2^i),
        Nat.testBit_lt_two_pow (by omega : c.val < 2^i)]

namespace Layout
variable (G : Layout) {q i k : Nat}

def Q (q : Nat) := G.p * (q+2)

def row (q : Nat) : Letter → Nat
  | .point s _ => G.idx s
  | .left _ => q
  | .right _ => q+1

def slot : Letter → Nat
  | .point _ y | .left y | .right y => y

/-- The same integer numbering as the executable reduction. The modulo
    just totalizes the function outside the source alphabet. -/
def name (q : Nat) (a : Letter) : Fin (G.Q q) :=
  ⟨(G.p * G.row q a + slot a) % G.Q q, Nat.mod_lt _ (Nat.mul_pos G.pos (by omega))⟩

def Legal (a : Letter) := slot a < G.p ∧
  match a with
  | .point s _ => Active G.items s
  | _ => True

def Fits (q : Nat) := ∀ s, Active G.items s → G.idx s < q

theorem pt_legal {s : Sym} (hs : Active G.items s) : G.Legal (G.pt i s) :=
  ⟨Nat.mod_lt _ G.pos,hs⟩

theorem body_legal {a : Letter} {es : List Item} (sub : es ⊆ G.items)
    (h : a ∈ G.body i es) : G.Legal a := by
  induction es with
  | nil =>
    have : a = G.R i := List.mem_singleton.mp h
    subst a; exact ⟨Nat.mod_lt _ G.pos,trivial⟩
  | cons e es ih =>
    have he := sub (a:=e) List.mem_cons_self
    rw [body] at h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
        exact G.pt_legal (Or.inr ⟨e,he,Or.inl hs⟩)
      · rw [List.mem_singleton.mp h]
        exact G.pt_legal (G.sep_active he)
    · exact ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) h

theorem copy_legal {a : Letter} (hi : i < G.p*G.p) (h : a ∈ G.copy i) : G.Legal a := by
  rcases List.mem_append.mp h with h|h
  · rw [List.mem_singleton.mp h]
    exact ⟨Nat.div_lt_of_lt_mul hi,trivial⟩
  · exact G.body_legal (List.Subset.refl _) h

theorem word_legal {a : Letter} (hi : i+k < G.p*G.p) (h : a ∈ G.word i k) : G.Legal a := by
  induction k generalizing i with
  | zero => exact G.copy_legal hi h
  | succ k ih =>
    rcases List.mem_append.mp h with h|h
    · exact G.copy_legal (by omega) h
    · exact ih (by omega) h

theorem name_inj (fits : G.Fits q) {a b : Letter}
    (ha : G.Legal a) (hb : G.Legal b) (h : G.name q a = G.name q b) : a = b := by
  have bound (z : Letter) (hz : G.Legal z) : G.p * G.row q z + slot z < G.Q q := by
    have row_lt : G.row q z < q+2 := by
      cases z with
      | point s y => have := fits _ hz.2; simp [row]; omega
      | left x | right x => simp [row]
    have := Nat.mul_le_mul_left G.p row_lt
    rw [Nat.mul_succ] at this
    unfold Q
    have := hz.1
    omega
  have eq := congrArg Fin.val h
  simp only [name,Nat.mod_eq_of_lt (bound _ ha),Nat.mod_eq_of_lt (bound _ hb)] at eq
  have same := congrArg (· / G.p) eq
  have value := congrArg (· % G.p) eq
  simp only [Nat.mul_add_div G.pos,Nat.div_eq_of_lt ha.1,Nat.div_eq_of_lt hb.1,
    Nat.add_zero] at same
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha.1,Nat.mod_eq_of_lt hb.1] at value
  have below (s : Sym) (v) (h : G.Legal (.point s v)) : G.idx s < q := fits _ h.2
  cases a <;> cases b <;> simp only [row] at same <;> simp only [slot] at value
  · exact congrArg Letter.left value
  · omega
  · have := below _ _ hb; omega
  · omega
  · exact congrArg Letter.right value
  · have := below _ _ hb; omega
  · have := below _ _ ha; omega
  · have := below _ _ ha; omega
  · rw [G.distinct _ _ ha.2 hb.2 same,value]

theorem decoder (fits : G.Fits q) (hi : i+k < G.p*G.p) :
    ∃ read : Fin (G.Q q) → Letter, ((G.word i k).map (G.name q)).map read = G.word i k := by
  classical
  let read (x : Fin (G.Q q)) :=
    if h : ∃ a, G.Legal a ∧ G.name q a = x then h.choose else Letter.left 0
  refine ⟨read,?_⟩
  rw [List.map_map]
  apply Eq.trans _ (List.map_id _)
  apply List.map_congr_left
  intro a ha
  have legal := G.word_legal hi ha
  have h : ∃ z, G.Legal z ∧ G.name q z = G.name q a := ⟨a,legal,rfl⟩
  change read (G.name q a) = a
  exact (dite_eq_left h).trans (G.name_inj fits h.choose_spec.1 legal h.choose_spec.2)

end Layout
end Round19
