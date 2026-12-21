import Shared

namespace Round19.Layout
open Round15
variable (G : Layout) {q b budget : Nat}

/-- All p² copies, with the exact encoding used in the Python reduction. -/
def target (positive : 0 < b) (fits : G.Q q ≤ 2^b) :=
  (binary positive fits).encode ((G.word 0 (G.p*G.p-1)).map (G.name q))

theorem square_pos : 0 < G.p * G.p := Nat.mul_pos G.pos G.pos

theorem concrete {vertices : List Nat} {edges : List (Nat × Nat)}
    (items : G.items = graphItems vertices edges) (nonempty : edges ≠ [])
    (ends : ∀ u v, (u,v) ∈ edges → u ∈ vertices ∧ v ∈ vertices)
    (alphabet : G.Fits q) (positive : 0 < b) (fits : G.Q q ≤ 2^b)
    (wide : 2 ≤ b) (book : Nat) (gap : book < G.p*G.p)
    (price : book = 3+2*b*G.Q q ∨ book = sharedCost b (G.Q q)) :
    Small (G.target positive fits)
        ((G.p*G.p)*(6*vertices.length+3*edges.length+2+budget)-1 + book) ↔
      ∃ vs : List Nat, (∀ u v, (u,v) ∈ edges → u ∈ vs ∨ v ∈ vs) ∧ vs.length ≤ budget := by
  let k := G.p*G.p-1
  have pos := G.square_pos
  have copies : k+1 = G.p*G.p := by unfold k; omega
  have endpt : 0+k < G.p*G.p := by omega
  obtain ⟨read,rename⟩ := G.decoder alphabet endpt
  have ne : G.items ≠ [] := by simp [items,graphItems,nonempty]
  let ids := List.finRange (G.Q q)
  have size : ids.length = G.Q q := List.length_finRange
  have listed (a) : G.name q a ∈ ids := List.mem_finRange _
  have full := graph_complete items ends
  have aux : Small (G.target positive fits) ((k+1)*(G.base+budget)-1+book) ↔
      ∃ vs, Covers G.items vs ∧ vs.length ≤ budget := by
    rcases price with h|h
    · have eq : book = 3+2*(binary positive fits).width*ids.length := by rw [size]; exact h
      rw [eq]
      exact G.threshold ne full endpt (binary positive fits) (G.name q) read rename ids listed
        (by omega)
    · have eq : book = sharedCost (binary positive fits).width ids.length := by rw [size]; exact h
      rw [eq]
      exact G.shared_threshold ne full endpt (binary positive fits) (G.name q) read rename ids
        listed wide (by omega)
  rw [copies,graph_base items] at aux
  simpa only [items,graph_cover] using aux

/-- A linear prime threshold now suffices for the strict gap. The
    implementation can choose any smaller prime passing the exact test. -/
theorem linear_gap (wide : 4 ≤ b) (minimal : 2^b < 2*G.Q q) (large : 4*(q+2) ≤ G.p) :
    sharedCost b (G.Q q) < G.p*G.p := by
  have le := Nat.mul_le_mul_left G.p large
  rw [Nat.mul_left_comm G.p 4 (q+2)] at le
  exact Nat.lt_of_lt_of_le (cost_lt_four wide minimal) le

end Round19.Layout
