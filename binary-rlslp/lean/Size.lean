import Graph

open Round15
namespace Round19

def width (Q : Nat) := (Q-1).log2+1

theorem width_bounds {Q : Nat} (big : 8 < Q) :
    4 ≤ width Q ∧ Q ≤ 2^width Q ∧ 2^width Q < 2*Q := by
  have pos : Q-1 ≠ 0 := by omega
  have h := (Nat.le_log2 (k:=3) pos).mpr (by omega)
  have := Nat.lt_log2_self (n:=Q-1)
  have := Nat.log2_self_le pos
  unfold width
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.pow_succ]
  omega

private theorem bit_length (C : Code α) (w : List α) :
    (C.encode w).length = w.length*(2*C.width+1) := by
  induction w with
  | nil => simp [Code.encode]
  | cons a t ih =>
    unfold Code.encode at ih ⊢
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul t.length]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,window_length]
    omega

namespace Layout
variable (G : Layout)

private theorem body_size (i : Nat) (es : List Item) :
    (G.body i es).length = (es.map (fun e => e.raw.length+1)).sum + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [body,List.length_append,ih,List.length_append,List.map_cons,List.sum_cons]
    simp only [payload,List.length_map,List.length_cons,List.length_nil]
    omega

private theorem constant_sum (xs : List α) (m : Nat) :
    (xs.map (fun _ => m)).sum = m*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem copy_size {vs es} (items : G.items = graphItems vs es) (i : Nat) :
    (G.copy i).length = 6*vs.length + 6*es.length + 2 := by
  rw [copy,List.length_append,G.body_size,items,graphItems]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,Item.raw,
    List.length_cons,List.length_nil,constant_sum]
  omega

theorem word_size {vs es} (items : G.items = graphItems vs es) (i k : Nat) :
    (G.word i k).length = (k+1)*(6*vs.length + 6*es.length + 2) := by
  induction k generalizing i with
  | zero => simp [word,G.copy_size items]
  | succ k ih =>
    rw [word,List.length_append,ih,G.copy_size items,Nat.succ_mul (k+1),Nat.add_comm]

theorem target_size {vs es q b} (items : G.items = graphItems vs es)
    (positive : 0 < b) (fits : G.Q q ≤ 2^b) :
    (G.target positive fits).length = G.p*G.p*(6*vs.length+6*es.length+2)*(2*b+1) := by
  rw [target,bit_length,List.length_map,G.word_size items,Nat.sub_add_cancel G.square_pos]
  rfl

end Layout

namespace Graph
variable (H : Graph)

/-- A sufficient-prime version. The text is fixed for all cover budgets.
    This form also proves the exact output length and strict price gap. -/
theorem linear_prime {p : Nat} (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (large : 4*(H.q+2) ≤ p) :
    let Q := p*(H.q+2)
    let b := width Q
    let book := sharedCost b Q
    book < p*p ∧ ∃ text, text.length = p*p*(6*H.vs.length+6*H.es.length+2)*(2*b+1) ∧
      ∀ k, Small text (p*p*(6*H.vs.length+3*H.es.length+2+k)-1+book) ↔
        ∃ vs : List Nat, (∀ u v, (u,v) ∈ H.es → u ∈ vs ∨ v ∈ vs) ∧ vs.length ≤ k := by
  have hp : 1 < p := by omega
  have room : H.q ≤ p := by omega
  let G := H.layout p hp prime room
  have big : 8 < p*(H.q+2) := by
    have := Nat.mul_le_mul_left p (show 2 ≤ H.q+2 by omega)
    omega
  obtain ⟨wide,fits,minimal⟩ := width_bounds big
  have gap := G.linear_gap (q:=H.q) wide minimal large
  let target := G.target (q:=H.q) (b:=width (p*(H.q+2))) (by omega) fits
  refine ⟨gap,target,?_,?_⟩
  · exact G.target_size (vs:=H.vs) (es:=H.es) rfl (q:=H.q) (b:=width (p*(H.q+2)))
      (by omega) fits
  · exact fun _ => H.reduction hp prime room (by omega) fits gap

end Graph
end Round19
