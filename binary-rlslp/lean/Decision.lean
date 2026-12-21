import Book
open Round19
namespace Round23

theorem size {Q} (xs : List (Fin Q)) : (encode xs).length ≤ xs.length * (Q*Q) := by
  induction xs with
  | nil => simp [encode]
  | cons a t ih =>
    change (block Q a.val ++ encode t).length ≤ _
    have bound := Nat.mul_le_mul_left Q (show a.val+1 ≤ Q from a.isLt)
    rw [Nat.mul_succ] at bound
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    simp only [block,zeros,List.length_append,List.length_replicate,List.length_cons]
    have := a.isLt
    omega

variable {vs : List Nat} {es : List (Nat × Nat)} {G : Layout} {q : Nat}

theorem distinct (items : G.items = graphItems vs es)
    (loops : ∀ u v, (u,v) ∈ es → u ≠ v) : ∀ u v, Item.edge u v ∈ G.items → u ≠ v := by
  intro u v m
  apply loops
  simpa [items,graphItems] using m

theorem threshold (items : G.items = graphItems vs es) (ne : es ≠ [])
    (loops : ∀ u v, (u,v) ∈ es → u ≠ v) (ends : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs)
    (alphabet : G.Fits q) (gap : cost (G.Q q) < G.p*G.p) (k : Nat) :
    Feasible (target G q) (G.p*G.p*(6*vs.length+3*es.length+2+k)-1+cost (G.Q q)) ↔
      ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧ cs.length ≤ k := by
  rw [← graph_base items]
  have claim : Feasible (target G q) (G.p*G.p*(G.base+k)-1+cost (G.Q q)) ↔
      ∃ cs : List Nat, Covers G.items cs ∧ cs.length ≤ k := by
    refine ⟨?_,upper G q k (graph_complete items ends)⟩
    intro sys
    have data := binary_recover G (by simp [items,graphItems,ne]) (distinct items loops) alphabet sys
    have := Nat.mul_pos G.square_pos (show 0 < G.base+k by unfold Layout.base; omega)
    exact data.small_cover G gap (by omega)
  simpa only [items,graph_cover] using claim

theorem reduction (H : Graph) (loops : ∀ u v, (u,v) ∈ H.es → u ≠ v)
    {p : Nat} (prime : ∀ d, d ∣ p → d = 1 ∨ d = p) (large : 4*(H.q+2) ≤ p) :
    let Q := p*(H.q+2)
    cost Q < p*p ∧ ∃ w : Bits, w.length ≤ p*p*(6*H.vs.length+6*H.es.length+2)*(Q*Q) ∧
      ∀ k, Feasible w (p*p*(6*H.vs.length+3*H.es.length+2+k)-1+cost Q) ↔
        ∃ cs : List Nat, (∀ u v, (u,v) ∈ H.es → u ∈ cs ∨ v ∈ cs) ∧ cs.length ≤ k := by
  let L := H.layout p (by omega) prime (by omega)
  have gap : cost (p*(H.q+2)) < p*p := by
    have h := Nat.mul_le_mul_left p large
    rw [Nat.mul_left_comm p 4 (H.q+2)] at h
    have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < p)
    unfold cost
    omega
  refine ⟨gap,target L H.q,?_,threshold (G:=L) (q:=H.q) rfl H.nonempty loops H.endpoints
    (fun _ hs => H.index_lt hs) gap⟩
  have h := size ((L.word 0 (L.p*L.p-1)).map (L.name H.q))
  rw [List.length_map,L.word_size (vs:=H.vs) (es:=H.es) rfl,
    Nat.sub_add_cancel L.square_pos] at h
  exact h

#print axioms reduction
end Round23
