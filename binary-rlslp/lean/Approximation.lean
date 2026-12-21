import Decision
import Gap
open Round19
namespace Round23

-- Use the minimum by length. List entries may be repeated.
private theorem average (cs : List (List Nat)) (ne : cs ≠ []) :
    ∃ c ∈ cs, cs.length*c.length ≤ (cs.map List.length).sum := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases empty : cs = []
    · exact ⟨c,List.mem_cons_self,by simp [empty]⟩
    obtain ⟨d,mem,le⟩ := ih empty
    by_cases short : c.length ≤ d.length
    · have := Nat.mul_le_mul_left cs.length short
      exact ⟨c,List.mem_cons_self,by rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]; omega⟩
    · exact ⟨d,List.mem_cons_of_mem _ mem,by
        rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]; omega⟩

theorem transfer (G : Layout) {vs es q τ h j}
    (items : G.items = graphItems vs es) (ne : es ≠ [])
    (loops : ∀ u v, (u,v) ∈ es → u ≠ v)
    (ends : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs)
    (alphabet : G.Fits q) (margin : 2*cost (G.Q q) ≤ G.p*G.p)
    (active : 1 ≤ τ) (vertices : vs.length ≤ 4*τ) (edges : es.length ≤ 3*τ)
    (cover : ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧ cs.length ≤ τ)
    (lower : ∀ s, Feasible (target G q) s → h ≤ s)
    (g : Feasible (target G q) j) :
    ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧
      h*(cs.length-τ) ≤ 73*τ*(j-h) := by
  have pos := G.square_pos
  have opt := lower _ ((threshold items ne loops ends alphabet (by omega) τ).mpr cover)
  have pay := Nat.mul_pos pos (show 0 < 6*vs.length+3*es.length+2+τ by omega)
  obtain ⟨cs,length,covers,price⟩ := binary_recover G (by simp [items,graphItems,ne])
    (distinct items loops) alphabet g
  rw [graph_base items] at price
  have hn : cs ≠ [] := by intro nil; simp [nil] at length; omega
  obtain ⟨c,mem,le⟩ := average cs hn
  rw [length] at le
  refine ⟨c,by simpa only [items,graph_cover] using covers _ mem,?_⟩
  apply Round20.ratio active vertices edges margin (by omega)
  rw [Nat.mul_add]
  omega

#print axioms transfer
end Round23
