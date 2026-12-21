import Certificate

namespace Round20

/-- t copies, b codebook, τ optimal cover size, v recovered cover size,
    h optimal total price, j actual price. e = v-τ can be rounded because
    it is integral. -/
theorem excess {t b A τ v h j : Nat}
    (margin : 2*b ≤ t) (opt : h+1 ≤ t*(A+τ)+b) (bound : t*(A+v) ≤ j+1) :
    t*(v-τ) ≤ 2*(j-h) := by
  by_cases small : v ≤ τ
  · rw [Nat.sub_eq_zero_of_le small,Nat.mul_zero]; omega
  have large := Nat.mul_le_mul_left t (show 1 ≤ v-τ by omega)
  rw [Nat.mul_one] at large
  rw [Nat.mul_sub] at large ⊢
  rw [Nat.mul_add] at opt bound
  omega

/-- A relative excess of δ over optimal grammar size gives a cover with
    relative excess at most 73δ on isolate-free subcubic inputs. The
    inequality below is cross-multiplied and uses no real arithmetic. -/
theorem ratio {n m t b τ v h j : Nat}
    (active : 1 ≤ τ) (vertices : n ≤ 4*τ) (edges : m ≤ 3*τ)
    (margin : 2*b ≤ t) (opt : h+1 ≤ t*(6*n+3*m+2+τ)+b)
    (bound : t*(6*n+3*m+2+v) ≤ j+1) :
    h*(v-τ) ≤ 73*τ*(j-h) := by
  have gain := excess margin opt bound
  have upper := Nat.mul_le_mul_left t (show 6*n+3*m+2+τ ≤ 36*τ by omega)
  rw [Nat.mul_left_comm t 36 τ] at upper
  have more := Nat.mul_le_mul_left t active
  rw [Nat.mul_one] at more
  have size : 2*h ≤ t*(73*τ) := by rw [Nat.mul_left_comm]; omega
  have lhs := Nat.mul_le_mul_right (v-τ) size
  have rhs := Nat.mul_le_mul_left (73*τ) gain
  rw [← Nat.mul_assoc,Nat.mul_comm (73*τ) t,Nat.mul_left_comm (73*τ) 2] at rhs
  rw [Nat.mul_assoc 2] at lhs
  have := Nat.le_trans lhs rhs
  omega

open Round19 Round15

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

/-- Compose the ratio bound with both grammar directions, for any concrete
    assignment and prime passing the margin test. h may be any lower bound
    on optimum, τ the size of any supplied cover satisfying the graph bounds. -/
theorem transfer (G : Layout) {vs es q b τ h j}
    (items : G.items = graphItems vs es) (ne : es ≠ [])
    (ends : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs)
    (alphabet : G.Fits q) (positive : 0 < b) (fits : G.Q q ≤ 2^b)
    (margin : 2*cost b (G.Q q) ≤ G.p*G.p)
    (active : 1 ≤ τ) (vertices : vs.length ≤ 4*τ) (edges : es.length ≤ 3*τ)
    (cover : ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧ cs.length ≤ τ)
    (lower : ∀ s, BinarySmall (target G positive fits) s → h ≤ s)
    (g : BinarySmall (target G positive fits) j) :
    ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧
      h*(cs.length-τ) ≤ 73*τ*(j-h) := by
  have pos := G.square_pos
  have gap : cost b (G.Q q) < G.p*G.p := by omega
  have opt := lower _ ((concrete G items ne ends alphabet positive fits gap).mpr cover)
  have pay := Nat.mul_pos pos (show 0 < 6*vs.length+3*es.length+2+τ by omega)
  let k := G.p*G.p-1
  have copies : k+1 = G.p*G.p := by unfold k; omega
  have endpt : 0+k < G.p*G.p := by omega
  obtain ⟨read,rename⟩ := G.decoder alphabet endpt
  have nonempty : G.items ≠ [] := by simp [items,graphItems,ne]
  obtain ⟨cs,length,covers,price⟩ := sound G nonempty endpt (binary positive fits) read rename g
  rw [copies,graph_base items] at price
  rw [copies] at length
  have hn : cs ≠ [] := by intro nil; simp [nil] at length; omega
  obtain ⟨c,mem,le⟩ := average cs hn
  rw [length] at le
  refine ⟨c,by simpa only [items,graph_cover] using covers _ mem,?_⟩
  apply ratio active vertices edges margin (by omega)
  rw [Nat.mul_add]
  omega

end Round20
