import Hom

namespace Round20
open Round15 Round19

def cost (b Q : Nat) := sharedCost (b+1) Q + 2

theorem cost_bound (b Q : Nat) (large : 6 ≤ b) (tight : 2^b < 2*Q) : cost b Q ≤ 4*Q := by
  have := Nat.pow_le_pow_right (n:=2) (by decide)
    (show (b+1+1)/2+1+1 ≤ b by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at this
  unfold cost sharedCost
  omega

theorem encode_length (C : Code α) (z : List α) :
    (encode C z).length = z.length*(4*C.width+5) := by
  induction z with
  | nil => simp [encode,flat,Code.encode]
  | cons a t ih =>
    simp only [encode,flat,List.length_map,Code.encode,List.flatMap_cons] at ih ⊢
    rw [List.length_append,ih,List.length_cons,Nat.succ_mul t.length]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,window_length]
    change 2*C.width+2+(0+1)+(2*C.width+2) + _ = _
    omega

variable {α : Type} {i k budget : Nat}

/-- The proof counts all original definitions. An anchored child of a
    power need not project to the empty word in the binary setting. -/
theorem sound (G : Layout) (nonempty : G.items ≠ []) (endpt : i+k < G.p*G.p)
    (C : Code α) (decode : α → Letter) {w : List α} (rename : w.map decode = G.word i k)
    {s : Nat} (h : BinarySmall (encode C w) s) :
    G.Recovered (k+1) s := by
  obtain ⟨env,g,root,expands,size,_⟩ := h
  have ne : w ≠ [] := by
    intro e; exact G.word_ne i k (by rw [← rename,e]; rfl)
  have cf : Code.CubeFree w := by
    intro l z r nz cube
    apply G.guarded_cube_free nonempty endpt (l.map decode) (z.map decode) (r.map decode)
      (by simpa using nz)
    rw [← rename,cube]
    simp only [List.map_append]
  obtain ⟨a,⟨source,start⟩,le⟩ := project C decode w ne cf g root expands
  rw [rename] at start
  exact (G.ordinary nonempty endpt source start).mono G (by omega)

theorem threshold (G : Layout) (ne : G.items ≠ []) (complete : G.Complete)
    (endpt : i+k < G.p*G.p) (C : Code α) (name : Letter → α) (read : α → Letter)
    (rename : ((G.word i k).map name).map read = G.word i k)
    (ids : List α) (listed : ∀ a, name a ∈ ids) (gap : cost C.width ids.length < k+1) :
    BinarySmall (encode C ((G.word i k).map name))
        ((k+1)*(G.base+budget)-1 + cost C.width ids.length) ↔
      ∃ vs, Covers G.items vs ∧ vs.length ≤ budget := by
  constructor
  · intro h
    have pos : 0 < (k+1)*(G.base+budget) :=
      Nat.mul_pos (by omega) (by unfold Layout.base; omega)
    exact (sound G ne endpt C read rename h).small_cover G gap (by omega)
  · intro h
    have wide : 2 ≤ (longer C).width := Nat.succ_le_succ C.positive
    have upper := G.shared_upper (i:=i) (k:=k) (longer C) name ids listed wide complete h
    have out := small_morph upper
    rw [morph_encode,Nat.add_assoc] at out
    exact out

def target (G : Layout) {q b} (positive : 0 < b) (fits : G.Q q ≤ 2^b) :=
  encode (binary positive fits) ((G.word 0 (G.p*G.p-1)).map (G.name q))

theorem concrete (G : Layout) {vs es q b}
    (items : G.items = graphItems vs es) (ne : es ≠ [])
    (ends : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs)
    (alphabet : G.Fits q) (positive : 0 < b) (fits : G.Q q ≤ 2^b)
    (gap : cost b (G.Q q) < G.p*G.p) :
    BinarySmall (target G positive fits)
        (G.p*G.p*(6*vs.length+3*es.length+2+budget)-1 + cost b (G.Q q)) ↔
      ∃ cs : List Nat, (∀ u v, (u,v) ∈ es → u ∈ cs ∨ v ∈ cs) ∧ cs.length ≤ budget := by
  let k := G.p*G.p-1
  have pos := G.square_pos
  have copies : k+1 = G.p*G.p := by unfold k; omega
  have endpt : 0+k < G.p*G.p := by omega
  obtain ⟨read,rename⟩ := G.decoder alphabet endpt
  have nonempty : G.items ≠ [] := by simp [items,graphItems,ne]
  have result := threshold (budget:=budget) G nonempty (graph_complete items ends) endpt
    (binary positive fits) (G.name q) read rename (List.finRange (G.Q q))
    (fun _ => List.mem_finRange _) (by rw [List.length_finRange,copies]; exact gap)
  rw [List.length_finRange,copies,graph_base items] at result
  simp only [items,graph_cover] at result
  exact result

/-- Binary graph threshold and exact text length. A single prime and a
    single binary target work simultaneously at every cover budget. -/
theorem binary_graph (H : Graph) {p : Nat} (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (large : 4*(H.q+2) < p) :
    let Q := p*(H.q+2)
    let b := width Q
    cost b Q < p*p ∧ ∃ text, none ∉ text ∧
      text.length = p*p*(6*H.vs.length+6*H.es.length+2)*(4*b+5) ∧
      ∀ k, BinarySmall text (p*p*(6*H.vs.length+3*H.es.length+2+k)-1+cost b Q) ↔
        ∃ vs : List Nat, (∀ u v, (u,v) ∈ H.es → u ∈ vs ∨ v ∈ vs) ∧ vs.length ≤ k := by
  let Q := p*(H.q+2)
  have hp : 1 < p := by omega
  have room : H.q ≤ p := by omega
  let G := H.layout p hp prime room
  have big : 32 < Q := by
    have := Nat.mul_le_mul_left p (show 3 ≤ H.q+2 by unfold Graph.q; omega)
    unfold Q Graph.q at *
    omega
  obtain ⟨_,fits,tight⟩ := width_bounds (by omega : 8 < Q)
  have wide : 6 ≤ width Q := by
    have := (Nat.le_log2 (k:=5) (show Q-1 ≠ 0 by omega)).mpr (by omega)
    unfold width; omega
  have gap : cost (width Q) Q < p*p := by
    have lt := Nat.mul_lt_mul_of_pos_left large (show 0 < p by omega)
    rw [Nat.mul_left_comm p 4 (H.q+2)] at lt
    exact Nat.lt_of_le_of_lt (cost_bound _ _ wide tight) lt
  have positive : 0 < width Q := by omega
  refine ⟨gap,target G (q:=H.q) positive fits,?_,?_,?_⟩
  · simp [target,encode,flat,bit]
  · unfold target
    rw [encode_length,List.length_map,
       G.word_size (vs:=H.vs) (es:=H.es) rfl,Nat.sub_add_cancel G.square_pos]
    rfl
  · exact fun _ => concrete G (q:=H.q) rfl H.nonempty H.endpoints
      (fun _ hs => H.index_lt hs) positive fits gap

end Round20
