import Gap

/-!
Manual-review entry point. Read `main_reduction` and the four definitions below first.
This combines the formal mathematics for ONE explicit binary target:
the cover/grammar equivalence, bounded witnesses, and approximation transfer.

The prime is supplied. The approximation clause explicitly assumes the two
graph-size bounds used for isolate-free subcubic graphs. Prime existence,
those incidence bounds, polynomial algorithms and external NP/APX-hardness
theorems remain written dependencies; no complexity classes are defined here.
-/
namespace BinaryRLSLP
open Round15 Round19 Round20

/-- A vertex list meets every input edge. Repeated entries are permitted;
removing repetitions cannot increase its length. -/
def Covers (H : Graph) (cs : List Nat) : Prop :=
  ∀ u v, (u,v) ∈ H.es → u ∈ cs ∨ v ∈ cs

/-- A cover of size at most τ exists and every cover has size at least τ. -/
def MinimumCover (H : Graph) (τ : Nat) : Prop :=
  (∃ cs, Covers H cs ∧ cs.length ≤ τ) ∧
    ∀ cs, Covers H cs → τ ≤ cs.length

/-- The least feasible grammar rule budget, with terminal rules charged. -/
def MinimumGrammar (text : Tokens) (h : Nat) : Prop :=
  BinarySmall text h ∧ ∀ s, BinarySmall text s → h ≤ s

/-- A binary grammar witness bounded in rule count, every expansion length,
and every power exponent. `Program` defines the actual allowed rules. -/
def BoundedCertificate (text : Tokens) (s : Nat) : Prop :=
  ∃ env, ∃ g : Program env, text ∈ env ∧
    env.length ≤ min s (2*text.length-1) ∧ Exponents text.length g ∧
      ∀ x ∈ env, x.length ≤ text.length ∧ none ∉ x

theorem certificate_iff (text : Tokens) (s : Nat) :
    BinarySmall text s ↔ BoundedCertificate text s := by
  constructor
  · rintro ⟨env,g,root,expands,size,alphabet⟩
    have mem : text ∈ env := expands ▸ List.getElem_mem root.isLt
    have allowed : ∀ x ∈ env, ∀ b ∈ x, b ≠ none := by
      intro x hx b hb eq
      subst b
      exact alphabet x hx hb
    obtain ⟨out,p,member,count,exps,all⟩ :=
      bounded_witness g mem size (fun b => b ≠ none) allowed
    refine ⟨out,p,member,count,exps,?_⟩
    intro x hx
    exact ⟨(all x hx).1,fun hn => (all x hx).2 none hn rfl⟩
  · rintro ⟨env,g,mem,count,_,all⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨env,g,⟨i,hi⟩,eq,Nat.le_trans count (Nat.min_le_left _ _),
      fun x hx => (all x hx).2⟩

/-- MAIN REDUCTION THEOREM: one binary text simultaneously gives the exact decision
reduction, bounded certificates at every budget, and the factor-73 relative
error transfer. Its length and dictionary margin are included explicitly.

The final inequality is division-free: if j ≤ (1+δ)h and h is optimal,
it implies |cs| ≤ (1+73δ)τ. The two incidence bounds are explicit hypotheses
of that clause, rather than a hidden assumption about the input graph.

`Graph` requires nonempty edges and valid, duplicate-free lists. The supplied
prime is chosen above 8(q+2) so this SAME text has the approximation margin.
-/
theorem main_reduction (H : Graph) {p : Nat}
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (large : 8*(H.q+2) < p) :
    let Q := p*(H.q+2)
    let b := width Q
    let C := cost b Q
    2*C < p*p ∧ ∃ text : Tokens,
      none ∉ text ∧
      text.length = p*p*(6*H.vs.length+6*H.es.length+2)*(4*b+5) ∧
      (∀ k, BinarySmall text (p*p*(6*H.vs.length+3*H.es.length+2+k)-1+C) ↔
        ∃ cs, Covers H cs ∧ cs.length ≤ k) ∧
      (∀ s, BinarySmall text s ↔ BoundedCertificate text s) ∧
      (∀ τ h j, MinimumCover H τ → MinimumGrammar text h →
        1 ≤ τ → H.vs.length ≤ 4*τ → H.es.length ≤ 3*τ →
        BinarySmall text j →
        ∃ cs, Covers H cs ∧ τ ≤ cs.length ∧
          h*(cs.length-τ) ≤ 73*τ*(j-h)) := by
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
    unfold width
    omega
  have book := cost_bound (width Q) Q wide tight
  have margin : 2*cost (width Q) Q < p*p := by
    have lt := Nat.mul_lt_mul_of_pos_left large (show 0 < p by omega)
    dsimp [Q] at book ⊢
    rw [Nat.mul_left_comm p 8 (H.q+2)] at lt
    omega
  have positive : 0 < width Q := by omega
  let text := target G (q:=H.q) positive fits
  have gap : cost (width Q) Q < p*p := by omega
  have decision (k : Nat) :
      BinarySmall text (p*p*(6*H.vs.length+3*H.es.length+2+k)-1+cost (width Q) Q) ↔
        ∃ cs, Covers H cs ∧ cs.length ≤ k := by
    exact concrete G (q:=H.q) rfl H.nonempty H.endpoints
      (fun _ hs => H.index_lt hs) positive fits gap
  refine ⟨margin,text,?_,?_,decision,certificate_iff text,?_⟩
  · simp [text,target,encode,flat,bit]
  · unfold text target
    rw [encode_length,List.length_map,
      G.word_size (vs:=H.vs) (es:=H.es) rfl,Nat.sub_add_cancel G.square_pos]
    rfl
  · intro τ h j minimum optimum active vertices edges grammar
    obtain ⟨cs,cover,quality⟩ := transfer G (q:=H.q) rfl H.nonempty H.endpoints
      (fun _ hs => H.index_lt hs) positive fits (Nat.le_of_lt margin)
      active vertices edges minimum.1 optimum.2 grammar
    exact ⟨cs,cover,minimum.2 cs cover,quality⟩

#check main_reduction
#print axioms main_reduction

end BinaryRLSLP
