import Construction

open Round15
namespace Round19

/-- A grammar with any root, charging all definitions. -/
def Small (text : Tokens) (s : Nat) :=
  ∃ (env : List Tokens) (_ : Program env) (root : Fin env.length),
    env[root] = text ∧ env.length ≤ s

theorem graph_complete {G : Layout} {vs : List Nat} {es : List (Nat × Nat)}
    (items : G.items = graphItems vs es)
    (ends : ∀ u v, (u,v) ∈ es → u ∈ vs ∧ v ∈ vs) : G.Complete := by
  intro u v
  simp [items,graphItems]
  exact ends u v

namespace Layout
variable (G : Layout) {i k budget : Nat}

theorem construct (C : Code α) (name : Letter → α) (ids : List α)
    (listed : ∀ a, name a ∈ ids) (complete : G.Complete)
    (yes : ∃ vs, Covers G.items vs ∧ vs.length ≤ budget) :
    Small (C.encode ((G.word i k).map name))
      ((k+1)*(G.base+budget)-1 + (3+2*C.width*ids.length)) := by
  obtain ⟨vs,cover,size⟩ := yes
  obtain ⟨env,valid,book,ready⟩ := Ext.start_book C ids
  have lits (a : Letter) : (spelling C name).text [a] ∈ env := ready _ (listed a)
  obtain ⟨out,ext,mem⟩ := G.make_word (spelling C name) i k complete cover valid lits
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨g⟩ := ext.valid
  have le := Nat.mul_le_mul_left (k+1) (Nat.add_le_add_left size G.base)
  have := ext.cost
  exact ⟨out,g,⟨j,hj⟩,eq,by omega⟩

/-- Both directions for the same ternary string, the same count of total
    definitions, and the same binary-join and power syntax as round 15. -/
theorem threshold (nonempty : G.items ≠ []) (complete : G.Complete)
    (endpt : i+k < G.p*G.p) (C : Code α) (name : Letter → α) (decode : α → Letter)
    (rename : ((G.word i k).map name).map decode = G.word i k)
    (ids : List α) (listed : ∀ a, name a ∈ ids) (gap : 3+2*C.width*ids.length < k+1) :
    Small (C.encode ((G.word i k).map name))
        ((k+1)*(G.base+budget)-1 + (3+2*C.width*ids.length)) ↔
      ∃ vs, Covers G.items vs ∧ vs.length ≤ budget := by
  constructor
  · rintro ⟨env,g,root,expands,size⟩
    exact G.below_threshold nonempty endpt C decode rename g root expands gap size
  · exact G.construct C name ids listed complete

theorem graph_threshold {vertices : List Nat} {edges : List (Nat × Nat)}
    (items : G.items = graphItems vertices edges) (nonempty : edges ≠ [])
    (ends : ∀ u v, (u,v) ∈ edges → u ∈ vertices ∧ v ∈ vertices)
    (endpt : i+k < G.p*G.p) (C : Code α) (name : Letter → α) (decode : α → Letter)
    (rename : ((G.word i k).map name).map decode = G.word i k)
    (ids : List α) (listed : ∀ a, name a ∈ ids) (gap : 3+2*C.width*ids.length < k+1) :
    Small (C.encode ((G.word i k).map name))
        ((k+1)*(6*vertices.length+3*edges.length+2+budget)-1 + (3+2*C.width*ids.length)) ↔
      ∃ vs : List Nat, (∀ u v, (u,v) ∈ edges → u ∈ vs ∨ v ∈ vs) ∧ vs.length ≤ budget := by
  have ne : G.items ≠ [] := by simp [items,graphItems,nonempty]
  rw [← graph_base items, G.threshold ne (graph_complete items ends) endpt C name decode
    rename ids listed gap]
  simp only [items, graph_cover]

end Layout
end Round19
