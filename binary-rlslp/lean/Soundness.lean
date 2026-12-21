import Cover

open Round15
namespace Round19
variable {α β : Type}

private theorem map_ref (f : α → β) {bank : List (List α)} {x : List α}
    (ref : Reference bank x) : Nonempty (Reference (bank.map (List.map f)) (x.map f)) := by
  cases ref with
  | literal a => exact ⟨.literal (f a)⟩
  | earlier i =>
    have mem : bank[i].map f ∈ bank.map (List.map f) :=
      List.mem_map_of_mem (List.getElem_mem i.isLt)
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
    exact e ▸ Nonempty.intro (Reference.earlier ⟨j,hj⟩)

private theorem map_joins (f : α → β) {bank : List (List α)}
    (g : Joins bank) : Nonempty (Joins (bank.map (List.map f))) := by
  induction g with
  | nil => exact ⟨.nil⟩
  | add prev left right ih =>
    obtain ⟨l⟩ := map_ref f left
    obtain ⟨r⟩ := map_ref f right
    obtain ⟨old⟩ := ih
    rw [List.map_cons,List.map_append]
    exact ⟨.add old l r⟩

namespace Layout
variable (G : Layout) {i k : Nat} {w : List α} {env : List Tokens}

/-- Relabel the source by finite identifiers. Only the single round trip
    on the word is needed. The decoder need not be injective elsewhere. -/
theorem sound (nonempty : G.items ≠ []) (endpt : i+k < G.p*G.p)
    (C : Code α) (decode : α → Letter) (rename : w.map decode = G.word i k)
    (g : Program env) (root : Fin env.length) (expands : env[root] = C.encode w) :
    G.Recovered (k+1) (charged g (fun j => j == root.val)) ∧
    charged g (fun j => j == root.val) ≤ env.length := by
  have ne : w ≠ [] := by
    intro e
    exact G.word_ne i k (by rw [← rename,e]; rfl)
  have cf : Code.CubeFree w := by
    intro l z r nz h
    apply G.guarded_cube_free nonempty endpt (l.map decode) (z.map decode) (r.map decode)
      (by simpa using nz)
    rw [← rename,h]
    simp only [List.map_append]
  obtain ⟨src,⟨grammar,ref⟩,le,tot⟩ := C.project_grammar w ne cf g root expands
  obtain ⟨source⟩ := map_joins decode grammar
  obtain ⟨start⟩ := map_ref decode ref
  rw [rename] at start
  have h := G.ordinary nonempty endpt source start
  rw [List.length_map] at h
  exact ⟨h.mono G le,tot⟩

/-- NO-to-NO direction with the strict codebook inequality. -/
theorem below_threshold {budget book : Nat} (nonempty : G.items ≠ [])
    (endpt : i+k < G.p*G.p) (C : Code α) (decode : α → Letter)
    (rename : w.map decode = G.word i k) (g : Program env)
    (root : Fin env.length) (expands : env[root] = C.encode w)
    (gap : book < k+1) (size : env.length ≤ (k+1)*(G.base+budget)-1+book) :
    ∃ vs, Covers G.items vs ∧ vs.length ≤ budget := by
  obtain ⟨h,total⟩ := G.sound nonempty endpt C decode rename g root expands
  have positive : 0 < (k+1)*(G.base+budget) :=
    Nat.mul_pos (by omega) (by unfold base; omega)
  exact h.small_cover G gap (by omega)

end Layout

def graphItems (vs : List Nat) (es : List (Nat × Nat)) :=
  vs.map Item.start ++ vs.map Item.finish ++ es.map (fun e => Item.edge e.1 e.2)

theorem graph_base {G : Layout} (items : G.items = graphItems vs es) :
    G.base = 6*vs.length + 3*es.length + 2 := by
  simp [Layout.base,items,graphItems]
  omega

theorem graph_cover {vs cs : List Nat} {es : List (Nat × Nat)} :
    Covers (graphItems vs es) cs ↔ ∀ (u v : Nat), (u,v) ∈ es → u ∈ cs ∨ v ∈ cs := by
  simp [Covers,graphItems]

end Round19
