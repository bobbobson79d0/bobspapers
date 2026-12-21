import Library

open Round15
namespace Round19.Layout

/-- All edge endpoints have both two-letter payloads. -/
def Complete (G : Layout) :=
  ∀ u v, Item.edge u v ∈ G.items →
    Item.start u ∈ G.items ∧ Item.finish u ∈ G.items ∧
    Item.start v ∈ G.items ∧ Item.finish v ∈ G.items

variable (G : Layout) (F : Spelling) {env : List Tokens} {vs : List Nat}

def triple (i v : Nat) := [G.pt i .bar,G.pt i (.vertex v),G.pt i .bar]

theorem prepare (i : Nat) (complete : G.Complete) (cover : Covers G.items vs)
    (valid : HasRules env) (letters : ∀ a, F.text [a] ∈ env) :
    ∃ out, Ext env out (G.items.length+vs.length) ∧
      ∀ e ∈ G.items, F.text (G.payload i e) ∈ out := by
  let pair : Item → Bool := fun e => match e with
    | .edge _ _ => false
    | _ => true
  let short := G.items.filter pair
  let long := G.items.filter (fun e => !pair e)
  have size : short.length + long.length = G.items.length := by
    unfold short long
    induction G.items with
    | nil => rfl
    | cons e es ih => cases h : pair e <;> simp [h] <;> omega
  have buildShort : ∀ e ∈ short, True → ∃ x y, G.payload i e = x++y ∧
      F.text x ∈ env ∧ F.text y ∈ env := by
    intro e he _
    have yes := (List.mem_filter.mp he).2
    cases e with
    | start v => exact ⟨_,_,rfl,letters (G.pt i .bar),letters (G.pt i (.vertex v))⟩
    | finish v => exact ⟨_,_,rfl,letters (G.pt i (.vertex v)),letters (G.pt i .bar)⟩
    | edge u v => contradiction
  obtain ⟨a,step,pairs⟩ := F.buy valid short (fun _ => True) (G.payload i) buildShort
  have start (v) (h : Item.start v ∈ G.items) :=
    pairs (.start v) (List.mem_filter.mpr ⟨h,rfl⟩) trivial
  have finish (v) (h : Item.finish v ∈ G.items) :=
    pairs (.finish v) (List.mem_filter.mpr ⟨h,rfl⟩) trivial
  obtain ⟨b,more,helpers⟩ := F.buy step.valid vs (fun v => Item.start v ∈ G.items)
    (G.triple i) (fun v _ hv => ⟨G.payload i (.start v),[G.pt i .bar],rfl,
      start v hv,step.keep (letters _)⟩)
  have buildLong : ∀ e ∈ long, True → ∃ x y, G.payload i e = x++y ∧
      F.text x ∈ b ∧ F.text y ∈ b := by
    intro e he _
    obtain ⟨hm,no⟩ := List.mem_filter.mp he
    cases e with
    | start v | finish v => contradiction
    | edge u v =>
      obtain ⟨su,_,sv,fv⟩ := complete u v hm
      rcases cover _ _ hm with hu|hv
      · exact ⟨G.triple i u,G.payload i (.finish v),rfl,helpers u hu su,more.keep (finish v fv)⟩
      · exact ⟨G.payload i (.start u),G.triple i v,rfl,more.keep (start u su),helpers v hv sv⟩
  obtain ⟨c,last,edges⟩ := F.buy more.valid long (fun _ => True) (G.payload i) buildLong
  refine ⟨c,step.chain (more.chain last (Nat.le_refl _)) (by omega),?_⟩
  intro e he
  cases h : pair e with
  | false => exact edges e (List.mem_filter.mpr ⟨he,by simp [h]⟩) trivial
  | true => exact last.keep (more.keep (pairs e (List.mem_filter.mpr ⟨he,h⟩) trivial))

theorem assemble (i : Nat) (valid : HasRules env) (letters : ∀ a, F.text [a] ∈ env)
    (es : List Item) (paid : ∀ e ∈ es, F.text (G.payload i e) ∈ env) :
    ∃ out, Ext env out (2*es.length) ∧ F.text (G.body i es) ∈ out := by
  induction es with
  | nil => exact ⟨env,by simpa using Ext.stay valid,letters _⟩
  | cons e es ih =>
    obtain ⟨a,step,h⟩ := ih (fun f hf => paid f (List.mem_cons_of_mem _ hf))
    obtain ⟨b,more,s⟩ := F.one step.valid (step.keep (paid _ List.mem_cons_self))
      (step.keep (letters (G.pt i (.sep e))))
    obtain ⟨c,last,t⟩ := F.one more.valid s (more.keep h)
    exact ⟨c,step.chain (more.chain last (Nat.le_refl _))
      (by rw [List.length_cons]; omega),t⟩

theorem make_copy (i : Nat) (complete : G.Complete) (cover : Covers G.items vs)
    (valid : HasRules env) (letters : ∀ a, F.text [a] ∈ env) :
    ∃ out, Ext env out (G.base+vs.length-1) ∧ F.text (G.copy i) ∈ out := by
  obtain ⟨a,step,paid⟩ := G.prepare F i complete cover valid letters
  obtain ⟨b,more,tail⟩ := G.assemble F i step.valid (fun a => step.keep (letters a)) _ paid
  obtain ⟨c,last,both⟩ := F.one more.valid (more.keep (step.keep (letters (G.L i)))) tail
  exact ⟨c,step.chain (more.chain last (Nat.le_refl _)) (by unfold base; omega),both⟩

theorem make_word (i k : Nat) (complete : G.Complete) (cover : Covers G.items vs)
    (valid : HasRules env) (letters : ∀ a, F.text [a] ∈ env) :
    ∃ out, Ext env out ((k+1)*(G.base+vs.length)-1) ∧ F.text (G.word i k) ∈ out := by
  induction k generalizing i env with
  | zero => simpa [word] using G.make_copy F i complete cover valid letters
  | succ k ih =>
    obtain ⟨a,step,head⟩ := G.make_copy F i complete cover valid letters
    obtain ⟨b,more,tail⟩ := ih (i+1) step.valid (fun a => step.keep (letters a))
    obtain ⟨c,last,both⟩ := F.one more.valid (more.keep head) tail
    have pos : 0 < (k+1)*(G.base+vs.length) := Nat.mul_pos (by omega) (by unfold base; omega)
    have large : 0 < G.base := by unfold base; omega
    exact ⟨c,step.chain (more.chain last (Nat.le_refl _))
      (by rw [Nat.succ_mul (k+1)]; omega),both⟩

end Round19.Layout
