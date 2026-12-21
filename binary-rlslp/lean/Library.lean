import Soundness

open Round15
namespace Round19

abbrev HasRules (env : List Tokens) := Nonempty (Program env)

structure Ext (env out : List Tokens) (k : Nat) : Prop where
  valid : HasRules out
  keep : env ⊆ out
  cost : out.length ≤ env.length + k

namespace Ext
variable {env a b : List Tokens} {k l m : Nat}

theorem stay (h : HasRules env) : Ext env env 0 := ⟨h,List.Subset.refl _,by omega⟩

theorem chain (h : Ext env a k) (t : Ext a b l) (le : k+l ≤ m) : Ext env b m :=
  ⟨t.valid,h.keep.trans t.keep,by have := h.cost; have := t.cost; omega⟩

theorem join (h : HasRules env) (hx : x ∈ env) (hy : y ∈ env) :
    Ext env ((x++y)::env) 1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨g⟩ := h
  exact ⟨⟨g.join ⟨i,hi⟩ ⟨j,hj⟩⟩,List.subset_cons_of_subset _ (List.Subset.refl _),by simp⟩

/-- Add one word from the ternary alphabet at the cost of length minus one. -/
theorem spell (h : HasRules env) (lits : ∀ a, [a] ∈ env) (w : Tokens) (ne : w ≠ []) :
    ∃ out, Ext env out (w.length-1) ∧ w ∈ out := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    by_cases empty : t = []
    · subst t; exact ⟨env,stay h,lits _⟩
    obtain ⟨out,ext,ht⟩ := ih empty
    have := List.length_pos_iff.mpr empty
    exact ⟨_,ext.chain (join ext.valid (ext.keep (lits a)) ht)
      (by simp only [List.length_cons]; omega),List.mem_cons_self⟩

theorem book (C : Code α) (h : HasRules env) (lits : ∀ a, [a] ∈ env) (xs : List α) :
    ∃ out, Ext env out (2*C.width*xs.length) ∧ ∀ x ∈ xs, C.encode [x] ∈ out := by
  induction xs with
  | nil => exact ⟨env,by simpa using stay h,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,step,all⟩ := ih
    have len : (C.encode [x]).length = 2*C.width+1 := by simp [Code.encode]; omega
    obtain ⟨out,more,hx⟩ :=
      spell step.valid (fun a => step.keep (lits a)) (C.encode [x])
        (List.length_pos_iff.mp (by omega))
    refine ⟨out,step.chain more (by rw [List.length_cons,Nat.mul_succ]; omega),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|old
    · exact hx
    · exact more.keep (all _ old)

theorem start_book (C : Code α) (xs : List α) :
    ∃ env, HasRules env ∧ env.length ≤ 3+2*C.width*xs.length ∧
      ∀ x ∈ xs, C.encode [x] ∈ env := by
  let g := ((Program.nil.atom none).atom (some false)).atom (some true)
  have every (a : Option Bool) : [a] ∈ [[some true],[some false],[none]] := by
    cases a with
    | none => simp
    | some b => cases b <;> simp
  obtain ⟨env,step,all⟩ := book C ⟨g⟩ every xs
  exact ⟨env,step.valid,step.cost,all⟩

end Ext

/-- Concatenations of source letters stand for concatenations of their
    previously purchased codewords. -/
structure Spelling where
  text : List Letter → Tokens
  add : ∀ x y, text (x++y) = text x ++ text y

def spelling (C : Code α) (name : Letter → α) : Spelling where
  text xs := C.encode (xs.map name)
  add _ _ := by simp [Code.encode]

namespace Spelling
variable (F : Spelling) {env : List Tokens}

theorem one (valid : HasRules env) {x y : List Letter}
    (hx : F.text x ∈ env) (hy : F.text y ∈ env) :
    ∃ out, Ext env out 1 ∧ F.text (x++y) ∈ out :=
  ⟨_,Ext.join valid hx hy,by rw [F.add]; exact List.mem_cons_self⟩

theorem buy {β : Type} (valid : HasRules env)
    (xs : List β) (needed : β → Prop) (value : β → List Letter)
    (can : ∀ e ∈ xs, needed e → ∃ x y, value e = x++y ∧ F.text x ∈ env ∧ F.text y ∈ env) :
    ∃ out, Ext env out xs.length ∧ ∀ e ∈ xs, needed e → F.text (value e) ∈ out := by
  induction xs with
  | nil => exact ⟨env,Ext.stay valid,by simp⟩
  | cons e xs ih =>
    obtain ⟨a,step,old⟩ := ih (fun f hf => can f (List.mem_cons_of_mem _ hf))
    by_cases ne : needed e
    · obtain ⟨x,y,eq,hx,hy⟩ := can e List.mem_cons_self ne
      obtain ⟨b,more,new⟩ := F.one step.valid (step.keep hx) (step.keep hy)
      refine ⟨b,step.chain more (by simp),?_⟩
      intro f hf yes
      rcases List.mem_cons.mp hf with rfl|hf
      · rwa [eq]
      · exact more.keep (old _ hf yes)
    · refine ⟨a,step.chain (Ext.stay step.valid) (by simp),?_⟩
      intro f hf yes
      rcases List.mem_cons.mp hf with rfl|hf
      · contradiction
      · exact old _ hf yes

end Spelling
end Round19
