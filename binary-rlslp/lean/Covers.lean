import Grammar

/-! Any target satisfying the explicit repetition, boundary and
    ownership conditions gives one cover per copy. -/
namespace Ledger39
open Round19 (Clean)
open Round23 (Text gaps)

abbrev Edges := List (Nat × Nat)
def Covers (E : Edges) (vs : Word) : Prop :=
  ∀ u v, (u,v) ∈ E → u ∈ vs ∨ v ∈ vs

def InCopies (E : Edges) (t : Nat) (xs : Edges) : Prop :=
  ∀ i < t, ∀ u v, (u,v) ∈ E → (i,u) ∈ xs ∨ (i,v) ∈ xs

-- Partition by copy, retaining duplicates for an upper bound on cost.
theorem divide {E xs : Edges} {t : Nat} (h : InCopies E t xs) :
    ∃ cs : List Word, cs.length = t ∧ (∀ s ∈ cs, Covers E s) ∧
      (cs.map List.length).sum ≤ xs.length := by
  induction t generalizing xs with
  | zero => exact ⟨[],by simp⟩
  | succ t ih =>
    let here := xs.filter (fun z => z.1 == t)
    let rest := xs.filter (fun z => z.1 != t)
    have len : here.length + rest.length = xs.length := by
      unfold here rest
      clear h
      induction xs with
      | nil => rfl
      | cons z zs prev => by_cases q : z.1 = t <;> simp [q] at * <;> omega
    have old : InCopies E t rest := by
      intro i lo u v e
      have m := h i (by omega) u v e
      simpa [rest, Nat.ne_of_lt lo] using m
    obtain ⟨cs,n,all,cost⟩ := ih old
    have add (u : Nat) (m : (t,u) ∈ xs) : u ∈ here.map Prod.snd :=
      List.mem_map.mpr ⟨(t,u),by simp [here,m],rfl⟩
    have cov : Covers E (here.map Prod.snd) := fun u v e =>
      (h t (by omega) u v e).imp (add u) (add v)
    exact ⟨here.map Prod.snd :: cs,by simp [n],by simpa using And.intro cov all,
      by simp; omega⟩

def Realizes (g : Nat → Bool) (x : Word) (owner : Nat → Nat × Nat)
    (t : Nat) (E : Edges) :=
  ∀ i < t, ∀ u v, (u,v) ∈ E → ∃ w, w <:+: x ∧ Clean g w ∧ w.length = 4 ∧
    ∀ z ∈ w, owner z = (i,u) ∨ owner z = (i,v)

theorem recover {β : Type} {env : List (Text β)} {T : Text β}
    (f : List β → Nat) (g : Nat → Bool) (sys : Program env) (root : T ∈ env)
    (bs : Word) (bd : bs.Nodup) (labels : ∀ i ∈ bs, i ∈ gaps f T ∧ g i = false)
    (rs : List Word) (nd : rs.Nodup) (req : ∀ w ∈ rs, Required g (gaps f T) w)
    (owner : Nat → Nat × Nat) (t n : Nat) (E : Edges)
    (edges : Realizes g (gaps f T) owner t E)
    (count : bs.length + rs.length + 1 = t*(10*n+7*E.length+2)) :
    ∃ cs : List Word, cs.length = t ∧ (∀ s ∈ cs, Covers E s) ∧
      t*(10*n+7*E.length+2) + (cs.map List.length).sum ≤ env.length+1 := by
  obtain ⟨hits,len,paid⟩ := grammarLower f g sys root bs bd labels rs nd req
  have copies : InCopies E t (hits.map owner) := by
    intro i hi u v e
    obtain ⟨w,sub,clean,size,own⟩ := edges i hi u v e
    obtain ⟨z,m,hz⟩ := paid w sub clean size
    exact (own z m).imp (fun a => List.mem_map.mpr ⟨z,hz,a⟩) (fun a => List.mem_map.mpr ⟨z,hz,a⟩)
  obtain ⟨cs,num,cov,cost⟩ := divide copies
  rw [List.length_map] at cost
  exact ⟨cs,num,cov,by omega⟩

#print axioms divide
#print axioms recover
end Ledger39
