import Edges

open Round19
namespace Round23
-- Same disjoint-pool summation as Round19.Cover. Here an entry is either
-- an unpacked recorded run or a bookkeeping triple for a single chosen gap.
variable (G : Layout) {i j k : Nat} {b : Bank Pair}

private theorem divide {α : Type} (ls : List α) (p : α → Prop) :
    ∃ yes no : List α, yes.length + no.length = ls.length ∧
    (∀ x, x ∈ yes ↔ x ∈ ls ∧ p x) ∧ (∀ x, x ∈ no ↔ x ∈ ls ∧ ¬ p x) := by
  classical
  refine ⟨ls.filter (fun x => decide (p x)),ls.filter (fun x => decide (¬p x)),?_,
    by simp,by simp⟩
  induction ls with
  | nil => simp
  | cons a t ih => by_cases h : p a <;> simp [h] at ih ⊢ <;> omega

theorem pay_copy (diff : ∀ u v, Item.edge u v ∈ G.items → u ≠ v)
    (ss : Supplied G i b) (ls : List (List Letter))
    (has : ∀ w ∈ pool b, G.Own i w → w ∈ ls) :
    ∃ vs, Covers G.items vs ∧ G.items.length + vs.length ≤ ls.length := by
  obtain ⟨helpers,rest,total,hy,hn⟩ := divide ls (fun w => w.length = 3)
  have sub : G.items.map (G.payload i) ⊆ rest := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact (hn _).mpr ⟨has _ (whole_mem G diff ss he) (G.owns_payload i he),
      by cases e <;> simp [Layout.payload,Item.raw]⟩
  have bound := (G.distinct_payloads i).length_le_of_subset sub
  refine ⟨helpers.map pays,?_,by rw [List.length_map] at bound ⊢; omega⟩
  intro u v he
  obtain ⟨w,hw,own,hp,pay⟩ := covered G ss he
  have inHelp : w ∈ helpers := (hy _).mpr ⟨has _ hw own,hp⟩
  have inList := List.mem_map_of_mem (f:=pays) inHelp
  rcases pay with e|e
  · exact Or.inl (e ▸ inList)
  · exact Or.inr (e ▸ inList)

theorem pay_all (endpt : i+k < G.p*G.p)
    (diff : ∀ u v, Item.edge u v ∈ G.items → u ≠ v)
    (all : ∀ j, i ≤ j → j ≤ i+k → Supplied G j b)
    (ls : List (List Letter))
    (has : ∀ j, i ≤ j → j ≤ i+k → ∀ w ∈ pool b, G.Own j w → w ∈ ls) :
    ∃ cs : List (List Nat), cs.length = k+1 ∧ (∀ vs ∈ cs, Covers G.items vs) ∧
      (k+1)*G.items.length + (cs.map List.length).sum ≤ ls.length := by
  induction k generalizing i ls with
  | zero =>
    obtain ⟨vs,c,h⟩ := pay_copy G diff (all i (by omega) (by omega)) ls
      (has i (by omega) (by omega))
    exact ⟨[vs],rfl,by simpa using c,by simpa using h⟩
  | succ k ih =>
    obtain ⟨here,rest,len,hy,hn⟩ := divide ls (G.Own i)
    obtain ⟨vs,c,h⟩ := pay_copy G diff (all i (by omega) (by omega)) here
      (fun w hw own => (hy _).mpr ⟨has i (by omega) (by omega) w hw own,own⟩)
    have next : ∀ j, i+1 ≤ j → j ≤ i+1+k → ∀ w ∈ pool b, G.Own j w → w ∈ rest := by
      intro j lo hi w hw own
      apply (hn w).mpr
      refine ⟨has _ (by omega) (by omega) w hw own,?_⟩
      intro bad
      have := Layout.Own.unique G (by omega) (by omega) bad own
      omega
    obtain ⟨cs,length,covers,cost⟩ := ih (i:=i+1) (by omega)
      (fun j lo hi => all j (by omega) (by omega)) rest next
    refine ⟨vs::cs,by simp [length],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · exact c
      · exact covers v old
    · rw [Nat.succ_mul (k+1),List.map_cons,List.sum_cons]; omega

theorem recover (nonempty : G.items ≠ []) (endpt : i+k < G.p*G.p)
    (diff : ∀ u v, Item.edge u v ∈ G.items → u ≠ v)
    {β : Type} {env : List (Text β)} {txt : Text β}
    (sys : Program env) (root : txt ∈ env) (f : List β → Pair)
    (pairs : gaps f txt = adj (G.word i k)) :
    G.Recovered (k+1) env.length := by
  obtain ⟨nd,len,_⟩ := G.word_cuts nonempty endpt
  obtain ⟨a,sz,ready⟩ := charge f good sys
  have h := ready txt root
  rw [pairs] at h
  have bound := nd.length_le_of_subset (boundaries h)
  obtain ⟨cs,num,covered,cost⟩ := pay_all G endpt diff
    (fun _ lo hi => supplies G lo hi h) (pool a) (fun _ _ _ _ hw _ => hw)
  refine ⟨cs,num,covered,?_⟩
  have eq : G.base = (2*G.items.length+2) + G.items.length := by unfold Layout.base; omega
  rw [eq,Nat.mul_add]
  simp [pool] at cost
  unfold Bank.cost at sz
  omega

#print axioms recover
end Round23
