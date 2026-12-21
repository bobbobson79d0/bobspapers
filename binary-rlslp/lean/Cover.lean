import Pieces

namespace Round19
open Round15

def Covers (items : List Item) (vs : List Nat) :=
  ∀ u v, Item.edge u v ∈ items → u ∈ vs ∨ v ∈ vs

/-- Lists can repeat vertices. Deleting repetitions only improves the bound. -/
def Lower (items : List Item) (τ : Nat) :=
  ∀ vs, Covers items vs → τ ≤ vs.length

private theorem built_split {bank : List (List α)} (built : Built bank) (mem : w ∈ bank) :
    ∃ x y, w = x++y ∧ x ≠ [] ∧ y ≠ [] ∧ Available bank x ∧ Available bank y := by
  induction built with
  | nil => simp at mem
  | join _ hx hy nx ny ih =>
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨_,_,rfl,nx,ny,available_cons hx,available_cons hy⟩
    obtain ⟨x,y,h,u,v,ax,ay⟩ := ih old
    exact ⟨x,y,h,u,v,available_cons ax,available_cons ay⟩

private theorem two_or_more {bank : List (List α)} (h : Available bank w) (len : 2 ≤ w.length) :
    w ∈ bank := h.resolve_left (by omega)

private theorem edge_split {x y : List α} {a b c d f : α}
    (nx : x ≠ []) (ny : y ≠ []) (eq : x++y = [a,b,c,d,f]) :
    y = [b,c,d,f] ∨ y = [c,d,f] ∨ x = [a,b,c] ∨ x = [a,b,c,d] := by
  match x with
  | [] => contradiction
  | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at eq; grind
  | _::_::_::_::_::_ =>
    have size := congrArg List.length eq
    have := List.length_pos_iff.mpr ny
    simp only [List.length_append,List.length_cons,List.length_nil] at size
    omega

/-- Separate out a class of definitions, retaining multiplicity. -/
private theorem divide {α : Type} (ls : List α) (p : α → Prop) :
    ∃ yes no : List α, yes.length + no.length = ls.length ∧
    (∀ x, x ∈ yes ↔ x ∈ ls ∧ p x) ∧ (∀ x, x ∈ no ↔ x ∈ ls ∧ ¬ p x) := by
  classical
  refine ⟨ls.filter (fun x => decide (p x)),ls.filter (fun x => decide (¬p x)),?_,
    by simp,by simp⟩
  induction ls with
  | nil => rfl
  | cons a t ih => by_cases h : p a <;> simp [h] at ih ⊢ <;> omega

/-- Decode the first vertex, from a length-three or length-four child. -/
def pays : List Letter → Nat
  | .point (.vertex v) _ :: _ => v
  | _ :: .point (.vertex v) _ :: _ => v
  | _ => 0

namespace Layout
variable (G : Layout) {i j k u v : Nat} {e f : Item} {w : List Letter}
    {bank : List (List Letter)}

def Own (i : Nat) (w : List Letter) :=
  ∃ s t tail, Active G.items s ∧ Active G.items t ∧ s ≠ t ∧
    w = G.pt i s :: G.pt i t :: tail

theorem Own.unique (hi : i < G.p*G.p) (hj : j < G.p*G.p)
    (a : G.Own i w) (b : G.Own j w) : i = j := by
  obtain ⟨s,t,_,hs,ht,diff,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,eq⟩ := b
  obtain ⟨h,k⟩ := List.cons.inj eq
  exact G.two_points hi hj hs ht diff h (List.cons.inj k).1

theorem payload_inj (i) (eq : G.payload i e = G.payload i f) : e = f := by
  cases e <;> cases f <;> simp [payload,Item.raw,pt] at eq <;> grind

theorem distinct_payloads (i) : (G.items.map (G.payload i)).Nodup := by
  have nd := G.unique
  generalize G.items = es at nd ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨absent,h⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih h⟩
    intro he
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp he
    exact absent (G.payload_inj _ eq ▸ hf)

theorem owns_payload (i) (he : e ∈ G.items) : G.Own i (G.payload i e) := by
  have ha (s) (h : s ∈ e.raw) : Active G.items s := Or.inr ⟨e,he,Or.inl h⟩
  cases e with
  | start v => exact ⟨.bar,.vertex v,[],Or.inl rfl,ha _ (by simp [Item.raw]),by simp,rfl⟩
  | finish v => exact ⟨.vertex v,.bar,[],ha _ (by simp [Item.raw]),Or.inl rfl,by simp,rfl⟩
  | edge u v =>
    exact ⟨.bar,.vertex u,[G.pt i .bar,G.pt i (.vertex v),G.pt i .bar],Or.inl rfl,
      ha _ (by simp [Item.raw]),by simp,rfl⟩

def Helper (w : List Letter) := w.length = 3 ∨ w.length = 4

theorem edge_child (built : Built bank) (he : Item.edge u v ∈ G.items)
    (hm : G.payload i (.edge u v) ∈ bank) :
    ∃ w ∈ bank, G.Own i w ∧ Helper w ∧ (pays w = u ∨ pays w = v) := by
  obtain ⟨x,y,h,nx,ny,ax,ay⟩ := built_split built hm
  let a := G.pt i .bar
  let b := G.pt i (.vertex u)
  let c := G.pt i (.vertex v)
  have bar : Active G.items .bar := Or.inl rfl
  have hu : Active G.items (.vertex u) := Or.inr ⟨_,he,Or.inl (by simp [Item.raw])⟩
  have hv : Active G.items (.vertex v) := Or.inr ⟨_,he,Or.inl (by simp [Item.raw])⟩
  have eq : x ++ y = [a,b,a,c,a] := h.symm
  rcases edge_split nx ny eq with rfl|rfl|rfl|rfl
  · exact ⟨_,two_or_more ay (by simp),⟨_,_,[c,a],hu,bar,by simp,rfl⟩,
      Or.inr rfl,Or.inl rfl⟩
  · exact ⟨_,two_or_more ay (by simp),⟨_,_,[a],bar,hv,by simp,rfl⟩,
      Or.inl rfl,Or.inr rfl⟩
  · exact ⟨_,two_or_more ax (by simp),⟨_,_,[a],bar,hu,by simp,rfl⟩,
      Or.inl rfl,Or.inl rfl⟩
  · exact ⟨_,two_or_more ax (by simp),⟨_,_,[a,c],bar,hu,by simp,rfl⟩,
      Or.inr rfl,Or.inl rfl⟩

theorem pay_copy (built : Built bank)
    (all : ∀ e ∈ G.items, Available bank (G.payload i e))
    (pool : List (List Letter)) (has : ∀ w ∈ bank, G.Own i w → w ∈ pool) :
    ∃ vs, Covers G.items vs ∧ G.items.length + vs.length ≤ pool.length := by
  obtain ⟨helpers,rest,total,hy,hn⟩ := divide pool Helper
  have mem (e) (he : e ∈ G.items) : G.payload i e ∈ bank :=
    two_or_more (all e he) (by cases e <;> simp [payload,Item.raw])
  have sub : G.items.map (G.payload i) ⊆ rest := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    exact (hn _).mpr ⟨has _ (mem e he) (G.owns_payload i he),
      by cases e <;> simp [Helper,payload,Item.raw]⟩
  have bound := (G.distinct_payloads i).length_le_of_subset sub
  refine ⟨helpers.map pays,?_,by rw [List.length_map] at bound ⊢; omega⟩
  intro u v he
  obtain ⟨w,hw,own,hp,pay⟩ := G.edge_child built he (mem _ he)
  have inHelp : w ∈ helpers := (hy _).mpr ⟨has _ hw own,hp⟩
  have inList := List.mem_map_of_mem (f:=pays) inHelp
  rcases pay with e|e
  · exact Or.inl (e ▸ inList)
  · exact Or.inr (e ▸ inList)

/-- Assign disjoint pools of definitions to the copies, in order. -/
theorem pay_all (endpt : i+k < G.p*G.p) (built : Built bank)
    (all : ∀ j, i ≤ j → j ≤ i+k → ∀ e ∈ G.items, Available bank (G.payload j e))
    (pool : List (List Letter))
    (has : ∀ j, i ≤ j → j ≤ i+k → ∀ w ∈ bank, G.Own j w → w ∈ pool) :
    ∃ cs : List (List Nat), cs.length = k+1 ∧ (∀ vs ∈ cs, Covers G.items vs) ∧
      (k+1)*G.items.length + (cs.map List.length).sum ≤ pool.length := by
  induction k generalizing i pool with
  | zero =>
    obtain ⟨vs,c,h⟩ := G.pay_copy built (all i (by omega) (by omega)) pool
      (has i (by omega) (by omega))
    exact ⟨[vs],rfl,by simpa using c,by simpa using h⟩
  | succ k ih =>
    obtain ⟨here,rest,len,hy,hn⟩ := divide pool (G.Own i)
    obtain ⟨vs,c,h⟩ := G.pay_copy built (all i (by omega) (by omega)) here
      (fun w hw own => (hy _).mpr ⟨has i (by omega) (by omega) w hw own,own⟩)
    have next : ∀ j, i+1 ≤ j → j ≤ i+1+k → ∀ w ∈ bank, G.Own j w → w ∈ rest := by
      intro j lo hi w hw own
      apply (hn w).mpr
      refine ⟨has _ (by omega) (by omega) w hw own,?_⟩
      intro bad
      have := Own.unique G (by omega) (by omega) bad own
      omega
    obtain ⟨cs,length,covers,cost⟩ := ih (i:=i+1) (by omega)
      (fun j lo hi => all j (by omega) (by omega)) rest next
    refine ⟨vs::cs,by simp [length],?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · exact c
      · exact covers v old
    · rw [Nat.succ_mul (k+1),List.map_cons,List.sum_cons]; omega

def base := 3*G.items.length + 2

/-- An output witness in the original units of the reduction. -/
def Recovered (copies budget : Nat) :=
  ∃ cs : List (List Nat), cs.length = copies ∧ (∀ vs ∈ cs, Covers G.items vs) ∧
    copies*G.base + (cs.map List.length).sum ≤ budget+1

theorem ordinary {src : List (List Letter)} (nonempty : G.items ≠ [])
    (endpt : i+k < G.p*G.p) (g : Joins src) (root : Reference src (G.word i k)) :
    G.Recovered (k+1) src.length := by
  obtain ⟨nd,len,_⟩ := G.word_cuts nonempty endpt
  obtain ⟨out,hb,charge,h⟩ := cut_grammar g root nd
  obtain ⟨cs,num,covered,cost⟩ := G.pay_all endpt hb
    (fun _ lo hi _ he => h _ (G.word_run lo hi he)) out (fun _ _ _ _ hw _ => hw)
  refine ⟨cs,num,covered,?_⟩
  have eq : G.base = (2*G.items.length+2) + G.items.length := by unfold base; omega
  rw [eq,Nat.mul_add]
  omega

theorem Recovered.mono {copies a b : Nat} (h : G.Recovered copies a) (le : a ≤ b) :
    G.Recovered copies b := by
  obtain ⟨cs,num,covered,cost⟩ := h
  exact ⟨cs,num,covered,by omega⟩

theorem Recovered.lower {copies J τ : Nat} (h : G.Recovered copies J) (lb : Lower G.items τ) :
    copies*(G.base+τ) ≤ J+1 := by
  obtain ⟨cs,num,covered,cost⟩ := h
  have bound : ∀ ls : List (List Nat), (∀ vs ∈ ls, Covers G.items vs) →
      ls.length*τ ≤ (ls.map List.length).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons vs ls ih =>
      intro all
      have := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
      have := lb vs (all _ List.mem_cons_self)
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      omega
  have := bound cs covered
  rw [num] at this
  rw [Nat.mul_add]
  omega

theorem Recovered.small_cover {copies J k C : Nat} (h : G.Recovered copies J)
    (gap : C < copies) (small : J+1 ≤ copies*(G.base+k)+C) :
    ∃ vs, Covers G.items vs ∧ vs.length ≤ k := by
  apply Classical.byContradiction
  intro bad
  have lb : Lower G.items (k+1) := by
    intro vs cover
    have : ¬ vs.length ≤ k := fun le => bad ⟨_,cover,le⟩
    omega
  have := h.lower G lb
  rw [← Nat.add_assoc,Nat.mul_succ] at this
  omega

end Layout
end Round19
