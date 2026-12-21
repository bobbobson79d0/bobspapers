import Std
/-! Uncut parent graph of a topologically sorted grammar. An index is
    mixed when its expansion touches both disjoint alphabets. Each
    mixed parent has at most one mixed structural child. -/
namespace Round28.Seam

inductive Down (e : Nat → Nat → Prop) : Nat → Nat → Prop
  | stay (i) : Down e i i
  | step {i j k} (edge : e i j) (tail : Down e j k) : Down e i k

structure Graph where
  top : Nat
  edge : Nat → Nat → Prop
  mixed : Nat → Prop
  root : mixed top
  earlier : ∀ {i j}, edge i j → j < i
  parent : ∀ i, i < top → ∃ j, j ≤ top ∧ edge j i
  up : ∀ {i j}, edge i j → mixed j → mixed i
  single : ∀ {i j k}, edge i j → edge i k → mixed j → mixed k → j = k

variable (g : Graph)

theorem propagate {i j} (path : Down g.edge i j) (m : g.mixed j) : g.mixed i := by
  induction path with
  | stay => exact m
  | step e _ ih => exact g.up e (ih m)

theorem reachable (j : Nat) (b : j ≤ g.top) : Down g.edge g.top j := by
  suffices ∀ t i, g.top ≤ i + t → i ≤ g.top → Down g.edge g.top i from
    this g.top j (by omega) b
  intro t
  induction t with
  | zero =>
    intro i hi le
    rw [show i = g.top by omega]
    exact .stay _
  | succ t ih =>
    intro i hi le
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · rw [eq]
      exact .stay _
    obtain ⟨u,bound,e⟩ := g.parent i lt
    have := g.earlier e
    have path := ih u (by omega) bound
    suffices ∀ x y, Down g.edge x y → g.edge y i → Down g.edge x i from
      this _ _ path e
    intro x y walk last
    induction walk with
    | stay => exact .step last (.stay _)
    | step v _ rec => exact .step v (rec last)

-- Every earlier mixed row must be a structural descendant. This also
-- rules out two incomparable mixed joins via independent derivations.
theorem ordered (j i : Nat) (bound : j ≤ g.top) (le : i ≤ j)
    (a : g.mixed i) (b : g.mixed j) : Down g.edge j i := by
  suffices ∀ d j i, g.top ≤ j + d → j ≤ g.top → i ≤ j →
      g.mixed i → g.mixed j → Down g.edge j i from
    this g.top j i (by omega) bound le a b
  intro d
  induction d with
  | zero =>
    intro j i h lim l _ _
    have eq : j = g.top := by omega
    subst j
    exact reachable g i l
  | succ d ih =>
    intro j i h lim l m n
    by_cases small : j < g.top
    · obtain ⟨p,hp,e⟩ := g.parent j small
      have := g.earlier e
      have path := ih p i (by omega) hp (by omega) m (g.up e n)
      cases path with
      | stay => omega
      | @step _ k _ e' tail =>
        have same := g.single e' e (propagate g tail m) n
        exact same ▸ tail
    · exact ih j i (by omega) lim l m n

def Leaf (g : Graph) (j : Nat) := g.mixed j ∧ ∀ i, g.edge j i → ¬g.mixed i

theorem leafFirst {j i : Nat} (leaf : Leaf g j) (bound : j ≤ g.top)
    (m : g.mixed i) : j ≤ i := by
  apply Classical.byContradiction
  intro h
  have path := ordered g j i bound (by omega) m leaf.1
  cases path with
  | stay => omega
  | step e t => exact leaf.2 _ e (propagate g t m)

-- A mixed cut has no structural children and would require an earlier
-- mixed operand. It cannot appear in this graph.
theorem noMixedCut {j : Nat} (bound : j ≤ g.top) (leaf : Leaf g j) :
    ¬ ∃ i, i < j ∧ g.mixed i := by
  rintro ⟨i,lt,m⟩
  have := leafFirst g leaf bound m
  omega

theorem uniqueSeam : ∃ j, j ≤ g.top ∧ Leaf g j ∧
    ∀ k, k ≤ g.top → Leaf g k → k = j := by
  have get (t) (h : g.mixed t) : ∃ j, j ≤ t ∧ Leaf g j := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases endHere : ∀ i, g.edge t i → ¬g.mixed i
      · exact ⟨t,Nat.le_refl _,h,endHere⟩
      apply Classical.byContradiction
      intro impossible
      apply endHere
      intro k e m
      have lt := g.earlier e
      obtain ⟨j,l,w⟩ := ih k lt m
      exact impossible ⟨j,by omega,w⟩
  obtain ⟨j,h,w⟩ := get _ g.root
  refine ⟨j,h,w,?_⟩
  intro k b v
  exact Nat.le_antisymm (leafFirst g v b w.1) (leafFirst g w h v.1)

-- Each original uncut edge to a retained side either passes a pointer
-- through unchanged or becomes an uncut edge in the projected grammar.
structure Projection (g : Graph) where
  keep : Nat → Prop
  ptr : Nat → Nat
  edge : Nat → Nat → Prop
  pass : ∀ {i j}, g.edge i j → keep j →
    keep i ∧ (ptr i = ptr j ∨ edge (ptr i) (ptr j))

theorem structural (p : Projection g) (j : Nat) (b : j ≤ g.top) (h : p.keep j) :
    Down p.edge (p.ptr g.top) (p.ptr j) := by
  have topPath := reachable g j b
  suffices ∀ i j, Down g.edge i j → p.keep j →
      p.keep i ∧ Down p.edge (p.ptr i) (p.ptr j) from (this _ _ topPath h).2
  intro i k walk
  induction walk with
  | stay => exact fun m => ⟨m,.stay _⟩
  | step e _ ih =>
    intro m
    obtain ⟨a,u⟩ := ih m
    obtain ⟨v,eq|next⟩ := p.pass e a
    · exact ⟨v,eq.symm ▸ u⟩
    · exact ⟨v,.step next u⟩

-- A zero charge at the unique seam, one charge split between the
-- two sides elsewhere. The argument also permits local simplifications.
theorem projectedSize (left right : Nat → Nat)
    (cost : ∀ i, i ≤ g.top → left i + right i ≤ 1)
    (free : ∀ i, i ≤ g.top → Leaf g i → left i + right i = 0) :
    ((List.range (g.top+1)).map left).sum +
    ((List.range (g.top+1)).map right).sum ≤ g.top := by
  obtain ⟨j,b,l,_⟩ := uniqueSeam g
  have zero := free j b l
  have aux (n) (hn : n ≤ g.top+1) :
      ((List.range n).map left).sum + ((List.range n).map right).sum +
      (if j < n then 1 else 0) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have old := ih (by omega)
      have next := cost n (by omega)
      simp only [List.range_succ, List.map_append, List.sum_append,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      by_cases eq : n = j
      · subst n
        split <;> omega
      · split at old <;> split <;> omega
  have := aux (g.top+1) (Nat.le_refl _)
  split at this <;> omega

#print axioms ordered
#print axioms noMixedCut
#print axioms uniqueSeam
#print axioms structural
#print axioms projectedSize
end Round28.Seam
