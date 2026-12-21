import Std

/-! Seam paths and the two counts. Word occurrences supply the row
    inequalities and the bounded height hypotheses in the text. -/
namespace Paths36

-- The two pairs in one triple share a marker. Their producing events
-- are on its path. No binary split can be both of those events.
-- Each entry of the path gives a row and a split coordinate.
-- Even with intervening cuts, the same coordinate system can be
-- used along this one path by translating the retained offsets.
abbrev Event := Nat × Nat

theorem distinctSeams (path : List Event)
    (order : path.Pairwise (fun a b => a.1 < b.1))
    {a b k l m : Nat} (left : (a,k) ∈ path) (right : (b,l) ∈ path)
    (earlier : k ≤ m) (later : m < l) : a ≠ b := by
  induction path with
  | nil => simp at left
  | cons x xs ih =>
    obtain ⟨le,t⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp left with h|p <;>
      rcases List.mem_cons.mp right with e|q
    · have eq := h.trans e.symm
      simp only [Prod.mk.injEq] at eq
      omega
    · have := le _ q
      subst x
      simp at this
      omega
    · have := le _ p
      subst x
      simp at this
      omega
    exact ih t p q

-- A repeated one-marker period with arms l,r needs all three
-- markers and both outer arms in the text.
theorem noCube {l r g D : Nat} (seam : g = r+l)
    (wide : 2*D < g) (left : l ≤ D) (right : r ≤ D) : False := by omega

-- x is the shared source at the two joins a (left), b (right).
-- y is the source of the central left arm. A cut at x resets both
-- arms, so y cannot precede x. If b has already happened, the right
-- gap at y is complete. If not, the right arm survives to b.
theorem route {a b x y z g D big ry rz : Nat}
    (xs : x < a ∧ x < b) (ys : y < a) (zs : z < b)
    (order : x ≤ y) (separate : b ≠ y)
    (inward : x ≤ y → y < b → ry = big)
    (inside : b < y → y < a → ry = g)
    (outer : a ≤ b ∨ y < b → rz ≤ D) :
    (ry = big ∧ rz ≤ D) ∨ (ry = g ∧ z < y) := by
  by_cases h : y < b
  · exact .inl ⟨inward order h,outer (.inr h)⟩
  exact .inr ⟨inside (by omega) ys,by omega⟩

-- Structural uniqueness at a cut. In a tree two nodes are
-- disjoint or one is an ancestor, with rows decreasing down paths.
-- All nodes in the stopped tree covering one marker form a path.
-- A cut is its last node. An operand earlier than the cut cannot
-- be on that path even when another occurrence has the same value.
theorem uniqueCut {user child : Nat} (earlier : child < user)
    (before : List Nat)
    (decreasing : (before++[user]).Pairwise (fun a b => b < a))
    (overlap : child ∈ before++[user]) : False := by
  have cmp := (List.pairwise_append.mp decreasing).2.2
  rcases List.mem_append.mp overlap with a|b
  · have := cmp child a user (by simp)
    omega
  · simp at b
    omega

def credit (s h : Nat) (left : Bool) :=
  if left then h else 4*s-h

-- At a prefix p,h count open pairs of each kind, to is the number
-- of bad gaps so far. The two gap types alternate starting with a.
theorem height {p h a b badA badB s : Nat}
    (order : b ≤ a) (debt : p+h+(a-badA) = b-badB)
    (loss : badA+badB ≤ s) : p+h ≤ s ∧ p+s-h ≤ 2*s := by omega

-- R consumes one unit by increasing height. L decreases height
-- and forbids any R until a bad gap resets the direction.
inductive Scan (s : Nat) : Nat → Bool → Nat → Nat → Prop
  | stop {h side} : Scan s h side 0 0
  | right {h n b} : h+1 ≤ 2*s → Scan s (h+1) false n b →
      Scan s h false (n+1) b
  | left {h n b side} : h+1 ≤ 2*s → Scan s h true n b →
      Scan s (h+1) side (n+1) b
  | reset {h k n b side} : Scan s k false n b → Scan s h side (n+1) (b+1)

theorem consumption {s h n b : Nat} {side : Bool} (run : Scan s h side n b) :
    n ≤ credit s h side + b*(4*s+1) := by
  induction run with
  | stop => omega
  | right _ _ ih => simp only [credit,Bool.false_eq_true,ite_false] at *; omega
  | @left h n b side bound _ ih =>
    cases side <;> simp [credit] at ih ⊢ <;> omega
  | reset _ ih =>
    simp [credit] at ih
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem staircase {t s b m : Nat} (run : Scan s s false (2*t) b)
    (holes : b ≤ s) (slack : 2*m = 6*t+4+s) :
    2*t ≤ 4*s*s+5*s ∧ 6*t+4 ≤ 2*m := by
  have c := consumption run
  have le := Nat.mul_le_mul_right (4*s+1) holes
  simp only [credit, Bool.false_eq_true, ite_false] at c
  rw [Nat.mul_add s, Nat.mul_one, Nat.mul_comm s (4*s)] at le
  omega

theorem prices {t u f r v : Nat}
    (general : 2*u ≤ 7*t+9)
    (factor : 9*t+3 ≤ 2*f)
    (side : r ≤ 4*t+2)
    (slots : 2*t-1+3*t+2 ≤ v) (pos : 0 < t) :
    9*u ≤ 7*f+30 ∧ 5*r ≤ 4*v+6 ∧ 5*t+1 ≤ v := by omega

-- If the dominant endpoint of a different gap uses the defining
-- row of a single-marker base, the opposite arm exceeds this gap.
theorem overhang {g j arm other : Nat}
    (scale : 2*j < g ∨ 2*g < j)
    (base : arm+other = j)
    (large : g ≤ 2*arm ∧ arm ≤ g) : g < other := by omega

-- One resolved long gap per triple. A shared event needs two
-- slots at its base and one at a cut. A split event needs one.
theorem unrestricted {t m shared seams free : Nat}
    (events : seams+1+shared = 3*t)
    (bases : shared ≤ t)
    (room : 3*shared+(t-shared) ≤ 2*free)
    (total : seams+free+3 ≤ m) : 7*t+4 ≤ 2*m := by omega

theorem suffixExact {t m shared seams free : Nat}
    (events : seams+1+shared = 3*t)
    (cut : t+shared ≤ free)
    (total : seams+free+3 ≤ m) : 4*t+2 ≤ m := by omega

#print axioms overhang
#print axioms unrestricted
#print axioms suffixExact
#print axioms distinctSeams
#print axioms noCube
#print axioms route
#print axioms uniqueCut
#print axioms height
#print axioms consumption
#print axioms staircase
#print axioms prices
end Paths36
