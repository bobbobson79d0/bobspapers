import Std
/-! Proof of the two simultaneous accounting bounds. Local constructors
describe the shape of the rewrites. They do not assume the amortized costs.
All counts include terminals. Aliases require no production. -/
namespace Round31.Cost

inductive Op where
  | atom | join | power | cut

structure Bag where
  whole : Nat
  edge : Nat
  inner : Nat

def add (x y : Bag) : Bag :=
  ⟨x.whole+y.whole, x.edge+y.edge, x.inner+y.inner⟩

def nil : Bag := ⟨0,0,0⟩
def root : Bag := ⟨1,0,0⟩
def wt (f : Nat) (x : Bag) := f*x.whole + 2*x.edge + 3*x.inner

def price (f : Nat) : Op → Nat
  | .atom => 1-f
  | .join => 2
  | .power => 2+f
  | .cut => 3-f

def one (x : Bag) := x.whole + x.edge + x.inner = 1

-- Arguments after the operation are incoming requests, new rules, outgoing requests.
inductive Local : Op → Bag → Nat → Bag → Prop
  | unused (o) : Local o nil 0 nil
  | atom : Local .atom root 1 nil
  | join : Local .join root 1 ⟨2,0,0⟩
  | power : Local .power root 1 root
  | cut (y) (only : one y) : Local .cut root 0 y
  -- Duplicate whole requests alias. Other duplicates and shorter endpoint
  -- requests refer to a retained result using at most one cut each.
  | extra {o x k y} (step : Local o x k y) (d : Bag) (c : Nat)
        (small : c ≤ d.edge+d.inner) : Local o (add x d) (k+c) y
  -- A single-copy or single-child interval just passes through.
  | forward {o x k y} (step : Local o x k y) (d e : Bag)
        (stable : ∀ f, f ≤ 1 → wt f e ≤ wt f d) : Local o (add x d) k (add y e)
  -- A cut can lose both endpoint alignments. One request out per input.
  | redirect (a b : Nat) (y : Bag) (edges : a ≤ 2)
        (total : y.whole+y.edge+y.inner = a+b) :
        Local .cut ⟨0,a,b⟩ 0 y
  -- a exposed endpoints among the crossings give a whole child each.
  -- Each side uses one longest request and at most q-1 cuts.
  | split (o : Op) (a b l r : Nat) (ok : o = .join ∨ o = .power)
        (edges : a ≤ 2) (pos : 0 < a+b) (left : l < a+b) (right : r < a+b) :
        Local o ⟨0,a,b⟩ (a+b+l+r) ⟨a,2-a,0⟩
  -- Count the core and its ends separately from the other requests.
  | aligned (a b c d : Nat) (another : a ≤ 1) (seed : c ≤ 3)
        (other : d ≤ 3*a+3*b) :
        Local .power ⟨0,1+a,b⟩ (c+d) root
  | interior (a b c d : Nat) (seed : c ≤ 5) (other : d ≤ 2*a+3*b) :
        Local .power ⟨0,a,1+b⟩ (c+d) root

theorem localBound {o x k y} (step : Local o x k y) (f : Nat) (hf : f ≤ 1) :
    k + wt f y ≤ wt f x + price f o := by
  induction step with
  | extra step d c small ih =>
    simp only [wt, add, Nat.mul_add] at ih ⊢
    omega
  | forward step d e stable ih =>
    have h := stable f hf
    simp only [wt, add, Nat.mul_add] at h ih ⊢
    omega
  | split o a b l r ok edges pos left right =>
    rcases ok with rfl | rfl <;> (rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;>
      simp [wt, price] <;> omega)
  | unused o => simp [nil, wt]
  | cut y only =>
    unfold one at only
    (rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;>
      simp [wt, root, price] <;> omega)
  | _ => (rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;>
      simp [wt, root, nil, price] <;> omega)

inductive Run : Bag → List Op → Nat → Prop
  | done : Run nil [] 0
  | row {o x y k ops n} (rest : Bag) (step : Local o x k y)
        (tail : Run (add y rest) ops n) : Run (add x rest) (o::ops) (k+n)

def budget (f : Nat) (ops : List Op) := (ops.map (price f)).sum

theorem total {x ops n} (run : Run x ops n) (f : Nat) (hf : f ≤ 1) :
    n ≤ wt f x + budget f ops := by
  induction run with
  | done => exact Nat.zero_le _
  | row rest step _ ih =>
    have h := localBound step f hf
    simp only [wt, add, Nat.mul_add, budget, List.map_cons, List.sum_cons] at h ih ⊢
    omega

def letters : List Op → Nat
  | [] => 0
  | .atom :: l => 1 + letters l
  | _ :: l => letters l

def cuts : List Op → Nat
  | [] => 0
  | .cut :: l => 1 + cuts l
  | _ :: l => cuts l

def powers : List Op → Nat
  | [] => 0
  | .power :: l => 1 + powers l
  | _ :: l => powers l

theorem accounts (l : List Op) :
    budget 0 l + letters l = 2*l.length + cuts l ∧
    budget 1 l + 2*letters l = 2*l.length + powers l ∧
    cuts l + powers l + letters l ≤ l.length := by
  induction l with
  | nil => simp [budget,letters,cuts,powers]
  | cons o l ih =>
    cases o <;> simp only [budget, List.map_cons, List.sum_cons, List.length_cons,
      letters, cuts, powers, price] at ih ⊢ <;> omega

theorem refined {l n} (h : Run root l n) :
    n + letters l ≤ 2*l.length + cuts l ∧
    n + 2*letters l ≤ 2*l.length + powers l + 1 := by
  have a := total h 0 (by decide)
  have b := total h 1 (by decide)
  simp [wt, root] at a b
  have := accounts l
  omega

theorem factor {l n} (h : Run root l n) (pos : 0 < letters l) :
    n+1 ≤ 2*l.length + min (cuts l) (powers l) ∧ 2*n+3 ≤ 5*l.length := by
  have := accounts l
  have := refined h
  omega

-- Sharp accounting trace. Each pair asks for one interior interval,
-- creates five definitions, then passes one full request to the base.
def chain : Nat → List Op
  | 0 => [.join,.atom,.atom]
  | t+1 => .cut :: .power :: chain t

theorem tower (t : Nat) :
    Run root (chain t) (5*t+3) ∧ (chain t).length = 2*t+3 := by
  induction t with
  | zero =>
    exact ⟨.row nil .join (.row root .atom (.row nil .atom .done)), rfl⟩
  | succ t ih =>
    refine ⟨?_, by simp [chain, ih.2]; omega⟩
    rw [show 5*(t+1)+3 = 0+(5+(5*t+3)) by omega]
    exact .row nil (.cut ⟨0,0,1⟩ rfl)
      (.row nil (.interior 0 0 5 0 (by decide) (by decide)) ih.1)

#print axioms tower
#print axioms localBound
#print axioms total
#print axioms accounts
#print axioms refined
#print axioms factor
end Round31.Cost
