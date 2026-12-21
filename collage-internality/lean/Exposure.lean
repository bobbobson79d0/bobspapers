import Std
/-!
Glue two systems with unresolved requests. A value of type A is a completed definition,
type H an old request. Type B contains the new definitions and all
remaining requests, including unchanged ones. The old requests are
identified with their patch results. Edges point from user to operand.
-/
namespace Round31.Exposure

inductive Walk {α : Type} (e : α → α → Prop) : α → α → Prop
  | here (a) : Walk e a a
  | more {a b c} : Walk e a b → e b c → Walk e a c

variable {A H B : Type}

theorem concat {e : A → A → Prop} {a b c : A}
    (p : Walk e a b) (q : Walk e b c) : Walk e a c := by
  induction q with
  | here => exact p
  | more _ step ih => exact .more ih step

variable (subst : H → B)

def image : A ⊕ H → A ⊕ B
  | .inl a => .inl a
  | .inr h => .inr (subst h)

-- For structural reachability use only join and power edges.
-- For acyclicity use all edges, including cuts.
inductive Plug (old : A → A ⊕ H → Prop) (patch : B → B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | keep {a v} : old a v → Plug old patch (.inl a) (image subst v)
  | fresh {b c} : patch b c → Plug old patch (.inr b) (.inr c)

def fromOld (old : A → A ⊕ H → Prop) : A ⊕ H → A ⊕ H → Prop
  | .inl a, v => old a v
  | .inr _, _ => False

variable (old : A → A ⊕ H → Prop) (patch : B → B → Prop)

theorem liftOld {a b} (w : Walk (fromOld old) a b) :
    Walk (Plug subst old patch) (image subst a) (image subst b) := by
  induction w with
  | here => exact .here _
  | @more j k _ e ih =>
    cases j with
    | inl a => exact .more ih (.keep e)
    | inr h => exact False.elim e

theorem liftNew {a b} (w : Walk patch a b) :
    Walk (Plug subst old patch) (.inr a) (.inr b) := by
  induction w with
  | here => exact .here _
  | more _ e ih => exact .more ih (.fresh e)

-- Many requests may return a single shared result. No injectivity is needed.
theorem internal (r : A ⊕ H)
    (previous : ∀ x, Walk (fromOld old) r x)
    (localPaths : ∀ b, ∃ h, Walk patch (subst h) b)
    (x : A ⊕ B) : Walk (Plug subst old patch) (image subst r) x := by
  cases x with
  | inl a => exact liftOld subst old patch (previous (.inl a))
  | inr b =>
    obtain ⟨h, p⟩ := localPaths b
    exact concat (liftOld subst old patch (previous (.inr h))) (liftNew subst old patch p)

def rank (top : Nat) (left : A → Nat) (right : B → Nat) : A ⊕ B → Nat
  | .inl a => top + left a
  | .inr b => right b

theorem acyclic (top : Nat) (left : A → Nat) (right : B → Nat)
    (before : ∀ a b, old a (.inl b) → left b < left a)
    (after : ∀ b c, patch b c → right c < right b)
    (bound : ∀ b, right b < top)
    {u v} (e : Plug subst old patch u v) :
    rank top left right v < rank top left right u := by
  cases e with
  | @keep a v ref =>
    cases v with
    | inl z => exact Nat.add_lt_add_left (before _ _ ref) _
    | inr h => exact Nat.lt_of_lt_of_le (bound (subst h)) (Nat.le_add_right _ _)
  | fresh ref => exact after _ _ ref

#print axioms liftOld
#print axioms liftNew
#print axioms internal
#print axioms acyclic
end Round31.Exposure
