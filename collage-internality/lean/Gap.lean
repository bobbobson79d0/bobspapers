import Std

/-! Exact finite factor search, independent of the CNF. A word is encoded
    as 1 followed by its bits. The leading 1 is a length delimiter. -/
namespace Round28.Gap

def w : Nat := 0b10001000100
def width (x : Nat) := x.log2
def crop (x start len : Nat) :=
  2^len + x / 2^start % 2^len
def factors (x : Nat) : List Nat :=
  ((List.range (width x - 1)).flatMap fun k =>
    (List.range (width x - k - 1)).map fun i => crop x i (k+2)).eraseDups

def proper := (factors w).erase w

def joins (a b : Nat) := (a-1)*2^(width b) + b
def canMake (s : List Nat) (x : Nat) : Bool :=
  s.any fun a =>
    (s.any fun b => joins a b == x) ||
    ((factors a).contains x) ||
    -- Repeated binary blocks obey the geometric series identity.
    (width x % width a == 0 &&
      (x-2^(width x))*(2^(width a)-1) == (a-2^(width a))*(2^(width x)-1))

def search : Nat → List Nat → Bool
  | 0, s => canMake s w
  | k+1, s => canMake s w || proper.any fun y =>
       !s.contains y && canMake s y && search k (y::s)

inductive Steps : Nat → List Nat → Prop
  | stop {k s} (done : canMake s w = true) : Steps k s
  | more {k s y} (f : y ∈ proper) (fresh : s.contains y = false)
      (ok : canMake s y = true) (next : Steps k (y::s)) : Steps (k+1) s

theorem included {k s} (h : Steps k s) : search k s = true := by
  induction h with
  | @stop k s ok => cases k <;> simp [search,ok]
  | @more k s y f fresh ok _ ih =>
    rw [search, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨y,f,by simp only [fresh,ok,ih] <;> decide⟩)

set_option maxHeartbeats 0 in
theorem noFour : ¬ Steps 3 [2,3] := by
  have h : search 3 [2,3] = false := by decide +kernel
  intro t
  rw [included t] at h
  contradiction

theorem amplified (t : Nat) (pos : 1 ≤ t)
    {c internal : Nat} (small : c ≤ 7*t-1) (large : 8*t-1 ≤ internal) :
    c + t ≤ internal ∧ 8*c < 7*internal := by omega

#print axioms included
#print axioms noFour
#print axioms amplified
end Round28.Gap
