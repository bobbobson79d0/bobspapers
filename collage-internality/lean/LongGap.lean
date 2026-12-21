import Gap

namespace Round28.LongGap

open Round28.Gap (width crop factors joins canMake)

-- 00 1 0000000 1 0000000 1 000, with an extra leading delimiter bit.
def target := 0b10010000000100000001000
def choices := (factors target).erase target

def power (a x : Nat) : Bool :=
  width a < width x && width x % width a == 0 &&
  (x-2^(width x))*(2^(width a)-1) == (a-2^(width a))*(2^(width x)-1)

-- Necessary condition for structural reachability. Each value except the
-- root must have a possible use by a join or repetition in the set.
def supported (s : List Nat) : Bool :=
  let t := target :: s
  s.all fun a =>
    t.any (power a) || s.any fun b => t.contains (joins a b) || t.contains (joins b a)

-- One last nonroot definition may remain. At least one operand of the
-- final join is already available. A square would require a separate case.
-- Only structural internality needs the additional parent test.
def finish (accept : List Nat → Bool) (s : List Nat) : Bool :=
  s.any fun a =>
    let k := width target - width a
    let l := crop target k (width a)
    let r := crop target 0 (width a)
    (a == l && canMake s (crop target 0 k) && accept (crop target 0 k :: s)) ||
    (a == r && canMake s (crop target (width a) k) &&
      accept (crop target (width a) k :: s))

def search (accept : List Nat → Bool) : Nat → List Nat → Bool
  | 0, s => finish accept s
  | k+1, s => finish accept s || choices.any fun y =>
      !s.contains y && canMake s y && search accept k (y::s)

inductive Steps (accept : List Nat → Bool) : Nat → List Nat → Prop
  | stop {k s} (done : finish accept s = true) : Steps accept k s
  | more {k s y} (f : y ∈ choices) (fresh : s.contains y = false)
      (ok : canMake s y = true) (next : Steps accept k (y::s)) : Steps accept (k+1) s

theorem included {accept k s} (h : Steps accept k s) : search accept k s = true := by
  induction h with
  | @stop k s ok => cases k <;> simp [search,ok]
  | @more k s y f fresh ok _ ih =>
    rw [search, Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨y,f,by simp only [fresh,ok,ih] <;> decide⟩)

set_option maxHeartbeats 0

-- Factor condition alone: after the two terminals, allow three choices,
-- one more operand and the root join. No uncut parent is required.
theorem noFive : ¬ Steps (fun _ => true) 3 [2,3] := by
  have h : search (fun _ => true) 3 [2,3] = false := by decide +kernel
  intro t
  exact Bool.false_ne_true (h.symm.trans (included t))

-- Only eight first definitions are possible. Separate kernel reductions
-- bound the memory needed for the larger search with structural parents.

def firsts := choices.filter (fun y => ![2,3].contains y && canMake [2,3] y)
theorem firstsList : firsts.Perm [4,8,16,32,64,128,5,6] := by decide +kernel

private theorem branch4 : search supported 3 [4,2,3] = false := by decide +kernel
private theorem branch8 : search supported 3 [8,2,3] = false := by decide +kernel
private theorem branch16 : search supported 3 [16,2,3] = false := by decide +kernel
private theorem branch32 : search supported 3 [32,2,3] = false := by decide +kernel
private theorem branch64 : search supported 3 [64,2,3] = false := by decide +kernel
private theorem branch128 : search supported 3 [128,2,3] = false := by decide +kernel
private theorem branch5 : search supported 3 [5,2,3] = false := by decide +kernel
private theorem branch6 : search supported 3 [6,2,3] = false := by decide +kernel

theorem noSix : ¬ Steps supported 4 [2,3] := by
  intro t
  cases t with
  | stop done =>
    have : finish supported [2,3] = false := by decide +kernel
    simp [this] at done
  | @more _ _ y f fresh ok next =>
    have mem : y ∈ firsts := List.mem_filter.mpr ⟨f, by rw [fresh,ok] <;> decide⟩
    have find := included next
    have val := firstsList.mem_iff.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at val
    rcases val with e|e|e|e|e|e|e|e <;> subst y
    · exact Bool.false_ne_true (branch4.symm.trans find)
    · exact Bool.false_ne_true (branch8.symm.trans find)
    · exact Bool.false_ne_true (branch16.symm.trans find)
    · exact Bool.false_ne_true (branch32.symm.trans find)
    · exact Bool.false_ne_true (branch64.symm.trans find)
    · exact Bool.false_ne_true (branch128.symm.trans find)
    · exact Bool.false_ne_true (branch5.symm.trans find)
    · exact Bool.false_ne_true (branch6.symm.trans find)

theorem ratio (t : Nat) (pos : 1 ≤ t)
    {c internal : Nat} (small : c ≤ 7*t-1) (large : 10*t-1 ≤ internal) :
    c + 3*t ≤ internal ∧ 10*c < 7*internal := by omega

#print axioms included
#print axioms noFive
#print axioms noSix
#print axioms ratio
end Round28.LongGap
