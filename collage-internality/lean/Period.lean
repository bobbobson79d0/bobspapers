import Std
/-! All indices are zero based. A and n are lengths, L is a positive period.
A seed starts at phase s. The desired window starts at phase w. -/
namespace Round31.Period

def shift (L s w : Nat) := (w + L - s%L)%L
def stop (L A : Nat) := L * (A / L)

theorem align (L s w : Nat) (p : 0 < L) :
    (s + shift L s w)%L = w%L := by
  have b := Nat.mod_lt s p
  unfold shift
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  rw [show s%L + (w+L-s%L) = w+L by omega, Nat.add_mod_right]

theorem bounds {L A d n : Nat} (p : 0 < L) (base : L ≤ A)
    (start : d < L) (len : 0 < n)
    (room : n ≤ A ∨ (2*L ≤ A ∧ n ≤ A+L)) :
    d < min (stop L A) (d+n) ∧ min (stop L A) (d+n) ≤ A ∧
    d+n-stop L A ≤ A ∧ min (stop L A) (d+n) - d + (d+n-stop L A) = n := by
  have h : 1 ≤ A/L := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have lo : L ≤ stop L A := by simpa [stop] using Nat.mul_le_mul_left L h
  have hi : stop L A ≤ A := Nat.mul_div_le _ _
  rcases room with r | ⟨b, r⟩
  · omega
  · have h2 : 2 ≤ A/L := (Nat.le_div_iff_mul_le p).mpr b
    have low : 2*L ≤ stop L A := by
      simpa only [stop, Nat.mul_comm 2 L] using Nat.mul_le_mul_left L h2
    omega

-- Where character i is read after the two pieces are joined.
def index (L A d i : Nat) :=
  if d+i < stop L A then d+i else d+i-stop L A

theorem twoCuts {α : Type} (Y : Nat → α) (L A s w n : Nat)
    (p : 0 < L) (base : L ≤ A) (len : 0 < n)
    (room : n ≤ A ∨ (2*L ≤ A ∧ n ≤ A+L)) (i : Nat) (pos : i < n) :
    let j := index L A (shift L s w) i
    j < A ∧ Y ((s+j)%L) = Y ((w+i)%L) := by
  let d := shift L s w
  have start : d < L := Nat.mod_lt _ p
  obtain ⟨_,u,v,_⟩ := bounds p base start len room
  have eq : (s+(d+i))%L = (w+i)%L := by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, align L s w p, Nat.mod_add_mod]
  have hi : stop L A ≤ A := Nat.mul_div_le _ _
  change index L A d i < A ∧ Y ((s + index L A d i) % L) = _
  unfold index
  split
  · exact ⟨by omega, congrArg Y eq⟩
  · refine ⟨by omega, congrArg Y ?_⟩
    rw [← eq, show s+(d+i) = s+(d+i-stop L A)+stop L A by omega]
    exact (Nat.add_mul_mod_self_left _ _ _).symm

-- A short anchored request is at most one copy and one proper end.
-- A distant request fits in a single cut of the chosen longest seed.
theorem fallback {L A d n : Nat} (phase : d < L)
    (notPriority : ¬ (2*L ≤ n ∧ A ≤ n+L)) :
    n ≤ L ∨ (L < n ∧ 0 < n-L ∧ n-L < L) ∨ d+n ≤ A := by
  omega

theorem priority {L M A n : Nat} (big : 2*L ≤ A)
    (near : M ≤ A+L) (covered : n ≤ M) :
    n ≤ A ∨ (2*L ≤ A ∧ n ≤ A+L) := by omega

-- An interval without a complete copy is in one copy or straddles
-- a boundary with two proper nonempty pieces.
theorem noCore {L b n : Nat} (start : b < L)
    (none : n < (if b = 0 then 0 else L-b) + L) :
    b+n ≤ L ∨ (0 < b ∧ L < b+n ∧ b+n < 2*L ∧ 0 < L-b ∧ L-b < L ∧
                0 < b+n-L ∧ b+n-L < L ∧ (L-b)+(b+n-L) = n) := by
  split at none <;> omega

theorem decompose {L b n : Nat} (start : b < L)
    (full : (if b = 0 then 0 else L-b) + L ≤ n) :
    let l := if b = 0 then 0 else L-b
    let k := (n-l)/L
    let t := (n-l)%L
    0 < k ∧ l < L ∧ t < L ∧ l + L*k + t = n ∧
    (b+l)%L = 0 ∧ ((b+n)%L = 0 → t = 0) := by
  let l := if b = 0 then 0 else L-b
  have h : l+L ≤ n := full
  have p : 0 < L := by omega
  have a : l < L ∧ (b+l)%L = 0 := by
    unfold l
    split
    · simp_all
    · rw [show b+(L-b) = L by omega, Nat.mod_self]
      omega
  have k : 1 ≤ (n-l)/L := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have rem := Nat.mod_lt (n-l) p
  have eq := Nat.div_add_mod (n-l) L
  refine ⟨k, a.1, rem, ?_, a.2, ?_⟩
  · change l + L*((n-l)/L) + (n-l)%L = n
    omega
  · rw [show b+n = b+l+(n-l) by omega, ← Nat.mod_add_mod, a.2, Nat.zero_add]
    exact id

#print axioms align
#print axioms bounds
#print axioms twoCuts
#print axioms fallback
#print axioms priority
#print axioms noCore
#print axioms decompose
end Round31.Period
