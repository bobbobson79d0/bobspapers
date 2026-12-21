import Std

/-! Only arithmetic after assigning the root obligations. K is the
    size of each matching in the obstruction, R the assembly overhead
    per affine copy in a reduction. No assumption of existence of a
    solver or cover is made by the arithmetic itself. -/
namespace Margin39

theorem counter {k t c r j : Nat} (odd : t % 2 = 1) (many : 3 ≤ t) (enough : 3 ≤ k)
    (price : j + 1 + k*(t/2) = c + t*(r+k)) :
    j+1 ≤ c + t*(r+(k-1)) := by
  have st := Nat.mul_le_mul_right (t/2) enough
  rw [Nat.mul_add] at price ⊢
  rw [Nat.mul_sub,Nat.mul_one]
  have lt := Nat.mul_le_mul_left t (show 1 ≤ k by omega)
  rw [Nat.mul_one] at lt
  omega

theorem noLoss {j c t r k l : Nat}
    (cheap : j+1 ≤ c+t*(r+(k-1))) (pos : 1 ≤ k)
    (cover : t*(r+k) ≤ j+1+l) : t ≤ l+c := by
  have h := Nat.mul_le_mul_left t pos
  rw [Nat.mul_one] at h
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_one] at cheap
  rw [Nat.mul_add] at cover
  omega

theorem base (n m : Nat) :
    2*(4*n+3*m)+2+(2*n+m) = 10*n+7*m+2 := by omega

theorem recover {t c A k x : Nat} (margin : c < t)
    (lower : t*(A+k) ≤ x+1) (upper : x+1 ≤ t*(A+k)+c) :
    (x+1)/t = A+k := by
  have p : 0 < t := by omega
  apply Nat.le_antisymm
  · have u : (x+1)/t < A+k+1 := by
      rw [Nat.div_lt_iff_lt_mul p,Nat.add_mul,Nat.one_mul,Nat.mul_comm (A+k)]
      omega
    omega
  · rw [Nat.le_div_iff_mul_le p,Nat.mul_comm]
    exact lower

-- Integral excess argument of round 20 with the repeated payload count.
theorem transfer {n m t c τ v h j : Nat}
    (active : 1 ≤ τ) (vertices : n ≤ 4*τ) (edges : m ≤ 3*τ)
    (margin : 2*c ≤ t) (opt : h+1 ≤ t*(10*n+7*m+2+τ)+c)
    (bound : t*(10*n+7*m+2+v) ≤ j+1) :
    h*(v-τ) ≤ 129*τ*(j-h) := by
  have gain : t*(v-τ) ≤ 2*(j-h) := by
    by_cases small : v ≤ τ
    · simp [Nat.sub_eq_zero_of_le small]
    have large := Nat.mul_le_mul_left t (show 1 ≤ v-τ by omega)
    rw [Nat.mul_one,Nat.mul_sub] at large
    rw [Nat.mul_sub]
    rw [Nat.mul_add] at opt bound
    omega
  have upper := Nat.mul_le_mul_left t (show 10*n+7*m+2+τ ≤ 64*τ by omega)
  rw [Nat.mul_left_comm t 64 τ] at upper
  have more := Nat.mul_le_mul_left t active
  rw [Nat.mul_one] at more
  have size : 2*h ≤ t*(129*τ) := by rw [Nat.mul_left_comm]; omega
  have lhs := Nat.mul_le_mul_right (v-τ) size
  have rhs := Nat.mul_le_mul_left (129*τ) gain
  rw [← Nat.mul_assoc,Nat.mul_comm (129*τ) t,Nat.mul_left_comm (129*τ) 2] at rhs
  rw [Nat.mul_assoc 2] at lhs
  omega

#print axioms counter
#print axioms noLoss
#print axioms base
#print axioms recover
#print axioms transfer
end Margin39
