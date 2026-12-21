import Bounded
namespace Round23

theorem literal (w : Bits) (ne : w ≠ []) : Feasible w (2*w.length-1) := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    by_cases empty : t = []
    · subst t; exact ⟨_,.lit .nil a,List.mem_cons_self,by simp⟩
    obtain ⟨env,d,m,le⟩ := ih empty
    have := List.length_pos_iff.mpr empty
    exact ⟨_,.cat (.lit d a) List.mem_cons_self (List.mem_cons_of_mem _ m),
      List.mem_cons_self,by simp; omega⟩

theorem witness (w : Bits) (ne : w ≠ []) (K : Nat) :
    let s := min K (2*w.length-1)
    let B := w.length+2*s+3
    Feasible w K ↔ ∃ out, Bounded B out ∧ w ∈ out ∧ out.length ≤ s ∧
        ∀ x ∈ out, x.length ≤ B^s := by
  constructor
  · intro h
    apply certificate
    cases Nat.le_total K (2*w.length-1) with
    | inl le => rwa [Nat.min_eq_left le]
    | inr le => rw [Nat.min_eq_right le]; exact literal w ne
  · rintro ⟨out,b,h,le,_⟩
    exact ⟨out,b.valid,h,Nat.le_trans le (Nat.min_le_left _ _)⟩

#print axioms witness
end Round23
