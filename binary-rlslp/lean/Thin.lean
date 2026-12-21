import Binary
namespace Round23

-- Delete positions only when the predicate does not protect them.
inductive Thin : (Nat → Prop) → Bits → Bits → Prop
  | nil : Thin p [] []
  | keep {p x y a} : Thin (fun i => p (i+1)) x y → Thin p (a::x) (a::y)
  | drop {p x y a} : ¬ p 0 → Thin (fun i => p (i+1)) x y → Thin p (a::x) y

variable {p q : Nat → Prop} {x y u v : Bits}
theorem Thin.weaken (h : Thin p x u) (sub : ∀ i, i < x.length → q i → p i) :
    Thin q x u := by
  induction h generalizing q with
  | nil => exact .nil
  | keep _ ih => exact .keep (ih (fun i hi => sub (i+1) (by simp [hi])))
  | drop no _ ih =>
    exact .drop (fun m => no (sub 0 (by simp) m)) (ih (fun i hi => sub (i+1) (by simp [hi])))

theorem Thin.kill (no : ∀ i, i < x.length → ¬p i) : Thin p x [] := by
  induction x generalizing p with
  | nil => exact .nil
  | cons a t ih => exact .drop (no 0 (by simp)) (ih (fun i hi => no (i+1) (by simp [hi])))

theorem Thin.full (h : Thin p x u) (all : ∀ i, i < x.length → p i) : u = x := by
  induction h with
  | nil => rfl
  | keep _ ih => rw [ih (fun i hi => all (i+1) (by simp [hi]))]
  | drop no _ _ => exact (no (all 0 (by simp))).elim

theorem Thin.two (h : Thin p x u) (len : 2 ≤ x.length) (a : p 0) (b : p 1) :
    2 ≤ u.length := by
  cases h with
  | nil => contradiction
  | drop no _ => contradiction
  | keep next =>
    cases next with
    | nil => contradiction
    | keep => simp
    | drop no _ => exact (no b).elim

theorem Thin.cat (l : Thin p x u) (r : Thin (fun i => p (x.length+i)) y v) :
    Thin p (x++y) (u++v) := by
  induction l with
  | nil => simpa using r
  | keep _ ih => exact .keep (ih (by simpa [Nat.succ_add] using r))
  | drop no _ ih => exact .drop no (ih (by simpa [Nat.succ_add] using r))

theorem Thin.split (h : Thin p (x++y) u) :
    ∃ a b, u = a++b ∧ Thin p x a ∧ Thin (fun i => p (x.length+i)) y b := by
  induction x generalizing p u with
  | nil => exact ⟨[],u,rfl,.nil,by simpa using h⟩
  | cons c t ih =>
    rw [List.cons_append] at h
    cases h with
    | keep next =>
      obtain ⟨a,b,rfl,l,r⟩ := ih next
      exact ⟨c::a,b,rfl,.keep l,by simpa [Nat.succ_add] using r⟩
    | drop no next =>
      obtain ⟨a,b,rfl,l,r⟩ := ih next
      exact ⟨a,b,rfl,.drop no l,by simpa [Nat.succ_add] using r⟩

theorem rep_len (x : Bits) (k) : (rep x k).length = (k+1)*x.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,List.length_append,ih,Nat.succ_mul (k+1)]

-- A kept copy uses the same thinning of the child in every position.
theorem Thin.all_copies (child : Thin q x u) (k : Nat)
    (localize : ∀ i, i < (rep x k).length → p i → q (i%x.length)) :
    Thin p (rep x k) (rep u k) := by
  induction k with
  | zero => exact child.weaken (fun i hi h => by simpa [Nat.mod_eq_of_lt hi] using localize i hi h)
  | succ k ih =>
    rw [rep,rep]
    rw [rep,List.length_append] at localize
    refine .cat (ih (fun i hi => localize i (by omega))) (child.weaken ?_)
    intro i hi hp
    have := localize _ (Nat.add_lt_add_left hi _) hp
    rwa [rep_len,Nat.mul_comm (k+1),Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at this

theorem Thin.power (child : Thin q x u) (pos : 0 < x.length) (k : Nat)
    (localize : ∀ i, i < (rep x (k+2)).length → p i → q (i%x.length))
    (ids : List Nat) (marked : ∀ i, i < (rep x (k+2)).length → p i → i/x.length ∈ ids) :
    ∃ j, j ≤ ids.length ∧ Thin p (rep x (k+2)) (rep u (j+2)) := by
  induction k generalizing ids with
  | zero => exact ⟨0,by omega,child.all_copies 2 localize⟩
  | succ k ih =>
    rw [show k+1+2 = k+2+1 by omega,rep,List.length_append] at localize marked
    have atCopy (i : Nat) (hi : i < x.length) :
        ((rep x (k+2)).length+i)/x.length = k+3 := by
      rw [rep_len,Nat.mul_comm (k+2+1),Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero]
    by_cases keep : k+3 ∈ ids
    · obtain ⟨j,b,h⟩ := ih (fun i hi => localize i (by omega)) (ids.erase (k+3))
        (fun i hi hp => by
          have lt : i/x.length < k+3 := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [rep_len] at hi)
          exact (List.mem_erase_of_ne (Nat.ne_of_lt lt)).mpr (marked i (by omega) hp))
      rw [List.length_erase_of_mem keep] at b
      have := List.length_pos_of_mem keep
      refine ⟨j+1,by omega,?_⟩
      rw [rep,rep]
      refine .cat h (child.weaken ?_)
      intro i hi hp
      have := localize _ (Nat.add_lt_add_left hi _) hp
      rwa [rep_len,Nat.mul_comm (k+2+1),Nat.mul_add_mod,Nat.mod_eq_of_lt hi] at this
    · obtain ⟨j,b,h⟩ := ih (fun i hi => localize i (by omega)) ids (fun i hi => marked i (by omega))
      refine ⟨j,b,?_⟩
      rw [rep,← List.append_nil (rep u (j+2))]
      exact h.cat (.kill (fun i hi hp => keep (atCopy i hi ▸ marked _ (Nat.add_lt_add_left hi _) hp)))

#print axioms Thin.power
end Round23
