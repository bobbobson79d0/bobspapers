import Sync

open Round15
namespace Round20

theorem copies_end (y : Tokens) (k) : copies y (k+1) = copies y k ++ y := by
  induction k with
  | zero => simp [copies]
  | succ k ih => calc
    copies y (k+2) = y ++ (copies y k ++ y) := congrArg (y ++ ·) ih
    _ = _ := (List.append_assoc _ _ _).symm

theorem copies_len (y : Tokens) (k) : (copies y k).length = k*y.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

variable {α : Type} (C : Code α) (w : Nat → α)
    {s m d n : Nat} {y : Tokens}

@[simp] theorem view_length : (view C w s n).length = n := by simp [view,flat]

/-- At least two anchors give an interior occurrence of 00. In a power
    of exponent at least three, one of the two overlapping windows
    contains that pair in full, even if a copy boundary splits it. -/
theorem period_phase (hd : m+m ≤ d)
    (periodic : view C w s d = view C w (s+m) d) (v : Visible C s (m+d)) :
    s%(pad C).stride = (s+m)%(pad C).stride := by
  obtain ⟨i,lt,mark⟩ := v
  by_cases earlier : i+1 < d
  · exact same_phase C w periodic ⟨i,earlier,mark⟩
  apply Eq.symm
  apply same_phase C w periodic.symm
  exact ⟨i-m,by omega,by rwa [show s+m+(i-m+1) = s+(i+1) by omega]⟩

private theorem lift_copies (base : Nat) (k : Nat)
    (start : view C w base y.length = y)
    (phase : base%(pad C).stride = (base+y.length)%(pad C).stride)
    (align : s%(pad C).stride = base%(pad C).stride)
    (rep : view C w s (copies y k).length = copies y k) :
    (pad C).raw w s (copies y k).length = copies ((pad C).raw w base y.length) k := by
  induction k generalizing s with
  | zero => simp [copies,Code.raw,window]
  | succ k ih =>
    rw [copies,List.length_append,view_add] at rep
    obtain ⟨first,tail⟩ := List.append_inj rep (by simp)
    have next : (s+y.length)%(pad C).stride = base%(pad C).stride := by
      rw [← Nat.mod_add_mod,align,Nat.mod_add_mod,← phase]
    rw [copies,List.length_append,Code.raw_add,restore C w (first.trans start.symm) align,
      ih next tail,copies]

/-- No power on the encoded source can contain a complete 00.
    The only possible anchor is its very first bit. -/
theorem power_invisible {k : Nat} (free : Code.CubeFree (window w 0 n))
    (endpt : s+(copies y (k+3)).length ≤ (pad C).stride*n)
    (rep : view C w s (copies y (k+3)).length = copies y (k+3)) :
    ¬ Visible C s (copies y (k+3)).length := by
  intro visible
  have marked : 0 < ((pad C).raw w s (copies y (k+3)).length).count none := by
    obtain ⟨i,lt,h⟩ := visible
    apply List.count_pos_iff.mpr
    apply List.mem_iff_getElem.mpr
    refine ⟨i+1,by simpa using lt,?_⟩
    simpa [Code.raw,window] using (Code.marker_iff (pad C) (w:=w)).mpr h
  have front := rep
  rw [copies,List.length_append,view_add] at front
  obtain ⟨start,tail⟩ := List.append_inj front (by simp)
  have last := rep
  rw [copies_end,List.length_append,view_add] at last
  obtain ⟨init,_⟩ := List.append_inj last (by simp)
  have long : y.length + y.length ≤ (copies y (k+2)).length := by
    rw [copies_len,Nat.add_mul]; omega
  rw [copies,List.length_append] at visible
  have ph := period_phase C w long (init.trans tail.symm) visible
  have raw := lift_copies C w s (k+3) start ph rfl rep
  let z := (pad C).raw w s y.length
  have len : (copies z (k+3)).length = (copies y (k+3)).length := by
    simp [z,copies_len]
  have occ : (pad C).Occ w n s (copies z (k+3)) := ⟨by rwa [len], by rw [len]; exact raw⟩
  have zero := (pad C).power_marker_free w n free occ
  rw [raw] at marked
  exact (by change 0 < (copies z (k+3)).count none at marked; omega)

theorem power_small {k : Nat} (free : Code.CubeFree (window w 0 n))
    (endpt : s+(copies y (k+3)).length ≤ (pad C).stride*n)
    (rep : view C w s (copies y (k+3)).length = copies y (k+3)) :
    ((pad C).project w s (copies y (k+3)).length).length ≤ 1 := by
  apply Nat.le_of_not_gt
  intro two
  exact power_invisible C w free endpt rep (many C w two).1

end Round20
