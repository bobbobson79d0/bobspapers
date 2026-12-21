import Size

open Round15
namespace Round20

/-- Print the old conceptual marker as a zero, yielding an entirely binary text. -/
def bit (a : Option Bool) : Option Bool := some (a.getD false)
def flat (x : Tokens) := x.map bit

/-- A 1 precedes each data bit. A final 10 closes the identifier. -/
def pad (C : Code α) : Code α where
  width := 2*C.width+2
  positive := by omega
  bits a i := if i%2 = 0 then true else if i < 2*C.width then C.bits a (i/2) else false
  distinct := by
    intro a b same
    apply C.distinct
    intro j hj
    have := same (2*j+1) (by omega)
    simpa [show (2*j+1)%2 ≠ 0 by omega,show 2*j+1 < 2*C.width by omega,
      show (2*j+1)/2 = j by omega] using this

variable {α : Type} (C : Code α) (w : Nat → α)

def ink (p : Nat) := bit (erase ((pad C).tag w p))

private theorem first_bit (p : Nat) (zero : p % (pad C).stride = 0) : ink C w p = some true := by
  unfold ink Code.tag
  rw [zero]; rfl

/-- At every position but the text start a marker can be recognized by
    the bit at the position and its predecessor. -/
theorem sync (p : Nat) :
    (ink C w p = some false ∧ ink C w (p+1) = some false) ↔
      (p+1) % (pad C).stride = (pad C).width := by
  let L := (pad C).stride
  let r := p % L
  have defL : L = 2*(2*C.width+2)+1 := rfl
  have rlt : r < L := Nat.mod_lt p (pad C).stride_pos
  have step : (p+1) % L = (r+1) % L := (Nat.mod_add_mod p L 1).symm
  by_cases wrap : r+1 = L
  · have zero : (p+1) % L = 0 := by rw [step,wrap,Nat.mod_self]
    rw [first_bit C w _ zero,zero]
    simp [(Nat.ne_of_lt (pad C).positive)]
  have next : (p+1)%L = r+1 := by rw [step,Nat.mod_eq_of_lt (by omega)]
  have here : p%(pad C).stride = r := rfl
  change (p+1)%(pad C).stride = r+1 at next
  unfold ink Code.tag
  rw [here,next]
  simp only [Code.cell,pad,erase,bit]
  split <;> split <;> simp_all only [Option.some.injEq, Option.getD_some,Option.getD_none] <;> grind

/-- Equal residue at any common offset gives equal starting phase. -/
theorem phase {s t i L : Nat} (e : (s+i)%L = (t+i)%L) (pos : 0 < L) :
    s%L = t%L := by
  have back (a : Nat) : ((a+i)%L + (L-i%L))%L = a%L := by
    rw [← Nat.add_mod_mod a i L, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt i pos))]
    simp
  rw [← back s,e,back]

variable {s t n m : Nat}

def Visible (s n : Nat) := ∃ i, i+1 < n ∧ (s+(i+1))%(pad C).stride = (pad C).width

def view (s n : Nat) := flat ((pad C).raw w s n)

theorem view_add : view C w s (m+n) = view C w s m ++ view C w (s+m) n := by
  simp [view,flat,Code.raw_add]

theorem same_bit (h : view C w s n = view C w t n) {i : Nat} (hi : i < n) :
    ink C w (s+i) = ink C w (t+i) := by
  have eq := congrArg (fun l : Tokens => l[i]?) h
  simpa [ink,view,flat,Code.raw,window,hi,List.getElem?_eq_getElem] using eq

theorem same_phase (h : view C w s n = view C w t n) (v : Visible C s n) :
    s%(pad C).stride = t%(pad C).stride := by
  obtain ⟨i,hi,mark⟩ := v
  have pair := (sync C w (s+i)).mpr (by rwa [Nat.add_assoc])
  rw [Nat.add_assoc, same_bit C w h (i:=i) (by omega), same_bit C w h hi,
    ← Nat.add_assoc] at pair
  have mark' := (sync C w (t+i)).mp pair
  rw [Nat.add_assoc] at mark'
  exact phase (mark.trans mark'.symm) (pad C).stride_pos

theorem restore (h : view C w s n = view C w t n)
    (e : s%(pad C).stride = t%(pad C).stride) :
    (pad C).raw w s n = (pad C).raw w t n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp at hi
  have q := same_bit C w h hi
  have same : (s+i)%(pad C).stride = (t+i)%(pad C).stride := by
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod]
  have iff : erase ((pad C).tag w (s+i)) = none ↔ erase ((pad C).tag w (t+i)) = none := by
    rw [Code.marker_iff,Code.marker_iff,same]
  simp only [Code.raw,List.getElem_map,window,List.getElem_ofFn]
  unfold ink at q
  generalize erase ((pad C).tag w (s+i)) = x at *
  generalize erase ((pad C).tag w (t+i)) = y at *
  cases x <;> cases y <;> simp_all [bit]

private theorem twice {x : Tokens} (many : 2 ≤ x.count none) :
    ∃ i j : Nat, i < j ∧ x[i]? = some none ∧ x[j]? = some none := by
  induction x with
  | nil => simp at many
  | cons a xs ih =>
    cases a with
    | none =>
      have pos : 0 < xs.count none := by simpa [List.count_cons] using many
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp pos)
      exact ⟨0,j+1,by omega,rfl,by simpa using hj⟩
    | some b =>
      obtain ⟨i,j,h,hi,hj⟩ := ih (by simpa [List.count_cons] using many)
      exact ⟨i+1,j+1,by omega,by simpa using hi,by simpa using hj⟩

theorem many (h : 2 ≤ ((pad C).project w s n).length) :
    Visible C s n ∧ (pad C).stride < n := by
  rw [Code.project_length] at h
  obtain ⟨i,j,hij,hi,hj⟩ := twice h
  have rawMark {a} (e : ((pad C).raw w s n)[a]? = some none) :
      a < n ∧ erase ((pad C).tag w (s+a)) = none := by
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp e
    simp at bound
    exact ⟨bound,by simpa [Code.raw,window] using eq⟩
  obtain ⟨_,mi⟩ := rawMark hi
  obtain ⟨lt,mj⟩ := rawMark hj
  have := (pad C).separated mi mj (by omega)
  refine ⟨⟨j-1,by omega,?_⟩,by omega⟩
  rw [show j-1+1=j by omega]
  exact (Code.marker_iff _).mp mj

theorem same_labels (h : view C w s n = view C w t n)
    (two : 2 ≤ ((pad C).project w s n).length) :
    (pad C).project w s n = (pad C).project w t n := by
  obtain ⟨v,long⟩ := many C w two
  have eq := restore C w h (same_phase C w h v)
  unfold Code.stride at long
  exact congrArg (List.filterMap label) ((pad C).long_tags eq (by omega))

end Round20
