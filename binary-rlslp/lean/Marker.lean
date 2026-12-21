import Std

namespace Round15

/-- A finite window in a sequence. Only positions inside the stated text
    length will be used. -/
def window (f : Nat → α) (s n : Nat) : List α :=
  List.ofFn fun i : Fin n => f (s + i.val)

@[simp] theorem window_length : (window f s n).length = n := by simp [window]

theorem window_add (f : Nat → α) (s a b : Nat) :
    window f s (a+b) = window f s a ++ window f (s+a) b := by
  simp [window, List.ofFn_add, Nat.add_comm, Nat.add_left_comm]

theorem window_congr {f g : Nat → α} (h : ∀ i < n, f (s+i) = g (t+i)) :
    window f s n = window g t n := by
  unfold window
  congr 1
  funext i
  exact h i i.isLt

def erase : Sum Bool α → Option Bool
  | .inl b => some b
  | .inr _ => none

def label : Sum Bool α → Option α
  | .inl _ => none
  | .inr a => some a

structure Code (α : Type) where
  width : Nat
  positive : 0 < width
  bits : α → Nat → Bool
  distinct : ∀ {a a'}, (∀ i < width, bits a i = bits a' i) → a = a'

namespace Code
variable (C : Code α)

def stride := 2*C.width+1

theorem stride_pos : 0 < C.stride := by simp [stride]

/-- At offset width the annotation records the source letter. Erasing it
    leaves the unique marker of the ternary alphabet. -/
def cell (a : α) (r : Nat) : Sum Bool α :=
  if r < C.width then .inl (C.bits a r)
  else if r = C.width then .inr a
  else .inl (C.bits a (r-C.width-1))

def tag (w : Nat → α) (p : Nat) :=
  C.cell (w (p / C.stride)) (p % C.stride)

theorem tag_at (w : Nat → α) (i : Nat) {r : Nat} (hr : r < C.stride) :
    C.tag w (C.stride*i+r) = C.cell (w i) r := by
  simp [tag, Nat.mul_add_div C.stride_pos, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

def raw (w : Nat → α) (s n : Nat) := (window (C.tag w) s n).map erase

def project (w : Nat → α) (s n : Nat) := (window (C.tag w) s n).filterMap label

@[simp] theorem raw_length : (C.raw w s n).length = n := by simp [raw]

theorem raw_add : C.raw w s (a+b) = C.raw w s a ++ C.raw w (s+a) b := by
  simp [raw, window_add]

theorem project_add :
    C.project w s (a+b) = C.project w s a ++ C.project w (s+a) b := by
  simp [project, window_add]

private theorem label_count (l : List (Sum Bool α)) :
    (l.filterMap label).length = (l.map erase).count none := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons, label, erase, ih]

theorem project_length : (C.project w s n).length = (C.raw w s n).count none :=
  label_count _

theorem raw_point {w : Nat → α} (h : C.raw w s m = C.raw w t m) {i : Nat} (hi : i < m) :
    erase (C.tag w (s+i)) = erase (C.tag w (t+i)) := by
  have eq := congrArg (fun l : List (Option Bool) => l[i]?) h
  simpa [raw, window, hi, List.getElem?_eq_getElem] using eq

theorem marker_iff : erase (C.tag w p) = none ↔ p % C.stride = C.width := by
  unfold tag cell
  split <;> (try split) <;> simp_all [erase] <;> omega

theorem marker_decomp (h : erase (C.tag w p) = none) :
    C.stride*(p/C.stride)+C.width = p := by
  simpa [(C.marker_iff.mp h)] using Nat.div_add_mod p C.stride

theorem separated {p q : Nat} (hp : erase (C.tag w p) = none)
    (hq : erase (C.tag w q) = none) (hlt : p < q) : p+C.stride ≤ q := by
  have e := C.marker_decomp hp
  have f := C.marker_decomp hq
  have indices : p/C.stride < q/C.stride := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left C.stride h
    omega
  have := Nat.mul_le_mul_left C.stride indices
  rw [Nat.mul_succ] at this
  omega

/-- The suffix visible on the left and the prefix visible on the right
    together cover the identifier when the window has at least width+1 cells. -/
theorem long_tags {w : Nat → α} (h : C.raw w s m = C.raw w t m)
    (long : C.width < m) : window (C.tag w) s m = window (C.tag w) t m := by
  apply window_congr
  intro i hi
  have eq := C.raw_point h hi
  cases hs : C.tag w (s+i) with
  | inl bit =>
    cases ht : C.tag w (t+i) <;> simp_all [erase]
  | inr x =>
    cases ht : C.tag w (t+i) with
    | inl bit => simp [hs, ht, erase] at eq
    | inr y =>
      have mx : erase (C.tag w (s+i)) = none := by simp [hs, erase]
      have my : erase (C.tag w (t+i)) = none := by simp [ht, erase]
      let u := (s+i)/C.stride
      let v := (t+i)/C.stride
      have ex : C.stride*u+C.width = s+i := C.marker_decomp mx
      have ey : C.stride*v+C.width = t+i := C.marker_decomp my
      have xu : w u = x := by simpa [tag, C.marker_iff.mp mx, cell, u] using hs
      have yv : w v = y := by simpa [tag, C.marker_iff.mp my, cell, v] using ht
      suffices hh : w u = w v by simp [← xu, ← yv, hh]
      apply C.distinct
      intro j hj
      by_cases left : C.width ≤ i+j
      · let d := i+j-C.width
        have h1 : s+d = C.stride*u+j := by dsimp [d]; omega
        have h2 : t+d = C.stride*v+j := by dsimp [d]; omega
        have e := C.raw_point h (i := d) (by dsimp [d]; omega)
        rw [h1,h2,C.tag_at _ _ (by unfold stride; omega),
            C.tag_at _ _ (by unfold stride; omega)] at e
        simpa [cell, hj, erase] using e
      · let d := i+1+j
        have h1 : s+d = C.stride*u+(C.width+1+j) := by dsimp [d]; omega
        have h2 : t+d = C.stride*v+(C.width+1+j) := by dsimp [d]; omega
        have e := C.raw_point h (i := d) (by dsimp [d]; omega)
        rw [h1,h2,C.tag_at _ _ (by unfold stride; omega),
            C.tag_at _ _ (by unfold stride; omega)] at e
        have gt : C.width < C.width+1+j := by omega
        simpa [cell, Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt,
               show C.width+1+j-C.width-1 = j by omega, erase] using e

theorem block_tags (w : Nat → α) (j : Nat) :
    window (C.tag w) (C.stride*j) C.stride =
      let bits := (window (C.bits (w j)) 0 C.width).map Sum.inl
      bits ++ [Sum.inr (w j)] ++ bits := by
  let s := C.stride*j
  let b := C.width
  have splitLen : C.stride = (b+1)+b := by dsimp [stride,b]; omega
  have left : window (C.tag w) s b =
      (window (C.bits (w j)) 0 b).map Sum.inl := by
    simp only [window, List.map_ofFn]
    congr 1
    funext i
    rw [C.tag_at w j (by have := i.isLt; dsimp [stride,b] at *; omega)]
    simp [cell, i.isLt, b]
  have middle : window (C.tag w) (s+b) 1 = [Sum.inr (w j)] := by
    simp [window, List.ofFn_succ, s, C.tag_at w j (r := b) (by dsimp [b,stride]; omega),
      cell, b]
  have right : window (C.tag w) (s+(b+1)) b =
      (window (C.bits (w j)) 0 b).map Sum.inl := by
    simp only [window, List.map_ofFn]
    congr 1
    funext i
    rw [Nat.add_assoc, C.tag_at w j (by have := i.isLt; dsimp [stride,b] at *; omega)]
    have gt : C.width < b+1+i.val := by dsimp [b]; omega
    simp [cell, Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.ne_of_gt gt,
      show b+1+i.val-C.width-1 = i.val by dsimp [b]; omega]
  change window _ s C.stride = _
  rw [splitLen, window_add, window_add, left, middle, right]

theorem project_full (w : Nat → α) (n : Nat) :
    C.project w 0 (C.stride*n) = window w 0 n := by
  induction n with
  | zero => simp [project, window]
  | succ n ih =>
    rw [Nat.mul_succ, project_add, ih, window_add]
    simp only [Nat.zero_add]
    congr 1
    unfold project
    rw [C.block_tags]
    have unmarked (l : List Bool) :
        (l.map (Sum.inl : Bool → Sum Bool α)).filterMap label = [] := by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [List.filterMap_cons, label, ih]
    simp only [List.filterMap_append, unmarked, List.nil_append, List.append_nil]
    simp [label, window, List.ofFn_succ]

/-- The literal ternary list encoding used by the reduction. -/
def encode (word : List α) : List (Option Bool) :=
  word.flatMap fun a =>
    let u := (window (C.bits a) 0 C.width).map some
    u ++ [none] ++ u

theorem raw_full (w : Nat → α) (n : Nat) :
    C.raw w 0 (C.stride*n) = C.encode (window w 0 n) := by
  induction n with
  | zero => simp [raw, encode, window]
  | succ n ih =>
    rw [Nat.mul_succ, C.raw_add, ih, window_add]
    simp only [Nat.zero_add, encode, List.flatMap_append]
    congr 1
    unfold raw
    rw [C.block_tags]
    simp [window, List.ofFn_succ, erase, Function.comp_def]

/-- Variables denote token lists. An occurrence stores a start position,
    a spelling equality and an explicit end-of-text bound. -/
def Occ (w : Nat → α) (n s : Nat) (x : List (Option Bool)) : Prop :=
  s+x.length ≤ C.stride*n ∧ C.raw w s x.length = x

theorem occ_split (h : C.Occ w n s (x++y)) :
    C.Occ w n s x ∧ C.Occ w n (s+x.length) y := by
  obtain ⟨hb,he⟩ := h
  simp only [List.length_append] at hb he
  rw [C.raw_add] at he
  obtain ⟨hx,hy⟩ := List.append_inj he (by simp)
  exact ⟨⟨by omega,hx⟩,⟨by omega,hy⟩⟩

theorem occ_mark (h : C.Occ w n s x) (hi : x[i]? = some none) :
    erase (C.tag w (s+i)) = none := by
  obtain ⟨bound,e⟩ := h
  have ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← e] at hi
  simpa [raw, window, lt, List.getElem?_eq_getElem] using hi

private theorem two_marks (x : List (Option Bool)) (h : 2 ≤ x.count none) :
    ∃ i j : Nat, i < j ∧ x[i]? = some none ∧ x[j]? = some none := by
  induction x with
  | nil => simp at h
  | cons a xs ih =>
    cases a with
    | none =>
      have pos : 0 < xs.count none := by simpa [List.count_cons] using h
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp pos)
      exact ⟨0,j+1,by omega,rfl,by simpa using hj⟩
    | some bit =>
      have two : 2 ≤ xs.count none := by simpa using h
      obtain ⟨i,j,hij,hi,hj⟩ := ih two
      exact ⟨i+1,j+1,by omega,by simpa using hi,by simpa using hj⟩

theorem shared_projection (hs : C.Occ w n s x) (ht : C.Occ w n t x)
    (many : 2 ≤ x.count none) : C.project w s x.length = C.project w t x.length := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_marks x many
  have gap := C.separated (C.occ_mark hs hi) (C.occ_mark hs hj) (by omega)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
  unfold stride at gap
  exact congrArg (List.filterMap label) (C.long_tags (hs.2.trans ht.2.symm) (by omega))

def CubeFree (w : List α) : Prop :=
  ∀ pre z post, z ≠ [] → w ≠ pre ++ z ++ z ++ z ++ post

theorem marked_cube_impossible (cf : CubeFree (window w 0 n))
    (h : C.Occ w n s (y++(y++(y++rest)))) (marked : 0 < y.count none) : False := by
  obtain ⟨h1,r1⟩ := C.occ_split h
  obtain ⟨h2,r2⟩ := C.occ_split r1
  obtain ⟨h3,_⟩ := C.occ_split r2
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.count_pos_iff.mp marked)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
  have gap := C.separated (C.occ_mark h1 hi) (C.occ_mark h2 hi) (by omega)
  unfold stride at gap
  have long : C.width < y.length := by omega
  let z := C.project w s y.length
  have nz : z ≠ [] := by
    have hz := C.project_length (w := w) (s := s) (n := y.length)
    rw [h1.2] at hz
    intro e
    change C.project w s y.length = [] at e
    simp [e] at hz
    omega
  have same (u) (hu : C.Occ w n u y) : C.project w u y.length = z :=
    congrArg (List.filterMap label) (C.long_tags (hu.2.trans h1.2.symm) long)
  let stop := s+y.length+y.length+y.length
  have endBound : stop ≤ C.stride*n := h3.1
  have total : C.stride*n = stop+(C.stride*n-stop) := by omega
  apply cf (C.project w 0 s) z (C.project w stop (C.stride*n-stop)) nz
  rw [← C.project_full w n]
  apply Eq.trans (congrArg (C.project w 0) total)
  dsimp only [stop]
  rw [C.project_add, C.project_add, C.project_add, C.project_add]
  simp only [Nat.zero_add, same _ h3, same _ h2]
  rfl

end Code
end Round15
