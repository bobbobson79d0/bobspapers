import BinaryProjection
namespace Round20
open Round15 Round19

/-- Only binary terminal rules are permitted, even in unused parts. -/
def BinarySmall (text : Tokens) (s : Nat) :=
  ∃ (env : List Tokens) (_ : Program env) (root : Fin env.length),
    env[root] = text ∧ env.length ≤ s ∧ ∀ x ∈ env, none ∉ x

def expand : Option Bool → Tokens
  | none => [some false]
  | some b => [some true,some b]

def morph (x : Tokens) := x.flatMap expand

theorem morph_bits (x : Tokens) : none ∉ morph x := by
  induction x with
  | nil => simp [morph]
  | cons c t ih =>
    change none ∉ expand c ++ morph t
    cases c <;> simp [expand,ih]

theorem morph_power (x : Tokens) (k) : morph (copies x k) = copies (morph x) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [copies,morph,List.flatMap_append] at ih ⊢; rw [ih]

def converted (env : List Tokens) := env.map morph ++ [[some true],[some false]]

private theorem older (i : Fin env.length) :
    morph env[i] ∈ converted env := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))

/-- Each old definition costs one new definition. Seed the two binary
    terminals. The translated marker rule is a second zero terminal. -/
theorem translate (g : Program env) : HasRules (converted env) := by
  induction g with
  | nil => exact ⟨(Program.nil.atom (some false)).atom (some true)⟩
  | @atom env g c ih =>
    obtain ⟨h⟩ := ih
    cases c with
    | none => exact ⟨h.atom (some false)⟩
    | some b =>
      have t : [some true] ∈ converted env := by simp [converted]
      have v : [some b] ∈ converted env := by cases b <;> simp [converted]
      exact (Ext.join ⟨h⟩ t v).valid
  | join g i j ih =>
    rw [converted,List.map_cons,List.cons_append]
    have eq (x y) : morph (x++y) = morph x ++ morph y := List.flatMap_append
    rw [eq]
    exact (Ext.join ih (older i) (older j)).valid
  | power g i k ih =>
    obtain ⟨h⟩ := ih
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (older i)
    rw [converted,List.map_cons,List.cons_append,morph_power,← e]
    exact ⟨h.power ⟨j,hj⟩ k⟩

theorem small_morph (h : Small x s) : BinarySmall (morph x) (s+2) := by
  obtain ⟨env,g,i,rfl,cost⟩ := h
  obtain ⟨grammar⟩ := translate g
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (older i)
  refine ⟨_,grammar,⟨j,hj⟩,e,by simp [converted,cost],?_⟩
  intro x hx
  rcases List.mem_append.mp hx with first|last
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp first
    exact morph_bits y
  · simp at last; rcases last with rfl|rfl <;> simp

/-- Append a zero to the b-bit identifier before encoding its bits in pairs. -/
def longer (C : Code α) : Code α where
  width := C.width+1
  positive := by omega
  bits a i := if i < C.width then C.bits a i else false
  distinct := by
    intro a b same
    apply C.distinct
    intro j hj
    simpa [hj] using same j (by omega)

private theorem pairs_window (C : Code α) (a : α) (n) :
    (window ((longer C).bits a) 0 n).flatMap (fun b => expand (some b)) =
       (window ((pad C).bits a) 0 (2*n)).map some := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [Nat.mul_succ,window_add,window_add _ 0 (2*n),List.flatMap_append,List.map_append,ih]
    simp [window,List.ofFn_succ,pad,longer,expand,
      show (2*n+1)/2 = n by omega,
      show 2*n+1 < 2*C.width ↔ n < C.width by omega]

theorem morph_encode (C : Code α) (z : List α) :
    morph ((longer C).encode z) = encode C z := by
  have pair (a : α) :
      morph ((window ((longer C).bits a) 0 (longer C).width).map some) =
      flat ((window ((pad C).bits a) 0 (pad C).width).map some) := by
    rw [morph,List.flatMap_map,flat,List.map_map]
    have e : bit ∘ some = some := rfl
    rw [e, pairs_window]
    congr 2
  induction z with
  | nil => rfl
  | cons a t ih =>
    unfold encode Code.encode at ih ⊢
    have app (x y) : morph (x++y) = morph x ++ morph y := List.flatMap_append
    have out (x y) : flat (x++y) = flat x ++ flat y := List.map_append
    simp only [List.flatMap_cons,app,out,pair,ih]
    rfl

end Round20
