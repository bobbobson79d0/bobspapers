import Recovery
import Size
open Round19
namespace Round23

abbrev Bits := Text Unit
def zeros (n : Nat) : Bits := List.replicate n (some ())
def block (Q i : Nat) : Bits := zeros i ++ none :: zeros (Q*i)
def encode {Q : Nat} (xs : List (Fin Q)) : Bits :=
  xs.flatMap (fun x => block Q x.val)

variable {Q : Nat} (read : Fin Q → Letter)

def pairOf (w : List Unit) : Pair :=
  if h : w.length / Q < Q then
    (read ⟨_,h⟩,read ⟨w.length%Q,Nat.mod_lt _ (Nat.zero_lt_of_lt h)⟩)
  else (.left 0,.left 0)

theorem read_gap (x y : Fin Q) :
    pairOf read (List.replicate (Q*x.val) () ++ List.replicate y.val ()) =
      (read x,read y) := by
  have pos : 0 < Q := Nat.zero_lt_of_lt x.isLt
  simp [pairOf,Nat.mul_add_div pos,Nat.div_eq_of_lt y.isLt,
    Nat.mod_eq_of_lt y.isLt,x.isLt]

theorem scan_zeros (n : Nat) (b : Buffer Unit) (w : Bits) :
    scan (pairOf read) b (zeros n ++ w) =
    scan (pairOf read) (b.map (· ++ List.replicate n ())) w := by
  induction n generalizing b with
  | zero => simp [zeros]
  | succ n ih =>
    rw [show zeros (n+1) = some () :: zeros n from List.replicate_succ,
      List.cons_append,scan,ih,List.replicate_succ]
    cases b <;> simp

theorem skip (b : Buffer Unit) (x : Fin Q) (xs : List (Fin Q)) :
    (scan (pairOf read) b (encode (x::xs))).1 =
      (b.map (· ++ List.replicate x.val ())).toList.map (pairOf read) ++
      adj ((x::xs).map read) := by
  induction xs generalizing b x with
  | nil => simp [encode,block,scan_zeros,scan,adj,show ∀ n b,
       (scan (pairOf read) b (zeros n)).1 = [] by
        intro n b; simpa [scan] using congrArg Prod.fst (scan_zeros read n b [])]
  | cons y ys ih =>
    change (scan (pairOf read) b (block Q x.val ++ encode (y::ys))).1 = _
    rw [block,List.append_assoc,List.cons_append,scan_zeros,scan,scan_zeros,ih]
    have h := read_gap read x y
    simp at h
    simp [h,adj]

theorem project_bits (xs : List (Fin Q)) :
    gaps (pairOf read) (encode xs) = adj (xs.map read) := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [gaps,skip]

/-- The DCC constraints on exponents and retained lengths. The root can
    be any earlier entry since unused definitions can be deleted. -/
inductive DCC : List Bits → Prop
  | nil : DCC []
  | lit {env} : DCC env → ∀ c, DCC ([c]::env)
  | cat {env x y} : DCC env → x ∈ env → y ∈ env → DCC ((x++y)::env)
  | pow {env x} : DCC env → x ∈ env → ∀ k, DCC (rep x (k+2)::env)
  | pre {env x y} : DCC env → x++y ∈ env → 2 ≤ x.length → DCC (x::env)
  | post {env x y} : DCC env → x++y ∈ env → 2 ≤ y.length → DCC (y::env)

theorem DCC.relax {env} (d : DCC env) : Program env := by
  induction d with
  | nil => exact .empty
  | lit _ _ ih => exact .add ih (.lit _)
  | cat _ l r ih => exact .add ih (.cat l r)
  | pow _ h _ ih => exact .add ih (.power _ h)
  | pre _ h _ ih => exact .add ih (.pre h)
  | post _ h _ ih => exact .add ih (.post h)

def Feasible (w : Bits) (J : Nat) :=
  ∃ env, DCC env ∧ w ∈ env ∧ env.length ≤ J

def target (G : Layout) (q : Nat) :=
  encode ((G.word 0 (G.p*G.p-1)).map (G.name q))

theorem binary_recover (G : Layout) {q J} (nonempty : G.items ≠ [])
    (diff : ∀ u v, Item.edge u v ∈ G.items → u ≠ v)
    (fits : G.Fits q) (sys : Feasible (target G q) J) :
    G.Recovered (G.p*G.p) J := by
  have pos := G.square_pos
  have endpt : 0+(G.p*G.p-1) < G.p*G.p := by omega
  obtain ⟨decoder,rename⟩ := G.decoder fits endpt
  obtain ⟨env,d,root,size⟩ := sys
  have h := recover G nonempty endpt diff d.relax root (pairOf decoder)
    (by rw [target,project_bits,rename])
  rw [show G.p*G.p-1+1 = G.p*G.p by omega] at h
  exact h.mono G size

#print axioms binary_recover
end Round23
