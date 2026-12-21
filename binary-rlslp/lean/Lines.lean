import Cuts

namespace Round19

/-- A separator is named by its payload. The payload list is duplicate free. -/
inductive Item where
  | start (v : Nat)
  | finish (v : Nat)
  | edge (u v : Nat)
  deriving DecidableEq, Repr

inductive Sym where
  | bar
  | vertex (v : Nat)
  | sep (e : Item)
  deriving DecidableEq, Repr

def Item.raw : Item → List Sym
  | .start v => [.bar,.vertex v]
  | .finish v => [.vertex v,.bar]
  | .edge u v => [.bar,.vertex u,.bar,.vertex v,.bar]

def Active (items : List Item) (s : Sym) :=
  s = .bar ∨ ∃ e ∈ items, s ∈ e.raw ∨ s = .sep e

/-- Indexing named symbols by distinct field residues is an alphabet
    renaming. Only letters actually used need residues. -/
structure Layout where
  p : Nat
  large : 1 < p
  prime : ∀ d, d ∣ p → d = 1 ∨ d = p
  items : List Item
  unique : items.Nodup
  idx : Sym → Nat
  zero : idx .bar = 0
  small : ∀ s, Active items s → idx s < p
  distinct : ∀ s t, Active items s → Active items t → idx s = idx t → s = t

inductive Letter where
  | left (a : Nat)
  | right (d : Nat)
  | point (s : Sym) (y : Nat)
  deriving DecidableEq, Repr

def ok : Letter → Bool
  | .point .bar _ | .point (.vertex _) _ => true
  | _ => false

private theorem mod_cancel {p k u v : Nat} (hp : 0 < p)
    (h : (k + u) % p = (k + v) % p) : u % p = v % p := by
  have a := Nat.mod_lt k hp
  have lift (z : Nat) : (p-k%p + (k+z)) % p = z % p := by
    rw [← Nat.add_mod_mod _ (k+z) p, ← Nat.mod_add_mod k p z, Nat.add_mod_mod, ← Nat.add_assoc, Nat.sub_add_cancel (by omega)]
    simp
  simpa only [lift] using Nat.add_mod_eq_add_mod_left (p-k%p) h

private theorem mod_divides {p a b : Nat} (hp : 0 < p)
    (h : a % p = b % p) : p ∣ a-b := by
  by_cases le : a ≤ b
  · rw [Nat.sub_eq_zero_of_le le]; exact Nat.dvd_zero _
  apply Nat.dvd_of_mod_eq_zero
  have e := mod_cancel (k:=b) (u:=a-b) (v:=0) hp
    (by rw [Nat.add_sub_of_le (by omega),Nat.add_zero]; exact h)
  simpa using e

namespace Layout
variable (G : Layout) {i j : Nat} {s t : Sym}

theorem pos : 0 < G.p := Nat.lt_trans (by decide) G.large

def color (i x : Nat) := (i/G.p*x + i%G.p) % G.p
def pt (i : Nat) (s : Sym) := Letter.point s (G.color i (G.idx s))
def L (i : Nat) := Letter.left (i/G.p)
def R (i : Nat) := Letter.right (i%G.p)
def payload (i : Nat) (e : Item) := e.raw.map (G.pt i)

private theorem eq_index (a : i / G.p = j / G.p) (d : i % G.p = j % G.p) : i = j := by
  calc
    i = G.p * (i / G.p) + i % G.p := (Nat.div_add_mod _ _).symm
    _ = j := by rw [a,d,Nat.div_add_mod]

theorem between (hr : G.R i = G.R j) (hl : G.L (i+1) = G.L (j+1)) : i = j := by
  have hd : i % G.p = j % G.p := Letter.right.inj hr
  have hm : (i+1)%G.p = (j+1)%G.p := by
    rw [← Nat.mod_add_mod i G.p 1,hd,Nat.mod_add_mod]
  exact Nat.succ.inj (G.eq_index (Letter.left.inj hl) hm)

theorem at_left (ha : G.L i = G.L j) (h : G.pt i s = G.pt j t) : i = j := by
  obtain ⟨rfl,hc⟩ := Letter.point.inj h
  have hs := Letter.left.inj ha
  unfold color at hc
  rw [hs] at hc
  apply G.eq_index hs
  simpa only [Nat.mod_mod] using mod_cancel G.pos hc

private theorem slope {x y : Nat} (hx : x < y) (hy : y < G.p)
    (hi : i < G.p*G.p) (hj : j < G.p*G.p)
    (e : G.color i x = G.color j x) (f : G.color i y = G.color j y) : i/G.p = j/G.p := by
  have cop : Nat.Coprime G.p (y-x) := by
    rcases G.prime _ (Nat.gcd_dvd_left G.p (y-x)) with one | big
    · exact one
    have d := Nat.gcd_dvd_right G.p (y-x)
    rw [big] at d
    have := Nat.le_of_dvd (by omega) d
    omega
  have inc (k : Nat) : (G.color k x + k/G.p*(y-x)) % G.p = G.color k y := by
    unfold color
    rw [Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hx)]
  have mult : i/G.p*(y-x)%G.p = j/G.p*(y-x)%G.p :=
    mod_cancel (k:=G.color i x) G.pos (by rw [inc,e,inc,f])
  have le (a b : Nat) (small : a < G.p)
      (hm : a*(y-x)%G.p = b*(y-x)%G.p) : a ≤ b := by
    have dvd := mod_divides G.pos hm
    rw [← Nat.sub_mul] at dvd
    have d := cop.dvd_of_dvd_mul_right dvd
    by_cases h : a ≤ b
    · exact h
    have := Nat.le_of_dvd (by omega) d
    omega
  exact Nat.le_antisymm (le _ _ (Nat.div_lt_of_lt_mul hi) mult)
    (le _ _ (Nat.div_lt_of_lt_mul hj) mult.symm)

/-- Two adjacent, distinct point labels determine the entire copy. -/
theorem two_points {s' t' : Sym} (hi : i < G.p*G.p) (hj : j < G.p*G.p)
    (hs : Active G.items s) (ht : Active G.items t) (diff : s ≠ t)
    (h : G.pt i s = G.pt j s') (k : G.pt i t = G.pt j t') : i = j := by
  obtain ⟨rfl,he⟩ := Letter.point.inj h
  obtain ⟨rfl,ke⟩ := Letter.point.inj k
  apply G.at_left _ h
  unfold L
  congr 1
  rcases Nat.lt_trichotomy (G.idx s) (G.idx t) with a|a|a
  · exact G.slope a (G.small _ ht) hi hj he ke
  · exact (diff (G.distinct _ _ hs ht a)).elim
  · exact G.slope a (G.small _ hs) hi hj ke he

theorem at_right {e f : Item} (hi : i < G.p*G.p) (hj : j < G.p*G.p)
    (he : e ∈ G.items) (h : G.pt i (.sep e) = G.pt j (.sep f)) (d : G.R i = G.R j) : i = j := by
  have hd := Letter.right.inj d
  have same : G.pt i .bar = G.pt j .bar := by simp [pt,color,G.zero,hd]
  exact G.two_points hi hj (Or.inl rfl) (Or.inr ⟨e,he,Or.inr rfl⟩) (by simp) same h

end Layout
end Round19
