import Std

/-! An interval cut can issue two paid tags. The first hit on a
    four-label payload may be accompanied by a single free tag.
    The second coordinate identifies an adjacent boundary. -/
namespace Ledger39
abbrev Word := List Nat
abbrev Tag := Word × Nat

structure Bank where
  boundaries : List Nat := []
  hits : List Nat := []
  direct : List Word := []
  paid : List Tag := []
  extra : List Tag := []

def Hit (b : Bank) (r : Word) : Prop := ∃ x ∈ r, x ∈ b.hits

def TagOK (b : Bank) : Prop :=
  ∀ r x, (r,x) ∈ b.extra → r.length = 4 ∧ Hit b r ∧
    ∀ y, (r,y) ∈ b.extra → y = x

def cost (b : Bank) :=
  2 * (b.boundaries.length + b.hits.length + b.direct.length) + b.paid.length

def Valid (b : Bank) (j : Nat) := TagOK b ∧ cost b ≤ 2*j

inductive Step (b : Bank) : Bank → Prop
  | keep : Step b b
  | boundary (x : Nat) : Step b { b with boundaries := x :: b.boundaries }
  | hit (x : Nat) : Step b { b with hits := x :: b.hits }
  | whole (r : Word) : Step b { b with direct := r :: b.direct }
  | tags (l : List Tag) (cap : l.length ≤ 2) : Step b { b with paid := l ++ b.paid }
  | both (r : Word) (x c : Nat) (size : r.length = 4) (atSite : c ∈ r)
      (fresh : ¬Hit b r) : Step b { b with hits := c :: b.hits, extra := (r,x) :: b.extra }

theorem init : Valid {} 0 := by simp [Valid,TagOK,cost]

theorem more {b d : Bank} (s : Step b d) : b.hits ⊆ d.hits := by
  cases s <;> simp

theorem grow {b d : Bank} {r : Word} (s : Step b d) (h : Hit b r) : Hit d r := by
  obtain ⟨x,hx,m⟩ := h
  exact ⟨x,hx,more s m⟩

theorem validStep {b d : Bank} {j : Nat} (h : Valid b j) (s : Step b d) :
    Valid d (j+1) := by
  obtain ⟨ok,cap⟩ := h
  constructor
  · intro r x hx
    refine ⟨?_,?_,?_⟩
    · cases s <;> try exact (ok r x hx).1
      simp only [List.mem_cons, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl,_⟩|hx
      · assumption
      exact (ok r x hx).1
    · by_cases old : (r,x) ∈ b.extra
      · exact grow s (ok r x old).2.1
      cases s <;> try simp only [List.mem_cons, Prod.mk.injEq] at hx
      all_goals try contradiction
      rename_i a t c size atSite fresh
      obtain ⟨rfl,rfl⟩ := hx.resolve_right old
      exact ⟨c,atSite,List.mem_cons_self⟩
    · intro y hy
      cases s <;> try simp only [List.mem_cons, Prod.mk.injEq] at hx hy
      all_goals try exact (ok _ _ hx).2.2 _ hy
      rename_i a t c size atSite fresh
      rcases hx with ⟨rfl,rfl⟩|hx
      · rcases hy with ⟨_,e⟩|hy
        · exact e
        exact False.elim (fresh (ok _ _ hy).2.1)
      rcases hy with ⟨rfl,_⟩|hy
      · exact False.elim (fresh (ok _ _ hx).2.1)
      · exact (ok _ _ hx).2.2 _ hy
  · cases s <;> simp only [cost,List.length_cons,List.length_append] at * <;> omega

def tagged (b : Bank) (r : Word) (x : Nat) :=
  (r,x) ∈ b.paid ∨ (r,x) ∈ b.extra

def supplied (b : Bank) (r : Word) :=
  r ∈ b.direct ∨ ∃ x y, x ≠ y ∧ (r,x) ∈ b.paid ∧ (r,y) ∈ b.paid

def observed (b : Bank) (r : Word) :=
  r ∈ b.direct ∨ ∃ x y, x ≠ y ∧ tagged b r x ∧ tagged b r y ∧
    (r.length = 4 → ∃ z, z ≠ x ∧ z ≠ y ∧ tagged b r z)

theorem reserve {b : Bank} {r : Word} (ok : TagOK b) (h : observed b r) :
    supplied b r := by
  rcases h with h | ⟨x,y,ne,tx,ty,third⟩
  · exact Or.inl h
  right
  rcases tx with px|ex
  · rcases ty with py|ey
    · exact ⟨x,y,ne,px,py⟩
    obtain ⟨z,nx,ny,pz|ez⟩ := third (ok _ _ ey).1
    · exact ⟨z,x,nx,pz,px⟩
    exact False.elim (ny ((ok _ _ ey).2.2 z ez))
  obtain ⟨z,nx,ny,pz|ez⟩ := third (ok _ _ ex).1
  · exact ⟨z,y,ny,pz,ty.resolve_right (fun ey => ne ((ok _ _ ex).2.2 y ey).symm)⟩
  exact False.elim (nx ((ok _ _ ex).2.2 z ez))

-- Give a direct entry two slots with distinct negative-side flags.
-- Paid tags have positive-side flags. Match independently of row order.
def slots (b : Bank) : List (Word × Bool × Nat) :=
  b.direct.map (fun r => (r,false,0)) ++
  b.direct.map (fun r => (r,false,1)) ++ b.paid.map (fun t => (t.1,true,t.2))

theorem allocate {b : Bank} (rs : List Word) (nd : rs.Nodup)
    (all : ∀ r ∈ rs, supplied b r) :
    ∃ l : List (Word × Bool × Nat), l.Nodup ∧ l ⊆ slots b ∧
      l.length = 2*rs.length ∧ ∀ x ∈ l, x.1 ∈ rs := by
  induction rs with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨l,simple,sub,len,keys⟩ :=
      ih nd.2 (fun a h => all a (List.mem_cons_of_mem _ h))
    have pair : ∃ x y : Bool × Nat, x ≠ y ∧ (r,x) ∈ slots b ∧ (r,y) ∈ slots b := by
      rcases all r List.mem_cons_self with h | ⟨x,y,ne,hx,hy⟩
      · exact ⟨(false,0),(false,1),by simp [slots,h]⟩
      exact ⟨(true,x),(true,y),by simp [slots,ne,hx,hy]⟩
    obtain ⟨x,y,ne,hx,hy⟩ := pair
    have away (z : Bool × Nat) : (r,z) ∉ l := fun e => nd.1 (keys _ e)
    refine ⟨(r,x)::(r,y)::l,by simp [ne,away,simple],?_,?_,?_⟩
    · exact List.cons_subset.mpr ⟨hx,List.cons_subset.mpr ⟨hy,sub⟩⟩
    · simp [len]; omega
    · simp only [List.mem_cons]
      grind

theorem lower {b : Bank} {j : Nat} (v : Valid b j)
    (rs : List Word) (nd : rs.Nodup) (all : ∀ r ∈ rs, observed b r)
    {B H : Nat} (marks : B ≤ b.boundaries.length) (cover : H ≤ b.hits.length) :
    B + rs.length + H ≤ j := by
  obtain ⟨l,d,s,len,_⟩ := allocate rs nd (fun r hr => reserve v.1 (all r hr))
  have bound := d.length_le_of_subset s
  have cap := v.2
  simp only [cost,slots,List.length_append,List.length_map] at cap bound
  omega

#print axioms init
#print axioms more
#print axioms grow
#print axioms validStep
#print axioms reserve
#print axioms allocate
#print axioms lower
end Ledger39
