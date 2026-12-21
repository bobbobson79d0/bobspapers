import Gap

namespace Round20.Example
open Round19 Round15

-- Same eight-symbol assignment as the round-19 executable edge fixture.
private def items := graphItems [0,1] [(0,1)]

private def index : Sym → Nat
  | .bar => 0
  | .sep (.edge _ _) => 1
  | .sep (.start i) => 2+i
  | .sep (.finish i) => 4+i
  | .vertex i => 6+i

private theorem names {s : Sym} (h : Active items s) :
    s = .bar ∨ s = .vertex 0 ∨ s = .vertex 1 ∨ s = .sep (.start 0) ∨
    s = .sep (.start 1) ∨ s = .sep (.finish 0) ∨ s = .sep (.finish 1) ∨
    s = .sep (.edge 0 1) := by
  simp [Active,items,graphItems,Item.raw] at h
  grind

private theorem range (s : Sym) (h : Active items s) : index s < 8 := by
  rcases names h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def graph : Layout where
  p := 37
  large := by decide
  prime := by
    intro d hd
    have le := Nat.le_of_dvd (by decide : 0 < 37) hd
    have test : ∀ x : Fin 38, x.val ∣ 37 → x.val = 1 ∨ x.val = 37 := by decide
    exact test ⟨d,by omega⟩ hd
  items := items
  unique := by decide
  idx := index
  zero := rfl
  small := fun s h => Nat.lt_trans (range s h) (by decide)
  distinct := by
    intro s t hs ht same
    rcases names hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases names ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      revert same <;> decide

def single := target graph (b:=9) (q:=8) (by decide) (by decide)

theorem one_edge (budget : Nat) :
    BinarySmall single (1369*(17+budget)-1 + 1175) ↔ 1 ≤ budget := by
  have ends : ∀ u v : Nat, (u,v) ∈ [(0,1)] → u ∈ [0,1] ∧ v ∈ [0,1] := by simp
  have h := concrete graph (vs:=[0,1]) (es:=[(0,1)]) (budget:=budget)
    (q:=8) (b:=9) rfl (by decide) ends range (by decide) (by decide) (by decide)
  refine Iff.trans h ?_
  constructor
  · rintro ⟨vs,c,le⟩
    have h := c 0 1 List.mem_cons_self
    cases vs with
    | nil => simp at h
    | cons a xs => simp only [List.length_cons] at le; omega
  · intro yes
    exact ⟨[0],by simp,yes⟩

example : ¬ BinarySmall single 24447 := fun g => (by decide : ¬ 1 ≤ 0) ((one_edge 0).mp g)
example : BinarySmall single 25816 := (one_edge 1).mpr (by decide)

-- The middle zero starts a legal (01)^3. It projects to a singleton.
private def C := binary (Q:=2) (b:=2) (by decide) (by decide)
example : ((encode C [0]).drop 6).take 6 = copies [some false,some true] 3 := by decide
example : (pad C).project (fun _ => 0) 6 6 = [0] := by decide

#print axioms sync
#print axioms same_labels
#print axioms power_invisible
#print axioms power_small
#print axioms project
#print axioms small_morph
#print axioms binary_graph
#print axioms bounded_witness
#print axioms ratio
#print axioms transfer
#print axioms one_edge

end Round20.Example
