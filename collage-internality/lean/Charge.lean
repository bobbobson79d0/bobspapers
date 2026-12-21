import Std

/- Two slots per row outside the marker seams and the initial cost.
   A slot is identified by its row and end. Field values are fixed
   by that identifier. Unused companions can have zero arm. -/
namespace Charge36

structure Slot where
  row : Nat
  right : Bool
  arm : Nat
  reach : Nat
  deriving DecidableEq

def Band (g x : Nat) : Prop := x ≤ g ∧ g ≤ 2*x
def Large (g : Nat) (x : Slot) : Prop := Band g x.arm ∧ x.reach ≤ g
def Key (x : Slot) := max x.arm x.reach

def First (pool : List Slot) (x : Slot) : Prop :=
  ∀ y ∈ pool, y.arm = x.arm → x.reach < y.reach ∨
    (x.reach = y.reach ∧ x.row ≤ y.row)

def Early (x y : Slot) : Prop :=
  y.reach < x.reach ∨ (y.reach = x.reach ∧ y.row < x.row)

theorem leastExists (xs : List Slot) (x : Slot) (h : x ∈ xs) :
    ∃ z ∈ xs, z.arm = x.arm ∧ First xs z := by
  induction xs generalizing x with
  | nil => simp at h
  | cons u us ih =>
    by_cases ex : ∃ v ∈ us, v.arm = x.arm
    · obtain ⟨v,hv,eq⟩ := ex
      obtain ⟨w,hw,aw,fw⟩ := ih (x := v) hv
      by_cases good : u.arm = x.arm ∧ Early w u
      · refine ⟨u,by simp,good.1,?_⟩
        intro z hz az
        rcases List.mem_cons.mp hz with rfl | m
        · omega
        have := fw z m (by omega)
        unfold Early at good
        omega
      refine ⟨w,by simp [hw],by omega,?_⟩
      intro z hz az
      rcases List.mem_cons.mp hz with rfl | m
      · unfold Early at good
        omega
      exact fw z m az
    · have eq : x = u := (List.mem_cons.mp h).resolve_right (fun m => ex ⟨_,m,rfl⟩)
      subst u
      refine ⟨x,by simp,rfl,?_⟩
      intro z hz az
      rcases List.mem_cons.mp hz with rfl | m
      · omega
      exact (ex ⟨_,m,az⟩).elim

-- In the common-source case orient the triple so both large arms
-- point right. y is the centre's left slot, z the last marker's.
-- If y survives from before the right seam, the right context of z
-- survives to the triple. Otherwise y sees the whole right gap.
theorem tie {g D : Nat} {x y z : Slot}
    (scale : 2*D < g) (big : Large g x)
    (left : x.arm + y.arm = g) (right : x.arm + z.arm = g)
    (post : z.reach ≤ g)
    (route : (y.reach = x.arm ∧ z.reach ≤ D) ∨
             (y.reach = g ∧ z.row < y.row)) :
    Band g (Key y) ∧ y.arm = z.arm ∧ Early y z := by
  unfold Early Key Large Band at *
  omega

-- Spare slots either have a better representative at the same arm
-- or are empty companions of single-arm rows.
def Spare (p : List Slot) (x : Slot) : Prop :=
  x.arm ≤ 1 ∨ ∃ z ∈ p, x.arm = z.arm ∧ Early x z

def Eligible (p : List Slot) (D g : Nat) (x : Slot) : Prop :=
  x ∈ p ∧ Band g (Key x) ∧ (D < x.arm ∨ Spare p x)

theorem two {p : List Slot} {g D : Nat} {x x' : Slot}
    (scale : 2*D < g) (left : x ∈ p) (right : x' ∈ p)
    (a : Large g x) (b : Large g x')
    (bridge : x = x' → ∃ y ∈ p, x ≠ y ∧
       ((Band g (Key y) ∧ y.arm = 0) ∨
        ∃ z, (z ∈ p ∨ z.arm ≤ 1) ∧ x.arm+y.arm = g ∧ x.arm+z.arm = g ∧ z.reach ≤ g ∧
         ((y.reach = x.arm ∧ z.reach ≤ D) ∨ (y.reach = g ∧ z.row < y.row)))) :
    ∃ u v, u ≠ v ∧ Eligible p D g u ∧ Eligible p D g v := by
  have large : ∀ r ∈ p, Large g r → Eligible p D g r := by
    intro r mem h
    unfold Large Band at h
    exact ⟨mem, by unfold Band Key; omega, .inl (by omega)⟩
  by_cases eq : x=x'
  · obtain ⟨y,mem,ne,case⟩ := bridge eq
    refine ⟨x,y,ne,large x left a,mem,?_⟩
    rcases case with ⟨k,zero⟩ | ⟨z,m,l,r,u,c⟩
    · exact ⟨k,.inr (.inl (by omega))⟩
    obtain ⟨k,e,h⟩ := tie scale a l r u c
    rcases m with mem | tiny
    · exact ⟨k,.inr (.inr ⟨z,mem,e,h⟩)⟩
    exact ⟨k,.inr (.inl (by omega))⟩
  exact ⟨x,x',eq,large x left a,large x' right b⟩

theorem disjoint {p : List Slot} {g D : Nat} {x : Slot}
    (big : Eligible p D g x) (small : 1 < x.arm ∧ x.arm ≤ D ∧ First p x) : False := by
  rcases big.2.2 with h | zero | ⟨z,m,e,t⟩
  · omega
  · omega
  have := small.2.2 z m e.symm
  unfold Early at t
  omega

def Scales (gs : List Nat) := gs.Pairwise (fun i j => 2*i < j)

theorem gather {p : List Slot} {D : Nat} (gs : List Nat)
    (ord : Scales gs)
    (pairs : ∀ g ∈ gs, ∃ u v, u ≠ v ∧ Eligible p D g u ∧ Eligible p D g v) :
    ∃ xs : List Slot, xs.Nodup ∧ xs.length = 2*gs.length ∧
      ∀ x ∈ xs, ∃ g ∈ gs, Eligible p D g x := by
  induction gs with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨sep,ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨u,v,ne,a,b⟩ := pairs g (by simp)
    obtain ⟨xs,n,l,m⟩ := ih ord' (fun h z => pairs h (by simp [z]))
    have fresh : ∀ x, Eligible p D g x → x ∉ xs := by
      intro x hx inx
      obtain ⟨j,hj,h⟩ := m x inx
      have := sep j hj
      have k := hx.2.1
      have k' := h.2.1
      unfold Band at k k'
      omega
    refine ⟨u::v::xs,by simp [ne,fresh u a,fresh v b,n],by simp [l]; omega,?_⟩
    intro x h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | inside
    · exact ⟨g,by simp,a⟩
    · exact ⟨g,by simp,b⟩
    obtain ⟨j,k,e⟩ := m x inside
    exact ⟨j,by simp [k],e⟩

theorem smallSlots {p : List Slot} {D : Nat} (ds : List Nat)
    (ord : Scales ds)
    (arms : ∀ d ∈ ds, 2 < d ∧ d ≤ D ∧ ∃ x ∈ p, Band d x.arm) :
    ∃ xs : List Slot, xs.Nodup ∧ xs.length = ds.length ∧
      ∀ x ∈ xs, x ∈ p ∧ 1 < x.arm ∧ x.arm ≤ D ∧ First p x ∧
          ∃ d ∈ ds, Band d x.arm := by
  induction ds with
  | nil => exact ⟨[],by simp⟩
  | cons d ds ih =>
    obtain ⟨sep,ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨pos,lim,y,my,b⟩ := arms d (by simp)
    obtain ⟨x,mx,e,h⟩ := leastExists p y my
    obtain ⟨xs,n,l,m⟩ := ih ord' (fun j z => arms j (by simp [z]))
    have bx : Band d x.arm := e ▸ b
    have fresh : x ∉ xs := by
      intro z
      obtain ⟨j,hj,bj⟩ := (m x z).2.2.2.2
      have := sep j hj
      unfold Band at bx bj
      omega
    refine ⟨x::xs,by simp [n,fresh],by simp [l],?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · unfold Band at bx
      exact ⟨mx,by omega,by omega,h,d,by simp,bx⟩
    obtain ⟨a,c,f,i,j,z,k⟩ := m w mem
    exact ⟨a,c,f,i,j,by simp [z],k⟩

theorem bill {p : List Slot} {D t size : Nat} {gs ds : List Nat}
    (count : gs.length = t) (short : ds.length+1 = t)
    (ord : Scales gs) (ord' : Scales ds)
    (pairs : ∀ g ∈ gs, ∃ u v, u ≠ v ∧ Eligible p D g u ∧ Eligible p D g v)
    (arms : ∀ d ∈ ds, 2 < d ∧ d ≤ D ∧ ∃ x ∈ p, Band d x.arm)
    (pool : p.length + 2*(3*t+2) ≤ 2*size) :
    9*t+3 ≤ 2*size := by
  obtain ⟨xs,n,l,m⟩ := gather gs ord pairs
  obtain ⟨ys,b,k,h⟩ := smallSlots ds ord' arms
  have nd : (xs++ys).Nodup := by
    rw [List.nodup_append]
    refine ⟨n,b,?_⟩
    intro x r y s eq
    subst y
    obtain ⟨g,_,e⟩ := m x r
    obtain ⟨_,u,v,w,_⟩ := h x s
    exact disjoint e ⟨u,v,w⟩
  have sub : xs++ys ⊆ p := by
    intro x mem
    rcases List.mem_append.mp mem with z | z
    · obtain ⟨_,_,a⟩ := m x z
      exact a.1
    exact (h x z).1
  have size' := nd.length_le_of_subset sub
  rw [List.length_append] at size'
  omega

#print axioms leastExists
#print axioms tie
#print axioms two
#print axioms disjoint
#print axioms gather
#print axioms smallSlots
#print axioms bill
end Charge36
