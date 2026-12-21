import Thin
namespace Round23

-- Same rules, with a bound on each exponent.
inductive Bounded (B : Nat) : List Bits → Prop
  | nil : Bounded B []
  | lit {env} : Bounded B env → ∀ c, Bounded B ([c]::env)
  | cat {env x y} : Bounded B env → x ∈ env → y ∈ env → Bounded B ((x++y)::env)
  | pow {env x k} : Bounded B env → x ∈ env → k+3 ≤ B → Bounded B (rep x (k+2)::env)
  | pre {env x y} : Bounded B env → x++y ∈ env → 2 ≤ x.length → Bounded B (x::env)
  | post {env x y} : Bounded B env → x++y ∈ env → 2 ≤ y.length → Bounded B (y::env)

variable {B : Nat} {env : List Bits} {x y w : Bits}

theorem Bounded.valid (b : Bounded B env) : DCC env := by
  induction b with
  | nil => exact .nil
  | lit _ _ ih => exact .lit ih _
  | cat _ l r ih => exact .cat ih l r
  | pow _ h _ ih => exact .pow ih h _
  | pre _ h len ih => exact .pre ih h len
  | post _ h len ih => exact .post ih h len

theorem DCC.positive (d : DCC env) : ∀ a ∈ env, 0 < a.length := by
  induction d with
  | nil => simp
  | lit _ _ ih => simpa using ih
  | cat _ l _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · rw [List.length_append]; have := ih _ l; omega
    exact ih _ old
  | pow _ h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · rw [rep_len]; exact Nat.mul_pos (by omega) (ih _ h)
    exact ih _ old
  | pre _ _ _ ih | post _ _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · omega
    exact ih _ old

theorem Bounded.lengths (b : Bounded B env) (big : 3 ≤ B) :
    ∀ a ∈ env, a.length ≤ B^env.length := by
  have push {ls : List Bits} {z : Bits}
      (ih : ∀ a ∈ ls, a.length ≤ B^ls.length)
      (step : z.length ≤ B*B^ls.length) :
      ∀ a ∈ z::ls, a.length ≤ B^(z::ls).length := by
    intro a h
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    rcases List.mem_cons.mp h with rfl|old
    · exact step
    exact Nat.le_trans (ih _ old) (Nat.le_mul_of_pos_left _ (by omega))
  induction b with
  | nil => simp
  | @lit env _ _ ih =>
    apply push ih
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  | @cat env x y _ l r ih =>
    apply push ih
    have := Nat.mul_le_mul_right (B^env.length) (by omega : 2 ≤ B)
    rw [List.length_append]
    have := ih _ l
    have := ih _ r
    omega
  | pow _ h le ih =>
    apply push ih
    rw [rep_len]
    exact Nat.mul_le_mul le (ih _ h)
  | pre _ h _ ih | post _ h _ ih =>
    apply push ih
    have bound := Nat.le_trans (ih _ h) (Nat.le_mul_of_pos_left _ (by omega : 0 < B))
    rw [List.length_append] at bound
    omega

abbrev Demands := List (Bits × Nat)
def need (d : Demands) (w : Bits) (i : Nat) := (w,i) ∈ d
def send (d : Demands) (w : Bits) (f : Nat → Bits × Nat) :=
  d.map (fun a => if a.1 = w then f a.2 else a)

variable {d : Demands} {f : Nat → Bits × Nat}

theorem sent {i} (m : need d w i) (f : Nat → Bits × Nat) : f i ∈ send d w f :=
  List.mem_map.mpr ⟨(w,i),m,by simp⟩

def Images (d : Demands) (env out : List Bits) :=
  ∀ a ∈ env, ∃ z ∈ out, Thin (need d a) a z

-- If two definitions have the same expansion, redirect all demands to
-- the most recent one. This can only reduce the number of demands.
theorem Images.add {out : List Bits} {extra : Demands}
    (old : Images (extra ++ send d w f) env out) (new : Thin (need d w) w x) :
    Images d (w::env) (x::out) := by
  intro a ha
  by_cases eq : a = w
  · subst a; exact ⟨_,List.mem_cons_self,new⟩
  obtain ⟨z,h,t⟩ := old a ((List.mem_cons.mp ha).resolve_left eq)
  refine ⟨z,List.mem_cons_of_mem _ h,t.weaken ?_⟩
  intro i _ m
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,i),m,by simp [eq]⟩)

def Shorten (B : Nat) (d : Demands) (env : List Bits) :=
  ∃ out, Bounded B out ∧ out.length = env.length ∧ Images d env out

theorem shorten (sys : DCC env)
    (room : d.length + 2*env.length + 3 ≤ B) : Shorten B d env := by
  induction sys generalizing d with
  | nil => exact ⟨[],.nil,rfl,by simp [Images]⟩
  | lit _ c ih =>
    obtain ⟨a,b,len,old⟩ := ih (d:=d) (by simp at room; omega)
    refine ⟨_,.lit b c,by simp [len],?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,.keep .nil⟩
    obtain ⟨z,mem,t⟩ := old _ m
    exact ⟨_,List.mem_cons_of_mem _ mem,t⟩
  | @cat env x y _ l r ih =>
    let f := fun i => if i < x.length then (x,i) else (y,i-x.length)
    obtain ⟨a,b,len,old⟩ := ih (d:=[] ++ send d (x++y) f) (by simp [send] at room ⊢; omega)
    obtain ⟨u,hu,tu⟩ := old _ l
    obtain ⟨v,hv,tv⟩ := old _ r
    refine ⟨_,.cat b hu hv,by simp [len],old.add (.cat (tu.weaken ?_) (tv.weaken ?_))⟩
    · intro i hi hp; simpa [f,hi,need] using sent hp f
    · intro i _ hp; simpa [f,need,show ¬ x.length + i < x.length by omega] using sent hp f
  | @pow env x sys hx k ih =>
    let w := rep x (k+2)
    let f := fun i => (x,i%x.length)
    obtain ⟨a,b,len,old⟩ := ih (d:=[] ++ send d w f) (by simp [send] at room ⊢; omega)
    obtain ⟨u,hu,tu⟩ := old _ hx
    obtain ⟨j,le,t⟩ := tu.power (p:=need d w) (sys.positive x hx) k
      (fun _ _ hp => sent hp f) (d.map (fun z => z.2/x.length))
      (fun i _ hp => List.mem_map.mpr ⟨(w,i),hp,rfl⟩)
    simp only [List.length_cons,List.length_map] at room le
    exact ⟨_,.pow b hu (k:=j) (by omega),by simp [len],old.add t⟩
  | @pre env x y _ hx long ih =>
    let f := fun (i : Nat) => (x++y,i)
    obtain ⟨a,b,len,old⟩ := ih (d:=[f 0,f 1] ++ send d x f) (by simp [send] at room ⊢; omega)
    obtain ⟨z,hz,t⟩ := old _ hx
    obtain ⟨u,v,rfl,l,_⟩ := t.split
    have wide := l.two long (by simp [need,f]) (by simp [need,f])
    exact ⟨_,.pre b hz wide,by simp [len],
      old.add (l.weaken (fun i _ hp => List.mem_append_right _ (sent hp f)))⟩
  | @post env x y _ hx long ih =>
    let f := fun i => (x++y,x.length+i)
    obtain ⟨a,b,len,old⟩ := ih (d:=[f 0,f 1] ++ send d y f) (by simp [send] at room ⊢; omega)
    obtain ⟨z,hz,t⟩ := old _ hx
    obtain ⟨u,v,rfl,_,r⟩ := t.split
    have wide := r.two long (by simp [need,f]) (by simp [need,f])
    exact ⟨_,.post b hz wide,by simp [len],
      old.add (r.weaken (fun i _ hp => List.mem_append_right _ (sent hp f)))⟩

theorem certificate {w : Bits} {s : Nat} (h : Feasible w s) :
    let B := w.length+2*s+3
    ∃ out, Bounded B out ∧ w ∈ out ∧ out.length ≤ s ∧ ∀ x ∈ out, x.length ≤ B^s := by
  obtain ⟨e,g,root,le⟩ := h
  let d := (List.range w.length).map (fun i => (w,i))
  obtain ⟨a,b,len,old⟩ := shorten (d:=d) (B:=w.length+2*s+3) g (by simp [d]; omega)
  obtain ⟨z,hz,t⟩ := old w root
  have eq := t.full (fun i hi => List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  subst z
  exact ⟨a,b,hz,by omega,fun x hx => Nat.le_trans (b.lengths (by omega) x hx)
    (Nat.pow_le_pow_right (by omega) (by omega))⟩

#print axioms certificate
end Round23
