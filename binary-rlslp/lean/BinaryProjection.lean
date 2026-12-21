import Powers

namespace Round20
open Round15

variable {α β : Type} (C : Code α) (w : Nat → α) (n : Nat) (f : α → β)

def Occ (s : Nat) (x : Tokens) := s+x.length ≤ (pad C).stride*n ∧ view C w s x.length = x

def labels (s m : Nat) := ((pad C).project w s m).map f

/-- A short projection may vary with occurrence. -/
def Ready (a : List (List β)) (x : Tokens) :=
  ∀ s, Occ C w n s x → Available a (labels C w f s x.length)

variable {a : List (List β)} {x y : Tokens}

private theorem to_ref {z : List β} (avail : Available a z) (ne : z ≠ []) :
    Nonempty (Reference a z) := by
  rcases avail with short|mem
  · have := List.length_pos_iff.mpr ne
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by omega : z.length = 1)
    exact ⟨.literal b⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact eq ▸ Nonempty.intro (Reference.earlier ⟨i,hi⟩)

private theorem add_once {l r : List β} (g : Joins a) (al : Available a l) (ar : Available a r) :
    ∃ b, Nonempty (Joins b) ∧ b.length ≤ a.length+1 ∧
      (∀ z, Available a z → Available b z) ∧ Available b (l++r) := by
  by_cases left : l = []
  · exact ⟨a,⟨g⟩,by omega,fun _ h => h,by simpa [left] using ar⟩
  by_cases right : r = []
  · exact ⟨a,⟨g⟩,by omega,fun _ h => h,by simpa [right] using al⟩
  obtain ⟨rl⟩ := to_ref al left
  obtain ⟨rr⟩ := to_ref ar right
  exact ⟨_,⟨.add g rl rr⟩,by simp,fun _ h => available_cons h,Or.inr List.mem_cons_self⟩

private theorem join_step (g : Joins a) (hx : Ready C w n f a x) (hy : Ready C w n f a y) :
    ∃ b, Nonempty (Joins b) ∧ b.length ≤ a.length+1 ∧
      (∀ z, Available a z → Available b z) ∧ Ready C w n f b (x++y) := by
  classical
  by_cases long : ∃ s, Occ C w n s (x++y) ∧ 2 ≤ ((pad C).project w s (x++y).length).length
  · obtain ⟨s,⟨bound,e⟩,two⟩ := long
    have same := e
    rw [List.length_append,view_add] at e
    rw [List.length_append] at bound
    obtain ⟨l,r⟩ := List.append_inj e (by simp)
    obtain ⟨b,gb,size,keep,h⟩ := add_once g (hx s ⟨by omega,l⟩)
      (hy (s+x.length) ⟨by omega,r⟩)
    refine ⟨b,gb,size,keep,?_⟩
    intro t ht
    unfold labels
    rw [← same_labels C w (same.trans ht.2.symm) two, List.length_append,Code.project_add,
      List.map_append]
    exact h
  · refine ⟨a,⟨g⟩,by omega,fun _ h => h,?_⟩
    intro t ht
    have h : ¬ 2 ≤ ((pad C).project w t (x++y).length).length :=
      fun large => long ⟨t,ht,large⟩
    exact Or.inl (by rw [labels,List.length_map]; omega)

private theorem build {env : List Tokens} (cf : Code.CubeFree (window w 0 n)) (g : Program env) :
    ∃ a, Nonempty (Joins a) ∧ a.length ≤ env.length ∧ ∀ x ∈ env, Ready C w n f a x := by
  induction g with
  | nil => exact ⟨[],⟨.nil⟩,by simp,by simp⟩
  | atom prev c ih =>
    obtain ⟨a,ga,size,all⟩ := ih
    refine ⟨a,ga,by simp only [List.length_cons]; omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · intro s _
      apply Or.inl
      rw [labels,List.length_map,Code.project_length]
      exact Nat.le_trans List.count_le_length (by simp)
    · exact all _ old
  | join prev i j ih =>
    obtain ⟨a,⟨ga⟩,size,all⟩ := ih
    obtain ⟨b,gb,cost,keep,step⟩ := join_step C w n f ga
      (all _ (List.getElem_mem i.isLt)) (all _ (List.getElem_mem j.isLt))
    refine ⟨b,gb,by simp only [List.length_cons]; omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact step
    exact fun s hs => keep _ (all _ old _ hs)
  | power prev i k ih =>
    obtain ⟨a,ga,size,all⟩ := ih
    refine ⟨a,ga,by simp only [List.length_cons]; omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · intro s hs
      exact Or.inl (by rw [labels,List.length_map]; exact power_small C w cf hs.1 hs.2)
    exact all _ old

def encode (z : List α) := flat ((pad C).encode z)

/-- Binary projection to a shared ordinary grammar, with arbitrary renaming. -/
theorem project {env : List Tokens} (z : List α) (ne : z ≠ []) (cf : Code.CubeFree z)
    (g : Program env) (root : Fin env.length) (expands : env[root] = encode C z) :
    ∃ a, Nonempty (Joins a × Reference a (z.map f)) ∧ a.length ≤ env.length := by
  have pos := List.length_pos_iff.mpr ne
  let seq := fun i : Nat => z[i]?.getD z[0]
  have finite : window seq 0 z.length = z := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [window,seq]
  obtain ⟨a,⟨ga⟩,size,all⟩ := build C seq z.length f (by rwa [finite]) g
  have ready := all env[root] (List.getElem_mem root.isLt)
  have occ : Occ C seq z.length 0 env[root] := by
    have eq : view C seq 0 ((pad C).stride*z.length) = env[root] := by
      rw [expands,view,Code.raw_full,finite]; rfl
    rw [← eq]; simp [Occ]
  have available := ready 0 occ
  have len : env[root].length = (pad C).stride*z.length := by
    rw [expands,encode,← finite,← Code.raw_full]; simp [flat]
  rw [labels,len,Code.project_full,finite] at available
  obtain ⟨ref⟩ := to_ref available (by simpa using ne)
  exact ⟨a,⟨(ga,ref)⟩,size⟩

end Round20
