import BinaryReduction

namespace Round20
open Round15 Round19

/-- Uniform certificate bounds for arbitrary targets. Filtering by length
    preserves the whole dependency cone of every retained definition. -/
theorem positive (g : Program env) : ∀ x ∈ env, 0 < x.length := by
  induction g with
  | nil => simp
  | atom _ _ ih => simpa using ih
  | @join env _ i _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · rw [List.length_append]; have := ih env[i] (List.getElem_mem i.isLt); omega
    exact ih _ old
  | power _ i k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · rw [copies_len]
      exact Nat.mul_pos (by omega) (ih _ (List.getElem_mem i.isLt))
    exact ih _ old

def trimmed (env : List Tokens) (d : Nat) := env.filter (fun x => decide (x.length ≤ d))

private theorem keep {x : Tokens} (mem : x ∈ env) (le : x.length ≤ d) :
    x ∈ trimmed env d := List.mem_filter.mpr ⟨mem,decide_eq_true le⟩

theorem trim (g : Program env) (d : Nat) : HasRules (trimmed env d) := by
  induction g with
  | nil => exact ⟨.nil⟩
  | atom prev a ih =>
    obtain ⟨h⟩ := ih
    unfold trimmed
    rw [List.filter_cons]
    split
    · exact ⟨.atom h a⟩
    exact ⟨h⟩
  | @join env prev i j ih =>
    unfold trimmed; rw [List.filter_cons]
    split
    · next bound =>
        simp only [decide_eq_true_eq,List.length_append] at bound
        exact (Ext.join ih (keep (x:=env[i]) (List.getElem_mem i.isLt) (by omega))
          (keep (x:=env[j]) (List.getElem_mem j.isLt) (by omega))).valid
    exact ih
  | @power env prev i k ih =>
    unfold trimmed; rw [List.filter_cons]
    split
    · next bound =>
        simp only [decide_eq_true_eq,copies_len] at bound
        have le : env[i].length ≤ d := by rw [Nat.succ_mul] at bound; omega
        obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (keep (x:=env[i]) (List.getElem_mem i.isLt) le)
        obtain ⟨p⟩ := ih
        rw [← e]
        exact ⟨.power p ⟨j,hj⟩ k⟩
    exact ih

def Exponents (d : Nat) : {env : List Tokens} → Program env → Prop
  | _, .nil => True
  | _, .atom g _ => Exponents d g
  | _, .join g _ _ => Exponents d g
  | _, .power g _ k => Exponents d g ∧ k+3 ≤ d

theorem small_exponents {d : Nat} (g : Program env) (ok : ∀ x ∈ env, x.length ≤ d) :
    Exponents d g := by
  induction g with
  | nil => trivial
  | atom _ _ ih | join _ _ _ ih => exact ih (fun _ hx => ok _ (List.mem_cons_of_mem _ hx))
  | @power env prev i k ih =>
    refine ⟨ih (fun _ hx => ok _ (List.mem_cons_of_mem _ hx)),?_⟩
    have le := ok _ List.mem_cons_self
    rw [copies_len] at le
    have := Nat.mul_le_mul_left (k+3) (positive prev env[i] (List.getElem_mem i.isLt))
    omega

private theorem literal (w : Tokens) (ne : w ≠ []) :
    ∃ env, HasRules env ∧ w ∈ env ∧ env.length ≤ 2*w.length-1 ∧
      ∀ x ∈ env, ∀ b ∈ x, b ∈ w := by
  induction w with
  | nil => contradiction
  | cons c t ih =>
    by_cases empty : t = []
    · subst t
      exact ⟨_,⟨Program.nil.atom c⟩,List.mem_cons_self,by simp,by simp⟩
    obtain ⟨env,⟨g⟩,mem,len,all⟩ := ih empty
    have step := Ext.join ⟨g.atom c⟩ List.mem_cons_self (List.mem_cons_of_mem _ mem)
    have := List.length_pos_iff.mpr empty
    refine ⟨_,step.valid,List.mem_cons_self,by simp only [List.length_cons]; omega,?_⟩
    intro x hx a ha
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    rcases List.mem_cons.mp hx with rfl|hx
    · simp at ha; simp [ha]
    exact List.mem_cons_of_mem _ (all _ hx _ ha)

/-- For either alphabet, a YES witness with explicitly bounded indices
    and exponents exists, even when the binary budget itself is huge. -/
theorem bounded_witness {a : List Tokens} {z : Tokens} {s : Nat}
    (g : Program a) (zmem : z ∈ a) (le : a.length ≤ s) (allowed : Option Bool → Prop)
    (alphabet : ∀ x ∈ a, ∀ b ∈ x, allowed b) :
    ∃ env, ∃ g : Program env, z ∈ env ∧ env.length ≤ min s (2*z.length-1) ∧
      Exponents z.length g ∧ ∀ x ∈ env, x.length ≤ z.length ∧ ∀ b ∈ x, allowed b := by
  have nz := List.length_pos_iff.mp (positive g _ zmem)
  have short : ∃ env, HasRules env ∧ z ∈ env ∧ env.length ≤ min s (2*z.length-1) ∧
      ∀ x ∈ env, ∀ b ∈ x, allowed b := by
    by_cases small : a.length ≤ 2*z.length-1
    · exact ⟨a,⟨g⟩,zmem,by omega,alphabet⟩
    obtain ⟨env,valid,mem,size,all⟩ := literal z nz
    exact ⟨env,valid,mem,by omega,fun _ hx _ hb => alphabet _ zmem _ (all _ hx _ hb)⟩
  obtain ⟨env,⟨p⟩,mem,size,all⟩ := short
  obtain ⟨q⟩ := trim p z.length
  have count : (trimmed env z.length).length ≤ env.length := List.length_filter_le _ _
  have bound : ∀ x ∈ trimmed env z.length, x.length ≤ z.length :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  refine ⟨_,q,keep mem (Nat.le_refl _),Nat.le_trans count size,small_exponents q bound,?_⟩
  intro x hx
  refine ⟨bound _ hx,?_⟩
  exact all x (List.mem_filter.mp hx).1

end Round20
