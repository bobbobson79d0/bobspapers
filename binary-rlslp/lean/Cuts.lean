import Projection

open Round15
namespace Round19
variable {α : Type}

/-- Cut immediately before and after each delimiter (a false letter). -/
def link (ok : α → Bool) (a b : α) : List (α × α) :=
  if ok a && ok b then [] else [(a,b)]

def cuts (ok : α → Bool) : List α → List (α × α)
  | a::b::w => link ok a b ++ cuts ok (b::w)
  | _ => []

variable {ok : α → Bool} {x y w l z r : List α} {a b : α}

theorem cuts_join (hx : x.getLast? = some a) (hy : y.head? = some b) :
    cuts ok (x++y) = cuts ok x ++ link ok a b ++ cuts ok y := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hy
  clear hx
  induction u with
  | nil => simp [cuts]
  | cons c u ih =>
    cases u with
    | nil => simp [cuts]
    | cons d u => simp only [List.cons_append, cuts, List.append_assoc] at ih ⊢; rw [ih]

def Clean (ok : α → Bool) (z : List α) := ∀ a ∈ z, ok a = true
def StopL (ok : α → Bool) (l : List α) := ∀ a, l.getLast? = some a → ok a = false
def StopR (ok : α → Bool) (r : List α) := ∀ b, r.head? = some b → ok b = false
def Run (ok : α → Bool) (w z : List α) :=
  ∃ l r, w = l ++ z ++ r ∧ StopL ok l ∧ Clean ok z ∧ StopR ok r

theorem last_of_ne (nx : x ≠ []) : ∃ a, x.getLast? = some a := by
  cases h : x.getLast? with
  | none => exact (nx (List.getLast?_eq_none_iff.mp h)).elim
  | some a => exact ⟨a,rfl⟩

theorem head_of_ne (nx : x ≠ []) : ∃ a, x.head? = some a := by
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil nx
  exact ⟨a,rfl⟩

theorem end_clean (c : Clean ok x) (h : x.getLast? = some a) : ok a = true := by
  obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp h
  exact c a (by simp)

theorem begin_clean (c : Clean ok x) (h : x.head? = some a) : ok a = true := by
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp h
  exact c a (by simp)

theorem cleave (e : x ++ y = l ++ z ++ r) :
    (∃ t, x = l ++ z ++ t ∧ r = t ++ y) ∨
    (∃ t, l = x ++ t ∧ y = t ++ z ++ r) ∨
    ∃ u v, x = l ++ u ∧ y = v ++ r ∧ z = u ++ v ∧ u ≠ [] ∧ v ≠ [] := by
  rcases List.append_eq_append_iff.mp e with ⟨v,h,h'⟩|⟨t,h,h'⟩
  · rcases List.append_eq_append_iff.mp h with ⟨u,hu,hv⟩|⟨t,ht,ht'⟩
    · by_cases nu : u = []
      · subst u; simp at hu hv
        exact Or.inr (Or.inl ⟨[], by simp [hu], by simp [h',hv]⟩)
      by_cases nv : v = []
      · subst v; simp at hv h'
        exact Or.inl ⟨[], by simp [hu,hv], by simp [h']⟩
      exact Or.inr (Or.inr ⟨u,v,hu,h',hv,nu,nv⟩)
    · exact Or.inr (Or.inl ⟨t,ht,by rw [h',ht']⟩)
  · exact Or.inl ⟨t,h,h'⟩

def tailRun (ok : α → Bool) (x : List α) := (x.reverse.takeWhile ok).reverse

theorem trimL (sl : StopL ok l) (c : Clean ok z) : tailRun ok (l++z) = z := by
  have stop : l.reverse.takeWhile ok = [] := by
    by_cases h : l = []
    · simp [h]
    obtain ⟨a,ha⟩ := last_of_ne h
    have := sl a ha
    obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp ha
    simp [this]
  unfold tailRun
  rw [List.reverse_append, List.takeWhile_append_of_pos (by simpa [Clean] using c), stop]
  simp

theorem trimR (sr : StopR ok r) (c : Clean ok z) : (z++r).takeWhile ok = z := by
  rw [List.takeWhile_append_of_pos c]
  cases r with
  | nil => simp
  | cons b r => simp [ sr b rfl]

theorem split_run (h : Run ok (x++y) z) :
    Run ok x z ∨ Run ok y z ∨
    (Run ok x (tailRun ok x) ∧ Run ok y (y.takeWhile ok) ∧
     z = tailRun ok x ++ y.takeWhile ok ∧ tailRun ok x ≠ [] ∧ y.takeWhile ok ≠ [] ∧
     ∀ a b, x.getLast? = some a → y.head? = some b → ok a = true ∧ ok b = true) := by
  obtain ⟨l,r,e,sl,c,sr⟩ := h
  rcases cleave e with ⟨t,hx,hr⟩ | ⟨t,hl,hy⟩ | ⟨u,v,rfl,rfl,rfl,nu,nv⟩
  · refine Or.inl ⟨l,t,hx,sl,c,?_⟩
    intro b hb
    exact sr b (by simp [hr,List.head?_append,hb])
  · refine Or.inr (Or.inl ⟨t,r,hy,?_,c,sr⟩)
    intro a ha
    exact sl a (by simp [hl,List.getLast?_append,ha])
  · have cu : Clean ok u := fun a ha => c a (List.mem_append_left _ ha)
    have cv : Clean ok v := fun b hb => c b (List.mem_append_right _ hb)
    right; right
    rw [trimL sl cu, trimR sr cv]
    refine ⟨⟨l,[],by simp,sl,cu,by simp [StopR]⟩, ⟨[],r,by simp,by simp [StopL],cv,sr⟩,
      rfl,nu,nv,?_⟩
    obtain ⟨a,ha⟩ := last_of_ne nu
    obtain ⟨b,hb⟩ := head_of_ne nv
    simp [List.getLast?_append, List.head?_append, ha,hb, end_clean cu ha, begin_clean cv hb]

def Ready (ok : α → Bool) (out : List (List α)) (marks : List (α × α)) (w : List α) :=
  cuts ok w ⊆ marks ∧ ∀ z, Run ok w z → Available out z

theorem cut_step {out : List (List α)} {ms : List (α × α)}
    (built : Built out) (hx : Ready ok out ms x) (hy : Ready ok out ms y)
    (nx : x ≠ []) (ny : y ≠ []) :
    ∃ out' ms', Built out' ∧ out'.length + ms'.length ≤ out.length + ms.length + 1 ∧
      (∀ w, Ready ok out ms w → Ready ok out' ms' w) ∧ Ready ok out' ms' (x++y) := by
  obtain ⟨a,ha⟩ := last_of_ne nx
  obtain ⟨b,hb⟩ := head_of_ne ny
  by_cases boundary : ok a = true ∧ ok b = true
  · have hcut : cuts ok (x++y) ⊆ ms := by
      rw [cuts_join ha hb, link, ite_eq_left (by simp [boundary.1,boundary.2]),List.append_nil]
      exact List.append_subset.mpr ⟨hx.1,hy.1⟩
    by_cases h : Run ok x (tailRun ok x) ∧ Run ok y (y.takeWhile ok) ∧
        tailRun ok x ≠ [] ∧ y.takeWhile ok ≠ []
    · let f := tailRun ok x ++ y.takeWhile ok
      refine ⟨f::out,ms,.join built (hx.2 _ h.1) (hy.2 _ h.2.1) h.2.2.1 h.2.2.2,
        by simp; omega, fun _ ready => ⟨ready.1,fun u hu => available_cons (ready.2 u hu)⟩,
        hcut,?_⟩
      intro z hz
      rcases split_run hz with h'|h'|h'
      · exact available_cons (hx.2 z h')
      · exact available_cons (hy.2 z h')
      · exact Or.inr (by rw [h'.2.2.1]; exact List.mem_cons_self)
    · refine ⟨out,ms,built,by omega,fun _ h => h,hcut,?_⟩
      intro z hz
      rcases split_run hz with h'|h'|h'
      · exact hx.2 z h'
      · exact hy.2 z h'
      · exact (h ⟨h'.1,h'.2.1,h'.2.2.2.1,h'.2.2.2.2.1⟩).elim
  · refine ⟨out,(a,b)::ms,built,by simp [Nat.add_assoc],fun _ ready =>
      ⟨fun _ h => List.mem_cons_of_mem _ (ready.1 h),ready.2⟩,?_,?_⟩
    · rw [cuts_join ha hb, link, ite_eq_right (by simpa using boundary)]
      apply List.append_subset.mpr
      refine ⟨List.append_subset.mpr ⟨fun _ h => List.mem_cons_of_mem _ (hx.1 h),
         by simp⟩,fun _ h => List.mem_cons_of_mem _ (hy.1 h)⟩
    · intro z hz
      rcases split_run hz with h'|h'|h'
      · exact hx.2 z h'
      · exact hy.2 z h'
      · exact (boundary (h'.2.2.2.2.2 a b ha hb)).elim

private theorem ref_ready {out bank : List (List α)} {ms : List (α × α)}
    (h : ∀ w ∈ bank, w ≠ [] ∧ Ready ok out ms w)
    (p : Reference bank x) : x ≠ [] ∧ Ready ok out ms x := by
  cases p with
  | literal a =>
    refine ⟨by simp,by simp [cuts],?_⟩
    rintro z ⟨l,r,e,_⟩
    have := congrArg List.length e
    simp at this
    exact Or.inl (by omega)
  | earlier i => exact h _ (List.getElem_mem _)

theorem cut_all (ok : α → Bool) {bank : List (List α)} (g : Joins bank) :
    ∃ out ms, Built out ∧ out.length + ms.length ≤ bank.length ∧
      ∀ w ∈ bank, w ≠ [] ∧ Ready ok out ms w := by
  induction g with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | add prev left right ih =>
    obtain ⟨out,ms,hb,cost,all⟩ := ih
    obtain ⟨nx,hx⟩ := ref_ready all left
    obtain ⟨ny,hy⟩ := ref_ready all right
    obtain ⟨out',ms',bo,size,keep,fresh⟩ := cut_step hb hx hy nx ny
    refine ⟨out',ms',bo,by simp only [List.length_cons]; omega,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|old
    · exact ⟨by simp [nx],fresh⟩
    · exact ⟨(all _ old).1,keep _ (all _ old).2⟩

/-- All distinct boundary pairs and all maximal clean factors can be
    paid for at once. The clean factors share a single ordinary grammar. -/
theorem cut_grammar {bank : List (List α)} (g : Joins bank) (root : Reference bank w)
    (unique : (cuts ok w).Nodup) :
    ∃ out, Built out ∧ out.length + (cuts ok w).length ≤ bank.length ∧
      ∀ z, Run ok w z → Available out z := by
  obtain ⟨out,ms,bo,cost,h⟩ := cut_all ok g
  obtain ⟨_,cover,ready⟩ := ref_ready h root
  have := unique.length_le_of_subset cover
  exact ⟨out,bo,by omega,ready⟩

/-- No cube consisting solely of non-delimiters. -/
def Safe (ok : α → Bool) (w : List α) :=
  ∀ l z r, z ≠ [] → Clean ok z → w ≠ l ++ (z++z++z) ++ r

theorem safe_join (hx : x.getLast? = some a) (hy : y.head? = some b)
    (cut : ¬ (ok a = true ∧ ok b = true)) (sx : Safe ok x) (sy : Safe ok y) :
    Safe ok (x++y) := by
  intro l z r nz cz e
  rcases cleave e with ⟨t,hx,_⟩|⟨t,_,hy⟩|⟨u,v,rfl,rfl,eq,nu,nv⟩
  · exact sx _ _ _ nz cz hx
  · exact sy _ _ _ nz cz hy
  · have c : Clean ok (u++v) := by
      rw [← eq]
      intro a h
      exact cz a (by simpa using h)
    obtain ⟨i,hi⟩ := last_of_ne nu
    obtain ⟨j,hj⟩ := head_of_ne nv
    have hu := end_clean (show Clean ok u from fun _ h => c _ (List.mem_append_left _ h)) hi
    have hv := begin_clean (show Clean ok v from fun _ h => c _ (List.mem_append_right _ h)) hj
    simp [List.getLast?_append, hi] at hx
    simp [List.head?_append, hj] at hy
    exact cut ⟨hx ▸ hu,hy ▸ hv⟩

theorem cuts_parts (nd : (cuts ok (x++y)).Nodup) :
    (cuts ok x).Nodup ∧ (cuts ok y).Nodup := by
  by_cases nx : x = []
  · simp [nx,cuts] at nd ⊢
    exact nd
  by_cases ny : y = []
  · simp [ny,cuts] at nd ⊢
    exact nd
  obtain ⟨a,ha⟩ := last_of_ne nx
  obtain ⟨b,hb⟩ := head_of_ne ny
  rw [cuts_join ha hb] at nd
  exact ⟨(List.nodup_append.mp (List.nodup_append.mp nd).1).1,(List.nodup_append.mp nd).2.1⟩

private theorem clean_of_no_cuts (h : cuts ok (a::w) = []) (ha : ok a = true) :
    Clean ok (a::w) := by
  induction w generalizing a with
  | nil => simpa [Clean] using ha
  | cons b w ih =>
    simp [cuts,link,ha] at h
    obtain ⟨hb,hw⟩ := h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ha
    · exact ih hw hb i hi

theorem cube_free (nd : (cuts ok w).Nodup) (s : Safe ok w) : Code.CubeFree w := by
  intro l z r nz eq
  have eq' : w = l ++ (z++z++z) ++ r := by simpa [List.append_assoc] using eq
  apply s l z r nz _ eq'
  rw [eq'] at nd
  have h := (cuts_parts (cuts_parts nd).1).2
  obtain ⟨a,ha⟩ := last_of_ne nz
  obtain ⟨b,hb⟩ := head_of_ne nz
  have hz : (z++z).getLast? = some a := by simp [List.getLast?_append,ha]
  rw [cuts_join hz hb, cuts_join ha hb] at h
  simp only [List.append_assoc] at h
  have dup := (List.nodup_append.mp h).2.2
  have empty : cuts ok z = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,is,ei⟩ := List.exists_cons_of_ne_nil ne
    exact dup i (by simp [ei]) i (by simp [ei]) rfl
  simp [empty,List.nodup_append] at h
  have clean : ok b = true := by
    apply Classical.byContradiction
    intro bad
    simp [link,bad] at h
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hb
  exact clean_of_no_cuts empty clean

end Round19
