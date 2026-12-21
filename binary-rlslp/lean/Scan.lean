import Operations
namespace Round23

-- none is a marker, some d is a data character. A missing buffer means
-- that we have not seen a marker yet. The buffer is in forward order.
variable {α β : Type} (f : List β → α)
abbrev Text (β : Type) := List (Option β)
abbrev Buffer (β : Type) := Option (List β)

def scan : Buffer β → Text β → List α × Buffer β
  | b, [] => ([],b)
  | b, some d :: w => scan (b.map (· ++ [d])) w
  | b, none :: w =>
    let r := scan (some []) w
    (b.toList.map f ++ r.1, r.2)

def gaps (w : Text β) := (scan f none w).1

theorem append_scan (b : Buffer β) (x y : Text β) :
    scan f b (x++y) =
      let u := scan f b x
      let v := scan f u.2 y
      (u.1 ++ v.1,v.2) := by
  induction x generalizing b with
  | nil => simp [scan]
  | cons d x ih =>
    cases d <;> simp only [List.cons_append,scan,ih,List.append_assoc]

theorem split_scan (w : Text β) :
    (∃ d, ∀ b, scan f b w = ([],b.map (· ++ d))) ∨
    (∃ l r, ∀ b, scan f b w = ((b.map (· ++ l)).toList.map f ++ gaps f w,some r)) := by
  induction w with
  | nil => exact .inl ⟨[],by simp [scan]⟩
  | cons d w ih =>
    cases d with
    | none =>
      right
      rcases ih with ⟨d,h⟩ | ⟨l,r,h⟩
      · exact ⟨[],d,by simp [gaps,scan,h]⟩
      · refine ⟨[],r,?_⟩
        intro b
        simp only [scan,List.append_nil,gaps]
        rw [h]
        simp
    | some d =>
      rcases ih with ⟨u,h⟩|⟨l,r,h⟩
      · exact .inl ⟨d::u,by intro b; cases b <;> simp [scan,h]⟩
      · right
        refine ⟨d::l,r,?_⟩
        intro b
        have eq : gaps f (some d :: w) = gaps f w := rfl
        rw [eq,scan,h]
        cases b <;> simp

theorem append_gap (x y : Text β) :
    (gaps f (x++y) = gaps f x ∧ gaps f y = []) ∨ (gaps f (x++y) = gaps f y ∧ gaps f x = []) ∨
    ∃ c, gaps f (x++y) = gaps f x ++ c :: gaps f y := by
  rcases split_scan f x with ⟨d,h⟩|⟨l,r,h⟩
  · right; left
    simp [gaps,append_scan,h]
  · have eq : gaps f (x++y) = gaps f x ++ (scan f (some r) y).1 := by
      unfold gaps
      rw [append_scan,h]
    rw [eq]
    rcases split_scan f y with ⟨d,u⟩|⟨j,k,u⟩
    · left; exact ⟨by simp [u],by simp [gaps,u]⟩
    · exact .inr (.inr ⟨f (r++j),by simp [u]⟩)

def rep (x : Text β) : Nat → Text β
  | 0 => x
  | n+1 => rep x n ++ x

theorem rep_gap (x : Text β) (n : Nat) :
    gaps f (rep x n) = gaps f x ∨ ∃ c, gaps f (rep x n) = copies (gaps f x) c n := by
  rcases split_scan f x with ⟨d,h⟩|⟨l,r,h⟩
  · left
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold gaps at *
      rw [rep,append_scan]
      simpa only [h,List.append_nil] using ih
  · right
    refine ⟨f (r++l),?_⟩
    suffices scan f none (rep x n) = (copies (gaps f x) (f (r++l)) n,some r) by
      exact congrArg Prod.fst this
    induction n with
    | zero => simpa [rep,copies] using h none
    | succ n ih =>
      rw [rep,append_scan,ih]
      simp only [h,Option.map_some,Option.toList_some,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,copies]

-- Count even terminals. References are membership in the earlier environment.
-- Both truncation rules allow arbitrary splits, a relaxation for lower bounds.
inductive Rule (env : List (Text β)) : Text β → Prop
  | lit (c) : Rule env [c]
  | cat {x y} : x ∈ env → y ∈ env → Rule env (x++y)
  | power {x} (n) : x ∈ env → Rule env (rep x n)
  | pre {x y} : x++y ∈ env → Rule env x
  | post {x y} : x++y ∈ env → Rule env y

inductive Program : List (Text β) → Prop
  | empty : Program []
  | add {env w} : Program env → Rule env w → Program (w :: env)

theorem charge (g : α → Bool) {env : List (Text β)} (sys : Program env) :
    ∃ a : Bank α, a.cost ≤ env.length ∧ ∀ x ∈ env, Live g a (gaps f x) := by
  induction sys with
  | empty => exact ⟨⟨[],[],[]⟩,by simp [Bank.cost],by simp⟩
  | @add env w sys rule ih =>
    obtain ⟨a,sz,old⟩ := ih
    have step : Step g a (gaps f w) := by
      cases rule with
      | lit c => cases c <;> exact Live.empty.stay
      | @cat x y hx hy =>
        rcases append_gap f x y with ⟨h,_⟩|⟨h,_⟩|⟨c,h⟩
        · rw [h]; exact (old _ hx).stay
        · rw [h]; exact (old _ hy).stay
        · rw [h]; exact join_step (old _ hx) (old _ hy) c
      | @power x n hx =>
        rcases rep_gap f x n with h|⟨c,h⟩
        · rw [h]; exact (old _ hx).stay
        · rw [h]; exact power_step (old _ hx) c n
      | @pre _ y h =>
        have r := old _ h
        rcases append_gap f w y with ⟨e,_⟩|⟨_,emp⟩|⟨c,e⟩
        · rw [e] at r; exact r.stay
        · rw [emp]; exact Live.empty.stay
        · rw [e] at r; exact left_live r
      | @post x _ h =>
        have r := old _ h
        rcases append_gap f x w with ⟨_,emp⟩|⟨e,_⟩|⟨c,e⟩
        · rw [emp]; exact Live.empty.stay
        · rw [e] at r; exact r.stay
        · rw [e,List.append_cons] at r
          exact right_live r
    obtain ⟨b,e,u,new⟩ := step
    refine ⟨b,by simp;omega,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|m
    · exact new
    · exact (old x m).grow e

#print axioms charge
end Round23
