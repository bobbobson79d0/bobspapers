import Binary
open Round19
namespace Round23
open Round15 (Tokens)

-- Reuse the two-letter subset {some false, none} of the old library.
-- Collapsing both data symbols also works on arbitrary library entries.
def collapse (x : Tokens) : Bits := x.map (Option.map (fun _ => ()))

theorem rep_succ (x : Bits) (k) : rep x (k+1) = x ++ rep x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,List.append_assoc]; exact congrArg (x ++ ·) ih

theorem collapse_pow (x : Tokens) (k : Nat) :
    collapse (Round15.copies x (k+1)) = rep (collapse x) k := by
  induction k with
  | zero => simp [Round15.copies,rep]
  | succ k ih =>
    rw [Round15.copies,rep_succ,← ih]
    exact List.map_append

theorem collapse_valid {env} (g : Round15.Program env) : DCC (env.map collapse) := by
  have mem {ls : List Tokens} (i : Fin ls.length) : collapse ls[i] ∈ ls.map collapse :=
    List.mem_map_of_mem (List.getElem_mem i.isLt)
  induction g with
  | nil => exact .nil
  | atom _ _ ih => exact .lit ih _
  | join _ i j ih =>
    rw [List.map_cons,show ∀ x y, collapse (x++y) = collapse x ++ collapse y from
      fun _ _ => List.map_append]
    exact .cat ih (mem i) (mem j)
  | power _ i k ih =>
    rw [List.map_cons,collapse_pow]
    exact .pow ih (mem i) k

def z (n : Nat) : Tokens := List.replicate n (some false)
def code (Q i : Nat) : Tokens := (z i ++ [none]) ++ z (Q*i)
def cost (Q : Nat) := 4*Q-3

theorem steps {env : List Tokens} (valid : HasRules env) {d : Nat} (unit : z d ∈ env)
    (n : Nat) :
    ∃ out, Round19.Ext env out n ∧ ∀ i, 1 ≤ i → i ≤ n+1 → z (d*i) ∈ out := by
  induction n with
  | zero =>
    exact ⟨env,.stay valid,fun i lo hi => by rw [show i = 1 by omega,Nat.mul_one]; exact unit⟩
  | succ n ih =>
    obtain ⟨a,step,all⟩ := ih
    have more := Round19.Ext.join step.valid (all (n+1) (by omega) (by omega)) (step.keep unit)
    refine ⟨_,step.chain more (by omega),?_⟩
    intro i lo hi
    by_cases small : i ≤ n+1
    · exact more.keep (all i lo small)
    · rw [show i = n+1+1 by omega,Nat.mul_succ d (n+1)]
      simp [z,Nat.mul_succ]

theorem book {Q : Nat} (big : 2 ≤ Q) :
    ∃ env, HasRules env ∧ env.length ≤ cost Q ∧ ∀ i, i < Q → code Q i ∈ env := by
  let base : List Tokens := [[none],z 1]
  have ok : HasRules base := ⟨(Round15.Program.nil.atom (some false)).atom none⟩
  obtain ⟨a,step,units⟩ := steps ok (d:=1) (by simp [base]) (Q-1)
  have short (i) (lo : 1 ≤ i) (hi : i ≤ Q) : z i ∈ a := by
    simpa using units i lo (by omega)
  obtain ⟨b,more,mults⟩ := steps step.valid (short Q (by omega) (by omega)) (Q-2)
  have one : [none] ∈ b := more.keep (step.keep List.mem_cons_self)
  let ids := List.range (Q-1)
  have sm {i} (m : i ∈ ids) : i+1 < Q := by have := List.mem_range.mp m; omega
  obtain ⟨c,next,half⟩ := Round19.Ext.pairs more.valid ids (fun i => z (i+1) ++ [none])
    (fun i m => ⟨_,_,rfl,more.keep (short (i+1) (by omega) (by have := sm m; omega)),one⟩)
  obtain ⟨out,last,ready⟩ := Round19.Ext.pairs next.valid ids (fun i => code Q (i+1))
    (fun i m => ⟨_,_,rfl,half _ m,next.keep (mults (i+1) (by omega) (by have := sm m; omega))⟩)
  refine ⟨_,last.valid,?_,?_⟩
  · have := step.cost
    have := more.cost
    have := next.cost
    have := last.cost
    have len : ids.length = Q-1 := List.length_range
    have init : base.length = 2 := rfl
    unfold cost
    omega
  · intro i hi
    cases i with
    | zero => simpa [code,z] using last.keep (next.keep one)
    | succ i => exact ready _ (List.mem_range.mpr (by omega))

def words {Q} (name : Letter → Fin Q) : Spelling where
  text w := w.flatMap (fun x => code Q (name x).val)
  add _ _ := List.flatMap_append

theorem bits {Q} (name : Letter → Fin Q) (w : List Letter) :
    collapse ((words name).text w) = encode (w.map name) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    change collapse (code Q (name a).val ++ (words name).text t) =
      block Q (name a).val ++ encode (t.map name)
    rw [← ih]
    simp [collapse,code,z,block,zeros]

theorem upper (G : Layout) (q budget : Nat) (complete : G.Complete)
    (yes : ∃ vs, Covers G.items vs ∧ vs.length ≤ budget) :
    Feasible (target G q) (G.p*G.p*(G.base+budget)-1 + cost (G.Q q)) := by
  obtain ⟨vs,cover,size⟩ := yes
  have big : 2 ≤ G.Q q := Nat.le_trans (by omega : 2 ≤ q+2) (Nat.le_mul_of_pos_left _ G.pos)
  obtain ⟨a,valid,sz,all⟩ := book big
  have letters (x : Letter) : (words (G.name q)).text [x] ∈ a := by
    simpa [words] using all _ (G.name q x).isLt
  obtain ⟨out,ext,mem⟩ := G.make_word _ 0 (G.p*G.p-1) complete cover valid letters
  obtain ⟨g⟩ := ext.valid
  refine ⟨_,collapse_valid g,?_,?_⟩
  · rw [target,← bits]
    exact List.mem_map_of_mem mem
  · have bound := ext.cost
    rw [Nat.sub_add_cancel G.square_pos] at bound
    have := Nat.mul_le_mul_left (G.p*G.p) (Nat.add_le_add_left size G.base)
    rw [List.length_map]
    omega

#print axioms upper
end Round23
