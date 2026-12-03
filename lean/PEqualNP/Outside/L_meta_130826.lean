import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_130826

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset

abbrev Values := Nat → Bool

def direction (p a b : Bool) : Prop := if p then a ≤ b else b ≤ a

def Ordered (s : Finset Nat) (p x y : Values) : Prop :=
  ∀ i ∈ s, direction (p i) (x i) (y i)

def Signed (s : Finset Nat) (f : Values → Bool) : Prop :=
  ∃ p : Values, ∀ x y, Ordered s p x y → f x ≤ f y

def Split (s : Finset Nat) (f : Values → Bool) : Prop :=
  ∃ a b : Finset Nat, Disjoint a b ∧ a ∪ b = s ∧
    ∃ h : Values → Bool, Signed a h ∧
      ∃ p : Values, ∀ x y, Ordered b p x y → h x = h y → f x ≤ f y

def State (s : Finset Nat) (d : Nat) (f : Values → Bool) : Prop :=
  (∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) ∧
  (d = 0 → Signed s f) ∧ (d ≤ 1 → Signed s f ∨ Split s f)

def good (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def neg (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

def actual (g : Gate) : List Nat := if neg g then g.inputs.take 1 else g.inputs

def deps (g : Gate) : Finset Nat := (actual g).toFinset

def gval (g : Gate) (x : Values) : Bool := g.op.eval (g.inputs.map x)

def upd (k : Nat) (g : Gate) (x : Values) : Values := fun i => if i = k then gval g x else x i

def sgn (g : Gate) (p : Bool) : Bool := if neg g then !p else p

theorem actual_sub (g : Gate) {i : Nat} (hi : i ∈ deps g) : i ∈ g.inputs := by
  simp only [deps, List.mem_toFinset, actual] at hi
  split at hi
  · exact List.mem_of_mem_take hi
  · exact hi

theorem deps_card (g : Gate) (hg : good g) : (deps g).card ≤ if neg g then 1 else 2 := by
  unfold deps actual
  split
  · exact le_trans (List.toFinset_card_le _) (by simp)
  · exact le_trans (List.toFinset_card_le _) hg.2

theorem dir_refl (p a : Bool) : direction p a a := by cases p <;> simp [direction]

theorem dir_rev (p a b : Bool) : direction (!p) a b ↔ direction p b a := by
  cases p <;> rfl

theorem eval_and_le {l : List Nat} {x y : Values} (h : ∀ i ∈ l, x i ≤ y i) :
    (l.map x).all id ≤ (l.map y).all id := by
  rw [Bool.le_iff_imp]
  intro hx
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have he := List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact Bool.le_iff_imp.mp (h _ hi) he

theorem eval_or_le {l : List Nat} {x y : Values} (h : ∀ i ∈ l, x i ≤ y i) :
    (l.map x).any id ≤ (l.map y).any id := by
  rw [Bool.le_iff_imp]
  intro hx
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨y i, List.mem_map.mpr ⟨i, hi, rfl⟩,
    Bool.le_iff_imp.mp (h _ hi) he⟩

theorem gval_dir (g : Gate) (hg : good g) (p : Bool) {x y : Values}
    (h : Ordered (deps g) (fun _ => sgn g p) x y) : direction p (gval g x) (gval g y) := by
  obtain ⟨ho, _⟩ := hg
  rcases g with ⟨op, l⟩
  rcases ho with he | he | he <;> simp only at he <;> subst op
  · simp only [Ordered, deps, actual, neg, sgn, gval, GateOp.eval, List.mem_toFinset,
      Bool.false_eq_true, ite_false] at h ⊢
    cases p
    · exact eval_and_le h
    · exact eval_and_le h
  · simp only [Ordered, deps, actual, neg, sgn, gval, GateOp.eval, List.mem_toFinset,
      Bool.false_eq_true, ite_false] at h ⊢
    cases p
    · exact eval_or_le h
    · exact eval_or_le h
  · cases l with
    | nil => exact dir_refl _ _
    | cons i l =>
      have hh := h i (by simp [deps, actual, neg])
      change direction (!p) (x i) (y i) at hh
      change direction p (!(x i)) (!(y i))
      cases p <;> cases hx : x i <;> cases hy : y i <;> simp_all [direction]

theorem gval_eq (g : Gate) (hg : good g) {x y : Values}
    (h : ∀ i ∈ deps g, x i = y i) : gval g x = gval g y := by
  apply le_antisymm
  · exact gval_dir g hg true (fun i hi => by rw [h i hi]; exact dir_refl _ _)
  · exact gval_dir g hg true (fun i hi => by rw [h i hi]; exact dir_refl _ _)

def push (s : Finset Nat) (k : Nat) (g : Gate) : Finset Nat :=
  if k ∈ s then s.erase k ∪ deps g else s

def clashes (s : Finset Nat) (k : Nat) (g : Gate) : Finset Nat :=
  if k ∈ s then s.erase k ∩ deps g else ∅

theorem push_order {s : Finset Nat} {k : Nat} {g : Gate} (hg : good g) (p : Values)
    (hc : clashes s k g = ∅) :
    ∃ q : Values, ∀ x y, Ordered (push s k g) q x y → Ordered s p (upd k g x) (upd k g y) := by
  by_cases hk : k ∈ s
  · refine ⟨fun i => if i ∈ deps g then sgn g (p k) else p i, ?_⟩
    intro x y hp i hi
    by_cases hik : i = k
    · subst i
      simpa [upd] using gval_dir g hg (p k) (fun j hj => by
        have hh := hp j (by simp [push, hk, hj]); simpa only [if_pos hj] using hh)
    · have hir : i ∈ s.erase k := mem_erase.mpr ⟨hik, hi⟩
      have hid : i ∉ deps g := by
        intro hh
        have hm : i ∈ clashes s k g := by
          rw [clashes, if_pos hk]
          exact mem_inter.mpr ⟨hir, hh⟩
        rw [hc] at hm
        exact notMem_empty i hm
      have hh := hp i (by simp [push, hk, hir])
      simpa only [upd, if_neg hik, if_neg hid] using hh
  · refine ⟨p, ?_⟩
    intro x y h i hi
    have hik : i ≠ k := by rintro rfl; exact hk hi
    simpa [upd, hik] using h i (by simpa [push, hk] using hi)

theorem push_eq {s : Finset Nat} {k : Nat} {g : Gate} (hg : good g) {x y : Values}
    (h : ∀ i ∈ push s k g, x i = y i) : ∀ i ∈ s, upd k g x i = upd k g y i := by
  intro i hi
  by_cases hik : i = k
  · subst i
    simp only [upd, if_pos rfl]
    apply gval_eq g hg
    intro j hj
    exact h j (by simp [push, hi, hj])
  · simp only [upd, if_neg hik]
    apply h i
    by_cases hk : k ∈ s <;> simp [push, hk, hik, hi]

theorem signed_push {s : Finset Nat} {k : Nat} {g : Gate} {f : Values → Bool} (hg : good g)
    (hc : clashes s k g = ∅) (hf : Signed s f) : Signed (push s k g) (fun x => f (upd k g x)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := push_order hg p hc
  exact ⟨q, fun x y h => hp _ _ (hq _ _ h)⟩

theorem split_collision {s : Finset Nat} {k w : Nat} {g : Gate} {f : Values → Bool}
    (hg : good g) (hc : clashes s k g = {w}) (hf : Signed s f) :
    Split (push s k g) (fun x => f (upd k g x)) := by
  have hk : k ∈ s := by
    by_contra hn
    simp [clashes, hn] at hc
  have hw : w ∈ s.erase k ∩ deps g := by
    have hw0 : w ∈ clashes s k g := by rw [hc]; exact mem_singleton_self w
    rwa [clashes, if_pos hk] at hw0
  have hw' : w ∈ push s k g := by simp [push, hk, (mem_inter.mp hw).2]
  obtain ⟨p, hp⟩ := hf
  refine ⟨{w}, (push s k g).erase w, by simp, by simp [hw'], fun x => x w,
    ⟨fun _ => true, fun x y h => h w (by simp)⟩,
    fun i => if i ∈ deps g then sgn g (p k) else p i, ?_⟩
  intro x y h he
  apply hp
  change x w = y w at he
  intro i hi
  by_cases hik : i = k
  · subst i
    simp only [upd, if_pos rfl]
    apply gval_dir g hg (p k)
    intro j hj
    by_cases hjw : j = w
    · subst j; rw [he]; exact dir_refl _ _
    · have hm : j ∈ (push s k g).erase w := by simp [push, hk, hj, hjw]
      simpa only [if_pos hj] using h j hm
  · have hir : i ∈ s.erase k := mem_erase.mpr ⟨hik, hi⟩
    simp only [upd, if_neg hik]
    by_cases hiw : i = w
    · subst i; rw [he]; exact dir_refl _ _
    · have hn : i ∉ deps g := by
        intro hD
        have hc' : i ∈ clashes s k g := by rw [clashes, if_pos hk]; exact mem_inter.mpr ⟨hir,hD⟩
        rw [hc, mem_singleton] at hc'
        exact hiw hc'
      have hm : i ∈ (push s k g).erase w := by simp [push, hk, hir, hiw]
      simpa only [if_neg hn] using h i hm

theorem push_disjoint {a b : Finset Nat} {k : Nat} {g : Gate} (hab : Disjoint a b)
    (hc : clashes (a ∪ b) k g = ∅) :
    Disjoint (push a k g) (push b k g) ∧ push a k g ∪ push b k g = push (a ∪ b) k g ∧
      clashes a k g = ∅ ∧ clashes b k g = ∅ := by
  classical
  have hz (i : Nat) : ¬ (i ∈ a ∧ i ∈ b) := fun h => disjoint_left.mp hab h.1 h.2
  have hen (i : Nat) : i ∉ clashes (a ∪ b) k g := by simp [hc]
  constructor
  · rw [disjoint_left]
    intro i hi hj
    by_cases ha : k ∈ a <;> by_cases hb : k ∈ b
    · exact hz k ⟨ha, hb⟩
    · have hn := hen i
      simp only [push, ha, hb, if_true, if_false, mem_union, mem_erase] at hi hj
      exact hi.elim (fun h => hz i ⟨h.2, hj⟩) (fun h => hn (by
        have : i ≠ k := fun eq => hb (eq ▸ hj)
        simp [clashes, ha, this, hj, h]))
    · have hn := hen i
      simp only [push, ha, hb, if_true, if_false, mem_union, mem_erase] at hi hj
      exact hj.elim (fun h => hz i ⟨hi, h.2⟩) (fun h => hn (by
        have : i ≠ k := fun eq => ha (eq ▸ hi)
        simp [clashes, hb, this, hi, h]))
    · exact hz i ⟨by simpa [push, ha] using hi, by simpa [push, hb] using hj⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i
      by_cases ha : k ∈ a <;> by_cases hb : k ∈ b <;>
        by_cases he : i = k <;> simp_all [push] <;> tauto
    · apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      apply hen i
      by_cases hk : k ∈ a
      · have hh : i ≠ k ∧ i ∈ a ∧ i ∈ deps g := by simpa [clashes, hk] using hi
        simp [clashes, hk, hh.1, hh.2.1, hh.2.2]
      · simpa [clashes, hk] using hi
    · apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      apply hen i
      by_cases hk : k ∈ b
      · have hh : i ≠ k ∧ i ∈ b ∧ i ∈ deps g := by simpa [clashes, hk] using hi
        simp [clashes, hk, hh.1, hh.2.1, hh.2.2]
      · simpa [clashes, hk] using hi

theorem split_push {s : Finset Nat} {k : Nat} {g : Gate} {f : Values → Bool} (hg : good g)
    (hc : clashes s k g = ∅) (hf : Split s f) : Split (push s k g) (fun x => f (upd k g x)) := by
  obtain ⟨a,b,hab,rfl,h,hA,p,hB⟩ := hf
  obtain ⟨hd,he,ha,hb⟩ := push_disjoint hab hc
  obtain ⟨q,hq⟩ := push_order hg p hb
  exact ⟨_, _, hd, he, _, signed_push hg ha hA, q, fun x y hx he' => hB _ _ (hq _ _ hx) he'⟩

theorem state_push {s : Finset Nat} {k d : Nat} {g : Gate} {f : Values → Bool} (hg : good g)
    (hf : State s d f) : State (push s k g) (d + (clashes s k g).card) (fun x => f (upd k g x)) := by
  refine ⟨fun x y h => hf.1 _ _ (push_eq hg h), ?_, ?_⟩
  · intro h
    apply signed_push hg (card_eq_zero.mp (by omega))
    exact hf.2.1 (by omega)
  · intro h
    by_cases hc : (clashes s k g).card = 0
    · rcases hf.2.2 (by omega) with hh | hh
      · exact Or.inl (signed_push hg (card_eq_zero.mp hc) hh)
      · exact Or.inr (split_push hg (card_eq_zero.mp hc) hh)
    · obtain ⟨w,hw⟩ := card_eq_one.mp (show (clashes s k g).card = 1 by omega)
      exact Or.inr (split_collision hg hw (hf.2.1 (by omega)))

def credit (g : Gate) : Nat := if neg g then 0 else 1

def budget (gs : List Gate) : Nat := (gs.map credit).sum

theorem push_card {s : Finset Nat} {k : Nat} {g : Gate} (hg : good g) :
    (push s k g).card + (clashes s k g).card ≤ s.card + credit g := by
  by_cases hk : k ∈ s
  · unfold push clashes
    rw [if_pos hk, if_pos hk, card_union_add_card_inter]
    have he := card_erase_add_one hk
    have hh := deps_card g hg
    unfold credit
    cases hn : neg g <;> simp [hn] at hh ⊢ <;> omega
  · simp [push, clashes, hk]

def Back (n : Nat) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j

def execute : Nat → List Gate → Values → Values
  | _, [], x => x
  | n, g :: rest, x => execute (n + 1) rest (upd n g x)

theorem execute_append (n : Nat) (gs hs : List Gate) (x : Values) :
    execute n (gs ++ hs) x = execute (n + gs.length) hs (execute n gs x) := by
  induction gs generalizing n x with
  | nil => simp [execute]
  | cons g gs ih =>
    simp only [List.cons_append, execute, List.length_cons]
    rw [ih, show n + 1 + gs.length = n + (gs.length + 1) by omega]

theorem eliminate (n : Nat) (gs : List Gate) (hB : Back n gs) (hG : ∀ g ∈ gs, good g)
    (s : Finset Nat) (hs : ∀ i ∈ s, i < n + gs.length) (d : Nat)
    (f : Values → Bool) (hf : State s d f) :
    ∃ t : Finset Nat, ∃ e : Nat, (∀ i ∈ t, i < n) ∧
      t.card + e ≤ s.card + d + budget gs ∧
      State t e (fun x => f (execute n gs x)) := by
  induction gs using List.reverseRecOn generalizing s d f with
  | nil => exact ⟨s,d,by simpa using hs,by simp [budget],hf⟩
  | append_singleton gs g ih =>
    have hb0 : Back n gs := by
      intro j hj i hi
      exact hB j (by simp; omega) i (by simpa [List.getElem_append_left hj] using hi)
    have hb1 : ∀ i ∈ deps g, i < n + gs.length := by
      intro i hi
      apply hB gs.length (by simp) i
      simpa using actual_sub g hi
    have hg := hG g (by simp)
    let k := n + gs.length
    have hb2 : ∀ i ∈ push s k g, i < k := by
      intro i hi
      have h0 (hs' : i ∈ s) (hn' : i ≠ k) : i < k := by
        have hh := hs i hs'
        simp [k] at hn' ⊢
        simp at hh
        omega
      by_cases hk : k ∈ s
      · rw [push, if_pos hk, mem_union] at hi
        rcases hi with he | he
        · exact h0 (mem_of_mem_erase he) (ne_of_mem_erase he)
        · exact hb1 _ he
      · rw [push, if_neg hk] at hi
        exact h0 hi (by rintro rfl; exact hk hi)
    obtain ⟨t,e,ht,hcard,he⟩ := ih hb0 (fun a ha => hG a (by simp [ha])) _ hb2 _
      _ (state_push (k := k) hg hf)
    refine ⟨t,e,ht,?_,?_⟩
    · have hell := push_card (s := s) (k := k) hg
      simp only [budget, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      unfold budget at hcard
      omega
    · simpa [execute_append, execute, k] using he

def listValues (xs : List Bool) : Values := fun i => xs.getD i false

def addValue (xs : List Bool) (g : Gate) : List Bool := xs ++ [gval g (listValues xs)]

theorem add_length (xs : List Bool) (g : Gate) : (addValue xs g).length = xs.length + 1 := by
  simp [addValue]

theorem add_eval (xs : List Bool) (g : Gate) :
    listValues (addValue xs g) = upd xs.length g (listValues xs) := by
  funext i
  by_cases hi : i < xs.length
  · have h1 : i < (xs ++ [gval g (listValues xs)]).length := by simp; omega
    simp only [listValues, addValue, upd, if_neg (show i ≠ xs.length by omega)]
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
  · by_cases he : i = xs.length
    · subst i
      simp [listValues, addValue, upd, List.getD_eq_getElem _ _ (by simp :
        xs.length < (xs ++ [gval g (listValues xs)]).length), List.getElem_append_right]
    · have h0 : xs.length ≤ i := by omega
      have h1 : (xs ++ [gval g (listValues xs)]).length ≤ i := by simp; omega
      simp only [listValues, addValue, upd, if_neg he]
      rw [List.getD_eq_default _ _ h0, List.getD_eq_default _ _ h1]

theorem exec_eval (n : Nat) (gs : List Gate) (xs : List Bool) (hn : xs.length = n) :
    execute n gs (listValues xs) = listValues (gs.foldl addValue xs) := by
  induction gs generalizing n xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [execute, List.foldl_cons]
    rw [← hn, ← add_eval, ih _ _ (add_length xs g)]

theorem exec_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl addValue xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, add_length, List.length_cons]; omega

theorem budget_length (gs : List Gate) :
    budget gs + PEqualNP.NotBracket.notCount ⟨gs,0⟩ = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [budget, List.map_cons, List.sum_cons, PEqualNP.NotBracket.notCount,
      List.length_cons, List.filter_cons] at ih ⊢
    cases g with
    | mk op l => cases op <;> simp [credit, neg] <;> omega

end PEqualNP.Outside.L_meta_130826

namespace PEqualNP.Outside.L_meta_130826.Cut

abbrev table (r c : Fin 6) : Bool := Nat.testBit 7938485736 (6 * r.val + c.val)

abbrev rowMix (r s : Fin 6) : Prop :=
  ∃ c d : Fin 6,
    table r c = true ∧ table s c = false ∧ table r d = false ∧ table s d = true

abbrev colMix (c d : Fin 6) : Prop :=
  ∃ r s : Fin 6,
    table r c = true ∧ table r d = false ∧ table s c = false ∧ table s d = true

abbrev colInCut (c₀ c : Fin 6) : Prop := c = c₀ ∨ colMix c₀ c

abbrev rowCutWitness (r₀ r c d : Fin 6) : Prop :=
  table r₀ c = true ∧ table r c = false ∧ table r₀ d = false ∧ table r d = true

theorem rowsDistinct : ∀ r s : Fin 6, r ≠ s → ∃ c : Fin 6, table r c ≠ table s c := by
  decide +kernel

theorem colsDistinct : ∀ c d : Fin 6, c ≠ d → ∃ r : Fin 6, table r c ≠ table r d := by
  decide +kernel

theorem rowsHavePeer : ∀ r : Fin 6, ∃ s : Fin 6, rowMix r s := by
  decide +kernel

theorem colsHavePeer : ∀ c : Fin 6, ∃ d : Fin 6, colMix c d := by
  decide +kernel

theorem rowMix_ne {r s : Fin 6} (h : rowMix r s) : r ≠ s := by
  rintro rfl
  obtain ⟨c, _, hc, hc', _, _⟩ := h
  exact Bool.false_ne_true (hc'.symm.trans hc)

theorem colMix_ne {c d : Fin 6} (h : colMix c d) : c ≠ d := by
  rintro rfl
  obtain ⟨r, _, hr, hr', _, _⟩ := h
  exact Bool.false_ne_true (hr'.symm.trans hr)

-- Even the peer row can be chosen before the omitted column is known.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem uniformRowCut :
    ∀ r₀ : Fin 6, ∃ r : Fin 6, ∀ c₀ : Fin 6, ∃ c d : Fin 6,
      colInCut c₀ c ∧ colInCut c₀ d ∧ rowCutWitness r₀ r c d := by
  decide +kernel

theorem rowCut (r₀ c₀ : Fin 6) :
    ∃ r c d : Fin 6, r ≠ r₀ ∧ rowMix r₀ r ∧
      colInCut c₀ c ∧ colInCut c₀ d ∧ rowCutWitness r₀ r c d := by
  obtain ⟨r, hr⟩ := uniformRowCut r₀
  obtain ⟨c, d, hc, hd, hv⟩ := hr c₀
  have hm : rowMix r₀ r := ⟨c, d, hv⟩
  exact ⟨r, c, d, (rowMix_ne hm).symm, hm, hc, hd, hv⟩

private theorem wireEdge {out : Bool → Bool} {x y : Bool}
    (ordered : x = true → y = true) (differs : out x ≠ out y) : x = false ∧ y = true := by
  cases x <;> cases y <;> simp_all

-- A shared monotone wire sees no active row at r₀, and sees an additional
-- active row at an incomparable peer. Every relevant outside input is fixed,
-- so the same unary output map must work in both columns of the witness.
theorem noSingleWire (r₀ c₀ : Fin 6) (wire : Fin 6 → Fin 6 → Bool)
    (out : Bool → Bool)
    (ordered : ∀ r c, rowMix r₀ r → colInCut c₀ c → wire r₀ c = true → wire r c = true)
    (rep : ∀ r c, (r = r₀ ∨ rowMix r₀ r) → colInCut c₀ c → out (wire r c) = table r c) :
    False := by
  obtain ⟨r, c, d, _, hr, hc, hd, h₁, h₂, h₃, h₄⟩ := rowCut r₀ c₀
  have hc₀ := (rep r₀ c (Or.inl rfl) hc).trans h₁
  have hc₁ := (rep r c (Or.inr hr) hc).trans h₂
  have hd₀ := (rep r₀ d (Or.inl rfl) hd).trans h₃
  have hd₁ := (rep r d (Or.inr hr) hd).trans h₄
  have ec := wireEdge (out := out) (ordered r c hr hc) (fun eq => Bool.false_ne_true
    (hc₁.symm.trans (eq.symm.trans hc₀)))
  have ed := wireEdge (out := out) (ordered r d hr hd) (fun eq => Bool.false_ne_true
    (hd₀.symm.trans (eq.trans hd₁)))
  have eq := congrArg out (ec.1.trans ed.1.symm)
  exact Bool.false_ne_true (hd₀.symm.trans (eq.symm.trans hc₀))

end PEqualNP.Outside.L_meta_130826.Cut
namespace PEqualNP.Outside.L_meta_130826

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset

def sample (r c : Fin 6) : Values := fun i => decide (i = r.val ∨ i = 6 + c.val)

theorem sample_eq_lists : ∀ (r c : Fin 6) (i : Fin 12),
    sample r c i.val = listValues (oneEach r c) i.val := by decide +kernel

theorem sample_eq_listValues (r c : Fin 6) : sample r c = listValues (oneEach r c) := by
  funext i
  by_cases hi : i < 12
  · exact sample_eq_lists r c ⟨i,hi⟩
  · have hl : 12 = (oneEach r c).length := by simp [oneEach]
    have hr : i ≠ r.val := by have := r.isLt; omega
    have hc : i ≠ 6 + c.val := by have := c.isLt; omega
    simp only [sample, listValues, hr, hc, or_false, decide_false]
    rw [List.getD_eq_default _ _ (show (oneEach r c).length ≤ i by omega)]

theorem row_eq {r r' c : Fin 6} {i : Nat} (h : i ≠ r.val) (h' : i ≠ r'.val) :
    sample r c i = sample r' c i := by simp [sample, h, h']

theorem col_eq {r c c' : Fin 6} {i : Nat} (h : i ≠ 6+c.val) (h' : i ≠ 6+c'.val) :
    sample r c i = sample r c' i := by simp [sample, h, h']

def Realizes (f : Values → Bool) : Prop := ∀ r c : Fin 6, f (sample r c) = Cut.table r c

theorem at_most_one_row {f : Values → Bool} {s : Finset Nat}
    (hf : Realizes f) (hs : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y)
    {r r' : Fin 6} (h : r.val ∉ s) (h' : r'.val ∉ s) : r = r' := by
  by_contra he
  obtain ⟨c, hc⟩ := Cut.rowsDistinct r r' he
  apply hc
  rw [← hf, ← hf]
  exact hs _ _ (fun i hi => row_eq (by rintro rfl; exact h hi) (by rintro rfl; exact h' hi))

theorem at_most_one_col {f : Values → Bool} {s : Finset Nat}
    (hf : Realizes f) (hs : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y)
    {c c' : Fin 6} (h : 6+c.val ∉ s) (h' : 6+c'.val ∉ s) : c = c' := by
  by_contra he
  obtain ⟨r, hr⟩ := Cut.colsDistinct c c' he
  apply hr
  rw [← hf, ← hf]
  exact hs _ _ (fun i hi => col_eq (by rintro rfl; exact h hi) (by rintro rfl; exact h' hi))

theorem omissions {f : Values → Bool} {s : Finset Nat}
    (hf : Realizes f) (hs : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    10 ≤ s.card ∧ (s.card ≤ 10 → ∃ r c : Fin 6, r.val ∉ s ∧ 6+c.val ∉ s) := by
  classical
  let a := (range 6) \ s
  let b := (range 12 \ range 6) \ s
  have ha : a.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi0 : i < 6 ∧ i ∉ s := by simpa [a] using hi
    have hj0 : j < 6 ∧ j ∉ s := by simpa [a] using hj
    exact congrArg Fin.val (at_most_one_row hf hs (r := ⟨i,hi0.1⟩) (r' := ⟨j,hj0.1⟩) hi0.2 hj0.2)
  have b_mem (i : Nat) : i ∈ b ↔ i < 12 ∧ 6 ≤ i ∧ i ∉ s := by simp [b, and_assoc]
  have hb : b.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi12,hi6,hiS⟩ := (b_mem i).mp hi
    obtain ⟨hj12,hj6,hjS⟩ := (b_mem j).mp hj
    let c : Fin 6 := ⟨i-6,by omega⟩
    let d : Fin 6 := ⟨j-6,by omega⟩
    have hic : 6+c.val = i := by dsimp [c]; omega
    have hjd : 6+d.val = j := by dsimp [d]; omega
    have he := at_most_one_col hf hs (c := c) (c' := d) (hic ▸ hiS) (hjd ▸ hjS)
    rw [← hic, ← hjd, he]
  have hc : range 12 ⊆ (s ∪ a) ∪ b := by
    intro i hi
    have h0 := mem_range.mp hi
    by_cases hiS : i ∈ s
    · exact mem_union_left _ (mem_union_left _ hiS)
    · by_cases h6 : i < 6
      · exact mem_union_left _ (mem_union_right _ (by simp [a, h6, hiS]))
      · exact mem_union_right _ ((b_mem i).mpr ⟨h0, by omega, hiS⟩)
  have hd : 12 ≤ s.card + a.card + b.card := by
    calc
      12 = (range 12).card := by simp
      _ ≤ ((s ∪ a) ∪ b).card := card_le_card hc
      _ ≤ (s ∪ a).card + b.card := card_union_le _ _
      _ ≤ s.card + a.card + b.card := Nat.add_le_add_right (card_union_le _ _) _
  refine ⟨by omega, fun hh => ?_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < b.card by omega)
  have hi0 : i < 6 ∧ i ∉ s := by simpa [a] using hi
  obtain ⟨hj12,hj6,hjS⟩ := (b_mem j).mp hj
  exact ⟨⟨i,hi0.1⟩,⟨j-6,by omega⟩,hi0.2,by simpa [Nat.add_sub_of_le hj6] using hjS⟩

theorem ordered_eq {s : Finset Nat} {p x y : Values} (h : ∀ i ∈ s, x i = y i) : Ordered s p x y :=
  fun i hi => by rw [h i hi]; exact dir_refl _ _

theorem one_change {s : Finset Nat} {p x y : Values} {i : Nat}
    (h : ∀ j ∈ s, j ≠ i → x j = y j) (hx : x i = false) (hy : y i = true) :
    if p i then Ordered s p x y else Ordered s p y x := by
  split
  · rename_i hp
    intro j hj
    by_cases he : j = i
    · subst j; simp [direction, hp, hx, hy]
    · rw [h j hj he]; exact dir_refl _ _
  · rename_i hp
    intro j hj
    by_cases he : j = i
    · subst j; simp [direction, hp, hx, hy]
    · rw [h j hj he]; exact dir_refl _ _

theorem signed_change {s : Finset Nat} {p x y : Values} {i : Nat} {f : Values → Bool}
    (hf : ∀ x y, Ordered s p x y → f x ≤ f y)
    (h : ∀ j ∈ s, j ≠ i → x j = y j) (hx : x i = false) (hy : y i = true) :
    direction (p i) (f x) (f y) := by
  have hm := one_change (p := p) h hx hy
  by_cases hpi : p i = true
  · rw [direction, if_pos hpi]
    rw [if_pos hpi] at hm
    exact hf _ _ hm
  · rw [direction, if_neg hpi]
    rw [if_neg hpi] at hm
    exact hf _ _ hm

theorem signed_row {s : Finset Nat} {p : Values} {f : Values → Bool}
    (hf : ∀ x y, Ordered s p x y → f x ≤ f y) {r₀ r : Fin 6}
    (h₀ : r₀.val ∉ s) (hr : r ≠ r₀) (c : Fin 6) :
    direction (p r.val) (f (sample r₀ c)) (f (sample r c)) := by
  refine signed_change hf (fun i hi he => row_eq (by rintro rfl; exact h₀ hi) he) ?_ ?_
  · have hh := r.isLt
    simp [sample, show r.val ≠ r₀.val by exact fun h => hr (Fin.ext h), show r.val ≠ 6+c.val by omega]
  · simp [sample]

theorem signed_col {s : Finset Nat} {p : Values} {f : Values → Bool}
    (hf : ∀ x y, Ordered s p x y → f x ≤ f y) {c₀ c : Fin 6}
    (h₀ : 6+c₀.val ∉ s) (hc : c ≠ c₀) (r : Fin 6) :
    direction (p (6+c.val)) (f (sample r c₀)) (f (sample r c)) := by
  refine signed_change hf (fun i hi he => col_eq (by rintro rfl; exact h₀ hi) he) ?_ ?_
  · have hh := r.isLt
    simp [sample, show 6+c.val ≠ r.val by omega, show c.val ≠ c₀.val by exact fun h => hc (Fin.ext h)]
  · simp [sample]

theorem row_conflict {f : Values → Bool} (hf : Realizes f) {r₀ r : Fin 6}
    (hm : Cut.rowMix r₀ r) (p : Bool)
    (ho : ∀ c, direction p (f (sample r₀ c)) (f (sample r c))) : False := by
  obtain ⟨c,d,hc,hc',hd,hd'⟩ := hm
  have h1 := ho c
  have h2 := ho d
  rw [hf r₀ c, hf r c, hc, hc'] at h1
  rw [hf r₀ d, hf r d, hd, hd'] at h2
  cases p <;> simp [direction, Bool.le_iff_imp] at h1 h2

theorem col_conflict {f : Values → Bool} (hf : Realizes f) {c₀ c : Fin 6}
    (hm : Cut.colMix c₀ c) (p : Bool)
    (ho : ∀ r, direction p (f (sample r c₀)) (f (sample r c))) : False := by
  obtain ⟨r,s,hr,hr',hs,hs'⟩ := hm
  have h1 := ho r
  have h2 := ho s
  rw [hf r c₀, hf r c, hr, hr'] at h1
  rw [hf s c₀, hf s c, hs, hs'] at h2
  cases p <;> simp [direction, Bool.le_iff_imp] at h1 h2

theorem some_omission {s : Finset Nat} (hs : s.card ≤ 11) :
    (∃ r : Fin 6, r.val ∉ s) ∨ ∃ c : Fin 6, 6+c.val ∉ s := by
  by_contra h
  push_neg at h
  have hh : range 12 ⊆ s := by
    intro i hi
    have hlt := mem_range.mp hi
    by_cases h6 : i < 6
    · exact h.1 ⟨i,h6⟩
    · let c : Fin 6 := ⟨i-6,by omega⟩
      have hc := h.2 c
      simpa [c, Nat.add_sub_of_le (show 6 ≤ i by omega)] using hc
  have hc := card_le_card hh
  simp at hc
  omega

theorem signed_impossible {s : Finset Nat} {f : Values → Bool}
    (hf : Realizes f) (hc : s.card ≤ 11) (hs : Signed s f) : False := by
  obtain ⟨p,hp⟩ := hs
  rcases some_omission hc with ⟨r₀,hr₀⟩ | ⟨c₀,hc₀⟩
  · obtain ⟨r,hr⟩ := Cut.rowsHavePeer r₀
    exact row_conflict hf hr _ (signed_row hp hr₀ (Cut.rowMix_ne hr).symm)
  · obtain ⟨c,hc⟩ := Cut.colsHavePeer c₀
    exact col_conflict hf hc _ (signed_col hp hc₀ (Cut.colMix_ne hc).symm)

theorem slice_eq {b : Finset Nat} {p : Values} {f w : Values → Bool}
    (hf : ∀ x y, Ordered b p x y → w x = w y → f x ≤ f y)
    {x y : Values} (h : ∀ i ∈ b, x i = y i) (h' : w x = w y) : f x = f y :=
  le_antisymm (hf _ _ (ordered_eq h) h') (hf _ _ (ordered_eq (fun i hi => (h i hi).symm)) h'.symm)

theorem same_low_bit (p u v x y : Bool) (h : direction p u v) (h' : direction p x y)
    (hne : u ≠ v) (hne' : x ≠ y) : u = x := by
  cases p <;> cases u <;> cases v <;> cases x <;> cases y <;> simp_all [direction, Bool.le_iff_imp]

theorem split_impossible {s : Finset Nat} {f : Values → Bool} (hf : Realizes f)
    (hS : Split s f) {r₀ c₀ : Fin 6} (hr₀ : r₀.val ∉ s) (hc₀ : 6+c₀.val ∉ s) : False := by
  obtain ⟨a,b,hab,rfl,w,⟨q,hq⟩,p,hp⟩ := hS
  have hra : r₀.val ∉ a := fun h => hr₀ (mem_union_left _ h)
  have hca : 6+c₀.val ∉ a := fun h => hc₀ (mem_union_left _ h)
  have hrb : r₀.val ∉ b := fun h => hr₀ (mem_union_right _ h)
  have hcb : 6+c₀.val ∉ b := fun h => hc₀ (mem_union_right _ h)
  have ra (r : Fin 6) (hm : Cut.rowMix r₀ r) : r.val ∈ a := by
    by_contra hn
    have ho (x y : Values) (hb : Ordered b p x y) (he : ∀ i ∈ a, x i = y i) : f x ≤ f y := by
      apply hp _ _ hb
      exact le_antisymm (hq _ _ (ordered_eq he)) (hq _ _ (ordered_eq (fun i hi => (he i hi).symm)))
    apply row_conflict hf hm (p r.val)
    intro c
    have he (i : Nat) (hi : i ∈ a) : sample r₀ c i = sample r c i :=
      row_eq (by rintro rfl; exact hra hi) (by rintro rfl; exact hn hi)
    have h₁ : sample r₀ c r.val = false := by
      have he' := r.isLt
      simp [sample, show r.val ≠ r₀.val from fun h => Cut.rowMix_ne hm (Fin.ext h).symm,
        show r.val ≠ 6+c.val by omega]
    have h₂ : sample r c r.val = true := by simp [sample]
    have h₃ := one_change (p := p) (s := b) (fun i hi hh =>
      row_eq (by rintro rfl; exact hrb hi) hh) h₁ h₂
    by_cases hpr : p r.val = true
    · rw [direction, if_pos hpr]
      rw [if_pos hpr] at h₃
      exact ho _ _ h₃ he
    · rw [direction, if_neg hpr]
      rw [if_neg hpr] at h₃
      exact ho _ _ h₃ (fun i hi => (he i hi).symm)
  have cb (c : Fin 6) (hm : Cut.colInCut c₀ c) : 6+c.val ∉ b := by
    rcases hm with rfl | hm
    · exact hcb
    by_contra hb
    have hn := fun ha => disjoint_left.mp hab ha hb
    apply col_conflict hf hm (p (6+c.val))
    intro r
    have he (i : Nat) (hi : i ∈ a) : sample r c₀ i = sample r c i :=
      col_eq (by rintro rfl; exact hca hi) (by rintro rfl; exact hn hi)
    have hew : w (sample r c₀) = w (sample r c) := le_antisymm
      (hq _ _ (ordered_eq he)) (hq _ _ (ordered_eq (fun i hi => (he i hi).symm)))
    have h₁ : sample r c₀ (6+c.val) = false := by
      have he' := r.isLt
      simp [sample, show c.val ≠ c₀.val from fun h => Cut.colMix_ne hm (Fin.ext h).symm,
        show 6+c.val ≠ r.val by omega]
    have h₂ : sample r c (6+c.val) = true := by simp [sample]
    have h₃ := one_change (p := p) (s := b) (fun i hi hh =>
      col_eq (by rintro rfl; exact hcb hi) hh) h₁ h₂
    by_cases hpc : p (6+c.val) = true
    · rw [direction, if_pos hpc]
      rw [if_pos hpc] at h₃
      exact hp _ _ h₃ hew
    · rw [direction, if_neg hpc]
      rw [if_neg hpc] at h₃
      exact hp _ _ h₃ hew.symm
  obtain ⟨r,c,d,hr,hm,hc,hd,h1,h2,h3,h4⟩ := Cut.rowCut r₀ c₀
  have hrb' : r.val ∉ b := fun hb => disjoint_left.mp hab (ra r hm) hb
  have allZero (i : Fin 6) (hi : i.val ∉ b) (j : Fin 6) (hj : 6+j.val ∉ b)
      (k : Nat) (hk : k ∈ b) : sample i j k = false := by
    simp [sample, show k ≠ i.val by rintro rfl; exact hi hk,
      show k ≠ 6+j.val by rintro rfl; exact hj hk]
  have eqB (i j : Fin 6) (hi : i.val ∉ b) (hj : j.val ∉ b) (u v : Fin 6)
      (hu : Cut.colInCut c₀ u) (hv : Cut.colInCut c₀ v) (k : Nat) (hk : k ∈ b) :
      sample i u k = sample j v k := (allZero i hi u (cb u hu) k hk).trans (allZero j hj v (cb v hv) k hk).symm
  have diff (i j : Fin 6) (hi : i.val ∉ b) (hj : j.val ∉ b) (u v : Fin 6)
      (hu : Cut.colInCut c₀ u) (hv : Cut.colInCut c₀ v)
      (hn : Cut.table i u ≠ Cut.table j v) : w (sample i u) ≠ w (sample j v) := by
    intro he
    apply hn
    rw [← hf i u, ← hf j v]
    exact slice_eq hp (eqB i j hi hj u v hu hv) he
  have wa := signed_row hq hra hr c
  have wb := signed_row hq hra hr d
  have wac := diff r₀ r hrb hrb' c c hc hc (by simp [h1,h2])
  have wbd := diff r₀ r hrb hrb' d d hd hd (by simp [h3,h4])
  have eq := same_low_bit _ _ _ _ _ wa wb wac wbd
  exact diff r₀ r₀ hrb hrb c d hc hd (by simp [h1,h3]) eq

end PEqualNP.Outside.L_meta_130826

namespace PEqualNP.Outside.L_meta_130826.Mono

-- Lower-bound proof ported from lean/PEqualNP/Outside/V_meta_124285__k17.lean
-- at 8eca1c8f397ebdac1de7a32609375ec9b0a6b5d3; witness and upper-bound statement omitted.

namespace Group4.Fanout

open Finset
open Relation
open scoped BigOperators

structure OrderedCircuit (N : Nat) where
  input : Finset (Fin N)
  parents : Fin N → Finset (Fin N)
  isOr : Fin N → Bool
  inputParents : ∀ w ∈ input, parents w = ∅
  parentsCard : ∀ w ∉ input, (parents w).card = 2
  earlier : ∀ {w v}, v ∈ parents w → v < w
  value : Finset (Fin N) → Fin N → Bool
  inputValue : ∀ P w, w ∈ input → value P w = decide (w ∈ P)
  gateValue : ∀ P w, w ∉ input → value P w =
    if isOr w then decide (∃ v ∈ parents w, value P v = true)
    else decide (∀ v ∈ parents w, value P v = true)

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

def users (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => x ∈ D.parents w

def outdeg (x : Fin N) : Nat := (D.users x).card

theorem mem_users {v w : Fin N} : w ∈ D.users v ↔ v ∈ D.parents w := by
  simp [users]

def orStep (v w : Fin N) : Prop :=
  D.users v = {w} ∧ D.isOr w = true

abbrev orPath := ReflTransGen D.orStep

def OrEnd (v w : Fin N) : Prop :=
  D.orPath v w ∧ ¬ ∃ z, D.orStep w z

theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
    z = w := by
  have h := (D.mem_users).mpr hz
  rwa [hx, mem_singleton] at h

theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
  D.earlier (D.successor_parent h)

theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
  D.unique_user hw.1 (D.successor_parent hz)

theorem path_le {v w : Fin N} (h : D.orPath v w) : v ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (D.successor_lt hs))

theorem find_end (v : Fin N) : ∃ w, D.OrEnd v w := by
  induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
  | h v ih =>
    by_cases next : ∃ z, D.orStep v z
    · obtain ⟨z, hz⟩ := next
      have lt := D.successor_lt hz
      have hlt : N - z.val < N - v.val := by
        have hzN := z.isLt
        change v.val < z.val at lt
        omega
      obtain ⟨w, hp, hf⟩ := ih z hlt
      exact ⟨w, hp.head hz, hf⟩
    · exact ⟨v, .refl, next⟩

theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → a = w ∨ ∃ b, D.orStep a b := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact Or.inr ⟨_, hst⟩
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
    ∀ a, D.orPath v a → D.orPath a w := by
  obtain ⟨p, stop⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl =>
    intro a pa
    rcases pa.cases_head with h | ⟨b, wb, _⟩
    · subst a
      exact .refl
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst htail ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact htail.head hst
    · rw [D.successor_eq hst hb] at ba
      exact ih a ba

theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (h : ∀ v ∈ D.parents w, D.value P v = D.value Q v) :
    D.value P w = D.value Q w := by
  rw [D.gateValue P w hw, D.gateValue Q w hw]
  split_ifs
  · congr 1
    apply propext
    exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
  · congr 1
    apply propext
    exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])

theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (ha : ∃ v ∈ D.parents w, D.value P v = true)
    (hall : D.isOr w = false → ∀ v ∈ D.parents w, D.value P v = true) :
    D.value P w = true := by
  rw [D.gateValue P w hw]
  cases hwop : D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha

theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
    D.value P w = true → D.value Q w = true := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro yes
    by_cases hw : w ∈ D.input
    · simp only [D.inputValue _ _ hw, decide_eq_true_eq] at yes ⊢
      exact h yes
    · rw [D.gateValue P w hw] at yes
      rw [D.gateValue Q w hw]
      cases form : D.isOr w
      · simp [form] at yes ⊢
        exact fun v hv => ih v (D.earlier hv) (yes v hv)
      · simp [form] at yes ⊢
        obtain ⟨v, hv, hv'⟩ := yes
        exact ⟨v, hv, ih v (D.earlier hv) hv'⟩

theorem value_zero (w : Fin N) : D.value ∅ w = false := by
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    by_cases hw : w ∈ D.input
    · simp [D.inputValue _ _ hw]
    · rw [D.gateValue ∅ w hw]
      obtain ⟨a, ah⟩ := card_pos.mp (by rw [D.parentsCard w hw]; decide : 0 < (D.parents w).card)
      cases form : D.isOr w
      · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
        exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
      · simp only [ite_true, decide_eq_false_iff_not]
        exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)

theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
    (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
  induction h with
  | refl => exact yes
  | @tail j k hp hs ih =>
    have hm := D.successor_parent hs
    have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
    rw [D.gateValue P _ nw, if_pos hs.2]
    exact decide_eq_true ⟨_, hm, ih⟩

theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) :
    ∀ w, ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw
    by_cases source : w ∈ D.input
    · rw [D.inputValue P _ source, D.inputValue Q _ source,
        decide_eq_decide]
      refine differ w source ?_
      rintro rfl
      exact hw .refl
    · apply D.gate_congr source
      intro a ha
      by_cases reach : D.orPath x a
      · rcases D.end_or_follow h a reach with rfl | ⟨b, hab⟩
        · exact stop
        · have hb := D.unique_user hab.1 ha
          exact False.elim (hw (reach.tail (hb ▸ hab)))
      · exact ih a (D.earlier ha) reach

theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
    (differ : ∀ z ∈ D.input, z ≠ x → (z ∈ P ↔ z ∈ Q))
    (stop : D.value P e = D.value Q e) (hw : ¬ D.orPath x w) :
    D.value P w = D.value Q w := D.stable_outside h differ stop w hw

end OrderedCircuit

namespace OrderedCircuit

variable {N : Nat} (D : OrderedCircuit N)

noncomputable def endWire (x : Fin N) : Fin N :=
  Classical.choose (D.find_end x)

theorem end_spec (x : Fin N) : D.OrEnd x (D.endWire x) :=
  Classical.choose_spec (D.find_end x)

theorem paths_join_at_end {x y w : Fin N}
    (hx : D.orPath x w) (hy : D.orPath y w) :
    D.endWire x = D.endWire y := by
  have hyToX := hy.trans (D.suffix_to_end (D.end_spec x) w hx)
  rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
  · exact endEq
  · exact False.elim ((D.end_spec x).2 next)

structure Sparse where
  output : Fin N
  outputNoUsers : D.users output = ∅
  everyWireUsed : ∀ w, w ≠ output → 0 < D.outdeg w
  singletonFalse : ∀ x ∈ D.input, D.value {x} output = false

namespace Sparse

variable {D} (S : D.Sparse)

def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true

theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
  simpa [Adj, Finset.pair_comm] using h

theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
  simp [Adj, S.singletonFalse _ hx]

theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
  D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx]; simp)

theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
  intro ht
  have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx]; simp)
  rw [S.singletonFalse _ hx] at yes
  contradiction

theorem end_not_output {x} (hx : x ∈ D.input) : D.endWire x ≠ S.output :=
  fun he => S.no_output_path hx (he ▸ (D.end_spec x).1)

theorem support_dominates {x y} (hx : x ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) :
    ∀ z, S.Adj x z → S.Adj y z := by
  intro z h
  let P : Finset (Fin N) := {y,z}
  let Q : Finset (Fin N) := insert x P
  have hboth : D.value P (D.endWire x) = D.value Q (D.endWire x) :=
    (D.value_mono (P := {y}) (Q := P) (by simp [P]) _ signal).trans
      (D.value_mono (P := {y}) (Q := Q) (by simp [P,Q]) _ signal).symm
  have e := D.stable_off_end (D.end_spec x)
    (P := P) (Q := Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
  have positive : D.value Q S.output = true :=
    D.value_mono (P := {x,z}) (Q := Q) (by simp [P,Q,insert_subset_iff]) _ h
  exact e.trans positive

theorem path_support_dominates {x y w} (hx : x ∈ D.input)
    (pending : D.orPath x w) (signal : D.value {y} w = true) :
    ∀ z, S.Adj x z → S.Adj y z :=
  S.support_dominates hx (D.good_or_path (D.suffix_to_end (D.end_spec x) w pending) signal)

theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
  fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)

theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (eq : D.endWire x = D.endWire y) : ∀ z, S.Adj x z ↔ S.Adj y z := by
  intro z
  constructor
  · apply S.support_dominates hx
    rw [eq]
    exact S.own_end hy
  · apply S.support_dominates hy
    rw [← eq]
    exact S.own_end hx

theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
    D.endWire x ≠ D.endWire y :=
  fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)

def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 ≤ D.outdeg (D.endWire x)

end Sparse

def AndExit (x g : Fin N) : Prop :=
  D.users (D.endWire x) = {g} ∧ D.isOr g = false

theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
  (D.mem_users).mp (by rw [h.1]; exact mem_singleton_self _)

theorem exit_not_input {x g} (h : D.AndExit x g) : g ∉ D.input := by
  intro hn
  have hp := D.exit_parent h
  simp [D.inputParents _ hn] at hp

theorem other_parent {x g} (h : D.AndExit x g) :
    ∃ z ∈ D.parents g, z ≠ D.endWire x := by
  have H := card_erase_of_mem (D.exit_parent h)
  rw [D.parentsCard _ (D.exit_not_input h)] at H
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
  exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩

theorem no_path_to_partner {x g z} (h : D.AndExit x g)
    (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) : ¬ D.orPath x z := by
  intro path
  rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
  · exact hne he
  · have hg := D.unique_user hw.1 hz
    have eq : D.isOr g = true := hg.symm ▸ hw.2
    rw [h.2] at eq
    contradiction

theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (region : Fin N → Prop)
    (earlierRegion : ∀ {w v}, region w → v ∈ D.parents w → region v)
    (gateEqual : region g → D.value P g = D.value Q g) :
    ∀ w, region w → ¬ D.orPath x w → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro hw hpath
    by_cases wi : w ∈ D.input
    · rw [D.inputValue P _ wi, D.inputValue Q _ wi, decide_eq_decide]
      exact diff w wi (fun e => hpath (e ▸ .refl))
    · by_cases he : w = g
      · subst w
        exact gateEqual hw
      · apply D.gate_congr wi
        intro a ha
        by_cases reach : D.orPath x a
        · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
          · subst a
            exact False.elim (he (D.unique_user h.1 ha))
          · have eb := D.unique_user hb.1 ha
            exact False.elim (hpath (reach.tail (eb ▸ hb)))
        · exact ih a (D.earlier ha) (earlierRegion hw ha) reach

theorem stable_before_and {x g z} (h : D.AndExit x g)
    {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q))
    (earlier : z < g) (hpath : ¬ D.orPath x z) :
    D.value P z = D.value Q z :=
  D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
    (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath

theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
    D.value {x} w = true ↔ D.orPath x w := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨z,hz,hne⟩ := D.other_parent h
    have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ ({x} : Finset (Fin N)) ↔
        a ∈ (∅ : Finset (Fin N))) := by
      intro a _ ha
      simp [ha]
    have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
      (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
    have hgoff : D.value {x} g = false := by
      rw [D.gateValue {x} g (D.exit_not_input h), if_neg (by simp [h.2])]
      exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
    have hsame : D.value {x} w = D.value ∅ w :=
      D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
        (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
    rw [D.value_zero, ht] at hsame
    contradiction
  · intro path
    exact D.good_or_path path (by rw [D.inputValue _ _ hx]; simp)

namespace Sparse

variable {D} (S : D.Sparse)

theorem find_and_exit {x} (hx : x ∈ D.input) (hb : ¬ S.Branch x) :
    ∃ g, D.AndExit x g := by
  have pos := S.everyWireUsed _ (S.end_not_output hx)
  have one : (D.users (D.endWire x)).card = 1 := by
    unfold Branch outdeg at hb
    unfold outdeg at pos
    omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have hop : D.isOr g = false := by
    cases e : D.isOr g
    · rfl
    · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
  exact ⟨g,hg,hop⟩

theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
    D.value {y} z = true := by
  by_contra! no
  let P : Finset (Fin N) := {y}
  let Q : Finset (Fin N) := {x,y}
  have diff : ∀ a ∈ D.input, a ≠ x → (a ∈ P ↔ a ∈ Q) := by
    intro a _ ha
    simp [P,Q,ha]
  have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
  have hzQ : D.value Q z = false :=
    (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
  have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
    rw [D.gateValue R g (D.exit_not_input he), if_neg (by simp [he.2])]
    exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
  have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
      (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
  change D.value {y} S.output = D.value {x,y} S.output at e
  rw [S.singletonFalse _ hy, adj] at e
  contradiction

theorem matching_exits {x y g h} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) (ey : D.AndExit y h) : g = h := by
  obtain ⟨z,hz,hne⟩ := D.other_parent ex
  have ht := S.exit_guard hx hy adj ex hz hne
  have walk := (D.unbranch_singleton hy ey z).mp ht
  rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
  · subst z
    exact D.unique_user ey.1 hz
  · have same := D.unique_user step.1 hz
    have e : D.isOr g = true := same ▸ step.2
    rw [ex.2] at e
    contradiction

theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
    (diff : D.endWire x ≠ D.endWire y) :
    D.parents g = {D.endWire x, D.endWire y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact D.exit_parent ex
    · exact D.exit_parent ey
  · rw [D.parentsCard g (D.exit_not_input ex)]
    simp [diff]

theorem unbranch_neighbors_same_end {x y z gx gy gz}
    (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
    (hxy : S.Adj x y) (hxz : S.Adj x z)
    (xx : D.AndExit x gx) (yy : D.AndExit y gy) (zz : D.AndExit z gz) :
    D.endWire y = D.endWire z := by
  have gxy := S.matching_exits hx hy hxy xx yy
  have gxz := S.matching_exits hx hz hxz xx zz
  subst gy
  subst gz
  have p := parents_pair (D := D) xx zz (S.pos_distinct_ends hx hz hxz)
  have em := D.exit_parent yy
  rw [p, mem_insert, mem_singleton] at em
  exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm

theorem unbranch_neighbors_cross {x y gx gy : Fin N}
    (hx : x ∈ D.input) (hy : y ∈ D.input)
    (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
    ∀ {a b}, a ∈ D.input → b ∈ D.input → S.Adj x a → S.Adj y b → S.Adj a b := by
  intro a b ha _ hxa hyb
  have same := S.matching_exits hx hy hxy xx yy
  subst gy
  have hyPartner := D.exit_parent yy
  have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
  exact S.support_dominates hy yes b hyb

theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (adj : S.Adj x y) (ex : D.AndExit x g) :
    D.value {y} g = false ∧ ∃ z ∈ D.parents g, D.value {y} z = true := by
  obtain ⟨z,hz,hd⟩ := D.other_parent ex
  have no : D.value {y} (D.endWire x) = false := by
    cases e : D.value {y} (D.endWire x)
    · rfl
    · exact False.elim (S.support_not_adj hx hy e adj)
  refine ⟨?_, z, hz, S.exit_guard hx hy adj ex hz hd⟩
  rw [D.gateValue _ _ (D.exit_not_input ex), if_neg (by simp [ex.2])]
  exact decide_eq_false_iff_not.mpr (fun yes =>
    Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))

theorem single_exit_injective {a x y g} (ha : a ∈ D.input) (hx : x ∈ D.input)
    (hy : y ∈ D.input) (hax : S.Adj a x) (hay : S.Adj a y)
    (ex : D.AndExit x g) (ey : D.AndExit y g) : D.endWire x = D.endWire y := by
  by_contra distinct
  have px := D.exit_parent ex
  have py := D.exit_parent ey
  have yes := S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
  exact S.support_not_adj hy ha yes (S.adj_symm hay)

theorem first_meet {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
    (h : S.Adj x y) :
    ∃ g, D.isOr g = false ∧ D.value {x} g = false ∧ D.value {y} g = false ∧
      ∃ a ∈ D.parents g, ∃ b ∈ D.parents g, a ≠ b ∧
        D.value {x} a = true ∧ D.value {y} a = false ∧
        D.value {x} b = false ∧ D.value {y} b = true := by
  classical
  let interesting := univ.filter fun w =>
    D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false
  have hmem : ∀ (w : Fin N), w ∈ interesting ↔
      D.value {x,y} w = true ∧ D.value {x} w = false ∧ D.value {y} w = false := by
    simp [interesting]
  have nonempty : interesting.Nonempty :=
    ⟨S.output, (hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
  let g := interesting.min' nonempty
  obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
  have input : g ∉ D.input := by
    intro hg
    rw [D.inputValue _ _ hg, decide_eq_true_eq, mem_insert, mem_singleton] at gxy
    rcases gxy with ex | ey
    · rw [ex, D.inputValue _ _ hx] at gx
      simp at gx
    · rw [ey, D.inputValue _ _ hy] at gy
      simp at gy
  have parent_on : ∀ a ∈ D.parents g, D.value {x,y} a = true →
      D.value {x} a = true ∨ D.value {y} a = true := by
    intro a ha hpair
    by_contra! hn
    have amem := (hmem a).mpr ⟨hpair, Bool.eq_false_iff.mpr hn.1, Bool.eq_false_iff.mpr hn.2⟩
    exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
  have andGate : D.isOr g = false := by
    cases f : D.isOr g
    · rfl
    · change D.value {x,y} g = true at gxy
      rw [D.gateValue _ _ input, if_pos f, decide_eq_true_eq] at gxy
      obtain ⟨a,ha,hp⟩ := gxy
      rcases parent_on a ha hp with tx | ty
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gx
        exact False.elim (gx ⟨a,ha,tx⟩)
      · rw [D.gateValue _ _ input, if_pos f, decide_eq_false_iff_not] at gy
        exact False.elim (gy ⟨a,ha,ty⟩)
  have aop : ¬ D.isOr g = true := by simp [andGate]
  rw [D.gateValue _ _ input, if_neg aop, decide_eq_true_eq] at gxy
  have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
      ∃ a ∈ D.parents g, D.value P a = false := by
    rw [D.gateValue _ _ input, if_neg aop, decide_eq_false_iff_not] at hfalse
    by_contra! no
    exact hfalse (fun v hv => by
      by_contra! hn
      exact no v hv (Bool.eq_false_iff.mpr hn))
  obtain ⟨a,ah,ay⟩ := some_fails {y} gy
  obtain ⟨b,bh,bx⟩ := some_fails {x} gx
  have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
  have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
  have ab : a ≠ b := by
    rintro rfl
    rw [atx] at bx
    contradiction
  exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Fanout.OrderedBridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t z = l.getD t z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
  simp [List.getD_eq_getElem?_getD]

theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, run_snoc, getD_ltz false _ _ _ (by
      rw [run_length, List.length_append]; omega), ih]

theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  have := run_init [] gs x i (by simpa using hi)
  simpa [run] using this

theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (run gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen : (run gs x).length = x.length + gs.length := run_length gs x
    have same : ∀ (k : ℕ), k ≤ gs.length → ∀ l : List ℕ,
        (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
      intro k hk l
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact run_init gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), run_init gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, run_snoc, ← hlen, getD_at']
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

abbrev Wire (n : Nat) (C : Circuit) := Fin (n + C.size)

abbrev earlierBinary (n : Nat) (C : Circuit) :=
  ∀ j < C.gates.length, ∃ a b, (gateAt C j).inputs = [a,b] ∧
    a < n + j ∧ b < n + j ∧ a ≠ b

private def raw (n : Nat) (C : Circuit) : Finset (Wire n C) :=
  univ.filter fun w => w.val < n

private def actualGate (n : Nat) (C : Circuit) (w : Wire n C) : Gate :=
  gateAt C (w.val - n)

private def parents (n : Nat) (C : Circuit) (w : Wire n C) : Finset (Wire n C) :=
  if w.val < n then ∅ else
    univ.filter fun v => v.val ∈ (actualGate n C w).inputs

private def isOr (n : Nat) (C : Circuit) (w : Wire n C) : Bool :=
  match (actualGate n C w).op with
  | .or => true
  | _ => false

def fromInputs (n : Nat) (C : Circuit) (P : Finset (Wire n C)) : List Bool :=
  List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)

private def circuitValue (n : Nat) (C : Circuit) (P : Finset (Wire n C)) (w : Wire n C) :
    Bool :=
  (C.wires (fromInputs n C P)).getD w.val false

private theorem raw_iff {n C} {w : Wire n C} : w ∈ raw n C ↔ w.val < n := by
  simp [raw]

private theorem gate_index {n C} (w : Wire n C) (hw' : n ≤ w.val) :
    w.val - n < C.gates.length := by
  have hw : w.val < n + C.gates.length := w.isLt
  omega

private theorem two_parents {n C} (sh : earlierBinary n C) {w : Wire n C} (hw : n ≤ w.val) :
    ∃ a b : Wire n C, (actualGate n C w).inputs = [a.val,b.val] ∧
      a < w ∧ b < w ∧ a ≠ b ∧ parents n C w = {a,b} := by
  obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (gate_index w hw)
  have hxw : x < w.val := by omega
  have hyw : y < w.val := by omega
  let a : Wire n C := ⟨x, hxw.trans w.isLt⟩
  let b : Wire n C := ⟨y, hyw.trans w.isLt⟩
  refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
  ext v
  simp [parents, actualGate, Nat.not_lt_of_ge hw, hxy, a,b,Fin.ext_iff]

private theorem value_of_input {n C} (P : Finset (Wire n C)) (w : Wire n C)
    (hw : w ∈ raw n C) : circuitValue n C P w = decide (w ∈ P) := by
  have small := raw_iff.mp hw
  have xlen : (fromInputs n C P).length = n := by simp [fromInputs]
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false = _
  rw [run_input _ _ _ (by simpa [xlen] using small)]
  rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
  simp only [fromInputs, List.getElem_ofFn]
  change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
  have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
  rw [eq]

private theorem value_of_gate {n C} (P : Finset (Wire n C)) {w a b : Wire n C}
    (hw : n ≤ w.val) (ha : a < w) (hb : b < w) (inp : (actualGate n C w).inputs = [a.val,b.val]) :
    circuitValue n C P w =
      (actualGate n C w).op.eval [circuitValue n C P a, circuitValue n C P b] := by
  let j := w.val - n
  have hj : j < C.gates.length := gate_index w hw
  have hwj : w.val = n + j := by dsimp [j]; omega
  have hlen : (fromInputs n C P).length = n := by simp [fromInputs]
  have hg : C.gates[j]'hj = actualGate n C w := by
    unfold actualGate gateAt
    exact (List.getD_eq_getElem _ _ hj).symm
  unfold circuitValue
  change (run C.gates (fromInputs n C P)).getD w.val false =
    (actualGate n C w).op.eval
      [(run C.gates (fromInputs n C P)).getD a.val false,
        (run C.gates (fromInputs n C P)).getD b.val false]
  have ix : w.val = (fromInputs n C P).length + j :=
    hwj.trans (congrArg (· + j) hlen.symm)
  rw [ix, run_gate _ _ j hj, hg, inp]
  simp [← ix, show a.val < w.val from ha, show b.val < w.val from hb]

def toOrdered (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : earlierBinary n C) :
    OrderedCircuit (n + C.size) where
  input := raw n C
  parents := parents n C
  isOr := isOr n C
  inputParents := by
    intro w hw
    simp [parents, raw_iff.mp hw]
  parentsCard := by
    intro w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,_,_,_,hne,he⟩ := two_parents sh after
    simp [he, hne]
  earlier := by
    intro w v hv
    by_cases less : w.val < n
    · simp [parents, less] at hv
    · obtain ⟨a,b,_,ha,hb,_,he⟩ := two_parents sh (Nat.le_of_not_lt less)
      rw [he, mem_insert, mem_singleton] at hv
      exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
  value := circuitValue n C
  inputValue := value_of_input
  gateValue := by
    intro P w hw
    have after : n ≤ w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
    obtain ⟨a,b,inp,ha,hb,hne,he⟩ := two_parents sh after
    have hgc : actualGate n C w ∈ C.gates := by
      unfold actualGate gateAt
      rw [List.getD_eq_getElem _ _ (gate_index w after)]
      exact List.getElem_mem (gate_index w after)
    have hop := (hmono (actualGate n C w) hgc).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rw [value_of_gate P after ha hb inp, he]
    rcases hop with hop | hop <;> simp [isOr, hop, GateOp.eval]

def inputLift {n : Nat} (C : Circuit) (i : Fin n) : Wire n C := Fin.castAdd C.size i

def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair (C : Circuit) (i j : Fin 6) :
    fromInputs 12 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
  outputNoUsers := by
    apply eq_empty_of_forall_notMem
    intro v hp
    have p := (OrderedCircuit.mem_users _).mp hp
    have q := (toOrdered 12 C hm hs).earlier p
    change C.output < v.val at q
    have w := v.isLt
    omega
  everyWireUsed := by
    intro v h
    have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
    obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
    let t : Wire 12 C := ⟨12+j,by simp [Circuit.size]; omega⟩
    apply card_pos.mpr
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 12 C t
    simp [parents, actualGate, t, hread]
  singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol

end Group4.Fanout.OrderedBridge

namespace Group4.Sized

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge

variable {width : Nat}

def oneWord : (BitVec width) := BitVec.allOnes width

def gateWord (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
  let values := g.inputs.map (fun w => p.getD w 0)
  match g.op, values with
  | .and, [] => oneWord
  | .and, [a] => a
  | .and, a :: b :: _ => a &&& b
  | .or, [] => 0
  | .or, [a] => a
  | .or, a :: b :: _ => a ||| b
  | .not, _ => 0
  | .mod _, _ => 0
  | .maj, _ => 0

def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
  gates.foldl (fun ws g => ws ++ [gateWord ws g]) p

def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k

private theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
    readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
  by_cases inside : w < p.length
  · simp [inside]
  · rw [List.getD_eq_default _ _ (by omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
    simp [readBit]

theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    readBit k.val (gateWord ws g) =
      g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
  obtain ⟨op,l⟩ := g
  have h₁ := hg.1
  have h₂ := hg.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁
  obtain rfl | rfl := h₁
  all_goals
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [gateWord, GateOp.eval, readBit, oneWord, k.isLt]
    · simpa [gateWord, GateOp.eval] using (read_getD k.val ws a)
    · simp only [gateWord, GateOp.eval, List.map_cons, List.map_nil]
      simp only [readBit, BitVec.getLsbD_and, BitVec.getLsbD_or]
      rw [← read_getD, ← read_getD]
      simp [readBit]
    · simp at h₂

theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
    (valid : Monotone2 ⟨gs,0⟩) :
    (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
  induction gs generalizing roots with
  | nil => rfl
  | cons g gs ih =>
    have step := gateBit k roots (valid g (by simp))
    have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
    change (wordRun gs (roots ++ [gateWord roots g])).map (readBit k.val) =
      run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
        (fun w => (roots.map (readBit k.val)).getD w false))])
    rw [ih _ remainder]
    simp only [List.map_append,List.map_singleton,step]

def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
  x = 0 ∨ x = oneWord ∨ x ∈ ws

inductive BuildStep (ws : List (BitVec width)) : (BitVec width) → Prop
  | conj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a &&& b)
  | disj {a b} : a ∈ ws → b ∈ ws → BuildStep ws (a ||| b)

inductive Built (roots : List (BitVec width)) : Nat → List (BitVec width) → Prop
  | base : Built roots 0 roots
  | add {n ws w} : Built roots n ws → BuildStep ws w → ¬Available ws w →
      Built roots (n+1) (ws ++ [w])

theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)

theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ (k : Nat) (ys : List (BitVec width)), k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n, ws, by simp, hb, h⟩
  | cons g gs ih =>
    have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
        (hay : ∀ w ∈ p ++ [gateWord p g], Available ys w) :
        ∃ (t : Nat) (zs : List (BitVec width)), t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p, Available zs w := by
      obtain ⟨t, zs, ht, hz, hzmem⟩ := ih _ _ _ hy hay
      exact ⟨t, zs, by simp [List.length_cons] at *; omega, hz, hzmem⟩
    by_cases ha : Available ws (gateWord p g)
    · apply finish (k := n) (ys := ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs := (gateWord_available h g).resolve_left ha
      apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))

private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
    wordRun (gs ++ [g]) roots = wordRun gs roots ++ [gateWord (wordRun gs roots) g] := by
  simp [wordRun, List.foldl_append]

theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
  induction b with
  | base => rfl
  | add _ _ _ ih => simp [ih, Nat.add_assoc]

private theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
    ∃ (a b : (BitVec width)) (isOr : Bool), a ∈ ws ∧ b ∈ ws ∧
      w = if isOr then a ||| b else a &&& b := by
  cases step with
  | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
  | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩

private theorem appendBinary {n : Nat} {C : Circuit} (old : earlierBinary n C)
    {a b : Nat} {op : GateOp}
    (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
    earlierBinary n ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ := by
  intro i hi
  by_cases before : i < C.gates.length
  · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩], 0⟩ i = gateAt C i := by
      unfold gateAt
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left before]
    rw [same]
    exact old i before
  · have eq : i = C.gates.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    exact ⟨a,b,by simp [gateAt, List.getD_eq_getElem?_getD],aOld,bOld,ne⟩

theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
    ∃ C : Circuit, C.gates.length = k ∧ wordRun C.gates roots = ws ∧
      Monotone2 C ∧ earlierBinary roots.length C := by
  induction build with
  | base =>
    refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
    · simp [Monotone2]
    · intro i h
      simp at h
  | @add k ws w prior step fresh ih =>
    obtain ⟨C,length,encoded,mono,binary⟩ := ih
    obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
    obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
    obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
    have oldLength := builtLength prior
    have different : i ≠ j := by
      intro same
      subst j
      have swap : a = b := v_i.symm.trans v_j
      have eqW : w = a := by
        rw [← swap] at equation
        cases mode <;> simpa using equation
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
    let op : GateOp := if mode then .or else .and
    let g : Gate := ⟨op,[i,j]⟩
    let grown : Circuit := ⟨C.gates ++ [g],0⟩
    have evaluated : gateWord ws g = w := by
      have argI : ws.getD i 0 = a := by
        rw [List.getD_eq_getElem _ _ hi]
        exact v_i
      have argJ : ws.getD j 0 = b := by
        rw [List.getD_eq_getElem _ _ hj]
        exact v_j
      rw [equation]
      cases mode <;> simp only [g,op,gateWord,List.map_cons,List.map_nil,Bool.false_eq_true,
        if_false,if_true,argI,argJ]
    refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
    · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
      rw [run_snoc,encoded,evaluated]
    · intro q hq
      rcases List.mem_append.mp hq with inner | appended
      · exact mono q inner
      · obtain rfl := List.mem_singleton.mp appended
        cases mode <;> simp [g,op]
    · exact appendBinary binary (by omega) (by omega) different

private theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
    (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
    (minimal : ∀ j < k, ¬∃ ys, Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen := builtLength run
    have onlyLast : target = w := by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega, ?_⟩
    have ix : roots.length+(k+1)-1 = starting.length := by omega
    rw [ix, getD_at']
    exact onlyLast.symm

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
    (roots : List (BitVec width)) (length : roots.length = n)
    (real : ∀ p : Fin width, roots.map (readBit p.val) = List.ofFn (input p))
    (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
    ∃ D : Circuit, Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E : Circuit, Monotone2 E → represents input target E → D.size ≤ E.size := by
  classical
  have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
      ∃ k ≤ F.size, ∃ ys, Built roots k ys ∧ target ∈ ys := by
    have output : (wordRun F.gates roots).getD F.output 0 = target := by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i : Fin width := ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD, wordRunBit F.gates i roots ok, real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
      (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail := available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
  let good (k : Nat) := ∃ ys, Built roots k ys ∧ target ∈ ys
  have goodSome : ∃ k, good k := ⟨k,ys,run,hit⟩
  let k₀ := Nat.find goodSome
  have kCap : k₀ ≤ C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
  obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
  have last := lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
  obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
  let D : Circuit := ⟨A.gates,n+k₀-1⟩
  have dlen : D.size = k₀ := len
  have kpos : 0 < k₀ := last.1
  have dOut : D.output+1 = n+D.size := by
    change n+k₀-1+1 = _
    omega
  have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
    have eq := wordRunBit A.gates i roots mono
    rw [tab,real i] at eq
    have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
    have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
    rw [← read_getD,hitLast] at value
    exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
    have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper

end Group4.Sized

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private def renamed (n m : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (eraseRedirect n m 0)⟩

private theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl

private theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size := by
  simp only [Circuit.size, drop_gates n m C hm, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
  intro g hg
  rw [drop_gates n m C hm, List.mem_append, List.mem_map] at hg
  rcases hg with l | ⟨u, hu, rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h := hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1, by simpa [renamed] using h.2⟩

private theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have : 1 ≤ i - w.length := by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl

private theorem unread_suffix (n m : ℕ) (gs : List Gate)
    (no : ∀ g ∈ gs, n + m ∉ g.inputs) (before after : List Bool)
    (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
    (agree : ∀ i, i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i, i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => before.getD j false)
    let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i, i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc : b = c := by
      simp only [b, c, renamed, List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he := agree i hi
    have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
      simp [eraseRedirect, hi]
    rw [read_append, read_append]
    by_cases early : i < before.length
    · have ee : eraseRedirect n m 0 i < after.length := by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early, ite_eq_left ee] using he
    · by_cases here : i = before.length
      · have ee : eraseRedirect n m 0 i = after.length := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_left here, ite_eq_right (by omega), ite_eq_left ee]
        exact bc
      · have ee : after.length < eraseRedirect n m 0 i := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_right here, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj

private theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (ho : C.output ≠ n + m)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs)
    (xs : List Bool) (len : xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs := by
  let pre := C.gates.take m
  let gs := C.gates.drop (m + 1)
  let a := run pre xs
  let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen : a.length = n + m := by
    simp [a, pre, run_length, len, Nat.min_eq_left hm.le]
  have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
    simp [pre, gs]
  have old : run C.gates xs = run gs (a ++ [b]) := by
    rw [gc]
    have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
      simp [run, List.foldl_append]
    rw [happ, run_snoc]
  have new : run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a := by
    simp [drop_gates n m C hm, run, List.foldl_append, gs, a, pre]
  have out : (eraseGate n C m 0).output = eraseRedirect n m 0 C.output := by
    simp [eraseGate, hm]
  have noSuffix : ∀ g ∈ gs, n + m ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have small : m + 1 + j < C.gates.length := by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no' := no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs, List.getElem_drop] using no'
  have inputAgree : ∀ i, i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false := by
    intro i hi
    rw [read_append, alen]
    by_cases h : i < n + m
    · simp [h, hi, eraseRedirect, show ¬n + m < i by omega]
    · rw [ite_eq_right h, ite_eq_right hi, eraseRedirect, ite_eq_right hi, ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old, new, out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho

private theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (shape : earlierBinary n C)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0) := by
  let D := eraseGate n C m 0
  have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
  have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre : j < m
  · have old : j < C.gates.length := by omega
    have eq : gateAt D j = gateAt C j := by
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = gateAt C j
      rw [gs, List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take, Nat.min_eq_left hm.le] using pre),
        List.getElem_take, gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old : j + 1 < C.gates.length := by omega
    have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
      have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = renamed n m (gateAt C (j+1))
      rw [gs, List.getD_eq_getElem _ _ all, List.getElem_append_right after,
        List.getElem_map, List.getElem_drop, gateAt_eq old]
      congr 2
      simp only [List.length_take, Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
    have an : a ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    have bn : b ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs = _
      rw [eq]
      change ((gateAt C (j+1)).inputs.map _) = _
      rw [hp]
      rfl
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega

theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ n + m)
    (unused : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs := by
  let D := eraseGate n C m 0
  have sizes : D.size + 1 = C.size := drop_size n m C bound
  have above : n + m < C.output := by
    change m < C.size at bound
    omega
  refine ⟨D, sizes, drop_mono n m C bound hm, drop_binary n m C bound hs unused, ?_, ?_⟩
  · have output : D.output = C.output - 1 := by
      simp [D, eraseGate, bound, eraseRedirect, notOutput, above]
    omega
  · exact drop_eval n m C bound notOutput unused

theorem erase_unused {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ 12 + m)
    (unused : ∀ j < C.gates.length, 12 + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary 12 D ∧
      D.output + 1 = 12 + D.size ∧ ∀ xs : List Bool, xs.length = 12 → C.eval xs = D.eval xs :=
  erase_unused_at hm hs last m bound notOutput unused

private theorem run_ignores (gs : List Gate) (w : ℕ)
    (no : ∀ g ∈ gs, w ∉ g.inputs) (x y : List Bool)
    (lengths : x.length = y.length)
    (agree : ∀ j, j ≠ w → x.getD j false = y.getD j false) :
    ∀ j, j ≠ w → (run gs x).getD j false = (run gs y).getD j false := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    let a := g.op.eval (g.inputs.map fun j => x.getD j false)
    let b := g.op.eval (g.inputs.map fun j => y.getD j false)
    have same : a = b := congrArg g.op.eval (List.map_congr_left fun j hj =>
      agree j (fun eq => no g List.mem_cons_self (eq ▸ hj)))
    change ∀ j, j ≠ w → (run gs (x ++ [a])).getD j false =
      (run gs (y ++ [b])).getD j false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
    intro j ne
    rw [read_append, read_append, lengths, same]
    split_ifs <;> first | exact agree j ne | rfl

theorem unread_input_eval {n : ℕ} {C : Circuit} {i : Fin n}
    (out : C.output ≠ i.val)
    (no : ∀ j < C.gates.length, i.val ∉ (gateAt C j).inputs)
    {x y : Fin n → Bool} (agree : ∀ j, j ≠ i → x j = y j) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have noGate : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    simpa only [gateAt_eq hj] using no j hj
  have same : ∀ j, j ≠ i.val →
      (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j ne
    by_cases small : j < n
    · have hx : j < (List.ofFn x).length := by simpa using small
      have hy : j < (List.ofFn y).length := by simpa using small
      rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
        List.getElem_ofFn, List.getElem_ofFn]
      exact agree ⟨j,small⟩ (fun eq => ne (congrArg Fin.val eq))
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
  exact run_ignores C.gates i.val noGate _ _ (by simp) same _ out

theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
    (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size)
    (inUse : ∀ w < n, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (preserve : ∀ D : Circuit, (∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  intro w hw hne
  by_cases h : w < n
  · exact inUse w h hne
  · by_contra! no
    let m := w-n
    have eq : n+m=w := by dsimp [m]; omega
    have small : m < C.gates.length := by change m < C.size; omega
    obtain ⟨D, ds, dm, db, dl, same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc := minimal D dm db dl (preserve D same)
    omega

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r, ∃ c, A r c = true) (colOn : ∀ c, ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 7938485736 (6 * i.val + j.val)

theorem all_used {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    ∀ w < 12 + C.size, w ≠ C.output → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  refine all_used_of_minimal hm hs last ?_ ?_ minimal
  · exact every_input hm hs (by omega) rep
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro D same i j
    exact (same _ (by simp [oneEach])).symm.trans (rep i j)

end Group4.Fanout.NoDeadWire

namespace Group4.Fanout

open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def uses (pred : V → Finset V) (v : V) : Finset V :=
  univ.filter fun w => v ∈ pred w

def leaving (pred : V → Finset V) (wires : Finset V) : Finset V :=
  univ.filter fun w => w ∉ wires ∧ ∃ v ∈ wires, v ∈ pred w

theorem sum_uses (pred : V → Finset V) (wires : Finset V) :
    (∑ v ∈ wires, (uses pred v).card) =
      ∑ w : V, (pred w ∩ wires).card := by
  classical
  calc
    _ = ∑ v ∈ wires, ∑ w : V, if v ∈ pred w then 1 else 0 := by
      simp [uses, sum_boole]
    _ = ∑ w : V, ∑ v ∈ wires, if v ∈ pred w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      simp [and_comm]

theorem leaving_le (pred : V → Finset V) (wires : Finset V) {source : V}
    (hs : source ∈ wires)
    (reachable : ∀ v ∈ wires, v ≠ source → (pred v ∩ wires).Nonempty)
    (above : ∀ v ∈ wires, 1 ≤ (uses pred v).card) :
    (leaving pred wires).card ≤ 1 + ∑ v ∈ wires, ((uses pred v).card - 1) := by
  classical
  let boundary := leaving pred wires
  have dis : Disjoint wires boundary := by
    rw [Finset.disjoint_left]
    intro w hw hb
    exact (Finset.mem_filter.mp hb).2.1 hw
  have boundaryCard : boundary.card ≤ ∑ v ∈ boundary, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
      (fun a ha => by
        obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
        exact card_pos.mpr ⟨a', mem_inter.mpr ⟨hpred, ha'⟩⟩)
    simpa using h
  have wiresCard : wires.card - 1 ≤ ∑ v ∈ wires, (pred v ∩ wires).card := by
    have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
      (g := fun v => (pred v ∩ wires).card)
      (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
    have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
    simpa [card_erase_of_mem hs] using h.trans k
  have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
    (subset_univ (wires ∪ boundary))
  rw [sum_union dis, ← sum_uses pred wires] at both
  have outSum : (∑ v ∈ wires, ((uses pred v).card - 1)) + wires.card =
      ∑ v ∈ wires, (uses pred v).card := by
    rw [card_eq_sum_ones wires, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    simp [Nat.sub_add_cancel (above w hw)]
  have : (leaving pred wires).card = boundary.card := rfl
  have positive : 0 < wires.card := card_pos.mpr ⟨source, hs⟩
  omega

end Group4.Fanout

namespace Group4.Fanout

open Finset
open scoped BigOperators

private theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
    {pred : V → Finset V} {A : Finset V} {w : V} :
    w ∈ leaving pred A ↔ w ∉ A ∧ ∃ v ∈ A, v ∈ pred w := by
  simp [leaving]

namespace OrderedCircuit

variable {N : Nat} {D : OrderedCircuit N}

theorem parent_pair_of_card {g a b : Fin N} (ha : a ∈ D.parents g)
    (hb : b ∈ D.parents g) (hne : a ≠ b) :
    D.parents g = {a,b} := by
  have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  · rw [D.parentsCard _ hgi]
    simp [hne]

namespace Sparse

variable (S : D.Sparse)

noncomputable def excess (_S : D.Sparse) : Nat :=
  ∑ w : Fin N, (D.outdeg w - 1)

theorem excess_count (hn : 0 < N) :
    S.excess + (N - 1) = 2 * (N - D.input.card) := by
  classical
  have hsum := sum_uses D.parents (univ : Finset (Fin N))
  change (∑ w : Fin N, D.outdeg w) = _ at hsum
  simp only [inter_univ] at hsum
  have gateDec : ∀ w, (D.parents w).card = if w ∈ D.input then 0 else 2 := by
    intro w
    by_cases hw : w ∈ D.input
    · simp [hw, D.inputParents _ hw]
    · simp [hw, D.parentsCard _ hw]
  have totalOut : (∑ w : Fin N, D.outdeg w) = 2 * (N - D.input.card) := by
    rw [hsum]
    simp_rw [gateDec]
    rw [sum_ite]
    simp [filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), Nat.mul_comm]
  let nonoutput : Finset (Fin N) := univ.erase S.output
  have output0 : D.outdeg S.output = 0 := by simp [outdeg, S.outputNoUsers]
  have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
    (mem_univ S.output)
  have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
  simp only [output0, Nat.zero_sub, Nat.add_zero] at hrem1 hrem2
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card =
      ∑ x ∈ nonoutput, D.outdeg x := by
    rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have pos := S.everyWireUsed w (ne_of_mem_erase hw)
    simpa using Nat.sub_add_cancel (show 1 ≤ D.outdeg w by omega)
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, hs, hrem2, totalOut]

def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
  univ.filter fun w => D.value {x} w = true

theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
  simp [active]

theorem active_parent {x} (hx : x ∈ D.input) :
    ∀ w ∈ S.active x, w ≠ x → (D.parents w ∩ S.active x).Nonempty := by
  intro w hw hne
  have val := S.active_eq.mp hw
  have hin : w ∉ D.input := by
    intro q
    simpa [D.inputValue _ _ q, hne] using val
  rw [D.gateValue _ _ hin] at val
  cases p : D.isOr w
  · simp [p] at val
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin]; decide : 0 < (D.parents w).card)
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr (val _ hv)⟩⟩
  · simp [p] at val
    obtain ⟨v, hv, yes⟩ := val
    exact ⟨v, mem_inter.mpr ⟨hv, S.active_eq.mpr yes⟩⟩

theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
    (ht : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (leaving D.parents (S.active x)).card ≤
      1 + (S.active x ∩ T).card + (S.excess - T.card) := by
  classical
  have used : ∀ w ∈ S.active x, 1 ≤ D.outdeg w := by
    intro w hw
    apply S.everyWireUsed
    rintro rfl
    have := S.active_eq.mp hw
    rw [S.singletonFalse _ hx] at this
    contradiction
  have hxact : x ∈ S.active x := by
    simp [active, D.inputValue _ _ hx]
  have general := leaving_le D.parents (S.active x)
    (source := x) hxact (S.active_parent hx) used
  change (leaving D.parents (S.active x)).card ≤
    1 + ∑ w ∈ S.active x, (D.outdeg w - 1) at general
  let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
  let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
  have split (A : Finset (Fin N)) :
      (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, remainder w := by
    have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
      by_cases hT : w ∈ T
      · have pos := ht w hT
        simp only [fee, hT, ite_true, remainder]
        omega
      · simp [fee, hT, remainder]
    simp_rw [pieces]
    rw [sum_add_distrib]
    have check : A.filter (fun w => w ∈ T) = A ∩ T := by
      ext w
      simp
    congr 1
    simp only [fee, sum_boole, check, Nat.cast_id]
  have limits := sum_le_sum_of_subset (f := remainder) (subset_univ (S.active x))
  have total := split univ
  change S.excess = _ at total
  rw [univ_inter] at total
  rw [split] at general
  omega

instance decidableAdj (v w) : Decidable (S.Adj v w) := by
  unfold Adj
  infer_instance

noncomputable instance decidableBranch (w) : Decidable (S.Branch w) := by
  unfold Branch
  infer_instance

noncomputable def branchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter S.Branch

noncomputable def unbranchReps (R : Finset (Fin N)) : Finset (Fin N) :=
  R.filter fun w => ¬ S.Branch w

def dominates (R : Finset (Fin N)) (v w : Fin N) : Prop :=
  ∀ z ∈ R, S.Adj w z → S.Adj v z

instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
  unfold dominates
  infer_instance

noncomputable def dominated (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  ((S.branchReps R).erase v).filter (S.dominates R v)

noncomputable def unbranchNbrs (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
  (S.unbranchReps R).filter (S.Adj v)

noncomputable def branchWires (R : Finset (Fin N)) : Finset (Fin N) :=
  (S.branchReps R).image D.endWire

theorem branch_count_le_excess {R : Finset (Fin N)}
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w) :
    (S.branchReps R).card ≤ S.excess := by
  classical
  let T := S.branchWires R
  have same : T.card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  have paid : T.card ≤ ∑ w ∈ T, (D.outdeg w - 1) := by
    rw [card_eq_sum_ones T]
    apply sum_le_sum
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have take : 2 ≤ D.outdeg (D.endWire v) := (mem_filter.mp hv).2
    omega
  rw [←same]
  exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))

theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
    (S.active x ∩ S.branchWires R).card ≤ 1 + (S.dominated R x).card := by
  classical
  have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
    have vi : v ∈ D.input := sub ((mem_filter.mp hv).1)
    have sig := S.active_eq.mp (mem_inter.mp hw).1
    have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
    apply mem_image.mpr
    refine ⟨v, ?_,rfl⟩
    by_cases e : v = x
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩, dom⟩)
  exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))

theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
    {v : Fin N} (hv : v ∈ R) :
    (leaving D.parents (S.active v)).card ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
  have hT : ∀ w ∈ S.branchWires R, 2 ≤ D.outdeg w := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have hi := S.boundary_le_branch_excess (sub hv) _ hT
  have hc := S.active_branch_card sub (x := v)
  omega

def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
  ∃ p ∈ S.branchReps R, S.Adj v p ∧ ∀ u ∈ S.unbranchNbrs R v, ¬ S.dominates R p u

noncomputable instance decidableNeedsNewExit (R) (v) :
    Decidable (S.needsNewExit R v) := by
  unfold needsNewExit
  infer_instance

theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      (leaving D.parents (S.active v)).card := by
  classical
  let U := S.unbranchNbrs R v
  let L := leaving D.parents (S.active v)
  have hvI := sub hv
  have parts (u : Fin N) (hu : u ∈ U) : u ∈ R ∧ ¬S.Branch u ∧ S.Adj v u := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨hu,hn⟩ := mem_filter.mp h₁
    exact ⟨hu,hn,h₂⟩
  have found (u : Fin N) (hu : u ∈ U) : ∃ g, D.AndExit u g :=
    S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1
  let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
  have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
    simp only [ex, dif_pos hu]
    exact Classical.choose_spec (found u hu)
  have hsub : U.image ex ⊆ L := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have hi := parts u hu
    obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
    apply mem_leaving_iff.mpr
    refine ⟨?_, z, S.active_eq.mpr on, hz⟩
    intro yes
    exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
  have hsame : (U.image ex).card = U.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have hA := parts a ha
    have hB := parts b hb
    apply separate hA.1 hB.1
    have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb
    exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
  change U.card + (if S.needsNewExit R v then 1 else 0) ≤ L.card
  by_cases need : S.needsNewExit R v
  · rw [if_pos need]
    obtain ⟨p,hp,hvp,hn⟩ := need
    have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
    obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
    have hg : g ∈ L := by
      apply mem_leaving_iff.mpr
      refine ⟨?_, a, S.active_eq.mpr ona, ha⟩
      intro yes
      exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
    have fresh : g ∉ U.image ex := by
      intro same
      obtain ⟨u,hu,eq⟩ := mem_image.mp same
      have exit : D.AndExit u g := eq ▸ hx u hu
      have m := D.exit_parent exit
      rw [parent_pair_of_card ha hb diff, mem_insert, mem_singleton] at m
      have uh := parts u hu
      rcases m with ea | eb
      · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
        exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
      · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
        apply (hn _ hu)
        exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
    have ct := card_le_card (insert_subset hg hsub)
    rw [card_insert_of_notMem fresh, hsame] at ct
    exact ct
  · have facts := card_le_card hsub
    rw [hsame] at facts
    simpa [need] using facts

theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
    (separate : ∀ {v w}, v ∈ R → w ∈ R → D.endWire v = D.endWire w → v = w)
    {v : Fin N} (hv : v ∈ R) :
    (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
      2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
  have hi := S.branch_exit_requirement sub separate hv
  have hc := S.branch_compact_capacity sub hv
  have eq : (S.branchWires R).card = (S.branchReps R).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
  rw [eq] at hc
  exact hi.trans hc

end Sparse

end OrderedCircuit

end Group4.Fanout

namespace Group4.Finite

abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat

def maskOf (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0

def countBits (n w : Nat) : Nat := (List.range n).countP w.testBit

def members (n w : Nat) : List Nat := (List.range n).filter w.testBit

def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0

def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
  (List.range n).map (fun i => arcs.foldl
    (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
      else if b == i then acc ||| (1 <<< a) else acc) 0)

def full (n : Nat) : Nat := (1 <<< n)-1

def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0

def others (n v : Nat) : Nat := full n ^^^ (1 <<< v)

def possibleDominates (g z : Graph) (b r : Nat) : Bool :=
  (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0

def pays (g z : Graph) (u limit : Nat) : Bool :=
  let n := g.length
  let b := full n ^^^ u
  let bCount := countBits n b
  bCount ≤ limit && (members n b).all fun v =>
    let peers := ((members n (b &&& others n v)).filter (possibleDominates g z v)).length
    let demand := members n (neighborhoods g v &&& u)
    let branchEdge := (members n (neighborhoods g v &&& b)).any (fun w =>
      demand.all (fun j => !possibleDominates g z w j))
    demand.length + (if branchEdge then 1 else 0) ≤ 2 + (limit-bCount) + peers

def complement (g : Graph) : Graph :=
  g.map (fun mask => full g.length ^^^ mask)

end Group4.Finite

namespace Group4.Finite

theorem one_shift_test (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem members_mem {n m q : Nat} : q ∈ members n m ↔ q < n ∧ m.testBit q = true := by
  simp [members]

theorem members_count (n m : Nat) : (members n m).length = countBits n m := by
  simp [members, countBits, List.countP_eq_length_filter]

private theorem maskFold_bit (l : List Nat) (i acc : Nat) :
    (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
      (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, one_shift_test]
    simp [Bool.or_assoc]

theorem maskOf_bit (l : List Nat) (i : Nat) : (maskOf l).testBit i = decide (i ∈ l) := by
  simp [maskOf, maskFold_bit]

private def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc

private def endpoints (i j : Nat) (e : Nat × Nat) : Prop :=
  (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j)

private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
    Decidable (endpoints i j e) := by
  unfold endpoints
  infer_instance

private theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
    (touch i acc e).testBit j = (acc.testBit j || decide (endpoints i j e)) := by
  rcases e with ⟨a,b⟩
  change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
    (acc.testBit j || decide (endpoints i j (a,b)))
  by_cases h₁ : a = i
  · have eq : (j=b) ↔ endpoints i j (a,b) := by
      unfold endpoints
      dsimp
      omega
    rw [if_pos h₁, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
  · by_cases h₂ : b = i
    · have eq : (j=a) ↔ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      rw [if_neg h₁, if_pos h₂, Nat.testBit_or, one_shift_test, decide_eq_decide.mpr eq]
    · have neq : ¬ endpoints i j (a,b) := by
        unfold endpoints
        dsimp
        omega
      simp [h₁,h₂,neq]

private theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
    (l.foldl (touch i) acc).testBit j =
      (acc.testBit j || l.any (fun e => decide (endpoints i j e))) := by
  induction l generalizing acc with
  | nil => simp
  | cons e t ih =>
    rw [List.foldl_cons, ih, touch_bit, Bool.or_assoc, List.any_cons]

theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
    (neighborhoods (arcMasks n l) i).testBit j = true ↔
      ∃ e ∈ l, (e.1 = i ∧ e.2 = j) ∨ (e.2 = i ∧ e.1 = j) := by
  have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
    unfold neighborhoods
    rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
    simp [arcMasks] <;> (congr 1 <;> rfl)
  simp [g, arcs_fold_bit, endpoints]

end Group4.Finite

namespace Group4.Finite

def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q

def pairConflict (g z : Graph) (p q : Nat) : Bool :=
  arc g p q && !(members g.length (neighborhoods g p)).all (fun u =>
    (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)

def conflictMasks (g z : Graph) : Graph :=
  (List.range g.length).map fun p =>
    maskOf ((List.range g.length).filter fun q => pairConflict g z p q || pairConflict g z q p)

def canAdd (g forbidden : Graph) (p chosen : Nat) : Bool :=
  let ns := neighborhoods g p &&& chosen
  (neighborhoods forbidden p &&& chosen) == 0 &&
    (ns == 0 ||
      ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))

def grow (g forbidden : Graph) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, chosen => [chosen]
  | rem+1, p, skip, chosen =>
    (if canAdd g forbidden p chosen then
      grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
    else []) ++
    (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)

def passingFast (g z : Graph) (cap : Nat) : List Nat :=
  (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)

def consume (bits : List Bool) (p chosen : Nat) : Nat :=
  match bits with
  | [] => chosen
  | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)

def validSteps (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
  match bits with
  | [] => True
  | use :: rest =>
    if use then
      canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
    else validSteps g bad rest (p+1) chosen

theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
    (budget : bits.count false ≤ skip)
    (follows : validSteps g bad bits p chosen) :
    consume bits p chosen ∈ grow g bad bits.length p skip chosen := by
  induction bits generalizing p chosen skip with
  | nil => simp [consume, grow]
  | cons x xs ih =>
    cases x
    · have positive : skip ≠ 0 := by simp at budget; omega
      simp only [List.count_cons_self, List.length_cons] at budget ⊢
      simp only [consume, grow, Bool.false_eq_true, ↓reduceIte, if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h : canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
        simpa [validSteps] using follows
      simp only [List.count_cons, Bool.false_eq_true, beq_false, List.length_cons] at budget ⊢
      simp only [consume, grow, ↓reduceIte, if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2

end Group4.Finite

namespace Group4.Finite

theorem and_mask_zero {m : Nat} {l : List Nat}
    (h : ∀ i ∈ l, m.testBit i = false) : m &&& maskOf l = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,maskOf_bit]
  by_cases p : i ∈ l
  · simp [p,h i p]
  · simp [p]

theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
    (hq : q ∈ l) (on : m.testBit q = true)
    (unique : ∀ i ∈ l, m.testBit i = true → i=q) :
    m &&& maskOf l = 1 <<< q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,maskOf_bit,one_shift_test]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩

theorem canAdd_of_relation (g forbidden : Graph) (p : Nat) (selected : List Nat)
    (compatible : ∀ q ∈ selected, (neighborhoods forbidden p).testBit q = false)
    (oneNbr : ∀ q ∈ selected, ∀ r ∈ selected, arc g p q = true → arc g p r = true → q=r)
    (disconnected : ∀ q ∈ selected, arc g p q = true → ∀ r ∈ selected, arc g q r = false) :
    canAdd g forbidden p (maskOf selected) = true := by
  have noBad := and_mask_zero compatible
  unfold canAdd
  dsimp
  rw [noBad]
  by_cases h : ∃ q ∈ selected, arc g p q = true
  · obtain ⟨q,hq,hx⟩ := h
    have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
    have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq, Nat.log2_two_pow]
    have qnone := and_mask_zero (disconnected q hq hx)
    simp [sq,sg,ln,qnone]
  · have zero : neighborhoods g p &&& maskOf selected = 0 := by
      apply and_mask_zero
      intro q hq
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ⟨q,hq,yes⟩
    simp [zero]

def selectedIndices : Nat → List Bool → List Nat
  | _, [] => []
  | p, b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs

theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]

theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
  simp [maskOf]

theorem mask_append_single (l : List Nat) (p : Nat) : maskOf (l++[p]) = maskOf l ||| (1 <<< p) := by
  rw [maskOf_append,maskOf_singleton]

theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
    consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits) := by
  induction bits generalizing p prior with
  | nil => simp [consume,selectedIndices]
  | cons b tail ih =>
    cases b
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl

theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
    (R : Nat → Prop) (prev : ∀ q ∈ prior, q < p ∧ R q)
    (future : ∀ q ∈ selectedIndices p bits, R q)
    (can : ∀ r, R r → ∀ known : List Nat, (∀ q ∈ known, q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior) := by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩ := prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp : R p := future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩ := prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])

theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
    (R : Nat → Prop) (budget : bits.count false ≤ cap)
    (future : ∀ q ∈ selectedIndices 0 bits, R q)
    (can : ∀ p, R p → ∀ prior : List Nat, (∀ q ∈ prior, q < p ∧ R q) →
      canAdd g bad p (maskOf prior) = true) :
    maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
  have steps := valid_selected_steps g bad bits 0 [] R (by simp) future can
  have yes := grow_complete g bad bits 0 (maskOf []) cap budget steps
  rw [consume_selected] at yes
  simpa [maskOf] using yes

theorem selectedIndices_filter (p count : Nat) (f : Nat → Bool) :
    selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f := by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.filter_cons]
    by_cases h : f p = true <;> simp [selectedIndices,h,ih]

theorem branch_count_false (n u : Nat) :
    ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u) := by
  simp only [List.count_eq_countP,List.countP_map,countBits]
  apply List.countP_congr
  intro j hj
  have lt := List.mem_range.mp hj
  have fullBit : (full n).testBit j = true := by simp [full,Nat.shiftLeft_eq,lt]
  rw [Nat.testBit_xor,fullBit,Bool.true_xor]
  change (u.testBit j == false) = true ↔ (!u.testBit j) = true
  cases u.testBit j <;> decide

theorem maskOf_members {n u : Nat} (outside : ∀ i, n ≤ i → u.testBit i = false) :
    maskOf (members n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [maskOf_bit,decide_eq_true_eq,members_mem]
  constructor
  · exact And.right
  · intro h
    by_cases ih : i<n
    · exact ⟨ih,h⟩
    · rw [outside i (Nat.le_of_not_lt ih)] at h
      contradiction

theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
    (outside : ∀ i, g.length ≤ i → u.testBit i = false)
    (budget : countBits g.length (full g.length ^^^ u) ≤ cap)
    (can : ∀ p, p < g.length → u.testBit p = true →
      ∀ known : List Nat, (∀ q ∈ known, q < p ∧ q < g.length ∧ u.testBit q = true) →
        canAdd g (conflictMasks g z) p (maskOf known) = true)
    (payment : pays g z u cap = true) :
    u ∈ passingFast g z cap := by
  let n := g.length
  let bs := (List.range n).map u.testBit
  have hselected : selectedIndices 0 bs = members n u := by
    simp only [bs,members,List.range_eq_range']
    exact selectedIndices_filter 0 n u.testBit
  have hfuel : bs.count false ≤ cap := by
    exact (branch_count_false n u).trans_le budget
  have selection : ∀ q ∈ selectedIndices 0 bs, q<n ∧ u.testBit q = true := by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h := grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length : bs.length = g.length := by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩

end Group4.Finite

namespace Group4.Finite

theorem pairConflict_false {g z : Graph} {p q : Nat}
    (rowBound : ∀ j, g.length ≤ j → arc g q j = false)
    (compatible : arc g p q = true →
      ∀ a b, a < g.length → b < g.length →
        arc g p a = true → arc g q b = true → arc z a b = false ∧ a ≠ b) :
    pairConflict g z p q = false := by
  by_cases hit : arc g p q = true
  · have all :
        (members g.length (neighborhoods g p)).all
          (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨hr,onA⟩ := members_mem.mp ha
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.testBit_zero]
      by_cases hb : b < g.length
      · by_cases onB : arc g q b = true
        · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
          have bne : b ≠ a := fun e => ne e.symm
          simp [show (neighborhoods z a).testBit b = false from off, bne]
        · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
          simp [no]
      · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
        simp [no]
    unfold pairConflict
    rw [hit,all]
    rfl
  · have no := Bool.eq_false_iff.mpr hit
    simp [pairConflict,no]

theorem conflict_mask_bit_false {g z : Graph} {p q : Nat} (hp : p < g.length)
    (h1 : pairConflict g z p q = false) (h2 : pairConflict g z q p = false) :
    (neighborhoods (conflictMasks g z) p).testBit q = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
  simp [conflictMasks,maskOf_bit,h1,h2]

end Group4.Finite

namespace Group4.Finite

theorem possibleDominates_relax {g z G Z : Graph}
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {v r : Nat} (strong : possibleDominates G Z v r = true) :
    possibleDominates g z v r = true := by
  have final : neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
    beq_iff_eq.mp strong
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bad
  have L := keptTrue r bit left
  unfold arc at L
  have R : ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true := by
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
  have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
  rw [← Nat.testBit_or, ← Nat.testBit_and, final, Nat.zero_testBit] at truth
  contradiction

theorem members_nodup (n mask : Nat) : (members n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
    (keptTrue : ∀ a b, arc g a b = true → arc G a b = true)
    (keptFalse : ∀ a b, arc z a b = true → arc Z a b = true)
    {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
  let n := G.length
  let b := full n ^^^ u
  let bCount := countBits n b
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
  refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
  intro v vb
  have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
  let d := members n (neighborhoods g v &&& u)
  let D := members n (neighborhoods G v &&& u)
  let p := (members n (b &&& others n v)).filter (possibleDominates g z v)
  let P := (members n (b &&& others n v)).filter (possibleDominates G Z v)
  let extra (g z : Graph) (l : List Nat) :=
    (members n (neighborhoods g v &&& b)).any fun w =>
      l.all fun j => !possibleDominates g z w j
  have adjSubset (mask : Nat) :
      members n (neighborhoods g v &&& mask) ⊆
        members n (neighborhoods G v &&& mask) := by
    intro a ha
    rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
  have ds : d ⊆ D := adjSubset u
  have nd : d.Nodup := members_nodup _ _
  have bigNodup : D.Nodup := members_nodup _ _
  have pNodup : P.Nodup := (members_nodup _ _).filter _
  have peer_included : P ⊆ p := by
    intro a ha
    obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
    exact List.mem_filter.mpr ⟨mem,possibleDominates_relax keptTrue keptFalse dom⟩
  have peer_count := pNodup.length_le_of_subset peer_included
  have deg_count := nd.length_le_of_subset ds
  have strictCount :
      d.length + (if extra g z d then 1 else 0) ≤
        D.length + (if extra G Z D then 1 else 0) := by
    by_cases eq : d.length = D.length
    · have memEq : ∀ a ∈ D, a ∈ d := by
        have inc : d.toFinset ⊆ D.toFinset := fun a h =>
          List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
        have card : D.toFinset.card ≤ d.toFinset.card := by
          rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
        have eqF := Finset.eq_of_subset_of_card_le inc card
        intro a ha
        rw [← List.mem_toFinset, eqF]
        exact List.mem_toFinset.mpr ha
      by_cases fresh : extra g z d = true
      · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
        have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
          apply List.all_eq_true.mpr
          intro j hj
          have no := List.all_eq_true.mp yes j (memEq j hj)
          cases e : possibleDominates G Z w j
          · rfl
          · have := possibleDominates_relax keptTrue keptFalse e
            simp [this] at no⟩
        simp [eq,fresh,new]
      · simp [eq,fresh]
    · have lt : d.length < D.length := by omega
      split_ifs <;> omega
  change (D.length + (if extra G Z D then 1 else 0) ≤ 2+(cap-bCount)+P.length) at bv
  apply decide_eq_true
  change (d.length + (if extra g z d then 1 else 0) ≤ 2+(cap-bCount)+p.length)
  omega

end Group4.Finite

namespace Group4.Fanout

open Finset OrderedCircuit
open Group4.Finite

structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
  classWire : Fin n → Fin N
  classWire_raw : ∀ q, classWire q ∈ D.input
  classWire_end_injective : Function.Injective (D.endWire ∘ classWire)

namespace Numbered

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)

set_option maxHeartbeats 1500000 in
abbrev Class (_K : Numbered S n) := Fin n

set_option maxHeartbeats 1500000 in
noncomputable def classBank : Finset (Fin N) := Finset.univ.image K.classWire

set_option maxHeartbeats 1500000 in
theorem classBank_subset : K.classBank ⊆ D.input := by
  intro w hw
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact K.classWire_raw q

set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w : Fin N} (hv : v ∈ K.classBank) (hw : w ∈ K.classBank)
    (eq : D.endWire v = D.endWire w) : v = w := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,rfl⟩ := mem_image.mp hw
  exact congrArg K.classWire (K.classWire_end_injective eq)

set_option maxHeartbeats 1500000 in
abbrev classAdj (v w : K.Class) : Prop :=
  S.Adj (K.classWire v) (K.classWire w)

set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v : K.Class) : List Nat :=
  ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val

set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w : K.Class) : w.val ∈ K.neighbors v ↔ K.classAdj v w := by
  unfold neighbors
  rw [List.mem_map]
  constructor
  · rintro ⟨c,hc,e⟩
    have h := List.mem_filter.mp hc
    exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
  · intro h
    exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
  List.ofFn fun v : K.Class => maskOf (K.neighbors v)

set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
  simp [actualGraph]

set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
    (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph, List.getElem_ofFn, maskOf_bit, decide_eq_true_eq]
  exact K.neighbor_mem v w

set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
  ⟨S.adj_symm,S.adj_symm⟩

set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
  S.not_loop (K.classWire_raw v)

set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
  maskOf (((List.finRange n).filter
    fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)

set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
    K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
  simp only [unbranchMask, maskOf_bit, decide_eq_true_eq]
  rw [List.mem_map]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
  · intro h
    exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩

set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
  fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)

set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N → Prop) [DecidablePred pred]
    (spec : ∀ v : K.Class, mask.testBit v.val = true ↔ pred (K.classWire v)) :
    countBits n mask = (K.classBank.filter pred).card := by
  let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
  let integers := members n mask
  have equalFirst : integers.toFinset = chosen.image Fin.val := by
    ext w
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro hw
      obtain ⟨hi,hit⟩ := members_mem.mp hw
      let v : Fin n := ⟨w,hi⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
  have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
    ext w
    change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
    · rintro ⟨⟨v,rfl⟩,h⟩
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
  calc
    countBits n mask = integers.length := (members_count _ _).symm
    _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
    _ = (chosen.image Fin.val).card := by rw [equalFirst]
    _ = chosen.card := card_image_of_injective _ Fin.val_injective
    _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
    _ = (K.classBank.filter pred).card := by rw [equalLast]

set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
    ((full n) ^^^ K.unbranchMask).testBit v.val = true ↔
      S.Branch (K.classWire v) := by
  have hi : (full n).testBit v.val = true := by
    simp [full, Nat.shiftLeft_eq, v.isLt]
  rw [Nat.testBit_xor, hi, Bool.true_xor]
  calc
    _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
      cases K.unbranchMask.testBit v.val <;> decide
    _ ↔ _ := by simp [K.unbranch_mask_bit]

set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
    countBits n
        (full n ^^^ K.unbranchMask) =
      (S.branchReps K.classBank).card :=
  K.count_class_predicate _ S.Branch K.branch_mask_bit

set_option maxHeartbeats 1500000 in
private theorem full_bit {n j : Nat} (h : j<n) : (full n).testBit j = true := by
  simp [full,Nat.shiftLeft_eq,h]

set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
    (neighborhoods (complement K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
  have hv : v.val < K.actualGraph.length := by rw [K.graph_length]; exact v.isLt
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by simpa [complement] using hv)]
  simp only [complement,List.getElem_map]
  rw [Nat.testBit_xor,full_bit (by rw [K.graph_length]; exact w.isLt),Bool.true_xor]
  have hx := K.graph_bit v w
  unfold neighborhoods at hx
  rw [List.getD_eq_getElem _ _ hv] at hx
  cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
  · exact hx
  · simp [hx]

set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n ≤ w) :
    (neighborhoods K.actualGraph v.val).testBit w = false := by
  unfold neighborhoods
  rw [List.getD_eq_getElem _ _ (by rw [K.graph_length]; exact v.isLt)]
  simp only [actualGraph,List.getElem_ofFn,maskOf_bit,decide_eq_false_iff_not]
  intro hit
  obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
  have lt := w'.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem actual_possible_iff (v r : K.Class) :
    possibleDominates K.actualGraph (complement K.actualGraph) v.val r.val = true ↔
      S.dominates K.classBank (K.classWire v) (K.classWire r) := by
  unfold possibleDominates
  rw [beq_iff_eq]
  constructor
  · intro e q hq hrq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    have yes := (K.graph_bit r w).mpr hrq
    have bad := congrArg (fun x : Nat => x.testBit w.val) e
    rw [Nat.testBit_and, Nat.testBit_or, yes, Bool.true_and, Nat.zero_testBit] at bad
    have off := (Bool.or_eq_false_iff.mp bad).1
    by_contra ne
    exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
  · intro condition
    apply Nat.eq_of_testBit_eq
    intro w
    simp only [Nat.testBit_and,Nat.testBit_or,one_shift_test,Nat.zero_testBit]
    by_cases inScope : w < n
    · let q : K.Class := ⟨w,inScope⟩
      by_cases hit : K.classAdj r q
      · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
        have no : (neighborhoods (complement K.actualGraph) v.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
        have neq : w ≠ v.val := by
          intro e
          have E : q = v := Fin.ext e
          rw [E] at h
          exact K.not_class_loop v h
        simp [no,neq]
      · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
          Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
        simp [off]
    · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]

set_option maxHeartbeats 1500000 in
private theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
    {n : Nat} (scope : ∀ w ∈ l, w<n) : countBits n (maskOf l) = l.length := by
  let p := members n (maskOf l)
  have eq : ∀ w, w ∈ p ↔ w ∈ l := by
    intro w
    change w ∈ members n (maskOf l) ↔ w ∈ l
    rw [members_mem,maskOf_bit,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
  have np : p.Nodup := (List.nodup_range (n := n)).filter _
  have len : p.length = l.length := Nat.le_antisymm
    (np.length_le_of_subset fun w h => (eq w).mp h)
    (nodup.length_le_of_subset fun w h => (eq w).mpr h)
  exact (members_count n (maskOf l)).symm.trans len

set_option maxHeartbeats 1500000 in
private theorem demand_count (v : K.Class) :
    (members n
      (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
      (S.unbranchNbrs K.classBank (K.classWire v)).card := by
  rw [members_count]
  have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
    (fun w => ¬ S.Branch w ∧ S.Adj (K.classWire v) w) (fun a => by
      rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
  rw [e]
  simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]

set_option maxHeartbeats 1500000 in
private theorem other_bit (v w : K.Class) :
    (others n v.val).testBit w.val = true ↔ w ≠ v := by
  have hi := full_bit w.isLt
  unfold others
  rw [Nat.testBit_xor,hi,Bool.true_xor,one_shift_test]
  by_cases h : w = v
  · simp [h]
  · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
    simp [h,h']

set_option maxHeartbeats 1500000 in
private theorem peer_count (v : K.Class) (b : Nat)
    (branch : ∀ w : K.Class, b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
    ((members n (b &&& others n v.val)).filter
      (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length =
      (S.dominated K.classBank (K.classWire v)).card := by
  let list := (members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)
  have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
  have scope : ∀ w ∈ list, w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
  have count := count_of_nodup list nd scope
  have matchesBit (w : K.Class) : (maskOf list).testBit w.val = true ↔
      (S.Branch (K.classWire w) ∧ K.classWire w ≠ K.classWire v) ∧
      S.dominates K.classBank (K.classWire v) (K.classWire w) := by
    rw [maskOf_bit,decide_eq_true_eq,List.mem_filter,members_mem,
      Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
    have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
      ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
    rw [one]
    exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
  change list.length = _
  rw [←count,K.count_class_predicate _ (fun w =>
    (S.Branch w ∧ w ≠ K.classWire v) ∧ S.dominates K.classBank (K.classWire v) w) matchesBit]
  congr 1
  ext w
  simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
  exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
    fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩

set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess ≤ cap) :
    pays K.actualGraph (complement K.actualGraph) K.unbranchMask cap = true := by
  classical
  let b := full n ^^^ K.unbranchMask
  have bcount : countBits n b = (S.branchReps K.classBank).card := K.count_branch_mask
  have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
    mem_image_of_mem _ (mem_univ w)
  have hbranch := S.branch_count_le_excess K.classBank_end_unique
  simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
  intro index hi
  let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
  let demand := members n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  let peers := ((members n (b &&& others n v.val)).filter
    (possibleDominates K.actualGraph (complement K.actualGraph) v.val)).length
  let extra := (members n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
    demand.all fun j => !possibleDominates K.actualGraph (complement K.actualGraph) w j)
  apply decide_eq_true
  change demand.length + (if extra then 1 else 0) ≤ 2 + (cap-countBits n b) + peers
  have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
  have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
    obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex
    obtain ⟨hj',hit⟩ := members_mem.mp hj
    rw [Nat.testBit_and,Bool.and_eq_true] at hit
    let w : K.Class := ⟨j,hj'⟩
    refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
      (K.graph_bit v w).mp hit.1,?_⟩
    intro u hu dom
    obtain ⟨hu,huAdj⟩ := mem_filter.mp hu
    obtain ⟨hu,huBranch⟩ := mem_filter.mp hu
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    have amem : a.val ∈ demand := by
      apply members_mem.mpr
      refine ⟨a.isLt,?_⟩
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
    have fail := List.all_eq_true.mp yes a.val amem
    have success := (K.actual_possible_iff w a).mpr dom
    change (!possibleDominates K.actualGraph (complement K.actualGraph) w.val a.val) = true at fail
    simp [success] at fail
  have extra_le : (if extra then (1 : Nat) else 0) ≤
      (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
    by_cases h : extra = true
    · simp [h,extra_necessary h]
    · simp [h]
  have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
    K.peer_count v b K.branch_mask_bit
  rw [bcount,K.demand_count v,peerEq]
  omega

set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n ≤ i) :
    K.unbranchMask.testBit i = false := by
  unfold unbranchMask
  rw [maskOf_bit,decide_eq_false_iff_not]
  intro h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  have lt := v.isLt
  rw [eq] at lt
  omega

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_unique {v w r : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r))
    (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw
  obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end
    (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg

set_option maxHeartbeats 1500000 in
private theorem class_unbranch_cross {v w : K.Class}
    (hv : ¬ S.Branch (K.classWire v))
    (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) {a b : K.Class}
    (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
  obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv
  obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
    hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb

set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
    (outside : ∀ (v : K.Class) j, g.length ≤ j → arc g v.val j = false)
    (on : ∀ v w : K.Class, arc g v.val w.val = true → K.classAdj v w)
    (off : ∀ v w : K.Class, arc z v.val w.val = true → ¬ K.classAdj v w)
    {cap : Nat} (bound : S.excess ≤ cap) (payment : pays g z K.unbranchMask cap = true) :
    K.unbranchMask ∈ passingFast g z cap := by
  apply passingFast_of_cap _ _ _ payment
  · intro i h
    rw [width] at h
    exact K.unbranch_outside i h
  · rw [width,K.count_branch_mask]
    exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
  · intro p hp useP selected prior
    let v : K.Class := ⟨p,width ▸ hp⟩
    have vUn := (K.unbranch_mask_bit v).mp useP
    have idx (q : Nat) (hq : q ∈ selected) : q < n :=
      width ▸ (prior q hq).2.1
    let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
    have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
      (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
    have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
        (bUn : ¬ S.Branch (K.classWire b)) : pairConflict g z a.val b.val = false := by
      apply pairConflict_false (outside b)
      intro hab i j hi hj hai hbj
      let x : K.Class := ⟨i,width ▸ hi⟩
      let y : K.Class := ⟨j,width ▸ hj⟩
      have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
      refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
      intro eq
      have coincide : y = x := Fin.ext eq.symm
      rw [coincide] at hxy
      exact K.not_class_loop x hxy
    apply canAdd_of_relation
    · intro q hq
      exact conflict_mask_bit_false hp
        (noConflict v (point q hq) vUn (pointUn q hq))
        (noConflict (point q hq) v (pointUn q hq) vUn)
    · intro q hq r hr hpq hpr
      exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
        (on v (point q hq) hpq) (on v (point r hr) hpr))
    · intro q hq hpq r hr
      apply Bool.eq_false_iff.mpr
      intro hqr
      have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
        ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
        (on (point q hq) (point r hr) hqr)
      have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
      have earlier := (prior r hr).1
      omega

end Numbered

end Group4.Fanout

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def table : Nat := 7938485736

def bitEdge (r c : Nat) : Bool := table.testBit (6*r+c)

def range6 : List Nat := List.range 6

def range12 : List Nat := List.range 12

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ range6.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  range6.flatMap (fun r => range6.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def compatiblePair (left right : Nat × Nat) : Prop :=
  right.2 ≠ left.2 ∧ bitEdge left.1 right.2 = bitEdge right.1 left.2

def ready (lo span : Nat) (past future : Matching) : Prop :=
  (∀ a ∈ future, lo ≤ a.1 ∧ a.1 < lo + span ∧ a.2 < 6 ∧ bitEdge a.1 a.2 = false) ∧
  future.Pairwise (fun a b => a.1 < b.1 ∧ compatiblePair a b) ∧
  ∀ a ∈ past, ∀ b ∈ future, compatiblePair a b

theorem matchingsFrom_complete (span lo : Nat) (past future : Matching)
    (valid : ready lo span past future) : past ++ future ∈ matchingsFrom span lo past := by
  induction span generalizing lo past future with
  | zero =>
    cases future with
    | nil => simp [matchingsFrom]
    | cons a tail =>
      have needs := valid.1 a (by simp)
      omega
  | succ span ih =>
    rcases future with _ | ⟨head, tail⟩
    · rw [matchingsFrom]
      apply List.mem_append_left
      exact ih (lo+1) past [] (by simp [ready])
    · have headSpec := valid.1 head (by simp)
      have split := List.pairwise_cons.mp valid.2.1
      by_cases atHead : head.1 = lo
      · rw [matchingsFrom]
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨head.2, List.mem_range.mpr headSpec.2.2.1,?_⟩
        have oldCompatible := fun a m => valid.2.2 a m head (by simp)
        have good : matchingExtension past lo head.2 = true := by
          simp only [matchingExtension, Bool.and_eq_true]
          refine ⟨by simpa [← atHead] using headSpec.2.2.2,?_⟩
          apply List.all_eq_true.mpr
          intro a m
          obtain ⟨ne,eq⟩ := oldCompatible a m
          simpa [Bool.and_eq_true, ← atHead] using And.intro ne eq
        rw [if_pos good]
        have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
        rw [entry]
        change (past ++ ([head] ++ tail)) ∈ matchingsFrom span (lo+1) (past ++ [head])
        rw [← List.append_assoc]
        apply ih (lo+1) (past ++ [head]) tail
        refine ⟨?_,split.2,?_⟩
        · intro b hb
          have h := valid.1 b (List.mem_cons_of_mem _ hb)
          have strict := (split.1 b hb).1
          exact ⟨by omega,by omega,h.2.2⟩
        · intro a ma b mb
          rcases List.mem_append.mp ma with old | hit
          · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
          · obtain rfl := List.mem_singleton.mp hit
            exact (split.1 b mb).2
      · rw [matchingsFrom]
        apply List.mem_append_left
        apply ih (lo+1) past (head :: tail)
        refine ⟨?_,valid.2⟩
        intro b mb
        have h := valid.1 b mb
        have bottom : lo+1 ≤ b.1 := by
          rcases List.mem_cons.mp mb with rfl | ht
          · omega
          · have strict := (split.1 b ht).1
            omega
        exact ⟨bottom,by omega,h.2.2⟩

theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 12) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 12) (hw : w < 12) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 12 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 6, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
        simpa [h] using he
      exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
    · simp [h] at he
  · rintro ⟨r,hr,c,hc,h,hea,heb⟩
    refine ⟨r,List.mem_range.mpr hr,?_⟩
    exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩

theorem forcedGraph_length (m : Matching) (label : Bool) :
    (forcedGraph m label).length = (classes m).length := by
  simp [forcedGraph,arcMasks]

theorem forcedGraph_outside {m : Matching} (hm : m ∈ matchings) {label i j}
    (hi : i < (classes m).length) (hj : (classes m).length ≤ j) :
    (neighborhoods (forcedGraph m label) i).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨⟨a,b⟩, he, side⟩ := (arcs_testBit (forcedArcs m label) hi).mp on
  obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
  rcases side with ⟨_,x⟩ | ⟨_,x⟩
  · change b = j at x
    have idx : locate (classes m) (6+c) < (classes m).length :=
      class_index_lt hm (by omega)
    rw [eb,x] at idx
    omega
  · change a = j at x
    have idx : locate (classes m) r < (classes m).length :=
      class_index_lt hm (by omega)
    rw [ea,x] at idx
    omega

theorem forcedGraph_scope {m : Matching} (hm : m ∈ matchings) {label i j}
    (on : (neighborhoods (forcedGraph m label) i).testBit j = true) :
    i < (classes m).length ∧ j < (classes m).length := by
  have hi : i < (classes m).length := by
    by_contra! h
    unfold neighborhoods at on
    have o := List.getD_eq_default (forcedGraph m label) 0 (n := i)
      (by simpa [forcedGraph_length] using h)
    rw [o,Nat.zero_testBit] at on
    contradiction
  refine ⟨hi,?_⟩
  by_contra! hj
  rw [forcedGraph_outside hm hi hj] at on
  contradiction

section EndMatching

variable {α : Type}

noncomputable def mateInEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Fin 6) := by
  classical
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 6 → α) (r : Fin 6) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 6 → α) : Matching :=
  (List.finRange 6).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 6 → α} {right : Fin 6 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 6 → α} {right : Fin 6 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 6, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 6 → α} (inj : Function.Injective right)
    (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
  constructor
  · intro h
    obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
    obtain ⟨c',indices,eq⟩ := entry_sound hr
    have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
    have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
    simpa [rr,cc] using eq
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨r, by simp, ?_⟩
    simp [entryFromEnds, mate_complete inj h]

theorem matching_ready {left : Fin 6 → α} {right : Fin 6 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 6 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩ := entry_sound hp
    obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh : c' = c := Fin.ext same
    have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 → Fin N} {right : Fin 6 → Fin N}
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 6, r ≠ r' → ∃ c : Fin 6, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 6, c ≠ c' → ∃ r : Fin 6, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
  decide +kernel

include leftInput agreesPairs in
theorem end_rows_injective : Function.Injective (D.endWire ∘ left) := by
  intro r r' same
  by_contra ne
  obtain ⟨c, bad⟩ := rows_distinct r r' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r' c]
  exact S.same_end_twins (leftInput r) (leftInput r') same (right c)

include rightInput agreesPairs in
theorem end_cols_injective : Function.Injective (D.endWire ∘ right) := by
  intro c c' same
  by_contra ne
  obtain ⟨r, bad⟩ := cols_distinct c c' ne
  apply bad
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c, ← agreesPairs r c']
  have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
  exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
    fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩

include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 6) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq

include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 6)
    (eq : D.endWire (left r) = D.endWire (right c))
    (eq' : D.endWire (left r') = D.endWire (right c')) :
    bitEdge r.val c'.val = bitEdge r'.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [← agreesPairs r c', ← agreesPairs r' c]
  have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
  have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
  exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
    fun h => a.mpr (S.adj_symm (b.mp h))⟩

include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 6 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)

include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c

end EndMatching

structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
  wire : Fin 12 → Fin N
  wire_input : ∀ v, wire v ∈ D.input
  table_agreement : ∀ (r : Fin 6) (c : Fin 6),
    S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c)) ↔ bitEdge r.val c.val = true

namespace Realization

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 6 c)

noncomputable def matching : Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)

theorem matching_ready : ready 0 6 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement

theorem matching_mem (r : Fin 6) (c : Fin 6) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c

theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement

theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement

theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready

private theorem row_of_raw (v : Fin 12) (hv : v.val < 6) :
    v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl

private theorem col_of_raw (v : Fin 12) (hv : ¬ v.val < 6) :
    v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 6) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 6 := ⟨p.1, by simpa using pr⟩
      let c : Fin 6 := ⟨p.2, pc⟩
      have same := (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
        have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
        have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm

theorem endpoints_class_eq (v w : Fin 12) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 12) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

noncomputable def classRaw (q : K.Class) : Fin 12 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩

theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2

theorem classRaw_end (v : Fin 12) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))

noncomputable def numbered : Numbered S (classes K.matching).length where
  classWire q := K.wire (K.classRaw q)
  classWire_raw q := K.wire_input (K.classRaw q)
  classWire_end_injective := by
    intro p q eq
    have same := (K.endpoints_class_eq _ _).mp eq
    have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

theorem class_adj_on_original (v w : Fin 12) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w) := by
  have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩

theorem graph_sample_bit (r : Fin 6) (c : Fin 6) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
        (K.classIndex (Fin.natAdd 6 c)).val = bitEdge r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)

theorem forced_arc_correct {label : Bool} {v w : K.Class}
    (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
  obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
  let rr : Fin 6 := ⟨r,hr⟩
  let cc : Fin 6 := ⟨c,hc⟩
  have aidx : (K.classIndex (Fin.castAdd 6 rr)).val = a := ea
  have bidx : (K.classIndex (Fin.natAdd 6 cc)).val = b := eb
  have direct := K.graph_sample_bit rr cc
  rw [aidx,bidx] at direct
  have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
  rcases side with ⟨x,y⟩ | ⟨x,y⟩
  · change a = v.val at x
    change b = w.val at y
    rwa [x,y] at ev
  · change b = v.val at x
    change a = w.val at y
    rw [x,y] at ev
    apply Bool.eq_iff_iff.mpr
    rw [← ev, K.numbered.graph_bit, K.numbered.graph_bit]
    exact K.numbered.class_adj_symm _ _

theorem forced_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.numbered.unbranchMask ∈ passingFast (forcedGraph K.matching true) (forcedGraph K.matching false) cap := by
  have width := forcedGraph_length K.matching true
  have htrue : ∀ a b, arc (forcedGraph K.matching true) a b = true →
      arc K.numbered.actualGraph a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  have hfalse : ∀ a b, arc (forcedGraph K.matching false) a b = true →
      arc (complement K.numbered.actualGraph) a b = true := by
    intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction
  have payment := pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
    (K.numbered.actual_pays bound)
  apply K.numbered.passing_of_arcs width _ _ _ bound payment
  · intro v j hj
    rw [width] at hj
    exact forcedGraph_outside K.matching_listed v.isLt hj
  · intro v w h
    exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
  · intro v w h
    exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)

end Realization

end Target

namespace Target

open Group4.Finite Group4.Fanout

private structure ScreenRow where
  matching : Matching
  positive : Graph
  negative : Graph
  conflict : Graph

private def ScreenRow.check (r : ScreenRow) : Bool :=
  decide (forcedGraph r.matching true = r.positive ∧
    forcedGraph r.matching false = r.negative ∧
    conflictMasks r.positive r.negative = r.conflict ∧
    (grow r.positive r.conflict r.positive.length 0 5 0).filter
      (fun u => pays r.positive r.negative u 5) = [])

private theorem ScreenRow.sound {r : ScreenRow} (h : r.check = true) :
    passingFast (forcedGraph r.matching true) (forcedGraph r.matching false) 5 = [] := by
  obtain ⟨hp, hn, hc, he⟩ := of_decide_eq_true (show decide _ = true from h)
  unfold passingFast
  rwa [hp, hn, hc]

private def batch0 : List ScreenRow := [
  ⟨[], [2560, 3520, 3712, 640, 1600, 448, 50, 46, 34, 29, 22, 7], [1472, 512, 320, 3392, 2432, 3584, 13, 17, 29, 34, 41, 56], [2560, 3520, 3712, 640, 1600, 192, 50, 46, 2, 29, 22, 7]⟩,
  ⟨[(5,3)], [506, 1025, 1984, 1665, 129, 577, 37, 29, 5, 44, 14], [1541, 960, 1, 320, 1856, 1408, 26, 34, 58, 19, 49], [250, 1025, 1984, 1665, 129, 577, 37, 29, 4, 44, 14]⟩,
  ⟨[(5,4)], [492, 1536, 1473, 1665, 640, 577, 37, 29, 5, 58, 14], [1555, 449, 512, 320, 1345, 1408, 26, 34, 58, 5, 49], [492, 1536, 1473, 1665, 640, 577, 37, 29, 5, 58, 14]⟩,
  ⟨[(5,5)], [462, 513, 1473, 1665, 640, 1600, 37, 29, 5, 58, 44], [1585, 1472, 512, 320, 1345, 385, 26, 34, 58, 5, 19], [462, 513, 1473, 1665, 640, 1600, 37, 29, 5, 58, 44]⟩,
  ⟨[(4,1)], [892, 1280, 1729, 1793, 257, 193, 37, 36, 27, 13, 14], [1155, 705, 256, 192, 1728, 1792, 26, 27, 36, 50, 49], [892, 1280, 1729, 1793, 257, 65, 37, 4, 27, 13, 14]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch0_checked : batch0.all ScreenRow.check = true := by
  decide +kernel

private def batch1 : List ScreenRow := [
  ⟨[(4,1), (5,3)], [378, 245, 514, 961, 771, 3, 11, 10, 25, 28], [645, 778, 449, 2, 192, 960, 52, 53, 38, 35], [378, 117, 514, 961, 771, 3, 11, 8, 25, 28]⟩,
  ⟨[(4,1), (5,4)], [378, 217, 768, 707, 771, 257, 11, 10, 53, 28], [645, 806, 195, 256, 192, 706, 52, 53, 10, 35], [378, 217, 768, 707, 771, 257, 11, 10, 53, 28]⟩,
  ⟨[(4,2)], [868, 1280, 1729, 1920, 384, 193, 37, 60, 27, 13, 14], [1179, 705, 256, 65, 1601, 1792, 26, 3, 36, 50, 49], [868, 1280, 1729, 1920, 384, 193, 37, 60, 27, 13, 14]⟩,
  ⟨[(4,2), (5,3)], [330, 245, 514, 961, 898, 130, 11, 58, 25, 28], [693, 778, 449, 2, 65, 833, 52, 5, 38, 35], [330, 245, 514, 961, 898, 130, 11, 58, 25, 28]⟩,
  ⟨[(4,2), (5,4)], [330, 217, 768, 707, 898, 384, 11, 58, 53, 28], [693, 806, 195, 256, 65, 579, 52, 5, 10, 35], [330, 217, 768, 707, 898, 384, 11, 58, 53, 28]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch1_checked : batch1.all ScreenRow.check = true := by
  decide +kernel

private def batch2 : List ScreenRow := [
  ⟨[(4,5)], [1614, 513, 1473, 1665, 640, 448, 37, 60, 36, 27, 13], [433, 1472, 512, 320, 1345, 1537, 26, 3, 27, 36, 50], [1614, 513, 1473, 1665, 640, 192, 37, 60, 4, 27, 13]⟩,
  ⟨[(3,0)], [372, 1280, 1729, 1856, 769, 193, 45, 36, 27, 28, 14], [1675, 705, 256, 129, 1216, 1792, 18, 27, 36, 35, 49], [372, 1280, 1729, 1856, 769, 65, 45, 4, 27, 28, 14]⟩,
  ⟨[(3,0), (5,3)], [106, 245, 514, 961, 834, 259, 27, 10, 56, 28], [917, 778, 449, 2, 129, 704, 36, 53, 7, 35], [106, 117, 514, 961, 834, 259, 27, 8, 56, 28]⟩,
  ⟨[(3,0), (4,1)], [170, 441, 640, 835, 898, 67, 40, 23, 26, 28], [853, 582, 323, 128, 65, 896, 23, 40, 37, 35], [170, 441, 640, 835, 898, 3, 8, 23, 26, 28]⟩,
  ⟨[(3,0), (4,1), (5,3)], [22, 181, 107, 260, 451, 390, 20, 50, 56], [489, 330, 404, 195, 4, 65, 43, 13, 7], [22, 181, 43, 260, 451, 390, 16, 50, 56]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch2_checked : batch2.all ScreenRow.check = true := by
  decide +kernel

private def batch3 : List ScreenRow := [
  ⟨[(3,2)], [420, 1280, 1729, 1920, 832, 193, 52, 45, 27, 28, 14], [1627, 705, 256, 65, 1153, 1792, 11, 18, 36, 35, 49], [420, 1280, 1729, 1920, 832, 193, 52, 45, 27, 28, 14]⟩,
  ⟨[(3,2), (5,3)], [138, 245, 514, 961, 898, 322, 42, 27, 56, 28], [885, 778, 449, 2, 65, 641, 21, 36, 7, 35], [138, 245, 514, 961, 898, 322, 42, 27, 56, 28]⟩,
  ⟨[(3,2), (4,5)], [424, 860, 258, 707, 898, 193, 42, 57, 23, 26], [599, 163, 705, 256, 65, 770, 21, 6, 40, 37], [424, 860, 258, 707, 898, 193, 42, 57, 23, 26]⟩,
  ⟨[(3,4)], [668, 1536, 1473, 1665, 577, 448, 52, 45, 36, 27, 14], [1379, 449, 512, 320, 1408, 1537, 11, 18, 27, 36, 49], [668, 1536, 1473, 1665, 577, 192, 52, 45, 4, 27, 14]⟩,
  ⟨[(3,4), (5,5)], [696, 476, 514, 451, 643, 577, 42, 27, 10, 53], [327, 547, 449, 512, 320, 386, 21, 36, 53, 10], [696, 476, 514, 451, 643, 577, 42, 27, 10, 53]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch3_checked : batch3.all ScreenRow.check = true := by
  decide +kernel

private def batch4 : List ScreenRow := [
  ⟨[(3,4), (4,1)], [282, 377, 768, 707, 771, 194, 42, 40, 23, 28], [741, 646, 195, 256, 192, 769, 21, 23, 40, 35], [282, 377, 768, 707, 771, 66, 42, 8, 23, 28]⟩,
  ⟨[(3,5)], [654, 513, 1473, 1665, 1600, 448, 52, 45, 36, 27, 28], [1393, 1472, 512, 320, 385, 1537, 11, 18, 27, 36, 35], [654, 513, 1473, 1665, 1600, 192, 52, 45, 4, 27, 28]⟩,
  ⟨[(3,5), (5,4)], [668, 504, 513, 451, 643, 578, 42, 27, 10, 53], [355, 519, 450, 512, 320, 385, 21, 36, 53, 10], [668, 504, 513, 451, 643, 578, 42, 27, 10, 53]⟩,
  ⟨[(3,5), (4,2)], [412, 872, 257, 707, 897, 194, 42, 57, 23, 26], [611, 151, 706, 256, 66, 769, 21, 6, 40, 37], [412, 872, 257, 707, 897, 194, 42, 57, 23, 26]⟩,
  ⟨[(3,5), (4,2), (5,4)], [440, 340, 242, 257, 199, 389, 22, 53, 43], [71, 171, 269, 198, 256, 66, 41, 10, 20], [440, 340, 242, 257, 199, 389, 22, 53, 43]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch4_checked : batch4.all ScreenRow.check = true := by
  decide +kernel

private def batch5 : List ScreenRow := [
  ⟨[(2,0)], [1908, 1280, 1729, 320, 769, 193, 45, 36, 27, 21, 7], [139, 705, 256, 1665, 1216, 1792, 18, 27, 36, 42, 56], [1908, 1280, 1729, 320, 769, 65, 45, 4, 27, 21, 7]⟩,
  ⟨[(2,0), (5,3)], [874, 245, 514, 961, 66, 259, 27, 10, 41, 13], [149, 778, 449, 2, 897, 704, 36, 53, 22, 50], [874, 117, 514, 961, 66, 259, 27, 8, 41, 13]⟩,
  ⟨[(2,0), (5,4)], [874, 233, 768, 707, 320, 259, 27, 10, 53, 13], [149, 790, 195, 256, 643, 704, 36, 53, 10, 50], [874, 233, 768, 707, 320, 259, 27, 10, 53, 13]⟩,
  ⟨[(2,0), (5,5)], [874, 205, 258, 707, 320, 769, 27, 10, 53, 41], [149, 818, 705, 256, 643, 194, 36, 53, 10, 22], [874, 205, 258, 707, 320, 769, 27, 10, 53, 41]⟩,
  ⟨[(2,0), (4,1)], [938, 441, 640, 835, 130, 67, 40, 23, 11, 13], [85, 582, 323, 128, 833, 896, 23, 40, 52, 50], [938, 441, 640, 835, 130, 3, 8, 23, 11, 13]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch5_checked : batch5.all ScreenRow.check = true := by
  decide +kernel

private def batch6 : List ScreenRow := [
  ⟨[(2,0), (4,1), (5,3)], [406, 181, 107, 260, 451, 6, 20, 19, 25], [105, 330, 404, 195, 4, 449, 43, 44, 38], [406, 181, 43, 260, 451, 6, 16, 19, 25]⟩,
  ⟨[(2,0), (4,1), (5,4)], [406, 181, 83, 384, 327, 130, 20, 43, 25], [105, 330, 428, 71, 128, 325, 43, 20, 38], [406, 181, 83, 384, 327, 130, 20, 43, 25]⟩,
  ⟨[(2,0), (4,5)], [874, 781, 258, 707, 320, 193, 57, 40, 23, 11], [149, 242, 705, 256, 643, 770, 6, 23, 40, 52], [874, 781, 258, 707, 320, 65, 57, 8, 23, 11]⟩,
  ⟨[(2,0), (3,2)], [1016, 232, 640, 835, 385, 67, 43, 23, 25, 13], [7, 791, 323, 128, 578, 896, 20, 40, 38, 50], [1016, 232, 640, 835, 385, 67, 43, 23, 25, 13]⟩,
  ⟨[(2,0), (3,2), (5,3)], [500, 84, 107, 260, 451, 133, 23, 49, 25], [11, 427, 404, 195, 4, 322, 40, 14, 38], [500, 84, 107, 260, 451, 133, 23, 49, 25]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch6_checked : batch6.all ScreenRow.check = true := by
  decide +kernel

private def batch7 : List ScreenRow := [
  ⟨[(2,0), (3,2), (4,5)], [500, 240, 409, 132, 327, 67, 51, 15, 21], [11, 271, 102, 323, 128, 388, 12, 48, 42], [500, 240, 409, 132, 327, 67, 51, 15, 21]⟩,
  ⟨[(2,2)], [1956, 1280, 1729, 384, 832, 193, 52, 45, 27, 21, 7], [91, 705, 256, 1601, 1153, 1792, 11, 18, 36, 42, 56], [1956, 1280, 1729, 384, 832, 193, 52, 45, 27, 21, 7]⟩,
  ⟨[(2,2), (5,3)], [906, 245, 514, 961, 130, 322, 42, 27, 41, 13], [117, 778, 449, 2, 833, 641, 21, 36, 22, 50], [906, 245, 514, 961, 130, 322, 42, 27, 41, 13]⟩,
  ⟨[(2,2), (5,4)], [906, 233, 768, 707, 384, 322, 42, 27, 53, 13], [117, 790, 195, 256, 579, 641, 21, 36, 10, 50], [906, 233, 768, 707, 384, 322, 42, 27, 53, 13]⟩,
  ⟨[(2,2), (5,5)], [906, 205, 258, 707, 384, 832, 42, 27, 53, 41], [117, 818, 705, 256, 579, 131, 21, 36, 10, 22], [906, 205, 258, 707, 384, 832, 42, 27, 53, 41]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch7_checked : batch7.all ScreenRow.check = true := by
  decide +kernel

private def batch8 : List ScreenRow := [
  ⟨[(2,2), (3,0)], [1000, 248, 640, 835, 386, 67, 43, 23, 25, 13], [23, 775, 323, 128, 577, 896, 20, 40, 38, 50], [1000, 248, 640, 835, 386, 67, 43, 23, 25, 13]⟩,
  ⟨[(2,2), (3,0), (5,3)], [468, 116, 107, 260, 451, 134, 23, 49, 25], [43, 395, 404, 195, 4, 321, 40, 14, 38], [468, 116, 107, 260, 451, 134, 23, 49, 25]⟩,
  ⟨[(1,3)], [2014, 1025, 1665, 129, 577, 448, 49, 45, 33, 21, 7], [33, 960, 320, 1856, 1408, 1537, 14, 18, 30, 42, 56], [2014, 1025, 1665, 129, 577, 192, 49, 45, 1, 21, 7]⟩,
  ⟨[(1,3), (4,1)], [990, 377, 513, 771, 3, 194, 35, 33, 11, 13], [33, 646, 450, 192, 960, 769, 28, 30, 52, 50], [990, 377, 513, 771, 3, 66, 35, 1, 11, 13]⟩,
  ⟨[(1,3), (4,2)], [990, 353, 513, 897, 129, 194, 35, 57, 11, 13], [33, 670, 450, 66, 834, 769, 28, 6, 52, 50], [990, 353, 513, 897, 129, 194, 35, 57, 11, 13]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch8_checked : batch8.all ScreenRow.check = true := by
  decide +kernel

private def batch9 : List ScreenRow := [
  ⟨[(1,3), (4,5)], [990, 589, 3, 643, 129, 448, 35, 57, 33, 11], [33, 434, 960, 320, 834, 515, 28, 6, 30, 52], [990, 589, 3, 643, 129, 192, 35, 57, 1, 11]⟩,
  ⟨[(1,3), (3,0)], [990, 113, 513, 833, 259, 194, 43, 33, 25, 13], [33, 910, 450, 130, 704, 769, 20, 30, 38, 50], [990, 113, 513, 833, 259, 66, 43, 1, 25, 13]⟩,
  ⟨[(1,3), (3,0), (4,1)], [478, 37, 179, 257, 389, 70, 33, 21, 25], [33, 474, 332, 198, 66, 385, 30, 42, 38], [478, 37, 179, 257, 389, 6, 1, 21, 25]⟩,
  ⟨[(1,3), (3,2)], [990, 161, 513, 897, 321, 194, 49, 43, 25, 13], [33, 862, 450, 66, 642, 769, 14, 20, 38, 50], [990, 161, 513, 897, 321, 194, 49, 43, 25, 13]⟩,
  ⟨[(1,3), (3,2), (4,5)], [478, 161, 345, 5, 389, 194, 37, 51, 21], [33, 350, 166, 450, 66, 261, 26, 12, 42], [478, 161, 345, 5, 389, 194, 37, 51, 21]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch9_checked : batch9.all ScreenRow.check = true := by
  decide +kernel

private def batch10 : List ScreenRow := [
  ⟨[(1,3), (3,4)], [990, 153, 513, 643, 67, 448, 49, 43, 33, 13], [33, 870, 450, 320, 896, 515, 14, 20, 30, 50], [990, 153, 513, 643, 67, 192, 49, 43, 1, 13]⟩,
  ⟨[(1,3), (3,4), (4,1)], [478, 21, 115, 257, 263, 196, 37, 33, 25], [33, 490, 396, 198, 192, 259, 26, 30, 38], [478, 21, 115, 257, 263, 68, 37, 1, 25]⟩,
  ⟨[(1,3), (3,5)], [990, 141, 3, 643, 577, 448, 49, 43, 33, 25], [33, 882, 960, 320, 386, 515, 14, 20, 30, 38], [990, 141, 3, 643, 577, 192, 49, 43, 1, 25]⟩,
  ⟨[(1,3), (3,5), (4,2)], [478, 153, 353, 3, 387, 196, 37, 51, 21], [33, 358, 158, 452, 68, 259, 26, 12, 42], [478, 153, 353, 3, 387, 196, 37, 51, 21]⟩,
  ⟨[(1,3), (2,0)], [990, 881, 513, 65, 259, 194, 43, 33, 19, 7], [33, 142, 450, 898, 704, 769, 20, 30, 44, 56], [990, 881, 513, 65, 259, 66, 43, 1, 19, 7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch10_checked : batch10.all ScreenRow.check = true := by
  decide +kernel

private def batch11 : List ScreenRow := [
  ⟨[(1,3), (2,0), (4,1)], [478, 421, 179, 257, 5, 70, 33, 7, 11], [33, 90, 332, 198, 450, 385, 30, 56, 52], [478, 421, 179, 257, 5, 6, 1, 7, 11]⟩,
  ⟨[(1,3), (2,0), (4,5)], [478, 357, 267, 5, 65, 194, 51, 33, 7], [33, 154, 244, 450, 390, 261, 12, 30, 56], [478, 357, 267, 5, 65, 66, 51, 1, 7]⟩,
  ⟨[(1,3), (2,0), (3,2)], [478, 497, 97, 257, 131, 70, 39, 19, 11], [33, 14, 414, 198, 324, 385, 24, 44, 52], [478, 497, 97, 257, 131, 70, 39, 19, 11]⟩,
  ⟨[(1,3), (2,0), (3,2), (4,5)], [222, 233, 97, 147, 9, 70, 39, 11], [33, 22, 158, 108, 198, 137, 24, 52], [222, 233, 97, 147, 9, 70, 39, 11]⟩,
  ⟨[(1,3), (2,2)], [990, 929, 513, 129, 321, 194, 49, 43, 19, 7], [33, 94, 450, 834, 642, 769, 14, 20, 44, 56], [990, 929, 513, 129, 321, 194, 49, 43, 19, 7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch11_checked : batch11.all ScreenRow.check = true := by
  decide +kernel

private def batch12 : List ScreenRow := [
  ⟨[(1,3), (2,2), (3,0)], [478, 481, 113, 257, 133, 70, 39, 19, 11], [33, 30, 398, 198, 322, 385, 24, 44, 52], [478, 481, 113, 257, 133, 70, 39, 19, 11]⟩,
  ⟨[(0,0)], [1330, 1729, 1856, 320, 769, 193, 46, 34, 29, 22, 7], [717, 256, 129, 1665, 1216, 1792, 17, 29, 34, 41, 56], [1330, 1729, 1856, 320, 769, 65, 46, 2, 29, 22, 7]⟩,
  ⟨[(0,0), (5,3)], [550, 249, 961, 834, 66, 259, 30, 6, 44, 13], [473, 774, 2, 129, 897, 704, 33, 57, 19, 50], [550, 121, 961, 834, 66, 259, 30, 4, 44, 13]⟩,
  ⟨[(0,0), (5,5)], [294, 205, 707, 834, 320, 769, 30, 6, 57, 44], [729, 818, 256, 129, 643, 194, 33, 57, 6, 19], [294, 205, 707, 834, 320, 769, 30, 6, 57, 44]⟩,
  ⟨[(0,0), (4,5)], [294, 781, 707, 834, 320, 193, 60, 36, 27, 14], [729, 242, 256, 129, 643, 770, 3, 27, 36, 49], [294, 781, 707, 834, 320, 65, 60, 4, 27, 14]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch12_checked : batch12.all ScreenRow.check = true := by
  decide +kernel

private def batch13 : List ScreenRow := [
  ⟨[(0,0), (3,2)], [692, 228, 835, 960, 385, 67, 46, 27, 28, 13], [331, 795, 128, 3, 578, 896, 17, 36, 35, 50], [692, 228, 835, 960, 385, 67, 46, 27, 28, 13]⟩,
  ⟨[(0,0), (3,2), (5,3)], [300, 76, 115, 451, 452, 133, 30, 56, 25], [211, 435, 396, 4, 3, 322, 33, 7, 38], [300, 76, 115, 451, 452, 133, 30, 56, 25]⟩,
  ⟨[(0,0), (3,2), (4,5)], [172, 232, 409, 327, 452, 67, 58, 23, 28], [339, 279, 102, 128, 3, 388, 5, 40, 35], [172, 232, 409, 327, 452, 67, 58, 23, 28]⟩,
  ⟨[(0,0), (3,4)], [820, 348, 707, 834, 259, 193, 46, 36, 27, 13], [203, 675, 256, 129, 704, 770, 17, 27, 36, 50], [820, 348, 707, 834, 259, 65, 46, 4, 27, 13]⟩,
  ⟨[(0,0), (3,4), (5,5)], [300, 376, 217, 199, 326, 259, 30, 12, 51], [211, 135, 294, 256, 129, 196, 33, 51, 12], [300, 376, 217, 199, 326, 259, 30, 12, 51]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch13_checked : batch13.all ScreenRow.check = true := by
  decide +kernel

private def batch14 : List ScreenRow := [
  ⟨[(0,0), (2,2)], [692, 996, 835, 192, 385, 67, 46, 27, 22, 7], [331, 27, 128, 771, 578, 896, 17, 36, 41, 56], [692, 996, 835, 192, 385, 67, 46, 27, 22, 7]⟩,
  ⟨[(0,0), (2,2), (5,3)], [300, 460, 115, 451, 68, 133, 30, 42, 11], [211, 51, 396, 4, 387, 322, 33, 21, 52], [300, 460, 115, 451, 68, 133, 30, 42, 11]⟩,
  ⟨[(0,0), (2,2), (5,5)], [172, 460, 75, 327, 192, 385, 30, 51, 42], [339, 51, 436, 128, 263, 70, 33, 12, 21], [172, 460, 75, 327, 192, 385, 30, 51, 42]⟩,
  ⟨[(0,0), (1,3)], [562, 989, 834, 66, 259, 193, 46, 34, 22, 7], [461, 34, 129, 897, 704, 770, 17, 29, 41, 56], [562, 989, 834, 66, 259, 65, 46, 2, 22, 7]⟩,
  ⟨[(0,0), (1,3), (4,5)], [38, 477, 267, 326, 66, 193, 58, 34, 14], [473, 34, 244, 129, 389, 262, 5, 29, 49], [38, 477, 267, 326, 66, 65, 58, 2, 14]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch14_checked : batch14.all ScreenRow.check = true := by
  decide +kernel

private def batch15 : List ScreenRow := [
  ⟨[(0,0), (1,3), (3,2)], [306, 477, 98, 450, 131, 69, 46, 26, 11], [205, 34, 413, 5, 324, 386, 17, 37, 52], [306, 477, 98, 450, 131, 69, 46, 26, 11]⟩,
  ⟨[(0,0), (1,3), (3,2), (4,5)], [42, 221, 98, 147, 202, 69, 54, 26], [213, 34, 157, 108, 5, 138, 9, 37], [42, 221, 98, 147, 202, 69, 54, 26]⟩,
  ⟨[(0,0), (1,3), (3,4)], [306, 477, 90, 326, 7, 193, 46, 34, 11], [205, 34, 421, 129, 448, 262, 17, 29, 52], [306, 477, 90, 326, 7, 65, 46, 2, 11]⟩,
  ⟨[(0,0), (1,3), (2,2)], [306, 477, 482, 66, 131, 69, 46, 22, 7], [205, 34, 29, 389, 324, 386, 17, 41, 56], [306, 477, 482, 66, 131, 69, 46, 22, 7]⟩,
  ⟨[(0,1)], [1326, 1729, 1793, 257, 832, 193, 50, 34, 29, 22, 7], [721, 256, 192, 1728, 1153, 1792, 13, 29, 34, 41, 56], [1326, 1729, 1793, 257, 832, 65, 50, 2, 29, 22, 7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch15_checked : batch15.all ScreenRow.check = true := by
  decide +kernel

private def batch16 : List ScreenRow := [
  ⟨[(0,1), (5,3)], [542, 249, 961, 771, 3, 322, 38, 6, 44, 13], [481, 774, 2, 192, 960, 641, 25, 57, 19, 50], [542, 121, 961, 771, 3, 322, 38, 4, 44, 13]⟩,
  ⟨[(0,1), (5,5)], [286, 205, 707, 771, 257, 832, 38, 6, 57, 44], [737, 818, 256, 192, 706, 131, 25, 57, 6, 19], [286, 205, 707, 771, 257, 832, 38, 6, 57, 44]⟩,
  ⟨[(0,1), (4,2)], [700, 484, 835, 897, 129, 67, 38, 27, 14, 13], [323, 539, 128, 66, 834, 896, 25, 36, 49, 50], [700, 484, 835, 897, 129, 67, 38, 27, 14, 13]⟩,
  ⟨[(0,1), (4,2), (5,3)], [316, 204, 115, 451, 389, 5, 14, 26, 25], [195, 307, 396, 4, 66, 450, 49, 37, 38], [316, 204, 115, 451, 389, 5, 14, 26, 25]⟩,
  ⟨[(0,1), (3,5)], [302, 269, 707, 771, 832, 193, 52, 36, 27, 28], [721, 754, 256, 192, 131, 770, 11, 27, 36, 35], [302, 269, 707, 771, 832, 65, 52, 4, 27, 28]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch16_checked : batch16.all ScreenRow.check = true := by
  decide +kernel

private def batch17 : List ScreenRow := [
  ⟨[(0,1), (3,5), (4,2)], [186, 153, 488, 327, 387, 69, 44, 23, 28], [325, 358, 23, 128, 68, 386, 19, 40, 35], [186, 153, 488, 327, 387, 69, 44, 23, 28]⟩,
  ⟨[(0,1), (1,3)], [558, 989, 771, 3, 322, 193, 50, 34, 22, 7], [465, 34, 192, 960, 641, 770, 13, 29, 41, 56], [558, 989, 771, 3, 322, 65, 50, 2, 22, 7]⟩,
  ⟨[(0,1), (1,3), (4,2)], [314, 477, 226, 387, 3, 69, 38, 14, 11], [197, 34, 285, 68, 452, 386, 25, 49, 52], [314, 477, 226, 387, 3, 69, 38, 14, 11]⟩,
  ⟨[(0,1), (1,3), (3,5)], [46, 477, 11, 263, 322, 193, 50, 34, 26], [465, 34, 500, 192, 133, 262, 13, 29, 37], [46, 477, 11, 263, 322, 65, 50, 2, 26]⟩,
  ⟨[(0,1), (1,3), (3,5), (4,2)], [54, 221, 19, 226, 135, 73, 42, 26], [201, 34, 236, 29, 72, 134, 21, 37], [54, 221, 19, 226, 135, 73, 42, 26]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch17_checked : batch17.all ScreenRow.check = true := by
  decide +kernel

private def batch18 : List ScreenRow := [
  ⟨[(0,2)], [1314, 1729, 1920, 384, 832, 193, 50, 46, 29, 22, 7], [733, 256, 65, 1601, 1153, 1792, 13, 17, 34, 41, 56], [1282, 1729, 1920, 384, 832, 192, 50, 46, 29, 22, 7]⟩,
  ⟨[(0,2), (5,3)], [518, 249, 961, 898, 130, 322, 38, 30, 44, 13], [505, 774, 2, 65, 833, 641, 25, 33, 19, 50], [518, 249, 961, 898, 130, 322, 38, 30, 44, 13]⟩,
  ⟨[(0,2), (5,5)], [262, 205, 707, 898, 384, 832, 38, 30, 57, 44], [761, 818, 256, 65, 579, 131, 25, 33, 6, 19], [262, 205, 707, 898, 384, 832, 38, 30, 57, 44]⟩,
  ⟨[(0,2), (4,1)], [676, 508, 835, 898, 130, 67, 38, 27, 14, 13], [347, 515, 128, 65, 833, 896, 25, 36, 49, 50], [676, 508, 835, 898, 130, 67, 38, 27, 14, 13]⟩,
  ⟨[(0,2), (4,1), (5,3)], [268, 252, 115, 451, 390, 6, 14, 26, 25], [243, 259, 396, 4, 65, 449, 49, 37, 38], [268, 252, 115, 451, 390, 6, 14, 26, 25]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch18_checked : batch18.all ScreenRow.check = true := by
  decide +kernel

private def batch19 : List ScreenRow := [
  ⟨[(0,2), (3,0)], [676, 244, 835, 960, 386, 67, 46, 27, 28, 13], [347, 779, 128, 3, 577, 896, 17, 36, 35, 50], [676, 244, 835, 960, 386, 67, 46, 27, 28, 13]⟩,
  ⟨[(0,2), (3,0), (5,3)], [268, 108, 115, 451, 452, 134, 30, 56, 25], [243, 403, 396, 4, 3, 321, 33, 7, 38], [268, 108, 115, 451, 452, 134, 30, 56, 25]⟩,
  ⟨[(0,2), (3,0), (4,1)], [360, 108, 250, 391, 452, 7, 23, 28, 25], [151, 403, 261, 64, 3, 448, 40, 35, 38], [360, 108, 250, 391, 452, 7, 23, 28, 25]⟩,
  ⟨[(0,2), (3,0), (4,1), (5,3)], [152, 28, 122, 39, 199, 204, 52, 49], [103, 227, 133, 216, 8, 3, 11, 14], [152, 28, 122, 39, 199, 204, 52, 49]⟩,
  ⟨[(0,2), (3,4)], [804, 412, 707, 898, 322, 193, 52, 46, 27, 13], [219, 611, 256, 65, 641, 770, 11, 17, 36, 50], [772, 412, 707, 898, 322, 192, 52, 46, 27, 13]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch19_checked : batch19.all ScreenRow.check = true := by
  decide +kernel

private def batch20 : List ScreenRow := [
  ⟨[(0,2), (3,4), (5,5)], [268, 440, 217, 199, 390, 322, 44, 30, 51], [243, 71, 294, 256, 65, 133, 19, 33, 12], [268, 440, 217, 199, 390, 322, 44, 30, 51]⟩,
  ⟨[(0,2), (3,4), (4,1)], [424, 156, 250, 327, 390, 69, 44, 23, 25], [87, 355, 261, 128, 65, 386, 19, 40, 38], [424, 156, 250, 327, 390, 69, 44, 23, 25]⟩,
  ⟨[(0,2), (2,0)], [676, 1012, 835, 192, 386, 67, 46, 27, 22, 7], [347, 11, 128, 771, 577, 896, 17, 36, 41, 56], [644, 1012, 835, 192, 386, 66, 46, 27, 22, 7]⟩,
  ⟨[(0,2), (2,0), (5,3)], [268, 492, 115, 451, 68, 134, 30, 42, 11], [243, 19, 396, 4, 387, 321, 33, 21, 52], [268, 492, 115, 451, 68, 134, 30, 42, 11]⟩,
  ⟨[(0,2), (2,0), (5,5)], [140, 492, 75, 327, 192, 386, 30, 51, 42], [371, 19, 436, 128, 263, 69, 33, 12, 21], [140, 492, 75, 327, 192, 386, 30, 51, 42]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch20_checked : batch20.all ScreenRow.check = true := by
  decide +kernel

private def batch21 : List ScreenRow := [
  ⟨[(0,2), (2,0), (4,1)], [360, 492, 250, 391, 68, 7, 23, 14, 11], [151, 19, 261, 64, 387, 448, 40, 49, 52], [360, 492, 250, 391, 68, 7, 23, 14, 11]⟩,
  ⟨[(0,2), (2,0), (4,1), (5,3)], [152, 220, 122, 39, 199, 12, 22, 19], [103, 35, 133, 216, 8, 195, 41, 44], [152, 220, 122, 39, 199, 12, 22, 19]⟩,
  ⟨[(0,2), (1,3)], [546, 989, 898, 130, 322, 193, 50, 46, 22, 7], [477, 34, 65, 833, 641, 770, 13, 17, 41, 56], [514, 989, 898, 130, 322, 192, 50, 46, 22, 7]⟩,
  ⟨[(0,2), (1,3), (4,1)], [290, 477, 250, 390, 6, 69, 38, 14, 11], [221, 34, 261, 65, 449, 386, 25, 49, 52], [290, 477, 250, 390, 6, 69, 38, 14, 11]⟩,
  ⟨[(0,2), (1,3), (3,0)], [290, 477, 114, 450, 134, 69, 46, 26, 11], [221, 34, 397, 5, 321, 386, 17, 37, 52], [290, 477, 114, 450, 134, 69, 46, 26, 11]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch21_checked : batch21.all ScreenRow.check = true := by
  decide +kernel

private def batch22 : List ScreenRow := [
  ⟨[(0,2), (1,3), (3,0), (4,1)], [162, 221, 42, 118, 202, 13, 26, 19], [93, 34, 213, 137, 5, 194, 37, 44], [162, 221, 42, 118, 202, 13, 26, 19]⟩,
  ⟨[(0,2), (1,3), (3,4)], [290, 477, 154, 390, 70, 193, 50, 46, 11], [221, 34, 357, 65, 385, 262, 13, 17, 52], [258, 477, 154, 390, 70, 192, 50, 46, 11]⟩,
  ⟨[(0,2), (1,3), (3,4), (4,1)], [162, 221, 26, 118, 142, 73, 42, 19], [93, 34, 229, 137, 65, 134, 21, 44], [162, 221, 26, 118, 142, 73, 42, 19]⟩,
  ⟨[(0,2), (1,3), (2,0)], [290, 477, 498, 66, 134, 69, 46, 22, 7], [221, 34, 13, 389, 321, 386, 17, 41, 56], [258, 477, 498, 66, 134, 68, 46, 22, 7]⟩,
  ⟨[(0,2), (1,3), (2,0), (4,1)], [162, 221, 234, 118, 10, 13, 14, 7], [93, 34, 21, 137, 197, 194, 49, 56], [162, 221, 234, 118, 10, 13, 14, 7]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch22_checked : batch22.all ScreenRow.check = true := by
  decide +kernel

private def batch23 : List ScreenRow := [
  ⟨[(0,4)], [1558, 1473, 1665, 640, 577, 448, 50, 46, 34, 29, 7], [489, 512, 320, 1345, 1408, 1537, 13, 17, 29, 34, 56], [1558, 1473, 1665, 640, 577, 192, 50, 46, 2, 29, 7]⟩,
  ⟨[(0,4), (4,5)], [526, 589, 451, 643, 640, 448, 38, 60, 36, 27], [497, 434, 512, 320, 323, 515, 25, 3, 27, 36], [526, 589, 451, 643, 640, 192, 38, 60, 4, 27]⟩,
  ⟨[(0,4), (3,0)], [796, 372, 707, 833, 259, 194, 46, 36, 27, 13], [227, 651, 256, 130, 704, 769, 17, 27, 36, 50], [796, 372, 707, 833, 259, 66, 46, 4, 27, 13]⟩,
  ⟨[(0,4), (3,2)], [796, 420, 707, 897, 321, 194, 52, 46, 27, 13], [227, 603, 256, 66, 642, 769, 11, 17, 36, 50], [796, 420, 707, 897, 321, 194, 52, 46, 27, 13]⟩,
  ⟨[(0,4), (3,2), (4,5)], [284, 424, 345, 199, 389, 194, 44, 58, 23], [227, 87, 166, 256, 66, 261, 19, 5, 40], [284, 424, 345, 199, 389, 194, 44, 58, 23]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch23_checked : batch23.all ScreenRow.check = true := by
  decide +kernel

private def batch24 : List ScreenRow := [
  ⟨[(0,4), (1,3)], [534, 989, 643, 130, 67, 448, 50, 46, 34, 7], [489, 34, 320, 833, 896, 515, 13, 17, 29, 56], [534, 989, 643, 130, 67, 192, 50, 46, 2, 7]⟩,
  ⟨[(0,4), (1,3), (4,5)], [14, 477, 75, 135, 130, 448, 38, 58, 34], [497, 34, 436, 320, 325, 7, 25, 5, 29], [14, 477, 75, 135, 130, 192, 38, 58, 2]⟩,
  ⟨[(0,4), (1,3), (3,0)], [282, 477, 114, 323, 7, 196, 46, 34, 11], [229, 34, 397, 132, 448, 259, 17, 29, 52], [282, 477, 114, 323, 7, 68, 46, 2, 11]⟩,
  ⟨[(0,4), (1,3), (3,2)], [282, 477, 162, 387, 67, 196, 50, 46, 11], [229, 34, 349, 68, 388, 259, 13, 17, 52], [282, 477, 162, 387, 67, 196, 50, 46, 11]⟩,
  ⟨[(0,4), (1,3), (3,2), (4,5)], [26, 221, 162, 83, 139, 196, 42, 54], [229, 34, 93, 172, 68, 11, 21, 9], [26, 221, 162, 83, 139, 196, 42, 54]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem batch24_checked : batch24.all ScreenRow.check = true := by
  decide +kernel

private def rows := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23 ++ batch24

private theorem matchings_covered : matchings = rows.map ScreenRow.matching := by
  decide +kernel

private theorem rows_checked : rows.all ScreenRow.check = true := by
  simp only [rows, List.all_append, batch0_checked, batch1_checked, batch2_checked, batch3_checked, batch4_checked, batch5_checked, batch6_checked, batch7_checked, batch8_checked, batch9_checked, batch10_checked, batch11_checked, batch12_checked, batch13_checked, batch14_checked, batch15_checked, batch16_checked, batch17_checked, batch18_checked, batch19_checked, batch20_checked, batch21_checked, batch22_checked, batch23_checked, batch24_checked, Bool.and_self]

theorem Realization.excess_gt_five {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : 5 < S.excess := by
  by_contra! h
  have hm := K.matching_listed
  rw [matchings_covered, List.mem_map] at hm
  obtain ⟨r, hr, he⟩ := hm
  have empty := ScreenRow.sound (List.all_eq_true.mp rows_checked r hr)
  rw [he] at empty
  have member := K.forced_passing h
  rw [empty] at member
  exact List.not_mem_nil member

end Target

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout
open OrderedBridge Finset

private theorem raw_iff66 {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff66.mpr v.isLt

theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff66, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

abbrev Table := NoDeadWire.Table

end Target

namespace Target.Full.Samples

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Group4.Fanout.OrderedBridge
open Group4

def target : BitVec 36 := 7938485736

def table (r : Fin 6) (c : Fin 6) : Bool := Nat.testBit 7938485736 (6*r.val+c.val)

def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

def sample (r : Fin 6) (c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r : Fin 6) (c : Fin 6), Sized.readBit (sample r c).val target = table r c := by
  decide +kernel

theorem filters_at : ∀ (r : Fin 6) (c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36, roots.map (Sized.readBit p.val) = List.ofFn (atSample p) := by
  decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r : Fin 6) (c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val/6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

theorem exactSamples {C : Circuit} :
    Sized.represents atSample target C ↔ Represents table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead target
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

end Target.Full.Samples

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout
open OrderedBridge

set_option maxHeartbeats 800000 in
theorem lower17_of_used {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents Table C) : 17 ≤ C.size := by
  let S := toSparse mono binary last used rep (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := inputLift C
    wire_input := lifted_input
    table_agreement := by
      intro r c
      change (toOrdered 12 C mono binary).value {rowLift C r,colLift C c}
        ⟨C.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair mono binary, rep r c]
      rfl
  }
  have bound := K.excess_gt_five
  have count := S.excess_count (by omega : 0 < 12 + C.size)
  rw [raw_inputs_count] at count
  omega

theorem lower17_of_minimal {C : Circuit} (mono : Monotone2 C) (binary : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (rep : Represents Table C)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary 12 D →
      D.output + 1 = 12 + D.size → Represents Table D → C.size ≤ D.size) :
    17 ≤ C.size :=
  lower17_of_used mono binary last (NoDeadWire.all_used mono binary last rep minimal) rep

theorem mono_lower17 {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) :
    17 ≤ C.size := by
  obtain ⟨D, legal, hD, size, binary, last, minimal⟩ := Full.Samples.normal mono rep
  exact (lower17_of_minimal legal binary last hD (fun E hm _ _ hE => minimal E hm hE)).trans size

end Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem mono_bound (C : Circuit) (mono : Monotone2 C)
    (rep : Represents (fun (i j : Fin 6) => Nat.testBit 7938485736 (6 * i.val + j.val)) C) :
    12 ≤ C.size :=
  Nat.le_trans (by decide : 12 ≤ 17) (Target.mono_lower17 mono rep)

end PEqualNP.Outside.L_meta_130826.Mono
namespace PEqualNP.Outside.L_meta_130826

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset

theorem state_start (j : Nat) : State {j} 0 (fun x => x j) := by
  have hm : Signed {j} (fun x => x j) := ⟨fun _ => true, fun x y h => h j (by simp)⟩
  exact ⟨fun x y h => h j (by simp), fun _ => hm, fun _ => Or.inl hm⟩

theorem via_backwards (C : Circuit) (hG : FanInTwo C) (hB : NestedCover.ReadsBack 12 C)
    (hR : Represents Cut.table C) (large : 0 < PEqualNP.NotBracket.notCount C) : 12 ≤ C.size := by
  by_contra hsize
  have hb : Back 12 C.gates := by
    intro j hj i hi
    apply hB j hj i
    simpa only [NestedCover.gateAt, List.getD_eq_getElem _ _ hj] using hi
  have hg : ∀ g ∈ C.gates, good g := by
    intro g hm
    simpa [good] using hG g hm
  have hsamples : Realizes (fun x => execute 12 C.gates x C.output) := by
    intro r c
    have hL : (oneEach r c).length = 12 := by simp [oneEach]
    change execute 12 C.gates (sample r c) C.output = _
    rw [sample_eq_listValues, exec_eval _ _ _ hL]
    exact hR r c
  have hout : C.output < 12 + C.gates.length := by
    by_contra hh
    have hh' : (C.gates.foldl addValue (oneEach (0 : Fin 6) (3 : Fin 6))).length ≤ C.output := by
      rw [exec_length]
      simp only [oneEach, List.length_append, List.length_ofFn, Nat.reduceAdd]
      omega
    have hs := hR (0 : Fin 6) (3 : Fin 6)
    change (C.gates.foldl addValue _).getD C.output false = true at hs
    rw [List.getD_eq_default _ _ hh'] at hs
    contradiction
  obtain ⟨t,e,ht,hcount,hstate⟩ := eliminate 12 C.gates hb hg {C.output}
    (by simpa using hout) 0 _ (state_start C.output)
  have hbudget := budget_length C.gates
  change budget C.gates + PEqualNP.NotBracket.notCount C = C.size at hbudget
  simp only [card_singleton, Nat.add_zero] at hcount
  obtain ⟨ht10,hom⟩ := omissions hsamples hstate.1
  have hel : e ≤ 1 := by omega
  rcases hstate.2.2 hel with hsign | hsplit
  · exact signed_impossible hsamples (by omega) hsign
  · by_cases he : e = 0
    · exact signed_impossible hsamples (by omega) (hstate.2.1 he)
    · obtain ⟨r,c,hr,hc⟩ := hom (by omega)
      exact split_impossible hsamples hsplit hr hc

theorem lower (C : Circuit) (hG : FanInTwo C) (hB : NestedCover.ReadsBack 12 C)
    (hR : Represents Cut.table C) : 12 ≤ C.size := by
  by_cases hn : PEqualNP.NotBracket.notCount C = 0
  · apply Mono.mono_bound C _ hR
    intro g hg
    have h := hG g hg
    refine ⟨?_, h.2⟩
    rcases (show g.op = .and ∨ g.op = .or ∨ g.op = .not by simpa using h.1) with ha | ho | hno
    · exact Or.inl ha
    · exact Or.inr ho
    · have hnil : (C.gates.filter fun g => @decide (g.op = .not) (lineDegreeGateOpDecEq _ _)) = [] :=
        List.length_eq_zero_iff.mp hn
      have hm : g ∈ C.gates.filter (fun g => @decide (g.op = .not) (lineDegreeGateOpDecEq _ _)) :=
        List.mem_filter.mpr ⟨hg, by rw [hno]; rfl⟩
      simp [hnil] at hm
  · exact via_backwards C hG hB hR (by omega)

end PEqualNP.Outside.L_meta_130826

theorem PEqualNP.Outside.L_meta_130826 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7938485736 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  intro C hG hB _ hR
  exact PEqualNP.Outside.L_meta_130826.lower C hG hB hR
