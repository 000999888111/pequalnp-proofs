import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Tauto
import Mathlib.Data.List.GetD
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110583__k10

inductive Move {w : ℕ} (a : Finset (BitVec w)) : BitVec w → Prop where
  | neg (x) (hx : x ∈ a) : Move a (~~~x)
  | meet (x y) (hx : x ∈ a) (hy : y ∈ a) : Move a (x &&& y)
  | join (x y) (hx : x ∈ a) (hy : y ∈ a) : Move a (x ||| y)

inductive Reach {w : ℕ} : Finset (BitVec w) → ℕ → BitVec w → Prop where
  | done {a x k} (hx : x ∈ a) : Reach a k x
  | step {a k x y} (hop : Move a x) (h : Reach (insert x a) k y) : Reach a (k+1) y

theorem reach_mono {w k : ℕ} {a b : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (hab : a ⊆ b) : Reach b k t := by
  induction h generalizing b with
  | done hx => exact .done (hab hx)
  | @step a k x y op h ih =>
    apply Reach.step (x := x)
    · cases op with
      | neg x hx => exact .neg _ (hab hx)
      | meet x y hx hy => exact .meet _ _ (hab hx) (hab hy)
      | join x y hx hy => exact .join _ _ (hab hx) (hab hy)
    · exact ih (Finset.insert_subset_insert _ hab)

inductive StepExpr (w : ℕ) where
  | neg (x : BitVec w)
  | meet (x y : BitVec w)
  | join (x y : BitVec w)
  deriving DecidableEq

def StepExpr.args {w : ℕ} : StepExpr w → List (BitVec w)
  | .neg x => [x]
  | .meet x y | .join x y => [x,y]

def StepExpr.value {w : ℕ} : StepExpr w → BitVec w
  | .neg x => ~~~x
  | .meet x y => x &&& y
  | .join x y => x ||| y

theorem StepExpr.move {w : ℕ} (e : StepExpr w) {a : Finset (BitVec w)}
    (h : e.args.toFinset ⊆ a) : Move a e.value := by
  cases e with
  | neg x => exact .neg _ (h (by simp [StepExpr.args]))
  | meet x y => exact .meet _ _ (h (by simp [StepExpr.args])) (h (by simp [StepExpr.args]))
  | join x y => exact .join _ _ (h (by simp [StepExpr.args])) (h (by simp [StepExpr.args]))

def StepExpr.ordered {w : ℕ} : StepExpr w → Bool
  | .neg _ => true
  | .meet x y | .join x y => decide (x.toNat ≤ y.toNat)

def StepExpr.before {w : ℕ} (e : StepExpr w) (b : Finset (BitVec w)) :=
  (b.erase e.value) ∪ e.args.toFinset

inductive Trim {w : ℕ} (target : BitVec w) : ℕ → Finset (BitVec w) → Prop where
  | done : Trim target 0 {target}
  | step {k b} (e : StepExpr w) (order : e.ordered = true) (used : e.value ∈ b)
      (fresh : e.value ∉ e.before b) (next : Trim target k b) :
      Trim target (k+1) (e.before b)

theorem trim_of_reach {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w} (h : Reach a k t) :
    ∃ l ≤ k, ∃ b ⊆ a, Trim t l b := by
  induction h with
  | done hx => exact ⟨0, Nat.zero_le _, _, Finset.singleton_subset_iff.mpr hx, .done⟩
  | @step a k x y op _ ih =>
    obtain ⟨l,hl,b,hb,proof⟩ := ih
    by_cases sub : b ⊆ a
    · exact ⟨l, by omega, b, sub, proof⟩
    have fresh : x ∉ a := by
      intro hx
      apply sub
      simpa [Finset.insert_eq_of_mem hx] using hb
    have used : x ∈ b := by
      by_contra hn
      apply sub
      intro q hq
      rcases Finset.mem_insert.mp (hb hq) with rfl | hq'
      · exact False.elim (hn hq)
      · exact hq'
    have aux (e : StepExpr w) (order : e.ordered = true) (hv : e.value = x) (ha : e.args.toFinset ⊆ a) :
        ∃ l' ≤ k+1, ∃ b' ⊆ a, Trim y l' b' := by
      have hh : e.before b ⊆ a := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
          exact (Finset.mem_insert.mp (hb hm)).resolve_left (hv ▸ hne)
        · exact ha hq
      refine ⟨l+1,by omega,_,hh,.step e order (hv ▸ used) ?_ proof⟩
      exact fun hw => fresh (hv ▸ hh hw)
    cases op with
    | neg x hx => exact aux (.neg x) rfl rfl (by simpa [StepExpr.args] using hx)
    | meet x y hx hy =>
      by_cases order : x.toNat ≤ y.toNat
      · exact aux (.meet x y) (by simp [StepExpr.ordered,order]) rfl
          (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
      · exact aux (.meet y x) (by simp [StepExpr.ordered,Nat.le_of_not_ge order])
          (BitVec.and_comm _ _) (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
    | join x y hx hy =>
      by_cases order : x.toNat ≤ y.toNat
      · exact aux (.join x y) (by simp [StepExpr.ordered,order]) rfl
          (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
      · exact aux (.join y x) (by simp [StepExpr.ordered,Nat.le_of_not_ge order])
          (BitVec.or_comm _ _) (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])

theorem trim_card {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)} (h : Trim t k b) :
    b.card ≤ k+1 := by
  induction h with
  | done => simp
  | @step k b e order used _ _ ih =>
    have hargs : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    have herase := Finset.card_erase_of_mem used
    have hunion := Finset.card_union_le (b.erase e.value) e.args.toFinset
    unfold StepExpr.before
    omega

theorem trim_reach {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)} (h : Trim t k b) :
    Reach b k t := by
  induction h with
  | done => exact .done (by simp)
  | @step k b e order used fresh next ih =>
    refine .step (e.move (Finset.subset_union_right)) (reach_mono ih ?_)
    intro q hq
    by_cases eq : q = e.value
    · simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩))

def choices {w : ℕ} (xs : List (BitVec w)) : List (StepExpr w) :=
  xs.flatMap fun x => .neg x :: xs.flatMap fun y => if x.toNat ≤ y.toNat then [.meet x y, .join x y] else []

theorem choice_mem {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w)
    (h : e.args.toFinset ⊆ xs.toFinset) (order : e.ordered = true) : e ∈ choices xs := by
  cases e with
  | neg x =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    exact List.mem_flatMap.mpr ⟨x,hx,by simp⟩
  | meet x y =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hy : y ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hxy : x.toNat ≤ y.toNat := of_decide_eq_true order
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,hy,by simp [hxy]⟩)⟩
  | join x y =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hy : y ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hxy : x.toNat ≤ y.toNat := of_decide_eq_true order
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,hy,by simp [hxy]⟩)⟩

def children {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w) : List (List (BitVec w)) :=
  e.args.sublists.map fun drop => e.value :: xs.filter (fun x => decide (x ∉ drop))

theorem child_mem {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w) (b : Finset (BitVec w))
    (hx : xs.toFinset = e.before b) (used : e.value ∈ b) :
    ∃ ys ∈ children xs e, ys.toFinset = b := by
  let drop := e.args.filter fun x => decide (x ∉ b)
  have hm : drop ∈ e.args.sublists := List.mem_sublists.mpr (List.filter_sublist)
  refine ⟨_,List.mem_map.mpr ⟨drop,hm,rfl⟩,?_⟩
  ext q
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  have hxs : q ∈ xs ↔ (q ≠ e.value ∧ q ∈ b) ∨ q ∈ e.args := by
    rw [← List.mem_toFinset, hx]
    simp [StepExpr.before]
  have hd : q ∈ drop ↔ q ∈ e.args ∧ q ∉ b := by simp [drop]
  rw [hxs, hd]
  by_cases hq : q = e.value
  · subst q
    simp [used]
  · simp [hq]
    tauto

theorem children_nodup {w : ℕ} {xs ys : List (BitVec w)} {e : StepExpr w}
    (hxs : xs.Nodup) (he : e.value ∉ xs) (hys : ys ∈ children xs e) : ys.Nodup := by
  obtain ⟨drop,_,rfl⟩ := List.mem_map.mp hys
  apply List.nodup_cons.mpr
  exact ⟨fun h => he (List.mem_filter.mp h).1, hxs.filter _⟩

def run {w : ℕ} (prune : List (BitVec w) → Bool) (t : BitVec w) :
    ℕ → List (BitVec w) → Bool
  | 0, xs => decide (t ∈ xs)
  | k+1, xs =>
      decide (t ∈ xs) ||
        (decide (xs.length ≤ k+2) && prune xs &&
          (choices xs).any fun e => decide (e.value ∉ xs) &&
            (children xs e).any (run prune t k))

theorem run_trim {w l : ℕ} {t : BitVec w} {b : Finset (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (xs : List (BitVec w)) (k : ℕ), Reach xs.toFinset k t → p xs = true)
    (h : Trim t l b) (xs : List (BitVec w)) (hb : xs.toFinset = b) (hx : xs.Nodup) (k : ℕ) (hk : l ≤ k) :
    run p t k xs = true := by
  induction h generalizing k xs with
  | done =>
    have hmem : t ∈ xs := List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t)
    cases k <;> simp [run,hmem]
  | @step l b e order used fresh rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      have parent := Trim.step e order used fresh rest
      have card : xs.length ≤ k+2 := by rw [← List.toFinset_card_of_nodup hx,hb]; have := trim_card parent; omega
      have ppass : p xs = true := hp xs (l+1) (hb ▸ trim_reach parent)
      have he : e ∈ choices xs := choice_mem xs e (by rw [hb]; exact Finset.subset_union_right) order
      have ne : e.value ∉ xs := by intro hj; exact fresh (hb ▸ List.mem_toFinset.mpr hj)
      obtain ⟨ys,hys,hyb⟩ := child_mem xs e b hb used
      have hr : run p t k ys = true := ih ys hyb (children_nodup hx ne hys) k (by omega)
      have any : (choices xs).any (fun g => decide (g.value ∉ xs) &&
          (children xs g).any (run p t k)) = true := by
        apply List.any_eq_true.mpr
        exact ⟨e,he,by simp [ne,List.any_eq_true.mpr ⟨ys,hys,hr⟩]⟩
      simp only [run, decide_eq_true card, ppass, Bool.true_and, any, Bool.or_true]

def runInitial {w : ℕ} (p : List (BitVec w) → Bool) (t : BitVec w) (k : ℕ)
    (xs : List (BitVec w)) : Bool :=
  xs.sublists.any (run p t k)

theorem runInitial_of_reach {w k : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (ys : List (BitVec w)) (l : ℕ), Reach ys.toFinset l t → p ys = true)
    (nodup : xs.Nodup) (h : Reach xs.toFinset k t) : runInitial p t k xs = true := by
  obtain ⟨l,hl,b,hb,hh⟩ := trim_of_reach h
  let ys := xs.filter fun q => decide (q ∈ b)
  have hym : ys ∈ xs.sublists := List.mem_sublists.mpr (List.filter_sublist)
  have hyb : ys.toFinset = b := by
    ext q
    simp only [ys, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right,fun hq => ⟨List.mem_toFinset.mp (hb hq),hq⟩⟩
  exact List.any_eq_true.mpr ⟨ys,hym,run_trim hp hh ys hyb (nodup.filter _) k hl⟩

theorem reach_more {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) : Reach a (k+1) t := by
  induction h with
  | done hx => exact .done hx
  | step o _ ih => exact .step o ih

def nonconstant {w : ℕ} (a : Finset (BitVec w)) :=
  (a.erase 0).erase (BitVec.allOnes w)

theorem reach_nonconstant {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (ht : t ≠ 0) (ht' : t ≠ BitVec.allOnes w) :
    Reach (nonconstant a) k t := by
  induction h with
  | done hx => exact .done (Finset.mem_erase.mpr ⟨ht',Finset.mem_erase.mpr ⟨ht,hx⟩⟩)
  | @step a k x t hop rest ih =>
    have hh := ih ht ht'
    by_cases live : x ∈ a
    · rw [Finset.insert_eq_of_mem live] at hh
      exact reach_more hh
    by_cases z : x = 0
    · subst x
      have eq : nonconstant (insert 0 a) = nonconstant a := by ext; simp [nonconstant] <;> tauto
      rw [eq] at hh
      exact reach_more hh
    by_cases o : x = BitVec.allOnes w
    · subst x
      have eq : nonconstant (insert (BitVec.allOnes w) a) = nonconstant a := by
        ext; simp [nonconstant] <;> tauto
      rw [eq] at hh
      exact reach_more hh
    have eq : nonconstant (insert x a) = insert x (nonconstant a) := by
      ext q
      by_cases hq : q = x <;> simp_all [nonconstant]
    rw [eq] at hh
    apply Reach.step (x := x) _ hh
    cases hop with
    | neg x hx =>
      apply Move.neg
      by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
    | meet x y hx hy =>
      apply Move.meet
      · by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
      · by_cases hz : y = 0 <;> by_cases ho : y = BitVec.allOnes w <;> simp_all [nonconstant]
    | join x y hx hy =>
      apply Move.join
      · by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
      · by_cases hz : y = 0 <;> by_cases ho : y = BitVec.allOnes w <;> simp_all [nonconstant]

theorem run_of_necessary {w k : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (ys : List (BitVec w)) (l : ℕ), Reach ys.toFinset l t → p ys = true)
    (nodup : xs.Nodup)
    (necessary : ∀ x ∈ xs, p (xs.filter (· != x)) = false)
    (h : Reach xs.toFinset k t) : run p t k xs = true := by
  obtain ⟨l,hl,b,hb,hh⟩ := trim_of_reach h
  have all : xs.toFinset ⊆ b := by
    intro x hx
    by_contra missing
    have sub : b ⊆ (xs.filter (· != x)).toFinset := by
      intro q hq
      have ne : q ≠ x := fun eq => missing (eq ▸ hq)
      simp [ne, List.mem_toFinset.mp (hb hq)]
    have yes := hp _ l (reach_mono (trim_reach hh) sub)
    rw [necessary x (List.mem_toFinset.mp hx)] at yes
    contradiction
  exact run_trim hp hh xs (Finset.Subset.antisymm all hb) nodup k hl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem index_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem index_lt {n : ℕ} (x : Fin n → Bool) : tableIndex x < 2 ^ n := by
  induction n with
  | zero => simp [tableIndex]
  | succ n ih =>
    rw [index_succ, pow_succ]
    have h := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

private theorem bit_index {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (tableIndex x).testBit i.val = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hlt := index_lt (fun i : Fin n => x i.castSucc)
    rw [index_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · change Nat.testBit (_ + _) j.val = x j.castSucc
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih _ j

private def rowInput {n : ℕ} (row : Fin (2 ^ n)) (i : Fin n) : Bool :=
  row.val.testBit i.val

private theorem index_rowInput {n : ℕ} (row : Fin (2 ^ n)) :
    tableIndex (rowInput row) = row.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact bit_index (rowInput row) ⟨i, hi⟩
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (index_lt _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le row.isLt hp)]

def frontierInputColumn (n : ℕ) (i : Fin n) : BitVec (2 ^ n) :=
  BitVec.ofNat (2 ^ n) (tableIndex (fun row : Fin (2 ^ n) => rowInput row i))

def frontierAvailable (n : ℕ) : Finset (BitVec (2 ^ n)) :=
  insert 0 (insert (BitVec.allOnes (2 ^ n)) (Finset.univ.image (frontierInputColumn n)))

def frontierBasis (n : ℕ) : List (BitVec (2 ^ n)) :=
  List.ofFn (frontierInputColumn n) ++ [0, BitVec.allOnes (2 ^ n)]

theorem frontierBasis_toFinset (n : ℕ) :
    (frontierBasis n).toFinset = frontierAvailable n := by
  ext c
  simp [frontierBasis, frontierAvailable, List.mem_ofFn, Finset.mem_image, or_left_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frontierBasis_seven :
    frontierBasis 7 =
      ([226854911280625642308916404954512140970, 272225893536750770770699685945414569164,
        320265757102059730318470218759311257840, 338958311018522360492699998064329424640,
        340277174703306882242637262502835978240, 340282366841710300967557013907638845440,
        340282366920938463444927863358058659840, 0, 340282366920938463463374607431768211455] :
        List (BitVec 128)) := by
  decide

theorem frontierInputColumn_bit {n : ℕ} (i : Fin n) (row : Fin (2 ^ n)) :
    (frontierInputColumn n i).getLsbD row.val = row.val.testBit i.val := by
  rw [frontierInputColumn, BitVec.getLsbD_ofNat, bit_index _ row]
  simp [rowInput, row.isLt]

private def readRow {w : ℕ} (row : Fin w) (cols : List (BitVec w)) : List Bool :=
  cols.map fun c => c.getLsbD row.val

private theorem readRow_getD {w : ℕ} (row : Fin w) (cols : List (BitVec w)) (i : ℕ) :
    (readRow row cols).getD i false = (cols.getD i 0).getLsbD row.val := by
  have hzero : (0 : BitVec w).getLsbD row.val = false := BitVec.getLsbD_zero
  simpa only [readRow, hzero] using
    (List.getD_map cols (0 : BitVec w) (fun c => c.getLsbD row.val) (n := i))

private def gateColumn {w : ℕ} (cols : List (BitVec w)) (g : Gate) : BitVec w :=
  let args := g.inputs.map fun i => cols.getD i 0
  match g.op with
  | .and => args.getD 0 (BitVec.allOnes w) &&& args.getD 1 (BitVec.allOnes w)
  | .or => args.getD 0 0 ||| args.getD 1 0
  | .not => ~~~(args.getD 0 0)
  | _ => 0

private def pushColumn {w : ℕ} (cols : List (BitVec w)) (g : Gate) : List (BitVec w) :=
  cols ++ [gateColumn cols g]

private abbrev FrontierOp (g : Gate) : Prop :=
  g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not

private theorem gateColumn_bit {w : ℕ} (row : Fin w) (cols : List (BitVec w)) (g : Gate)
    (hop : FrontierOp g) (hlen : g.inputs.length ≤ 2) :
    (gateColumn cols g).getLsbD row.val =
      g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false) := by
  have hread (i : ℕ) : (readRow row cols)[i]?.getD false = (cols[i]?.getD 0)[row.val] := by
    rw [← List.getD_eq_getElem?_getD, readRow_getD, BitVec.getLsbD_eq_getElem row.isLt,
      List.getD_eq_getElem?_getD]
  obtain ⟨op, args⟩ := g
  rcases hop with rfl | rfl | rfl <;>
    rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩ <;>
    simp_all [gateColumn, GateOp.eval, row.isLt]

private theorem getD_mem_available {α : Type} (a : Finset α) (cols : List α) (d : α)
    (hd : d ∈ a) (hcols : ∀ c ∈ cols, c ∈ a) (i : ℕ) : cols.getD i d ∈ a := by
  by_cases hi : i < cols.length
  · rw [List.getD_eq_getElem cols d hi]
    exact hcols _ (List.getElem_mem hi)
  · rw [List.getD_eq_default cols d (by omega)]
    exact hd

private theorem gateColumn_move {w : ℕ} (a : Finset (BitVec w))
    (cols : List (BitVec w)) (g : Gate) (hop : FrontierOp g)
    (hzero : (0 : BitVec w) ∈ a) (hones : BitVec.allOnes w ∈ a)
    (hcols : ∀ c ∈ cols, c ∈ a) : Move a (gateColumn cols g) := by
  let args := g.inputs.map fun i => cols.getD i 0
  have hargs : ∀ c ∈ args, c ∈ a := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact getD_mem_available a cols 0 hzero hcols i
  rcases hop with h | h | h
  · simp only [gateColumn, h]
    exact Move.meet _ _ (getD_mem_available a args _ hones hargs 0)
      (getD_mem_available a args _ hones hargs 1)
  · simp only [gateColumn, h]
    exact Move.join _ _ (getD_mem_available a args _ hzero hargs 0)
      (getD_mem_available a args _ hzero hargs 1)
  · simp only [gateColumn, h]
    exact Move.neg _ (getD_mem_available a args _ hzero hargs 0)

private theorem reach_columns {w : ℕ} (gs : List Gate) (a : Finset (BitVec w))
    (cols : List (BitVec w)) (o s : ℕ) (hzero : (0 : BitVec w) ∈ a)
    (hones : BitVec.allOnes w ∈ a) (hcols : ∀ c ∈ cols, c ∈ a)
    (hop : ∀ g ∈ gs, FrontierOp g) (hs : gs.length ≤ s) :
    Reach a s ((gs.foldl pushColumn cols).getD o 0) := by
  induction gs generalizing a cols s with
  | nil => exact Reach.done (getD_mem_available a cols 0 hzero hcols o)
  | cons g gs ih =>
    cases s with
    | zero => simp at hs
    | succ s =>
      have hmove := gateColumn_move a cols g (hop g List.mem_cons_self) hzero hones hcols
      refine Reach.step hmove (ih (insert (gateColumn cols g) a) (pushColumn cols g) s
        (Finset.mem_insert_of_mem hzero) (Finset.mem_insert_of_mem hones) ?_ ?_ (by simpa using hs))
      · intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact Finset.mem_insert_of_mem (hcols c h)
        · have he : c = gateColumn cols g := List.mem_singleton.mp h
          subst c
          exact Finset.mem_insert_self _ _
      · exact fun g hg => hop g (List.mem_cons_of_mem _ hg)

private theorem readRow_fold {w : ℕ} (row : Fin w) (gs : List Gate) (cols : List (BitVec w))
    (hok : ∀ g ∈ gs, FrontierOp g ∧ g.inputs.length ≤ 2) :
    readRow row (gs.foldl pushColumn cols) = (Circuit.mk gs 0).wires (readRow row cols) := by
  induction gs generalizing cols with
  | nil => rfl
  | cons g gs ih =>
    have hg := hok g List.mem_cons_self
    change readRow row (gs.foldl pushColumn (pushColumn cols g)) =
      (Circuit.mk gs 0).wires (readRow row cols ++
        [g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false)])
    rw [ih (pushColumn cols g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))]
    have hpush : readRow row (pushColumn cols g) = readRow row cols ++
        [g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false)] := by
      simp only [readRow, pushColumn, List.map_append, List.map_cons, List.map_nil,
        gateColumn_bit row cols g hg.1 hg.2]
    rw [hpush]

private theorem readRow_inputs {n : ℕ} (row : Fin (2 ^ n)) :
    readRow row (List.ofFn (frontierInputColumn n)) = List.ofFn (rowInput row) := by
  rw [readRow, List.map_ofFn]
  congr 1
  funext i
  exact frontierInputColumn_bit i row

theorem reach_of_hasCircuitSize {n s T : ℕ}
    (h : HasCircuitSize n (fun x => T.testBit (tableIndex x)) s) :
    Reach (frontierAvailable n) s (BitVec.ofNat (2 ^ n) T) := by
  obtain ⟨C, hfan, hsize, hC⟩ := h
  have hok (g : Gate) (hg : g ∈ C.gates) : FrontierOp g ∧ g.inputs.length ≤ 2 := by
    simpa only [FrontierOp, Set.mem_insert_iff, Set.mem_singleton_iff] using hfan g hg
  let cols := List.ofFn (frontierInputColumn n)
  have hcols : ∀ c ∈ cols, c ∈ frontierAvailable n := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hzero : (0 : BitVec (2 ^ n)) ∈ frontierAvailable n := Finset.mem_insert_self _ _
  have hones : BitVec.allOnes (2 ^ n) ∈ frontierAvailable n :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hreach := reach_columns C.gates (frontierAvailable n) cols C.output s hzero hones hcols
    (fun g hg => (hok g hg).1) hsize
  have hout : (C.gates.foldl pushColumn cols).getD C.output 0 = BitVec.ofNat (2 ^ n) T := by
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    let row : Fin (2 ^ n) := ⟨r, hr⟩
    change ((C.gates.foldl pushColumn cols).getD C.output 0).getLsbD row.val = _
    rw [← readRow_getD, readRow_fold row C.gates cols hok, readRow_inputs]
    change C.eval (List.ofFn (rowInput row)) = _
    rw [hC]
    change T.testBit (tableIndex (rowInput row)) = _
    rw [index_rowInput, BitVec.getLsbD_ofNat]
    simp [row, hr]
  rwa [hout] at hreach

private theorem reach_agree_on_rows {a : Finset (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach a k target) {i j : ℕ} (hi : i < w) (hj : j < w)
    (hAgree : ∀ x ∈ a, x.getLsbD i = x.getLsbD j) :
    target.getLsbD i = target.getLsbD j := by
  induction hReach with
  | done hx => exact hAgree _ hx
  | step hMove _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · cases hMove with
      | neg x hx =>
        simp only [BitVec.getLsbD_not, hi, hj, decide_true, Bool.true_and, hAgree x hx]
      | meet x y hx hy => simp only [BitVec.getLsbD_and, hAgree x hx, hAgree y hy]
      | join x y hx hy => simp only [BitVec.getLsbD_or, hAgree x hx, hAgree y hy]
    · exact hAgree z hz

def pickRows {w : ℕ} (rs : List (Fin w)) (x : BitVec w) : BitVec rs.length :=
  (BitVec.ofBoolListLE (rs.map (fun i => x.getLsbD i.val))).cast (by simp)

theorem pickRows_bit {w : ℕ} (rs : List (Fin w)) (x : BitVec w) (i : ℕ) (hi : i < rs.length) :
    (pickRows rs x).getLsbD i = x.getLsbD (rs[i].val) := by
  simp only [pickRows, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

theorem pickRows_neg {w : ℕ} (rs : List (Fin w)) (x : BitVec w) :
    pickRows rs (~~~x) = ~~~(pickRows rs x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pickRows_bit _ _ _ hi, BitVec.getLsbD_not, decide_eq_true hi, decide_eq_true rs[i].isLt, Bool.true_and]

theorem pickRows_meet {w : ℕ} (rs : List (Fin w)) (x y : BitVec w) :
    pickRows rs (x &&& y) = pickRows rs x &&& pickRows rs y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, pickRows_bit _ _ _ hi]

theorem pickRows_join {w : ℕ} (rs : List (Fin w)) (x y : BitVec w) :
    pickRows rs (x ||| y) = pickRows rs x ||| pickRows rs y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, pickRows_bit _ _ _ hi]

theorem reach_pickRows {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (rs : List (Fin w)) :
    Reach (a.image (pickRows rs)) k (pickRows rs t) := by
  induction h with
  | done hx => exact .done (Finset.mem_image_of_mem _ hx)
  | @step a k x y op _ ih =>
    refine .step (x := pickRows rs x) ?_ (by simpa only [Finset.image_insert] using ih)
    cases op with
    | neg x hx => rw [pickRows_neg]; exact .neg _ (Finset.mem_image_of_mem _ hx)
    | meet x y hx hy => rw [pickRows_meet]; exact .meet _ _ (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
    | join x y hx hy => rw [pickRows_join]; exact .join _ _ (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)

private def constantProjection {w : ℕ} (rs : List (Fin w))
    (a : Finset (BitVec w)) : Finset (BitVec rs.length) :=
  insert 0 (insert (BitVec.allOnes rs.length) (a.image (pickRows rs)))

private theorem constantProjection_mem {w : ℕ} {rs : List (Fin w)}
    {a : Finset (BitVec w)} {x : BitVec w} (hx : x ∈ a) :
    pickRows rs x ∈ constantProjection rs a := by
  simp [constantProjection, Finset.mem_image_of_mem (pickRows rs) hx]

private theorem constantProjection_insert {w : ℕ} (rs : List (Fin w))
    (x : BitVec w) (a : Finset (BitVec w)) :
    constantProjection rs (insert x a) = insert (pickRows rs x) (constantProjection rs a) := by
  ext y
  simp [constantProjection, Finset.image_insert, or_assoc, or_left_comm, or_comm]

private theorem move_constantProjection {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x : BitVec w} (hm : Move a x) :
    Move (constantProjection rs a) (pickRows rs x) := by
  cases hm with
  | neg x hx =>
    rw [pickRows_neg]
    exact .neg _ (constantProjection_mem hx)
  | meet x y hx hy =>
    rw [pickRows_meet]
    exact .meet _ _ (constantProjection_mem hx) (constantProjection_mem hy)
  | join x y hx hy =>
    rw [pickRows_join]
    exact .join _ _ (constantProjection_mem hx) (constantProjection_mem hy)

private theorem move_without_or_already_projected {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = BitVec.allOnes rs.length) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  cases hm with
  | neg x hx =>
    by_cases he : x = z
    · right
      simp [he, pickRows_neg, hz, constantProjection]
    · exact .inl (.neg _ (Finset.mem_erase.mpr ⟨he, hx⟩))
  | meet x y hx hy =>
    by_cases hex : x = z
    · right
      rw [pickRows_meet, hex, hz, BitVec.allOnes_and]
      exact constantProjection_mem hy
    · by_cases hey : y = z
      · right
        rw [pickRows_meet, hey, hz, BitVec.and_allOnes]
        exact constantProjection_mem hx
      · exact .inl (.meet _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))
  | join x y hx hy =>
    by_cases hex : x = z
    · right
      simp [pickRows_join, hex, hz, constantProjection]
    · by_cases hey : y = z
      · right
        simp [pickRows_join, hey, hz, constantProjection]
      · exact .inl (.join _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))

private theorem move_without_zero {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = 0) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  cases hm with
  | neg x hx =>
    by_cases he : x = z
    · right
      simp [he, pickRows_neg, hz, constantProjection]
    · exact .inl (.neg _ (Finset.mem_erase.mpr ⟨he, hx⟩))
  | meet x y hx hy =>
    by_cases hex : x = z
    · right
      simp [pickRows_meet, hex, hz, constantProjection]
    · by_cases hey : y = z
      · right
        simp [pickRows_meet, hey, hz, constantProjection]
      · exact .inl (.meet _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))
  | join x y hx hy =>
    by_cases hex : x = z
    · right
      rw [pickRows_join, hex, hz]
      change (0#rs.length ||| pickRows rs y) ∈ _
      rw [BitVec.zero_or]
      exact constantProjection_mem hy
    · by_cases hey : y = z
      · right
        rw [pickRows_join, hey, hz]
        change (pickRows rs x ||| 0#rs.length) ∈ _
        rw [BitVec.or_zero]
        exact constantProjection_mem hx
      · exact .inl (.join _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))

private theorem move_without_constant {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = 0 ∨ pickRows rs z = BitVec.allOnes rs.length) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  rcases hz with hz | hz
  · exact move_without_zero rs hz hm
  · exact move_without_or_already_projected rs hz hm
theorem reach_save_constant {w k : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {t z : BitVec w}
    (hz : pickRows rs z = 0 ∨ pickRows rs z = BitVec.allOnes rs.length) (hReach : Reach a k t) :
    Reach (a.erase z) k t ∨ t = z ∨
      ∃ l < k, Reach (constantProjection rs a) l (pickRows rs t) := by
  induction hReach with
  | @done a t k ht =>
    by_cases htz : t = z
    · exact .inr (.inl htz)
    · exact .inl (.done (Finset.mem_erase.mpr ⟨htz, ht⟩))
  | @step a k x t hm htail ih =>
    rcases move_without_constant rs hz hm with hExisting | hGone
    · rcases ih with h | h | ⟨l, hl, h⟩
      · left
        refine .step hExisting (reach_mono h ?_)
        intro y hy
        simp only [Finset.mem_erase, Finset.mem_insert] at hy ⊢
        tauto
      · exact .inr (.inl h)
      · right
        right
        refine ⟨l + 1, by omega, .step (move_constantProjection rs hm) ?_⟩
        simpa only [constantProjection_insert] using h
    · right
      right
      refine ⟨k, Nat.lt_succ_self k, reach_mono (reach_pickRows htail rs) ?_⟩
      rw [Finset.image_insert]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hGone
      · simp [constantProjection, hy]

namespace Restricted

def NoTrimThrough {w : ℕ} (t : BitVec w) (budget : ℕ) (xs : List (BitVec w)) : Prop :=
  ∀ l ≤ budget, ¬ Trim t l xs.toFinset

def sameFrontier {w : ℕ} (xs ys : List (BitVec w)) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

theorem sameFrontier_toFinset {w : ℕ} {xs ys : List (BitVec w)}
    (h : sameFrontier xs ys = true) : xs.toFinset = ys.toFinset := by
  obtain ⟨hxy, hyx⟩ := Bool.and_eq_true_iff.mp h
  ext q
  simp only [List.mem_toFinset]
  exact ⟨fun hq => of_decide_eq_true (List.all_eq_true.mp hxy q hq),
    fun hq => of_decide_eq_true (List.all_eq_true.mp hyx q hq)⟩

def PruneSound {w : ℕ} (t : BitVec w) (prune : List (BitVec w) → Bool) : Prop :=
  ∀ xs k, Reach xs.toFinset k t → prune xs = true

def cheapReject {w : ℕ} (prune : List (BitVec w) → Bool) (t : BitVec w)
    (budget : ℕ) (xs : List (BitVec w)) : Bool :=
  decide (t ∉ xs) &&
    (decide (budget + 1 < xs.length) ||
      match budget with
      | 0 => true
      | 1 => (choices xs).all fun e => decide (e.value ≠ t)
      | _ + 2 => !prune xs)

private theorem cheapReject_refutes {w budget l : ℕ} {t : BitVec w}
    {prune : List (BitVec w) → Bool} (hp : PruneSound t prune)
    {xs : List (BitVec w)} (hn : xs.Nodup) {b : Finset (BitVec w)}
    (hb : xs.toFinset = b) (hl : l ≤ budget) (ht : Trim t l b)
    (hcheck : cheapReject prune t budget xs = true) : False := by
  have hAnd := Bool.and_eq_true_iff.mp hcheck
  have ha : t ∉ xs := of_decide_eq_true hAnd.1
  have hlen : xs.length ≤ budget + 1 := by
    rw [← List.toFinset_card_of_nodup hn, hb]
    exact le_trans (trim_card ht) (by omega)
  have htest := hAnd.2
  simp only [decide_eq_false (not_lt_of_ge hlen), Bool.false_or] at htest
  cases ht with
  | done =>
    exact ha (List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t))
  | @step l b e order used fresh next =>
    cases budget with
    | zero => omega
    | succ budget =>
      cases budget with
      | zero =>
        have hz : l = 0 := by omega
        subst l
        cases next
        have he : e ∈ choices xs := choice_mem xs e
          (by rw [hb]; exact Finset.subset_union_right) order
        have hne : e.value ≠ t := of_decide_eq_true (List.all_eq_true.mp htest e he)
        exact hne (Finset.mem_singleton.mp used)
      | succ budget =>
        have hr : Reach xs.toFinset (l + 1) t :=
          hb.symm ▸ trim_reach (Trim.step e order used fresh next)
        have hpass := hp xs (l + 1) hr
        simp [hpass] at htest

theorem cheapReject_sound {w budget : ℕ} {t : BitVec w}
    {prune : List (BitVec w) → Bool} (hp : PruneSound t prune)
    {xs : List (BitVec w)} (hn : xs.Nodup)
    (h : cheapReject prune t budget xs = true) : NoTrimThrough t budget xs :=
  fun _ hl ht => cheapReject_refutes hp hn rfl hl ht h

def sharpChildren {w : ℕ} (lower : ℕ) (xs : List (BitVec w)) (e : StepExpr w) :
    List (List (BitVec w)) :=
  if xs.length = lower + 2 then
    [e.value :: xs.filter (fun x => decide (x ∉ e.args))]
  else children xs e

theorem sharpChildren_subset {w lower : ℕ} {xs ys : List (BitVec w)} {e : StepExpr w}
    (h : ys ∈ sharpChildren lower xs e) : ys ∈ children xs e := by
  unfold sharpChildren at h
  split at h
  · rw [List.mem_singleton] at h
    subst ys
    exact List.mem_map.mpr ⟨e.args, List.mem_sublists.mpr (List.Sublist.refl _), rfl⟩
  · exact h

theorem sharpChild_mem {w lower l : ℕ} {t : BitVec w} (xs : List (BitVec w))
    (e : StepExpr w) (b : Finset (BitVec w)) (hn : xs.Nodup) (hb : xs.toFinset = e.before b)
    (used : e.value ∈ b) (ht : Trim t l b) (hl : l ≤ lower) :
    ∃ ys ∈ sharpChildren lower xs e, ys.toFinset = b := by
  by_cases htight : xs.length = lower + 2
  · have ha : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    have hsize : (e.before b).card = lower + 2 := by
      rw [← hb, List.toFinset_card_of_nodup hn, htight]
    have hsum := Finset.card_union_add_card_inter (b.erase e.value) e.args.toFinset
    change (e.before b).card + ((b.erase e.value) ∩ e.args.toFinset).card = _ at hsum
    have hpos : 0 < b.card := Finset.card_pos.mpr ⟨e.value, used⟩
    have herase := Finset.card_erase_of_mem used
    have hchild := trim_card ht
    have hzero : ((b.erase e.value) ∩ e.args.toFinset).card = 0 := by omega
    have hdis := Finset.card_eq_zero.mp hzero
    have hnot (q : BitVec w) (hq : q ∈ b.erase e.value) : q ∉ e.args := by
      intro hq'
      have hh := Finset.mem_inter.mpr ⟨hq, List.mem_toFinset.mpr hq'⟩
      rw [hdis] at hh
      exact Finset.notMem_empty q hh
    refine ⟨e.value :: xs.filter (fun x => decide (x ∉ e.args)), by simp [sharpChildren, htight], ?_⟩
    ext q
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    have hxs : q ∈ xs ↔ (q ≠ e.value ∧ q ∈ b) ∨ q ∈ e.args := by
      rw [← List.mem_toFinset, hb]
      simp [StepExpr.before]
    constructor
    · rintro (rfl | ⟨hq, hnone⟩)
      · exact used
      · exact ((hxs.mp hq).resolve_right hnone).2
    · intro hq
      by_cases he : q = e.value
      · exact Or.inl he
      · exact Or.inr ⟨hxs.mpr (Or.inl ⟨he, hq⟩), hnot q (Finset.mem_erase.mpr ⟨he, hq⟩)⟩
  · simpa [sharpChildren, htight] using child_mem xs e b hb used

def rejectSharp {w : ℕ} (closed : List (BitVec w) → Bool) (t : BitVec w)
    (lower : ℕ) (xs : List (BitVec w)) : Bool :=
  decide (t ∉ xs) && (choices xs).all fun e =>
    decide (e.value ∈ xs) || (sharpChildren lower xs e).all closed

private theorem rejectSharp_refutes {w lower l : ℕ} {t : BitVec w}
    {closed : List (BitVec w) → Bool}
    (hc : ∀ ys, ys.Nodup → closed ys = true → NoTrimThrough t lower ys)
    {xs : List (BitVec w)} (hn : xs.Nodup) {b : Finset (BitVec w)}
    (hb : xs.toFinset = b) (hl : l ≤ lower + 1) (ht : Trim t l b)
    (hcheck : rejectSharp closed t lower xs = true) : False := by
  obtain ⟨ha, hall⟩ := Bool.and_eq_true_iff.mp hcheck
  cases ht with
  | done =>
    exact (of_decide_eq_true ha) (List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t))
  | @step l b e order used fresh next =>
    have he := choice_mem xs e (by rw [hb]; exact Finset.subset_union_right) order
    have hne : e.value ∉ xs := fun h => fresh (hb ▸ List.mem_toFinset.mpr h)
    have hbranch := List.all_eq_true.mp hall e he
    simp only [decide_eq_false hne, Bool.false_or] at hbranch
    have hsmall : l ≤ lower := by omega
    obtain ⟨ys, hy, hys⟩ := sharpChild_mem xs e b hn hb used next hsmall
    have hchild := List.all_eq_true.mp hbranch ys hy
    exact hc ys (children_nodup hn hne (sharpChildren_subset hy)) hchild l hsmall (hys.symm ▸ next)

theorem rejectSharp_sound {w lower : ℕ} {t : BitVec w}
    {closed : List (BitVec w) → Bool}
    (hc : ∀ ys, ys.Nodup → closed ys = true → NoTrimThrough t lower ys)
    {xs : List (BitVec w)} (hn : xs.Nodup) (hcheck : rejectSharp closed t lower xs = true) :
    NoTrimThrough t (lower + 1) xs :=
  fun _ hl ht => rejectSharp_refutes hc hn rfl hl ht hcheck

def CutSound {w : ℕ} (t : BitVec w) (cut : ℕ → List (BitVec w) → Bool) : Prop :=
  ∀ xs l budget, l ≤ budget → xs.Nodup → Trim t l xs.toFinset → cut budget xs = true

def cutReject {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (budget : ℕ) (xs : List (BitVec w)) : Bool :=
  cheapReject (fun _ => true) t budget xs || !cut budget xs

theorem cutReject_sound {w budget : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} (hp : CutSound t cut)
    {xs : List (BitVec w)} (hn : xs.Nodup) (h : cutReject cut t budget xs = true) :
    NoTrimThrough t budget xs := by
  rcases Bool.or_eq_true_iff.mp h with hb | hb
  · exact cheapReject_sound (fun _ _ _ => rfl) hn hb
  · intro l hl ht
    have pass := hp xs l budget hl hn ht
    simp [pass] at hb

theorem noReach_of_needed {w budget : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool} (hp : PruneSound t p)
    (needed : ∀ x ∈ xs, p (xs.filter fun y => decide (y ≠ x)) = false)
    (bad : NoTrimThrough t budget xs) : ¬ Reach xs.toFinset budget t := by
  intro reach
  obtain ⟨l, hl, b, hb, ht⟩ := trim_of_reach reach
  have hsub : xs.toFinset ⊆ b := by
    intro x hx
    by_contra hmiss
    have hfilter : b ⊆ (xs.filter fun y => decide (y ≠ x)).toFinset := by
      intro y hy
      have hne : y ≠ x := fun e => hmiss (e ▸ hy)
      simp [hne, List.mem_toFinset.mp (hb hy)]
    have hpass := hp _ l (reach_mono (trim_reach ht) hfilter)
    rw [needed x (List.mem_toFinset.mp hx)] at hpass
    contradiction
  exact bad l hl ((Finset.Subset.antisymm hsub hb).symm ▸ ht)

variable {w : ℕ}

private def rowDifferences (d : ℕ) (x : BitVec w) : BitVec w :=
  x ^^^ x.rotateRight d

private def differenceCoverage (d : ℕ) (xs : List (BitVec w)) : BitVec w :=
  xs.foldl (fun seen x => seen ||| rowDifferences d x) 0

def separated (shifts : List ℕ) (xs : List (BitVec w)) (target : BitVec w) : Bool :=
  shifts.all fun d =>
    let needed := rowDifferences d target
    (needed &&& differenceCoverage d xs) == needed

private def rotatedIndex (w d i : ℕ) : ℕ :=
  if i < w - (d % w) then (d % w) + i else i - (w - (d % w))

private theorem rotatedIndex_lt (d : ℕ) {i : ℕ} (hi : i < w) :
    rotatedIndex w d i < w := by
  unfold rotatedIndex
  split <;> omega

private theorem rowDifferences_bit_false (d i : ℕ) (x : BitVec w) (hi : i < w) :
    (rowDifferences d x).getLsbD i = false ↔
      x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
  have hRotated : (x.rotateRight d).getLsbD i = x.getLsbD (rotatedIndex w d i) := by
    rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < w - (d % w) <;> simp [rotatedIndex, hi, h]
  rw [rowDifferences, BitVec.getLsbD_xor, hRotated]
  cases x.getLsbD i <;> cases x.getLsbD (rotatedIndex w d i) <;> decide

private theorem foldl_coverage_bit_false (xs : List (BitVec w)) (d i : ℕ) (acc : BitVec w) :
    (xs.foldl (fun seen x => seen ||| rowDifferences d x) acc).getLsbD i = false ↔
      acc.getLsbD i = false ∧ ∀ x ∈ xs, (rowDifferences d x).getLsbD i = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, BitVec.getLsbD_or, Bool.or_eq_false_iff,
      List.forall_mem_cons, and_assoc]

private theorem reach_agree_on_rows {a : Finset (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach a k target) {i j : ℕ} (hi : i < w) (hj : j < w)
    (hAgree : ∀ x ∈ a, x.getLsbD i = x.getLsbD j) :
    target.getLsbD i = target.getLsbD j := by
  induction hReach with
  | done hx => exact hAgree _ hx
  | step hMove _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · cases hMove with
      | neg x hx =>
        simp only [BitVec.getLsbD_not, hi, hj, decide_true, Bool.true_and, hAgree x hx]
      | meet x y hx hy => simp only [BitVec.getLsbD_and, hAgree x hx, hAgree y hy]
      | join x y hx hy => simp only [BitVec.getLsbD_or, hAgree x hx, hAgree y hy]
    · exact hAgree z hz

private theorem covered_of_reach {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (d : ℕ) (hReach : Reach xs.toFinset k target) :
    rowDifferences d target &&& differenceCoverage d xs = rowDifferences d target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases hSeen : (differenceCoverage d xs).getLsbD i with
  | false =>
    have hInputs := ((foldl_coverage_bit_false xs d i 0).mp hSeen).2
    have hAgree : ∀ x ∈ xs.toFinset, x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
      intro x hx
      exact (rowDifferences_bit_false d i x hi).mp (hInputs x (List.mem_toFinset.mp hx))
    have hTarget := (rowDifferences_bit_false d i target hi).mpr
      (reach_agree_on_rows hReach hi (rotatedIndex_lt d hi) hAgree)
    simp only [Bool.and_false, hTarget]
  | true => simp only [Bool.and_true]

theorem separated_of_reach (shifts : List ℕ) {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach xs.toFinset k target) : separated shifts xs target = true := by
  unfold separated
  rw [List.all_eq_true]
  intro d _
  exact beq_iff_eq.mpr (covered_of_reach d hReach)

theorem trim_tight_closed {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)}
    {P : BitVec w → Prop} (h : Trim t k b) (tight : b.card = k+1)
    (meet : ∀ x y, P x → P y → P (x &&& y)) (join : ∀ x y, P x → P y → P (x ||| y))
    (base : ∀ x ∈ b, P x) : P t := by
  induction h with
  | done => exact base _ (by simp)
  | @step k b e order used fresh rest ih =>
    have he := Finset.card_erase_of_mem used
    have hu := Finset.card_union_le (b.erase e.value) e.args.toFinset
    have lim := trim_card rest
    have bp : 0 < b.card := Finset.card_pos.mpr ⟨_,used⟩
    have hd : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    change ((b.erase e.value) ∪ e.args.toFinset).card = _ at tight
    have nneed : e.args.toFinset.card = 2 := by omega
    have nt : b.card = k+1 := by omega
    apply ih nt
    intro q hq
    by_cases eq : q = e.value
    · subst q
      have par (x) (hx : x ∈ e.args) : P x :=
        base x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
      cases e with
      | neg x => simp [StepExpr.args] at nneed
      | meet x y => exact meet _ _ (par x (by simp [StepExpr.args])) (par y (by simp [StepExpr.args]))
      | join x y => exact join _ _ (par x (by simp [StepExpr.args])) (par y (by simp [StepExpr.args]))
    · exact base q (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩))

def directionalGap {w : ℕ} (d : ℕ) (x : BitVec w) : BitVec w :=
  x &&& ~~~(x.rotateRight d)

def monotoneCoverage {w : ℕ} (d : ℕ) (xs : List (BitVec w)) (t : BitVec w) : Bool :=
  let needed := directionalGap d t
  (needed &&& xs.foldl (fun acc x => acc ||| directionalGap d x) 0) == needed

theorem gap_zero {w : ℕ} (d i : ℕ) (x : BitVec w) (hi : i < w) :
    (directionalGap d x).getLsbD i = false ↔
      (x.getLsbD i = true → x.getLsbD (rotatedIndex w d i) = true) := by
  have hrot : (x.rotateRight d).getLsbD i = x.getLsbD (rotatedIndex w d i) := by
    rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < w - (d % w) <;> simp [rotatedIndex,hi,h]
  simp only [directionalGap,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true hi,
    Bool.true_and,hrot]
  cases x.getLsbD i <;> cases x.getLsbD (rotatedIndex w d i) <;> decide

theorem directional_fold {w : ℕ} (xs : List (BitVec w)) (d i : ℕ) (acc : BitVec w) :
    (xs.foldl (fun seen x => seen ||| directionalGap d x) acc).getLsbD i = false ↔
      acc.getLsbD i = false ∧ ∀ x ∈ xs, (directionalGap d x).getLsbD i = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,BitVec.getLsbD_or,Bool.or_eq_false_iff,List.forall_mem_cons,
      and_assoc]

theorem monotoneCoverage_tight {w k : ℕ} {xs : List (BitVec w)} {t : BitVec w}
    (d : ℕ) (h : Trim t k xs.toFinset) (tight : xs.toFinset.card = k+1) :
    monotoneCoverage d xs t = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases cc : (xs.foldl (fun seen x => seen ||| directionalGap d x) 0).getLsbD i with
  | true => simp only [Bool.and_true]
  | false =>
    let j := rotatedIndex w d i
    let P := fun x : BitVec w => x.getLsbD i = true → x.getLsbD j = true
    have inputs := ((directional_fold xs d i 0).mp cc).2
    have pm (x y : BitVec w) (hx : P x) (hy : P y) : P (x &&& y) := by
      simp only [P,BitVec.getLsbD_and,Bool.and_eq_true_iff] at *
      exact fun ⟨a,b⟩ => ⟨hx a,hy b⟩
    have po (x y : BitVec w) (hx : P x) (hy : P y) : P (x ||| y) := by
      simp only [P,BitVec.getLsbD_or,Bool.or_eq_true_iff] at *
      exact Or.imp hx hy
    have target : P t := trim_tight_closed h tight pm po (fun x hx =>
      (gap_zero d i x hi).mp (inputs x (List.mem_toFinset.mp hx)))
    have hz := (gap_zero d i t hi).mpr target
    simp only [Bool.and_false,hz]

def tightFilter {w : ℕ} (d : ℕ) (t : BitVec w) (k : ℕ) (xs : List (BitVec w)) : Bool :=
  if xs.length = k+1 then monotoneCoverage d xs t else separated [d] xs t

theorem tightFilter_ok {w l k : ℕ} {t : BitVec w} (d : ℕ) (xs : List (BitVec w))
    (hl : l ≤ k) (nodup : xs.Nodup) (h : Trim t l xs.toFinset) :
    tightFilter d t k xs = true := by
  unfold tightFilter
  split
  · rename_i eq
    have card := List.toFinset_card_of_nodup nodup
    have bound := trim_card h
    exact monotoneCoverage_tight d h (by omega)
  · exact separated_of_reach [d] (trim_reach h)

inductive MemoTree (α : Type) where
  | leaf (value : α)
  | fork (even odd : MemoTree α)

def MemoTree.get {α : Type} : MemoTree α → ℕ → α
  | .leaf x, _ => x
  | .fork even odd, n =>
    if n % 2 = 0 then even.get (n / 2) else odd.get (n / 2)

structure IndexedBuckets where
  size : ℕ
  tree : MemoTree (List ℕ)

def IndexedBuckets.get (buckets : IndexedBuckets) (i : ℕ) : List ℕ :=
  if i < buckets.size then buckets.tree.get i else []

def indexedEmpty : IndexedBuckets := ⟨0, .leaf []⟩

def indexedUnpack {w : ℕ} (columns : MemoTree (BitVec w)) (code : ℕ) : List (BitVec w) :=
  (List.range (code % 16)).map fun i => columns.get (code / 2 ^ (4 + 12 * i) % 4096)

def indexedHash {w : ℕ} (xs : List (BitVec w)) : ℕ :=
  xs.foldl (fun acc x =>
    let v := x.toNat
    let h := (v + v / 524288 + v / 137438953472 + v / 144115188075855872) % 65536
    acc + h * (2 * h + 1)) 0

def IndexedSound {w : ℕ} (t : BitVec w) (columns : MemoTree (BitVec w))
    (budget : ℕ) (buckets : IndexedBuckets) : Prop :=
  ∀ i < buckets.size, ∀ code ∈ buckets.tree.get i,
    NoTrimThrough t budget (indexedUnpack columns code)

theorem indexedEmpty_sound {w budget : ℕ} {t : BitVec w} {columns : MemoTree (BitVec w)} :
    IndexedSound t columns budget indexedEmpty := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

def indexedLookup {w : ℕ} (columns : MemoTree (BitVec w)) (memo : IndexedBuckets)
    (xs : List (BitVec w)) : Bool :=
  (memo.get (indexedHash xs % memo.size)).any fun code =>
    decide (code % 16 = xs.length) && sameFrontier xs (indexedUnpack columns code)

theorem indexedLookup_sound {w budget : ℕ} {t : BitVec w} {columns : MemoTree (BitVec w)}
    {memo : IndexedBuckets} {xs : List (BitVec w)}
    (hknown : IndexedSound t columns budget memo)
    (h : indexedLookup columns memo xs = true) : NoTrimThrough t budget xs := by
  unfold indexedLookup IndexedBuckets.get at h
  split at h
  · rename_i hi
    obtain ⟨code, hm, hok⟩ := List.any_eq_true.mp h
    have hset := sameFrontier_toFinset (Bool.and_eq_true_iff.mp hok).2
    intro l hl hTrim
    exact hknown _ hi code hm l hl (hset ▸ hTrim)
  · simp at h

def indexedChild {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (columns : MemoTree (BitVec w)) (memo : IndexedBuckets) (lower : ℕ)
    (xs : List (BitVec w)) : Bool :=
  cutReject cut t lower xs || indexedLookup columns memo xs

theorem indexedChild_sound {w lower : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} {columns : MemoTree (BitVec w)}
    {memo : IndexedBuckets} (hp : CutSound t cut) (hm : IndexedSound t columns lower memo)
    (xs : List (BitVec w)) (hn : xs.Nodup) (h : indexedChild cut t columns memo lower xs = true) :
    NoTrimThrough t lower xs := by
  rcases Bool.or_eq_true_iff.mp h with hc | hc
  · exact cutReject_sound hp hn hc
  · exact indexedLookup_sound hm hc

def indexedSlice (buckets : IndexedBuckets) (start count : ℕ) : List ℕ :=
  (List.range count).flatMap fun i => buckets.get (start + i)

def checkIndexedSlice {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (columns : MemoTree (BitVec w)) (memo buckets : IndexedBuckets) (lower start count : ℕ) : Bool :=
  (indexedSlice buckets start count).all fun code =>
    let xs := indexedUnpack columns code
    decide xs.Nodup && rejectSharp (indexedChild cut t columns memo lower) t lower xs

theorem checkIndexedTable_sound {w lower chunks chunkSize : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} {columns : MemoTree (BitVec w)}
    {memo buckets : IndexedBuckets} (hp : CutSound t cut) (hm : IndexedSound t columns lower memo)
    (hpositive : 0 < chunkSize) (hsize : buckets.size ≤ chunks * chunkSize)
    (hchecks : ∀ i < chunks,
      checkIndexedSlice cut t columns memo buckets lower (i * chunkSize) chunkSize = true) :
    IndexedSound t columns (lower + 1) buckets := by
  intro idx hidx code hcode
  have hc : idx / chunkSize < chunks :=
    (Nat.div_lt_iff_lt_mul hpositive).mpr (lt_of_lt_of_le hidx hsize)
  have hmem : code ∈ indexedSlice buckets (idx / chunkSize * chunkSize) chunkSize := by
    apply List.mem_flatMap.mpr
    refine ⟨idx % chunkSize, List.mem_range.mpr (Nat.mod_lt _ hpositive), ?_⟩
    rw [Nat.div_add_mod']
    simpa only [IndexedBuckets.get, hidx, ite_true] using hcode
  obtain ⟨hnd, hproof⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hchecks _ hc) code hmem)
  exact rejectSharp_sound (indexedChild_sound hp hm) (of_decide_eq_true hnd) hproof

abbrev restrictedRows : List (Fin 128) := [5, 5, 9, 9, 9, 9, 11, 19, 19, 39, 48, 48, 48, 50, 60, 62, 69, 73, 74, 74, 74, 74, 74, 80, 80, 80, 86, 92, 92, 103, 105, 106, 110, 110, 30, 99, 1, 46, 99, 108, 10, 3, 18, 35, 30, 46, 102, 18, 28, 46, 65, 65, 30, 46, 72, 99, 102, 16, 30, 99, 70, 28, 76, 102, 104, 42, 102, 108]
def restrictedBasis : List (BitVec 68) := [615878623727125503, 122043890107032576960, 239029518511187804675, 210152368433881071740, 2743136393474669952, 286618765797351292416, 255501663004620947456]
def restrictedTarget : BitVec 68 := 17179869183
def restrictedColumns : MemoTree (BitVec 68) :=
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 384) (.leaf 236430642441382593027))
                (.fork (.leaf 84847887673747898368) (.leaf 0)))
              (.fork
                (.fork (.leaf 2743136394011606915) (.leaf 286618765797351292800))
                (.fork (.leaf 124494129779760234432) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 16114385020) (.leaf 255501663004621011968))
                (.fork (.leaf 121431389252819394560) (.leaf 0)))
              (.fork
                (.fork (.leaf 37808347172348658624) (.leaf 292404768785878220415))
                (.fork (.leaf 210152368433881087100) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 536937347) (.leaf 239645397134377993215))
                (.fork (.leaf 85140784393966363008) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846318135476288) (.leaf 287771687302494748160))
                (.fork (.leaf 170650397646721515520) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878624255607807) (.leaf 257494276986636321283))
                (.fork (.leaf 122043890107493950400) (.leaf 0)))
              (.fork
                (.fork (.leaf 84235397799685980675) (.leaf 294982249390190755331))
                (.fork (.leaf 210296628758154575871) (.leaf 0))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 528546816) (.leaf 239029518511246524931))
                (.fork (.leaf 84851265374542299136) (.leaf 0)))
              (.fork
                (.fork (.leaf 2743136409589054972) (.leaf 286618767996374548416))
                (.fork (.leaf 154794120711501824000) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 612500854213182400) (.leaf 255501671800714034688))
                (.fork (.leaf 122043733976381423680) (.leaf 0)))
              (.fork
                (.fork (.leaf 39646231126465117632) (.leaf 294387766233567052415))
                (.fork (.leaf 210152368434418009087) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 1610809983) (.leaf 255501663004620947456))
                (.fork (.leaf 120598068583135772160) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846319209365628) (.leaf 292383373320855354880))
                (.fork (.leaf 202923790847686278144) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 2598876069738102784) (.leaf 275923007761348018815))
                (.fork (.leaf 122047267876546520063) (.leaf 0)))
              (.fork
                (.fork (.leaf 84847887673286500352) (.leaf 0))
                (.fork (.leaf 230666034918348407299) (.leaf 0)))))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 64896) (.leaf 239029518511187805059))
                (.fork (.leaf 84847898668864111552) (.leaf 0)))
              (.fork
                (.fork (.leaf 2743136395085479935) (.leaf 286618765797351423612))
                (.fork (.leaf 124494129848018337791) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 612498656263668224) (.leaf 255501663004621012480))
                (.fork (.leaf 121750990088279227904) (.leaf 0)))
              (.fork
                (.fork (.leaf 39501970802728550464) (.leaf 293847343383546101372))
                (.fork (.leaf 210152368434006900860) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 537001475) (.leaf 249715663382819961856))
                (.fork (.leaf 87591024066694020480) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846318672413251) (.leaf 289361902190825897856))
                (.fork (.leaf 173104015072320248895) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878638767637503) (.leaf 258244799397567135104))
                (.fork (.leaf 122043890108106449916) (.leaf 0)))
              (.fork
                (.fork (.leaf 84537754868735115779) (.leaf 295003633791906332796))
                (.fork (.leaf 230666034918348341760) (.leaf 0))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 536935936) (.leaf 239029663646722679683))
                (.fork (.leaf 84851276438378054655) (.leaf 0)))
              (.fork
                (.fork (.leaf 8529139382001533439) (.leaf 286622145764814749695))
                (.fork (.leaf 170650397646595686400) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878623727125503) (.leaf 255501674068456702975))
                (.fork (.leaf 122043890107032600512) (.leaf 0)))
              (.fork
                (.fork (.leaf 39646242174731878399) (.leaf 294532026556162637315))
                (.fork (.leaf 210152513569483055612) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 15040512000) (.leaf 255501663004620947840))
                (.fork (.leaf 121431244117821391424) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195991453737460160) (.leaf 292404767686895075327))
                (.fork (.leaf 210152368433881071740) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 2598876070342148611) (.leaf 286006267141087624192))
                (.fork (.leaf 122191383063607230403) (.leaf 0)))
              (.fork
                (.fork (.leaf 84847887673747832832) (.leaf 0))
                (.fork (.leaf 236421036970833149952) (.leaf 0))))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 64512) (.leaf 239029518511187804675))
                (.fork (.leaf 84847898668402738112) (.leaf 0)))
              (.fork
                (.fork (.leaf 2743136394548542972) (.leaf 286618765797351357955))
                (.fork (.leaf 124494129779760299971) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 292896720747012480) (.leaf 255501663004621012352))
                (.fork (.leaf 121750990087817830912) (.leaf 0)))
              (.fork
                (.fork (.leaf 37811724941862601727) (.leaf 292697665438367065024))
                (.fork (.leaf 210152368433948180604) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 536986115) (.leaf 249715663382819897344))
                (.fork (.leaf 85150244729450693120) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846318672347712) (.leaf 288064587321248120768))
                (.fork (.leaf 170650397646721516028) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878624255672319) (.leaf 258110144544975602179))
                (.fork (.leaf 122043890108106318784) (.leaf 0)))
              (.fork
                (.fork (.leaf 84537754868735050240) (.leaf 295000412222778172412))
                (.fork (.leaf 210768247056534324223) (.leaf 0))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 528547200) (.leaf 239029518512261677695))
                (.fork (.leaf 84851276437916681215) (.leaf 0)))
              (.fork
                (.fork (.leaf 3359015017201795071) (.leaf 286622143497072016896))
                (.fork (.leaf 154794120712038760963) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615867559891369984) (.leaf 255501673999737226176))
                (.fork (.leaf 122043890107032576960) (.leaf 0)))
              (.fork
                (.fork (.leaf 39646231127538990588) (.leaf 294532026555625700352))
                (.fork (.leaf 210152368434485117567) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 1610810367) (.leaf 255501663004620947580))
                (.fork (.leaf 120890821267800498752) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846319746286207) (.leaf 292404765419152342528))
                (.fork (.leaf 207553492364142968956) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 2598876069805211648) (.leaf 276535653749485331395))
                (.fork (.leaf 122047267876546543615) (.leaf 0)))
              (.fork
                (.fork (.leaf 84847887673286523904) (.leaf 0))
                (.fork (.leaf 230666034918348423043) (.leaf 0)))))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 528482304) (.leaf 239029518511187820035))
                (.fork (.leaf 84851265374080925696) (.leaf 0)))
              (.fork
                (.fork (.leaf 2743136408515181952) (.leaf 286618765797879774720))
                (.fork (.leaf 124497507549274177535) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 612498656263732736) (.leaf 255501671800713970176))
                (.fork (.leaf 121750993386285564480) (.leaf 0)))
              (.fork
                (.fork (.leaf 39501970803802423420) (.leaf 294369750735537684995))
                (.fork (.leaf 210152368434418008703) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 1073873020) (.leaf 254885795444729577472))
                (.fork (.leaf 120598068583135748608) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195846319209349244) (.leaf 291248466214699073024))
                (.fork (.leaf 202923790847686262784) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878639296119807) (.leaf 275923007760274145859))
                (.fork (.leaf 122047267807827043264) (.leaf 0)))
              (.fork
                (.fork (.leaf 84847887673286459392) (.leaf 0))
                (.fork (.leaf 230666034918348357120) (.leaf 0))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 536936963) (.leaf 239173778834857262979))
                (.fork (.leaf 84995536745471754115) (.leaf 0)))
              (.fork
                (.fork (.leaf 36903102414531395072) (.leaf 287771687302033374720))
                (.fork (.leaf 170650397646595686524) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 615878623727190015) (.leaf 255501674068456767487))
                (.fork (.leaf 122043890107032642499) (.leaf 0)))
              (.fork
                (.fork (.leaf 56118386668165021180) (.leaf 294532026557236510719))
                (.fork (.leaf 210296628757617638908) (.leaf 0)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 15568994304) (.leaf 255501663004620947971))
                (.fork (.leaf 121431244118895329919) (.leaf 0)))
              (.fork
                (.fork (.leaf 37195991454811333116) (.leaf 292404768785878155903))
                (.fork (.leaf 210152368433881072124) (.leaf 0))))
            (.fork
              (.fork
                (.fork (.leaf 2743136393474669952) (.leaf 286618765797351292416))
                (.fork (.leaf 124350014591625651136) (.leaf 0)))
              (.fork
                (.fork (.leaf 84847887673747897344) (.leaf 0))
                (.fork (.leaf 236421036970833150467) (.leaf 0))))))))
def restrictedCut : ℕ → List (BitVec 68) → Bool := tightFilter 34 restrictedTarget

theorem restrictedCutSound : CutSound restrictedTarget restrictedCut :=
  fun xs _ _ hl hn ht => tightFilter_ok 34 xs hl hn ht

def restrictedTable3 : IndexedBuckets := ⟨8,
  .fork
    (.fork
      (.leaf [])
      (.fork
        (.leaf [197958534627684, 197958534365604, 190246386205172])
        (.leaf [197950751113572, 197949677371764, 190245044027908])))
    (.fork
      (.fork
        (.leaf [190250142138724, 174862616953348, 174851881304580, 182556513796644, 174862616756772])
        (.leaf [158364306047332, 141868947931492, 153966259536244, 141868947865972, 148463601516948, 141868947669396, 197954776269236, 174862617084404, 174853223481844]))
      (.leaf []))⟩

def restrictedCheck3 (i : ℕ) : Bool :=
  checkIndexedSlice restrictedCut restrictedTarget restrictedColumns indexedEmpty restrictedTable3 2
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck3_0 : restrictedCheck3 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck3_1 : restrictedCheck3 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedCheck3All (i : ℕ) (hi : i < 2) : restrictedCheck3 i = true := by
  have h : (List.range 2).all restrictedCheck3 = true := by
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      restrictedCheck3_0, restrictedCheck3_1]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedSound3 : IndexedSound restrictedTarget restrictedColumns 3 restrictedTable3 := by
  exact checkIndexedTable_sound (chunks := 2) (chunkSize := 4) restrictedCutSound
    indexedEmpty_sound (by decide) (by decide) restrictedCheck3All

def restrictedTable4 : IndexedBuckets := ⟨16,
  .fork
    (.fork
      (.fork
        (.fork
          (.leaf [716186712780243157, 779243697653940581, 810822792858501541, 716226303254397429])
          (.leaf [716226283119247573, 716226284729860309, 810806273340539237, 810822792858763621, 779264604483748197, 810801875294028149]))
        (.fork
          (.leaf [779249195212013925])
          (.leaf [648660215291445605, 630645816781963637, 716226301912220165])))
      (.fork
        (.fork
          (.leaf [581085314048983125, 581085315659595861, 779243700338229365, 648639315439518053, 657646514694259045, 630624916930036085, 716214207281824181])
          (.leaf [581077624446910549, 810822795544035829, 716237298372182517]))
        (.fork
          (.leaf [648644812997591397, 630630414488109429, 716237297030005253])
          (.leaf [810801878514663445, 810838156761235685]))))
    (.fork
      (.fork
        (.fork
          (.leaf [810822763598446837, 716237297029546533])
          (.leaf [630652411435090325, 630645816781242773, 747751499304862245]))
        (.fork
          (.leaf [716237279040831605, 716193305823477877, 716237278235525317])
          (.leaf [630645799060373525, 581095210458939413, 608106911813206085, 581095209653633093, 747751480510841029, 779264580858020101])))
      (.fork
        (.fork
          (.leaf [716226283924619621, 716193303676060005, 716193304212930917, 716226283119444325, 648660212872642917, 630645814363160949])
          (.leaf []))
        (.fork
          (.leaf [648660194886091109, 716226284461424997, 716198801234133349, 581085315123315045, 779264602065273189, 716226307010330981, 630645796376609141, 630645796645044597, 581085314854879605, 581085314049573269])
          (.leaf [779264602065011109]))))⟩

def restrictedCheck4 (i : ℕ) : Bool :=
  checkIndexedSlice restrictedCut restrictedTarget restrictedColumns restrictedTable3 restrictedTable4 3
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck4_0 : restrictedCheck4 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck4_1 : restrictedCheck4 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck4_2 : restrictedCheck4 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck4_3 : restrictedCheck4 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedCheck4All (i : ℕ) (hi : i < 4) : restrictedCheck4 i = true := by
  have h : (List.range 4).all restrictedCheck4 = true := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      restrictedCheck4_0, restrictedCheck4_1, restrictedCheck4_2, restrictedCheck4_3]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedSound4 : IndexedSound restrictedTarget restrictedColumns 4 restrictedTable4 := by
  exact checkIndexedTable_sound (chunks := 4) (chunkSize := 4) restrictedCutSound
    restrictedSound3 (by decide) (by decide) restrictedCheck4All

def restrictedTable5 : IndexedBuckets := ⟨64,
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [])
              (.leaf [2933662875450869743974, 3321130159554059764070, 2380125465047071654246, 3321062572583158743398, 3191917355166240538982, 3321044558184649261430]))
            (.fork
              (.leaf [2933662932636748677334])
              (.leaf [2786039440451171189094, 2933707974130580521318, 2933676443435630854502, 2933662932638627791206, 2767592696377461637494, 2786039440451171189110])))
          (.fork
            (.fork (.leaf [3062790146650273677670]) (.leaf [2970556420784167846246]))
            (.fork (.leaf [3321044481204339212310, 2933662932632453709942, 2933662938134843687270]) (.leaf []))))
        (.fork
          (.fork
            (.fork
              (.leaf [3321130159548422029542, 2933613393035747328358, 2933676448933188927846, 2656912231937083375974, 2933662938136185864550, 2933662932637285613926, 2933662953515390140774, 2583125255642245169526, 2583125255642513604982, 2933707996127527502422])
              (.leaf [3321130159553254457702, 2933662953518342799718, 2933707989532873654870]))
            (.fork
              (.leaf [2933662957913436520806, 2933662953516195316070])
              (.leaf [2933662953517269057894, 3007400369328706486630, 2933613393034673586534, 2933613393036284199270, 3376470352201628189030, 3062790141152715604326, 2933613393033868280198])))
          (.fork
            (.fork (.leaf [2583125265538922971158, 3191782185590272163958, 3191917349668682465638]) (.leaf []))
            (.fork
              (.leaf [3376470391773577806182, 3191894831663566225766, 2933707968633022447974, 2933662938134306881894, 3062790168647220658774])
              (.leaf [3376470391771967193446, 3191867819961406652774, 2933613387543289463142, 2970556426281725919590, 3062790162052566811222])))))
      (.fork
        (.fork
          (.fork
            (.fork (.leaf []) (.leaf [3321130170545954816358]))
            (.fork
              (.leaf [2583039659745427718166, 2583039659745427718246, 2933707968634901430390, 3321193209945621725542, 3191867810069828534630, 3210314546449909481830])
              (.leaf [2933662932639701533030])))
          (.fork
            (.fork (.leaf [3210314554139511554406, 2933662942532353392998]) (.leaf [2933662943631864955238]))
            (.fork
              (.leaf [3210314554141122167142, 3321193168176259465574])
              (.leaf [3321161684748230132070, 2656912231928225005926, 2933662938127327494502, 2656912231928493441382, 2583125255633923670374, 2583125255633386799478]))))
        (.fork
          (.fork
            (.fork
              (.leaf [2656912231938157117798, 2933662938137259606374, 2583125255643318911350])
              (.leaf [2583062177743296135190, 2933662932629769421158]))
            (.fork (.leaf [2933613393026351497462]) (.leaf [])))
          (.fork
            (.fork
              (.leaf [2933662953536599228774])
              (.leaf [2656826636039997489270, 2583039659745159348342, 2583039659745159348374, 2583039659745159282854]))
            (.fork
              (.leaf [2583125255640365531222, 3191867810068486357350, 2656912241830808977766, 2583125265535970771318])
              (.leaf [3321193176965373165926, 2656939253532968550758, 2583152277238130344310]))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [3191867810065802002790, 3191867810067949486438])
              (.leaf [2933707989512469021030, 2933662932635138064742, 2583125255639560814950, 2583107241241856639334]))
            (.fork
              (.leaf [3191917370548129038694, 2933735023204861149542, 3321130159551643844966, 3099634089698059551078, 3191867810067412615526, 2933613393036821070182])
              (.leaf [3191867810066607309158, 3321130126571395285350])))
          (.fork
            (.fork (.leaf [3191867802376199930214]) (.leaf []))
            (.fork
              (.leaf [2583125265535970181190, 3062740601550640447846, 2933662932624669147494])
              (.leaf [2583152277238129754182, 3062790162032162177382]))))
        (.fork
          (.fork
            (.fork (.leaf [2933662953534180491686]) (.leaf [3321130159553522893158]))
            (.fork (.leaf [3321130159550838538598]) (.leaf [3062790141152715538630, 3321130159552449151334])))
          (.fork
            (.fork
              (.leaf [3321130119980499534182, 2933662953534180753766])
              (.leaf [2656912231923124732262, 2933662938122227220838, 2933662938122495656294, 2933662932625205952870, 2583125255628286525814]))
            (.fork (.leaf [2933707968633022382278]) (.leaf [])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [2583125255631507161110])
              (.leaf [3191867810058285220070, 3321130159552986022246, 2656912231935204327782, 2675358976008913879398, 2730699208230042534246, 2656921239134459068774, 2656912234134227583334, 2933662938134306816358, 2933662939233818444134, 2933662940333330071910, 2656912231935472763238, 2933662943631865020774, 2583125255640366121334, 2656912231935204327798, 2583134262839620862326, 2583125257839389376886, 2583125255640634556790]))
            (.fork
              (.leaf [3191867810069291663718, 2583125255640366121366])
              (.leaf [2933662953512973500678, 2933662932639969968486])))
          (.fork
            (.fork (.leaf [2933662942532353327318, 2933662932636748874086]) (.leaf [2767592696377461047382]))
            (.leaf [])))
        (.fork
          (.fork
            (.leaf [])
            (.fork (.leaf [2583125181958590955542]) (.leaf [2380125449645586776086, 2380125446347051892806])))
          (.fork
            (.fork
              (.leaf [2933662855656438628550, 2933662953518879670630, 2933640414632437809510, 2933662932636748743014])
              (.leaf [2933662960113265082726, 2933613402930278236518]))
            (.fork (.leaf [2933662858954973511798]) (.leaf [2933527771856873324662, 2933707989530455376374]))))))⟩

def restrictedCheck5 (i : ℕ) : Bool :=
  checkIndexedSlice restrictedCut restrictedTarget restrictedColumns restrictedTable4 restrictedTable5 4
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_0 : restrictedCheck5 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_1 : restrictedCheck5 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_2 : restrictedCheck5 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_3 : restrictedCheck5 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_4 : restrictedCheck5 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_5 : restrictedCheck5 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_6 : restrictedCheck5 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_7 : restrictedCheck5 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_8 : restrictedCheck5 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_9 : restrictedCheck5 9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_10 : restrictedCheck5 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_11 : restrictedCheck5 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_12 : restrictedCheck5 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_13 : restrictedCheck5 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_14 : restrictedCheck5 14 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck5_15 : restrictedCheck5 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedCheck5All (i : ℕ) (hi : i < 16) : restrictedCheck5 i = true := by
  have h : (List.range 16).all restrictedCheck5 = true := by
    rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      restrictedCheck5_0, restrictedCheck5_1, restrictedCheck5_2, restrictedCheck5_3, restrictedCheck5_4, restrictedCheck5_5,
      restrictedCheck5_6, restrictedCheck5_7, restrictedCheck5_8, restrictedCheck5_9, restrictedCheck5_10, restrictedCheck5_11,
      restrictedCheck5_12, restrictedCheck5_13, restrictedCheck5_14, restrictedCheck5_15]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedSound5 : IndexedSound restrictedTarget restrictedColumns 5 restrictedTable5 := by
  exact checkIndexedTable_sound (chunks := 16) (chunkSize := 4) restrictedCutSound
    restrictedSound4 (by decide) (by decide) restrictedCheck5All

def restrictedTable6 : IndexedBuckets := ⟨64,
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [12016283480194015926616423, 12016283457684813882786151, 12545188503767313658347879, 13603349133609309592027495, 13074093549838821270421863, 13603349133597217916911975])
              (.leaf [13602998510324323374727191, 12016283372082321606180983, 12016283457676017789763943, 12091841321401932113183079, 12469630640031503730278759, 12016320351164165208867175, 12016357244652312627970407, 12016412584884533756625255, 12016283462179617417134439, 12016283466683217044504935, 12545188530779015817920871, 13527791269871300640702823, 12016283457677117301391719, 12016283457678216813019495, 12016283457679316324647271, 12016283457676018058199399, 12016283457676018863505767, 12016283457676019400376679, 12016283457676021547860327, 12016283457676017789763959]))
            (.fork
              (.leaf [12545188418161522846859383, 13603349133588418871099751, 12318514912579675083440487, 12016283471186816671875431, 12016283457680415836275047, 12016283457676018595070311, 12016467925116757838070119, 12016283457676017789763975])
              (.leaf [11336059684362082867085335, 12016283457676017521328487, 12394072776305589406859623, 12016449478372681175728487, 12016283457676020474118503, 12016283457676021279424871])))
          (.fork
            (.fork
              (.leaf [12016283457676014836973927, 12016467952138352649503079, 13754464861049043610960231])
              (.leaf [13074093464242923110793335, 12016283457676014568538471, 12016283457676015642280295, 12998535686112903994212711, 12016467925126650489930087, 12545188503757421006487911]))
            (.fork
              (.leaf [12016283372097729265074535, 13074093549848713922281831, 13603349133607110568771943])
              (.leaf [12016467839520859678441591, 12016283394598120719777911, 12016283457676007857652071, 13074093576860416081854823]))))
        (.fork
          (.fork
            (.fork
              (.leaf [10580481047110636214288407, 12167399099531951229763703, 12016283372080122851950951, 12016467925116747905958247, 13830022724774957934379367])
              (.leaf [12016283372080122851360887, 12620746367483325397795175]))
            (.fork
              (.leaf [2933662953516195316070, 12016467925116749516570983, 12016283457676013494796647, 12016467916109555630539111])
              (.leaf [12016080457866724475535415, 12016283457599037479714999, 13074093549838811338309991, 13603349133597207984800103, 2933613393034673586534, 12016283457676020205683047])))
          (.fork
            (.fork
              (.leaf [12016338712312343711580279, 12016283372087819164319863, 12016080457895320099946855, 10580481047102951713079655, 12016467925109058303885671, 12242957048853760760021351, 12016283457676017789895015])
              (.leaf [12016283457648518724780391, 12016283372080129831272807, 12016301904420091499315559]))
            (.fork
              (.leaf [12545188503757411074376039, 12016283475690416299245927, 12016283484697617433035111])
              (.leaf [12016283457676019131941223, 12016283457685915273462119])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [12016283372051535280603255, 13603478260805730930983271])
              (.leaf [12016080457916216994890087]))
            (.fork
              (.leaf [12016283484697608574665063, 12016283457676016447586663, 12545372971198155149214055])
              (.leaf [12016283457685906415092071, 12016283457676015910715751])))
          (.fork
            (.fork
              (.leaf [12016283457676007320781159, 12016265010931944080212327])
              (.leaf [10580481047102939632959847, 13074278017279555413148007, 13603349178633211237826919]))
            (.fork
              (.leaf [10580481047128242896437607, 10580481105677237075509607, 11940725593950103466344807, 13603607388014246897844583])
              (.leaf [10580481047074352330571799, 12016283457676008394522983]))))
        (.fork
          (.fork
            (.fork
              (.leaf [10580481047115034260799511, 12016283457676017252893031, 12016283457674918278136167, 12016283453172418162393447])
              (.leaf [12016283412612519229259895, 10580481047102941780967783, 12016283457676006515474791, 13149651413564732641050983, 12545188503757419932746087]))
            (.fork
              (.leaf [10882915501787302938476903])
              (.leaf [12016283484707511158636903, 12545188503757418054091255])))
          (.fork
            (.fork
              (.leaf [12016283372092217210830967, 12016467925116756764328295])
              (.leaf [10580130446316172422348823, 12016283457676016716022119, 13074351804255850251354471]))
            (.fork
              (.leaf [10580481087635336279228439, 12016283435158019652911463, 13300767141016561287889255, 12016283484697618506776935, 12016283457685913394807143, 12016467925116754885673463])
              (.leaf [10580591727567381890203671, 13074444037976211819790695, 13074093549838820196680039, 13603349133597216843170151, 12016283457685916347203943, 12016283484697615554380135]))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork (.leaf [3191867810065802002790, 12016338797908238918418791]) (.leaf []))
            (.fork (.leaf [12016560208376719334113639]) (.leaf [10580481047102939632894263])))
          (.fork
            (.fork (.leaf [12016283457676014300103015]) (.leaf [12016504868144498205458791]))
            (.fork
              (.leaf [12016283457676003293659367, 13073890550058119822508391, 12016283457676017789829479])
              (.leaf [12016283457676008126087527, 12167399185127846436602215]))))
        (.fork
          (.fork
            (.fork
              (.leaf [12016283484697603474391399, 12016283457685902925431143])
              (.leaf [12016283457685901314818407, 12922977822386989670793575]))
            (.fork
              (.leaf [3321130159550838538598, 10580481087660639542772071, 12016283457676018326634855])
              (.leaf [12016283372030644559675511, 12016283457676008931393895, 12016283394625623006576999, 10580591786141679332819303, 10580647153395498225697127])))
          (.fork
            (.fork
              (.leaf [12016283457656215306174823, 12016283372087826412667239, 12620746367483332377117031])
              (.leaf [10580481047053461609644055, 13603349133569715093832039, 12016283457681515347902823]))
            (.fork (.leaf [12016283372080122583449959, 12016080498448613641224551]) (.leaf [])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [12545188481239419916845415])
              (.leaf [10882712502006596926570519, 10580517940591087051997207, 10580481056110138887634967, 10580481047104039144521751, 10580481047102939632959511, 10580481047102939632893991, 2656912231935204327782, 2933662938134306816358, 2583125255640366121334]))
            (.fork
              (.leaf [10580481047102939632894023, 12016283372080129294401895])
              (.leaf [13149835881005469736567143])))
          (.fork
            (.fork (.leaf []) (.leaf [12016283372080122582925447, 13074093549838817243890023]))
            (.fork (.leaf [12016560208376707254518119]) (.leaf []))))
        (.fork
          (.fork
            (.fork
              (.leaf [12016283457676012421054823, 12016283448668818535022951])
              (.leaf [13074093549838806238036327, 13603349133597202884526439, 12016283457676011615748455]))
            (.fork
              (.leaf [12016283372080122582925511])
              (.leaf [12016467925116742805684583, 12016283457676012957925735])))
          (.fork
            (.fork
              (.leaf [12545188503757405974102375, 2933662932636748743014])
              (.leaf [12016080457907414727852391, 10580481047115046340985191, 13603349133597213085073767, 13073890550076818499502439]))
            (.fork
              (.leaf [13603349133618093605454183])
              (.leaf [12016283457668321208369511, 13830022724784853539029351]))))))⟩

def restrictedCheck6 (i : ℕ) : Bool :=
  checkIndexedSlice restrictedCut restrictedTarget restrictedColumns restrictedTable5 restrictedTable6 5
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_0 : restrictedCheck6 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_1 : restrictedCheck6 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_2 : restrictedCheck6 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_3 : restrictedCheck6 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_4 : restrictedCheck6 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_5 : restrictedCheck6 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_6 : restrictedCheck6 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_7 : restrictedCheck6 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_8 : restrictedCheck6 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_9 : restrictedCheck6 9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_10 : restrictedCheck6 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_11 : restrictedCheck6 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_12 : restrictedCheck6 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_13 : restrictedCheck6 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_14 : restrictedCheck6 14 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck6_15 : restrictedCheck6 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedCheck6All (i : ℕ) (hi : i < 16) : restrictedCheck6 i = true := by
  have h : (List.range 16).all restrictedCheck6 = true := by
    rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      restrictedCheck6_0, restrictedCheck6_1, restrictedCheck6_2, restrictedCheck6_3, restrictedCheck6_4, restrictedCheck6_5,
      restrictedCheck6_6, restrictedCheck6_7, restrictedCheck6_8, restrictedCheck6_9, restrictedCheck6_10, restrictedCheck6_11,
      restrictedCheck6_12, restrictedCheck6_13, restrictedCheck6_14, restrictedCheck6_15]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedSound6 : IndexedSound restrictedTarget restrictedColumns 6 restrictedTable6 := by
  exact checkIndexedTable_sound (chunks := 16) (chunkSize := 4) restrictedCutSound
    restrictedSound5 (by decide) (by decide) restrictedCheck6All

def restrictedTable7 : IndexedBuckets := ⟨32,
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.leaf [49218697042640968866873081864, 49218697042640968866873081880, 49219452824278008716119179624])
            (.leaf [49218697042640968866873081912, 55100348031657098250800791912]))
          (.fork
            (.leaf [12016283457648526240973159, 56957258090585168663149478248, 57266743100406513731874259304, 57576228110227858800599040360])
            (.leaf [49218697042640968868484284776, 12016283372080129025966439])))
        (.fork
          (.fork
            (.leaf [49218697042640991971113369960, 49219755055732912373412856168])
            (.leaf [49218697171853773278046781800]))
          (.fork
            (.leaf [49218697042713053963197809000, 54790863021835753182076010856, 12016283457676023426908519])
            (.leaf [49218697042640968866873082040, 52314982943264992632277762408]))))
      (.fork
        (.fork
          (.fork
            (.leaf [49218697042640968869289591144, 49218697042640968873316122984, 51386527913800957426103419240, 13678906997344026722894327])
            (.leaf [49218697190300517351756333416]))
          (.fork
            (.leaf [49218697042640968866873082136, 12016283457676005710168423, 12016080457895317952463207])
            (.leaf [49218697042640968866873475432, 49218697042640968866873540968, 49218697042640968877611090280, 53552922982550372907176886632])))
        (.fork
          (.fork
            (.leaf [13225559814988540782379367])
            (.leaf [10580481047102941512532327, 52624467953086337701002543464]))
          (.fork
            (.leaf [49218697042640968866873082152, 49218697042640968866873082200])
            (.leaf [49218697042640968866873082184])))))
    (.fork
      (.fork
        (.fork
          (.fork (.leaf [12016283457676019668812135]) (.leaf [49219981729324090116383113576]))
          (.fork
            (.leaf [49218697042640968878684832104, 49219679497869186459089437032, 56028803061121133456975135080])
            (.leaf [49218697042640976577950581096, 49218697042640985374043603304])))
        (.fork
          (.fork
            (.leaf [49218697042640987573066858856, 49218697153407029204337230184, 12545188503757418053697895])
            (.leaf [49218697042640968866873081976, 49218697042690535965060956520]))
          (.fork
            (.leaf [49218697042681528765806215528, 12016467925116754885280103])
            (.leaf [49218697042640968873047687528, 49218697042640968873852993896, 13074093549838818317631847, 13603349133597214964121959]))))
      (.fork
        (.fork
          (.fork
            (.leaf [10580481047102939632893975, 12016283457676020742553959])
            (.leaf [49218697042640968868752720232]))
          (.fork
            (.leaf [12016283372080122582925431])
            (.leaf [49218697042640980975997092200, 54171893002193063044626448744, 12016283484697615553986919, 12016283457685913394413927])))
        (.fork
          (.fork
            (.leaf [55719318051299788388250354024])
            (.leaf [12016283457676010810442087, 49218697042640993070624997736, 49218697042695039564688327016]))
          (.fork (.leaf [49218697042640968874389864808]) (.leaf [])))))⟩

def restrictedCheck7 (i : ℕ) : Bool :=
  checkIndexedSlice restrictedCut restrictedTarget restrictedColumns restrictedTable6 restrictedTable7 6
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_0 : restrictedCheck7 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_1 : restrictedCheck7 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_2 : restrictedCheck7 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_3 : restrictedCheck7 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_4 : restrictedCheck7 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_5 : restrictedCheck7 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_6 : restrictedCheck7 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedCheck7_7 : restrictedCheck7 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedCheck7All (i : ℕ) (hi : i < 8) : restrictedCheck7 i = true := by
  have h : (List.range 8).all restrictedCheck7 = true := by
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      restrictedCheck7_0, restrictedCheck7_1, restrictedCheck7_2, restrictedCheck7_3, restrictedCheck7_4, restrictedCheck7_5,
      restrictedCheck7_6, restrictedCheck7_7]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem restrictedSound7 : IndexedSound restrictedTarget restrictedColumns 7 restrictedTable7 := by
  exact checkIndexedTable_sound (chunks := 8) (chunkSize := 4) restrictedCutSound
    restrictedSound6 (by decide) (by decide) restrictedCheck7All

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedNecessary : ∀ x ∈ restrictedBasis,
    separated [34] (restrictedBasis.filter fun y => decide (y ≠ x)) restrictedTarget = false := by
  simp only [restrictedBasis, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem restrictedRootChecked :
    rejectSharp (indexedChild restrictedCut restrictedTarget restrictedColumns restrictedTable7 7)
      restrictedTarget 7 restrictedBasis = true := by
  decide +kernel

theorem restrictedProjectedNoReach : ¬ Reach restrictedBasis.toFinset 8 restrictedTarget := by
  apply noReach_of_needed (fun _ _ h => separated_of_reach [34] h) restrictedNecessary
  exact rejectSharp_sound (indexedChild_sound restrictedCutSound restrictedSound7) (by decide) restrictedRootChecked

def available : Finset (BitVec 68) :=
  (restrictedBasis ++ [0, BitVec.allOnes 68]).toFinset

theorem lower {s : ℕ} (h : Reach available s restrictedTarget) : 9 ≤ s := by
  have hn := reach_nonconstant h (by decide) (by decide)
  have he : nonconstant available = restrictedBasis.toFinset := by decide +kernel
  rw [he] at hn
  have extend (k : ℕ) (hle : s ≤ k) : Reach restrictedBasis.toFinset k restrictedTarget := by
    induction hle with
    | refl => exact hn
    | step _ ih => exact reach_more ih
  by_contra! hs
  exact restrictedProjectedNoReach (extend 8 (by omega))

end Restricted

private abbrev rootRows : List (Fin 256) := [0, 1, 3, 5, 9, 10, 11, 16, 18, 19, 28, 30, 35, 39, 42, 46, 48, 50, 60, 62, 65, 69, 70, 72, 73, 74, 76, 80, 86, 92, 99, 102, 103, 104, 105, 106, 108, 110, 128]
private def rootBasis : Finset (BitVec 39) :=
  ([22568514142, 179621788516, 213480418312, 266951511152, 940511104, 273805209600, 274876858368, 274877906944, 0, 549755813887] : List (BitVec 39)).toFinset
private def rootTarget : BitVec 39 := 469144379992
private def rootFixed : BitVec 39 := 274877906944
private abbrev restrictionRows : List (Fin 39) := [3, 3, 4, 4, 4, 4, 6, 9, 9, 13, 16, 16, 16, 17, 18, 19, 21, 24, 25, 25, 25, 25, 25, 27, 27, 27, 28, 29, 29, 32, 34, 35, 37, 37, 11, 30, 1, 15, 30, 36, 5, 2, 8, 12, 11, 15, 31, 8, 10, 15, 20, 20, 11, 15, 23, 30, 31, 7, 11, 30, 22, 10, 26, 31, 33, 14, 31, 36]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem basisEight : frontierBasis 8 = ([77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639935] : List (BitVec 256)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem requiredFixed {s : ℕ} :
    ¬ Reach (rootBasis.erase rootFixed) s rootTarget := by
  intro hr
  have heq : ∀ y ∈ rootBasis.erase rootFixed,
      y.getLsbD 0 = y.getLsbD 38 := by
    have hb : rootBasis.erase rootFixed = ([22568514142, 179621788516, 213480418312, 266951511152, 940511104, 273805209600, 274876858368, 0, 549755813887] : List (BitVec 39)).toFinset := by
      decide +kernel
    rw [hb]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, and_true]
    decide +kernel
  have hSame := reach_agree_on_rows hr (i := 0) (j := 38)
    (by decide) (by decide) heq
  exact (by decide : rootTarget.getLsbD 0 ≠ rootTarget.getLsbD 38) hSame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rootLower {s : ℕ} (hr : Reach rootBasis s rootTarget) : 10 ≤ s := by
  have hFixed : pickRows restrictionRows rootFixed = 0 ∨
      pickRows restrictionRows rootFixed = BitVec.allOnes restrictionRows.length :=
    Or.inl (by decide +kernel)
  have hSave := (reach_save_constant restrictionRows hFixed hr).resolve_left requiredFixed
  obtain ⟨l, hl, hRestricted⟩ := hSave.resolve_left (by decide : rootTarget ≠ rootFixed)
  have hBasis : constantProjection restrictionRows rootBasis = Restricted.available := by
    decide +kernel
  have hTarget : pickRows restrictionRows rootTarget = Restricted.restrictedTarget := by
    decide +kernel
  rw [hBasis, hTarget] at hRestricted
  have hNine := Restricted.lower hRestricted
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem lower (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEEA0FFFFEEA0FFFFAAA0AAAAAAA0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s) : 10 ≤ s := by
  have hr := reach_pickRows (reach_of_hasCircuitSize h) rootRows
  rw [← frontierBasis_toFinset] at hr
  have hb : (frontierBasis 8).toFinset.image (pickRows rootRows) = rootBasis := by
    rw [basisEight]
    decide +kernel
  have ht : pickRows rootRows (BitVec.ofNat (2 ^ 8) 115792089237316195423570985008687907853269984313312925256491403739768864549536) = rootTarget := by
    decide +kernel
  rw [hb, ht] at hr
  exact rootLower hr

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit where
  gates :=
    [⟨.or, [1, 4]⟩,
     ⟨.or, [3, 4]⟩,
     ⟨.and, [4, 5]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.and, [0, 2]⟩,
     ⟨.or, [11, 12]⟩,
     ⟨.and, [6, 8]⟩,
     ⟨.or, [0, 14]⟩,
     ⟨.and, [9, 15]⟩,
     ⟨.or, [13, 16]⟩]
  output := 17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
private theorem witnessBits (a b c d e f g h : Bool) :
    witness.eval [a, b, c, d, e, f, g, h] =
      (115792089237316195423570985008687907853269984313312925256491403739768864549536 : ℕ).testBit
        ((if a then 1 else 0) +
       (if b then 2 else 0) +
       (if c then 4 else 0) +
       (if d then 8 else 0) +
       (if e then 16 else 0) +
       (if f then 32 else 0) +
       (if g then 64 else 0) +
       (if h then 128 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEEA0FFFFEEA0FFFFAAA0AAAAAAA0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · intro x
    simpa [List.ofFn_succ, tableIndex, Fin.sum_univ_succ, Nat.add_assoc] using
      witnessBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

end PEqualNP.Outside.V_meta_110583__k10

theorem PEqualNP.Outside.V_meta_110583__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEEA0FFFFEEA0FFFFAAA0AAAAAAA0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEEA0FFFFEEA0FFFFAAA0AAAAAAA0 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_110583__k10.upper, PEqualNP.Outside.V_meta_110583__k10.lower⟩
