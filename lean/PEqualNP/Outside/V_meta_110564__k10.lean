import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110564__k10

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
      simp only [P,BitVec.getLsbD_and,Bool.and_eq_true] at *
      exact fun ⟨a,b⟩ => ⟨hx a,hy b⟩
    have po (x y : BitVec w) (hx : P x) (hy : P y) : P (x ||| y) := by
      simp only [P,BitVec.getLsbD_or,Bool.or_eq_true] at *
      exact Or.imp hx hy
    have target : P t := trim_tight_closed h tight pm po (fun x hx =>
      (gap_zero d i x hi).mp (inputs x (List.mem_toFinset.mp hx)))
    have hz := (gap_zero d i t hi).mpr target
    simp only [Bool.and_false,hz]

def runBudget {w : ℕ} (prune : ℕ → List (BitVec w) → Bool) (t : BitVec w) :
    ℕ → List (BitVec w) → Bool
  | 0, xs => decide (t ∈ xs)
  | k+1, xs =>
      decide (t ∈ xs) ||
        (decide (xs.length ≤ k+2) && prune (k+1) xs &&
          (choices xs).any fun e => decide (e.value ∉ xs) &&
            (children xs e).any (runBudget prune t k))

theorem runBudget_trim {w l : ℕ} {t : BitVec w} {b : Finset (BitVec w)}
    {p : ℕ → List (BitVec w) → Bool}
    (hp : ∀ (xs : List (BitVec w)) (l k : ℕ), l ≤ k → xs.Nodup → Trim t l xs.toFinset → p k xs = true)
    (h : Trim t l b) (xs : List (BitVec w)) (hb : xs.toFinset = b) (hx : xs.Nodup) (k : ℕ) (hk : l ≤ k) :
    runBudget p t k xs = true := by
  induction h generalizing k xs with
  | done =>
    have hmem : t ∈ xs := List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t)
    cases k <;> simp [runBudget,hmem]
  | @step l b e order used fresh rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      have parent := Trim.step e order used fresh rest
      have card : xs.length ≤ k+2 := by rw [← List.toFinset_card_of_nodup hx,hb]; have := trim_card parent; omega
      have ppass : p (k+1) xs = true := hp xs (l+1) (k+1) hk hx (hb ▸ parent)
      have he : e ∈ choices xs := choice_mem xs e (by rw [hb]; exact Finset.subset_union_right) order
      have ne : e.value ∉ xs := by intro hj; exact fresh (hb ▸ List.mem_toFinset.mpr hj)
      obtain ⟨ys,hys,hyb⟩ := child_mem xs e b hb used
      have hr : runBudget p t k ys = true := ih ys hyb (children_nodup hx ne hys) k (by omega)
      have any : (choices xs).any (fun g => decide (g.value ∉ xs) &&
          (children xs g).any (runBudget p t k)) = true := by
        apply List.any_eq_true.mpr
        exact ⟨e,he,by simp [ne,List.any_eq_true.mpr ⟨ys,hys,hr⟩]⟩
      simp only [runBudget, decide_eq_true card, ppass, Bool.true_and, any, Bool.or_true]

theorem runBudget_of_necessary {w k : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool} {cut : ℕ → List (BitVec w) → Bool}
    (hp : ∀ (ys : List (BitVec w)) (l : ℕ), Reach ys.toFinset l t → p ys = true)
    (hc : ∀ (ys : List (BitVec w)) (l k : ℕ), l ≤ k → ys.Nodup → Trim t l ys.toFinset → cut k ys = true)
    (nodup : xs.Nodup)
    (necessary : ∀ x ∈ xs, p (xs.filter (· != x)) = false)
    (h : Reach xs.toFinset k t) : runBudget cut t k xs = true := by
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
  exact runBudget_trim hc hh xs (Finset.Subset.antisymm all hb) nodup k hl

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

private theorem raiseFuel {w s k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a s t) (hle : s ≤ k) : Reach a k t := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reach_more ih

private theorem required_card {w s : ℕ} {t : BitVec w} {a needed : Finset (BitVec w)}
    (h : Reach a s t) (hneed : ∀ x ∈ needed, ¬ Reach (a.erase x) s t) :
    needed.card ≤ s + 1 := by
  obtain ⟨l,hl,b,hba,ht⟩ := trim_of_reach h
  have sub : needed ⊆ b := by
    intro x hx
    by_contra hmiss
    have hb : b ⊆ a.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hba hy⟩
    exact hneed x hx (raiseFuel (reach_mono (trim_reach ht) hb) hl)
  have hs := Finset.card_le_card sub
  have hi := trim_card ht
  omega

private theorem noErase_of_rows {w s i j : ℕ} {t x : BitVec w} {a : Finset (BitVec w)}
    (hi : i < w) (hj : j < w) (hne : t.getLsbD i ≠ t.getLsbD j)
    (heq : ∀ y ∈ a.erase x, y.getLsbD i = y.getLsbD j) :
    ¬ Reach (a.erase x) s t := by
  intro hr
  exact hne (reach_agree_on_rows hr hi hj heq)

namespace FiveMemo0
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

abbrev core5Rows : List (Fin 32) := [5, 5, 5, 5, 5, 5, 7, 7, 10, 10, 10, 10, 10, 10, 11, 11, 13, 13, 14, 14, 21, 21, 22, 22, 22, 22, 22, 22, 23, 25, 25, 25, 25, 25, 25, 26, 26, 27, 29, 30, 1, 4, 6, 9, 19, 28, 3, 6, 2, 6, 8, 9, 19, 28, 3, 9, 9, 12, 6, 12, 17, 20, 6, 9, 18, 19, 20, 28, 19, 6, 9, 17, 19, 24, 28, 18, 24, 19, 28, 28]
def core5Basis : List (BitVec 80) := [159722419438210713370879, 194562733258119559577536, 926403423470531163128063, 1011924657371757870579456, 1207139957768668119564288]
def core5Target : BitVec 80 := 1099511627775
def core5Columns : MemoTree (BitVec 80) :=
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork (.leaf 275149684991) (.leaf 1011406020162459118010623))
            (.fork (.leaf 194562733258119559577536) (.leaf 1207139975853435373273280)))
          (.fork
            (.fork (.leaf 1785861845961055141887) (.leaf 1086125842908466726813951))
            (.fork (.leaf 925732134214188779110400) (.leaf 0))))
        (.fork
          (.fork
            (.fork (.leaf 595196435663943565567) (.leaf 1012595946628100254597119))
            (.fork (.leaf 197001162242871304126719) (.leaf 1208329901194276114776319)))
          (.fork
            (.fork (.leaf 159722419438210713370879) (.leaf 1206487390629087155322816))
            (.fork (.leaf 926403423470771681361919) (.leaf 0)))))
      (.fork
        (.fork
          (.fork
            (.fork (.leaf 595196435389062316224) (.leaf 1011924657371758142160895))
            (.fork (.leaf 196329854620286688690176) (.leaf 1207735172569749123825600)))
          (.fork
            (.fork (.leaf 158532476012602718158848) (.leaf 1170457151469781214298111))
            (.fork (.leaf 925807506457552986767615) (.leaf 0))))
        (.fork
          (.fork
            (.fork (.leaf 1189925340187641233663) (.leaf 1049203400176418461335296))
            (.fork (.leaf 198114994762208434454527) (.leaf 0)))
          (.fork
            (.fork (.leaf 193967518457038555316224) (.leaf 1207139957768668119761151))
            (.fork (.leaf 1010734010330176354582272) (.leaf 0))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork (.leaf 790274834176) (.leaf 1011924657371757870579456))
            (.fork (.leaf 194562733258394440826879) (.leaf 1207140678344608499826688)))
          (.fork
            (.fork (.leaf 156170157934121838493888) (.leaf 1120370960293261660389375))
            (.fork (.leaf 925807506457552986570752) (.leaf 0))))
        (.fork
          (.fork
            (.fork (.leaf 1189925340187369652224) (.leaf 1014363086356509615128639))
            (.fork (.leaf 197519798045894683902207) (.leaf 1208330604810249636413184)))
          (.fork
            (.fork (.leaf 159722419438863549202431) (.leaf 1207139957768668119564288))
            (.fork (.leaf 1010734010330176353730560) (.leaf 0)))))
      (.fork
        (.fork
          (.fork
            (.fork (.leaf 595196435629580550080) (.leaf 1012000750191062458302208))
            (.fork (.leaf 196925069421367692951488) (.leaf 1207735874781646296121599)))
          (.fork
            (.fork (.leaf 158532476012602718355711) (.leaf 1204701528786424635064320))
            (.fork (.leaf 926403423470531163128063) (.leaf 0))))
        (.fork
          (.fork
            (.fork (.leaf 1189925340840205483776) (.leaf 1084339982469880555241472))
            (.fork (.leaf 282522396144098011578112) (.leaf 0)))
          (.fork
            (.fork (.leaf 193967518457038556167936) (.leaf 1207139957768668120416000))
            (.fork (.leaf 1010810103149480941453312) (.leaf 0))))))
def core5Cut : ℕ → List (BitVec 80) → Bool := tightFilter 40 core5Target

theorem core5CutSound : CutSound core5Target core5Cut :=
  fun xs _ _ hl hn ht => tightFilter_ok 40 xs hl hn ht

def core5Table4 : IndexedBuckets := ⟨8,
  .fork
    (.fork
      (.fork
        (.leaf [207201873991565509])
        (.leaf [202698271411142725, 202691674341376117, 202694975829311685, 202698274364260549]))
      (.fork
        (.leaf [211705473618936005, 202698274632630469, 202698275706372293, 202698274364195029])
        (.leaf [202699373875822789])))
    (.fork
      (.fork (.leaf [202698274364129477, 220712672873676997, 202700473387450565]) (.leaf [193691075109454021]))
      (.fork
        (.leaf [202698274363932725, 202698274364194917, 202698274364194997, 148648479350063301, 202698274095759557, 148652879812493509, 175676676599972037, 202698274364195013, 216209073246306501, 202698274364391621])
        (.leaf [202698274364522757])))⟩

def core5Check4 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns indexedEmpty core5Table4 3
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_0 : core5Check4 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_1 : core5Check4 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check4All (i : ℕ) (hi : i < 2) : core5Check4 i = true := by
  have h : (List.range 2).all core5Check4 = true := by
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check4_0, core5Check4_1]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound4 : IndexedSound core5Target core5Columns 4 core5Table4 := by
  exact checkIndexedTable_sound (chunks := 2) (chunkSize := 4) core5CutSound
    indexedEmpty_sound (by decide) (by decide) core5Check4All

def core5Table5 : IndexedBuckets := ⟨8,
  .fork
    (.fork
      (.fork
        (.leaf [830252131795742752854, 977880134180970430662])
        (.leaf [830252131795742752774, 830252131795742752806, 830252131795742752902, 830252131796816756934, 830252131797353627846, 830252133997719060678, 830301677991666647238]))
      (.fork
        (.leaf [830252131795742884038])
        (.leaf [830252131795742752918, 830252131795742752934, 830252131797622063302])))
    (.fork
      (.fork
        (.leaf [830252131795742752790, 202698273290453189])
        (.leaf [148648478812930181, 202691675415380165, 830292670792411906246]))
      (.fork
        (.leaf [922539901959841775814])
        (.leaf [830252131797890498758, 830252131798158934214, 830265649194647683270, 830270152794275053766, 830274656393902424262, 830283663593157165254, 830288167192784535750, 940986646033551327430, 959433390107260879046, 202702674022039749, 202703773533667589])))⟩

def core5Check5 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns core5Table4 core5Table5 4
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_0 : core5Check5 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_1 : core5Check5 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check5All (i : ℕ) (hi : i < 2) : core5Check5 i = true := by
  have h : (List.range 2).all core5Check5 = true := by
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check5_0, core5Check5_1]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound5 : IndexedSound core5Target core5Columns 5 core5Table5 := by
  exact checkIndexedTable_sound (chunks := 2) (chunkSize := 4) core5CutSound
    core5Sound4 (by decide) (by decide) core5Check5All

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Necessary : ∀ x ∈ core5Basis,
    separated [40] (core5Basis.filter fun y => decide (y ≠ x)) core5Target = false := by
  simp only [core5Basis, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5RootChecked :
    rejectSharp (indexedChild core5Cut core5Target core5Columns core5Table5 5)
      core5Target 5 core5Basis = true := by
  decide +kernel

theorem core5ProjectedNoReach : ¬ Reach core5Basis.toFinset 6 core5Target := by
  apply noReach_of_needed (fun _ _ h => separated_of_reach [40] h) core5Necessary
  exact rejectSharp_sound (indexedChild_sound core5CutSound core5Sound5) (by decide) core5RootChecked

end FiveMemo0

private def adaptiveBasis0 : Finset (BitVec 28) :=
    ([89478485, 161064550, 236861560, 266354560, 268419072, 0, 268435455] : List (BitVec 28)).toFinset
private def adaptiveTarget0 : BitVec 28 := 232535632
private abbrev fiveMemoRows0 : List (Fin 28) := [4, 4, 4, 4, 4, 4, 6, 6, 9, 9, 9, 9, 9, 9, 10, 10, 12, 12, 13, 13, 18, 18, 19, 19, 19, 19, 19, 19, 20, 22, 22, 22, 22, 22, 22, 23, 23, 24, 26, 27, 0, 3, 5, 8, 16, 25, 2, 5, 1, 5, 7, 8, 16, 25, 2, 8, 8, 11, 5, 11, 14, 17, 5, 8, 15, 16, 17, 25, 16, 5, 8, 14, 16, 21, 25, 15, 21, 16, 25, 25]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound0 {s : ℕ} (h : Reach adaptiveBasis0 s adaptiveTarget0) : 7 ≤ s := by
  by_contra! hSmall
  have hr := reach_pickRows (raiseFuel h (by omega : s ≤ 6)) fiveMemoRows0
  have ht : pickRows fiveMemoRows0 adaptiveTarget0 = FiveMemo0.core5Target := by
    decide +kernel
  rw [ht] at hr
  have hn := reach_nonconstant hr (by decide +kernel) (by decide +kernel)
  have hb : nonconstant (adaptiveBasis0.image (pickRows fiveMemoRows0)) =
      FiveMemo0.core5Basis.toFinset := by decide +kernel
  rw [hb] at hn
  exact FiveMemo0.core5ProjectedNoReach hn

private def adaptiveBasis1 : Finset (BitVec 30) := ([357913770, 644257996, 947446000, 256, 1065418240, 1073676288, 0, 1073741823] : List (BitVec 30)).toFinset
private def adaptiveTarget1 : BitVec 30 := 930142624

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired1_3 {s : ℕ} :
    ¬ Reach (adaptiveBasis1.erase (256 : BitVec 30)) s adaptiveTarget1 := by
  have heq : ∀ y ∈ adaptiveBasis1.erase (256 : BitVec 30),
      y.getLsbD 0 = y.getLsbD 8 := by
    have hErase : adaptiveBasis1.erase (256 : BitVec 30) = ([357913770, 644257996, 947446000, 1065418240, 1073676288, 0, 1073741823] : List (BitVec 30)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 0) (j := 8) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows1 : List (Fin 30) := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound1 {s : ℕ} (h : Reach adaptiveBasis1 s adaptiveTarget1) : 8 ≤ s := by
  have hz : pickRows adaptiveRows1 (256 : BitVec 30) = 0 ∨
      pickRows adaptiveRows1 (256 : BitVec 30) = BitVec.allOnes _ := Or.inl (by decide +kernel)
  have ht : adaptiveTarget1 ≠ (256 : BitVec 30) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows1 hz h).resolve_left
    (adaptiveRequired1_3 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows1 adaptiveBasis1 = adaptiveBasis0 := by decide +kernel
  have hTarget : pickRows adaptiveRows1 adaptiveTarget1 = adaptiveTarget0 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound0 hr
  omega

private def adaptiveBasis2 : Finset (BitVec 31) := ([32, 715827530, 1288515980, 1894892016, 512, 2130836480, 2147352576, 0, 2147483647] : List (BitVec 31)).toFinset
private def adaptiveTarget2 : BitVec 31 := 1860285280

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired2_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis2.erase (32 : BitVec 31)) s adaptiveTarget2 := by
  have heq : ∀ y ∈ adaptiveBasis2.erase (32 : BitVec 31),
      y.getLsbD 4 = y.getLsbD 5 := by
    have hErase : adaptiveBasis2.erase (32 : BitVec 31) = ([715827530, 1288515980, 1894892016, 512, 2130836480, 2147352576, 0, 2147483647] : List (BitVec 31)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 4) (j := 5) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows2 : List (Fin 31) := [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound2 {s : ℕ} (h : Reach adaptiveBasis2 s adaptiveTarget2) : 9 ≤ s := by
  have hz : pickRows adaptiveRows2 (32 : BitVec 31) = 0 ∨
      pickRows adaptiveRows2 (32 : BitVec 31) = BitVec.allOnes _ := Or.inl (by decide +kernel)
  have ht : adaptiveTarget2 ≠ (32 : BitVec 31) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows2 hz h).resolve_left
    (adaptiveRequired2_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows2 adaptiveBasis2 = adaptiveBasis1 := by decide +kernel
  have hTarget : pickRows adaptiveRows2 adaptiveTarget2 = adaptiveTarget1 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound1 hr
  omega

private def adaptiveBasis3 : Finset (BitVec 33) := ([4, 134, 2863310120, 5154063920, 7579568064, 2048, 8523345920, 8589410304, 0, 8589934591] : List (BitVec 33)).toFinset
private def adaptiveTarget3 : BitVec 33 := 7441141124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired3_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis3.erase (4 : BitVec 33)) s adaptiveTarget3 := by
  have heq : ∀ y ∈ adaptiveBasis3.erase (4 : BitVec 33),
      y.getLsbD 1 = y.getLsbD 2 := by
    have hErase : adaptiveBasis3.erase (4 : BitVec 33) = ([134, 2863310120, 5154063920, 7579568064, 2048, 8523345920, 8589410304, 0, 8589934591] : List (BitVec 33)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 1) (j := 2) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows3 : List (Fin 33) := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound3 {s : ℕ} (h : Reach adaptiveBasis3 s adaptiveTarget3) : 10 ≤ s := by
  have hz : pickRows adaptiveRows3 (4 : BitVec 33) = 0 ∨
      pickRows adaptiveRows3 (4 : BitVec 33) = BitVec.allOnes _ := Or.inl (by decide +kernel)
  have ht : adaptiveTarget3 ≠ (4 : BitVec 33) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows3 hz h).resolve_left
    (adaptiveRequired3_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows3 adaptiveBasis3 = adaptiveBasis2 := by decide +kernel
  have hTarget : pickRows adaptiveRows3 adaptiveTarget3 = adaptiveTarget2 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound2 hr
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBasisLiteral : frontierBasis 8 =
    ([77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639935] : List (BitVec 256)) := by decide +kernel

private abbrev adaptiveRootRows : List (Fin 256) := [0, 2, 3, 4, 8, 12, 16, 18, 20, 24, 28, 32, 64, 68, 72, 76, 80, 84, 88, 132, 136, 140, 144, 148, 152, 156, 192, 196, 200, 204, 208, 212, 216]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveLower (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFCFFFCFFFFFFFFFFFCAAA8FFFFFFFFFFFCFFA8FFFFFFFFFCFCA8A8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s) : 10 ≤ s := by
  have hr := reach_pickRows (reach_of_hasCircuitSize h) adaptiveRootRows
  rw [← frontierBasis_toFinset] at hr
  have hBasis : (frontierBasis 8).toFinset.image (pickRows adaptiveRootRows) =
      adaptiveBasis3 := by
    rw [adaptiveBasisLiteral]
    decide +kernel
  have hTarget : pickRows adaptiveRootRows (BitVec.ofNat 256 115792089237314961276321688897996174998491232669526788219369100404398575364264) =
      adaptiveTarget3 := by decide +kernel
  rw [hBasis] at hr
  change Reach adaptiveBasis3 s
    (pickRows adaptiveRootRows (BitVec.ofNat 256 115792089237314961276321688897996174998491232669526788219369100404398575364264)) at hr
  rw [hTarget] at hr
  exact adaptiveBound3 hr

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit where
  gates :=
    [⟨.and, [3, 6]⟩,
     ⟨.or, [5, 8]⟩,
     ⟨.and, [3, 7]⟩,
     ⟨.or, [1, 10]⟩,
     ⟨.or, [2, 11]⟩,
     ⟨.or, [0, 4]⟩,
     ⟨.and, [6, 7]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.and, [12, 15]⟩,
     ⟨.or, [9, 16]⟩]
  output := 17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
private theorem witnessBits (a b c d e f g h : Bool) :
    witness.eval [a, b, c, d, e, f, g, h] =
      (115792089237314961276321688897996174998491232669526788219369100404398575364264 : ℕ).testBit
        ((if a then 1 else 0) +
       (if b then 2 else 0) +
       (if c then 4 else 0) +
       (if d then 8 else 0) +
       (if e then 16 else 0) +
       (if f then 32 else 0) +
       (if g then 64 else 0) +
       (if h then 128 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFCFFFCFFFFFFFFFFFCAAA8FFFFFFFFFFFCFFA8FFFFFFFFFCFCA8A8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · intro x
    simpa [List.ofFn_succ, tableIndex, Fin.sum_univ_succ, Nat.add_assoc] using
      witnessBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

end PEqualNP.Outside.V_meta_110564__k10

theorem PEqualNP.Outside.V_meta_110564__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFCFFFCFFFFFFFFFFFCAAA8FFFFFFFFFFFCFFA8FFFFFFFFFCFCA8A8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFCFFFCFFFFFFFFFFFCAAA8FFFFFFFFFFFCFFA8FFFFFFFFFCFCA8A8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_110564__k10.upper, PEqualNP.Outside.V_meta_110564__k10.adaptiveLower⟩
