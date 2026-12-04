import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110610__k12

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

private theorem move_erase_or_constant {w : ℕ} (rows : Bool → List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hzero : pickRows (rows false) x = 0)
    (hone : pickRows (rows true) x = BitVec.allOnes _)
    (hm : Move a z) :
    Move (a.erase x) z ∨ ∃ b, pickRows (rows b) z = 0 ∨ pickRows (rows b) z = BitVec.allOnes _ := by
  cases hm with
  | neg u hu =>
    by_cases hx : u = x
    · exact Or.inr ⟨false, Or.inr (by simp [pickRows_neg, hx, hzero])⟩
    · exact Or.inl (.neg _ (Finset.mem_erase.mpr ⟨hx, hu⟩))
  | meet u v hu hv =>
    by_cases he : u = x
    · exact Or.inr ⟨false, Or.inl (by simp [pickRows_meet, he, hzero])⟩
    by_cases he' : v = x
    · exact Or.inr ⟨false, Or.inl (by simp [pickRows_meet, he', hzero])⟩
    exact Or.inl (.meet _ _ (Finset.mem_erase.mpr ⟨he,hu⟩) (Finset.mem_erase.mpr ⟨he',hv⟩))
  | join u v hu hv =>
    by_cases he : u = x
    · exact Or.inr ⟨true, Or.inr (by simp [pickRows_join, he, hone])⟩
    by_cases he' : v = x
    · exact Or.inr ⟨true, Or.inr (by simp [pickRows_join, he', hone])⟩
    exact Or.inl (.join _ _ (Finset.mem_erase.mpr ⟨he,hu⟩) (Finset.mem_erase.mpr ⟨he',hv⟩))

theorem reach_save_two {w k : ℕ} (rows : Bool → List (Fin w))
    {a : Finset (BitVec w)} {t x : BitVec w}
    (hzero : pickRows (rows false) x = 0)
    (hone : pickRows (rows true) x = BitVec.allOnes _)
    (hn : ∀ b, pickRows (rows b) t ≠ 0 ∧ pickRows (rows b) t ≠ BitVec.allOnes _)
    (hr : Reach a k t) :
    Reach (a.erase x) k t ∨
      ∃ b l, l + 2 ≤ k ∧ Reach (constantProjection (rows b) a) l (pickRows (rows b) t) := by
  have htx : t ≠ x := fun h => (hn false).1 (h ▸ hzero)
  induction k generalizing a with
  | zero =>
    cases hr with
    | done ht => exact Or.inl (.done (Finset.mem_erase.mpr ⟨htx,ht⟩))
  | succ k ih =>
    cases hr with
    | done ht => exact Or.inl (.done (Finset.mem_erase.mpr ⟨htx,ht⟩))
    | @step _ _ z _ hm hrest =>
      rcases move_erase_or_constant rows hzero hone hm with hmove | ⟨b,hzc⟩
      · rcases ih hrest with h | ⟨b,l,hl,h⟩
        · left
          refine .step hmove (reach_mono h ?_)
          intro q hq
          simp only [Finset.mem_erase, Finset.mem_insert] at hq ⊢
          tauto
        · right
          refine ⟨b,l+1,by omega,.step (move_constantProjection (rows b) hm) ?_⟩
          simpa only [constantProjection_insert] using h
      · rcases reach_save_constant (rows b) hzc hrest with h | he | ⟨l,hl,h⟩
        · have hback : Reach a k t := reach_mono h (by
            intro q hq
            simp only [Finset.mem_erase, Finset.mem_insert] at hq
            tauto)
          rcases ih hback with h | ⟨c,j,hj,h⟩
          · exact Or.inl (reach_more h)
          · exact Or.inr ⟨c,j,by omega,h⟩
        · subst z
          exact False.elim (hzc.elim (hn b).1 (hn b).2)
        · have hmem : pickRows (rows b) z ∈ constantProjection (rows b) a := by
            rcases hzc with h | h <;> simp [constantProjection,h]
          rw [constantProjection_insert, Finset.insert_eq_of_mem hmem] at h
          exact Or.inr ⟨b,l,by omega,h⟩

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

private def adaptiveBasis0 : Finset (BitVec 16) := ([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset
private def adaptiveTarget0 : BitVec 16 := 59520

namespace AdaptiveCore59520_6

def splitInputs : List (BitVec 24) := [897535, 6479423, 11825095, 14356472]
def splitTarget : BitVec 24 := 4095
def splitCut : ℕ → List (BitVec 24) → Bool := tightFilter 12 splitTarget

private def splitBranch (e : StepExpr 24) : Bool :=
  decide (e.value ∉ splitInputs) &&
    (children splitInputs e).any (runBudget splitCut splitTarget 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate0 : splitBranch (.neg 897535) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate1 : splitBranch (.meet 897535 897535) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate2 : splitBranch (.join 897535 897535) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate3 : splitBranch (.meet 897535 6479423) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate4 : splitBranch (.join 897535 6479423) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate5 : splitBranch (.meet 897535 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate6 : splitBranch (.join 897535 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate7 : splitBranch (.meet 897535 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate8 : splitBranch (.join 897535 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate9 : splitBranch (.neg 6479423) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate10 : splitBranch (.meet 6479423 6479423) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate11 : splitBranch (.join 6479423 6479423) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate12 : splitBranch (.meet 6479423 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate13 : splitBranch (.join 6479423 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate14 : splitBranch (.meet 6479423 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate15 : splitBranch (.join 6479423 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate16 : splitBranch (.neg 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate17 : splitBranch (.meet 11825095 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate18 : splitBranch (.join 11825095 11825095) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate19 : splitBranch (.meet 11825095 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate20 : splitBranch (.join 11825095 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate21 : splitBranch (.neg 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate22 : splitBranch (.meet 14356472 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem splitGate23 : splitBranch (.join 14356472 14356472) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem splitAllBranches : (choices splitInputs).any splitBranch = false := by
  change ([.neg 897535, .meet 897535 897535, .join 897535 897535, .meet 897535 6479423, .join 897535 6479423, .meet 897535 11825095, .join 897535 11825095, .meet 897535 14356472, .join 897535 14356472, .neg 6479423, .meet 6479423 6479423, .join 6479423 6479423, .meet 6479423 11825095, .join 6479423 11825095, .meet 6479423 14356472, .join 6479423 14356472, .neg 11825095, .meet 11825095 11825095, .join 11825095 11825095, .meet 11825095 14356472, .join 11825095 14356472, .neg 14356472, .meet 14356472 14356472, .join 14356472 14356472] : List (StepExpr 24)).any splitBranch = false
  simp only [List.any_cons, List.any_nil, Bool.false_or, splitGate0, splitGate1, splitGate2, splitGate3, splitGate4, splitGate5, splitGate6, splitGate7, splitGate8, splitGate9, splitGate10, splitGate11, splitGate12, splitGate13, splitGate14, splitGate15, splitGate16, splitGate17, splitGate18, splitGate19, splitGate20, splitGate21, splitGate22, splitGate23]

theorem splitExclusion : runBudget splitCut splitTarget 6 splitInputs = false := by
  have hRoot : decide (splitTarget ∈ splitInputs) = false := by decide
  change (decide (splitTarget ∈ splitInputs) ||
    (decide (splitInputs.length ≤ 7) && splitCut 6 splitInputs &&
      (choices splitInputs).any splitBranch)) = false
  rw [hRoot, splitAllBranches]
  simp

private abbrev splitRows : List (Fin 16) := [7, 7, 7, 11, 11, 11, 13, 13, 13, 14, 14, 14, 3, 5, 6, 3, 9, 10, 5, 9, 12, 6, 10, 12]
private def splitAvailable : Finset (BitVec 16) :=
  ([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset
private def splitFullTarget : BitVec 16 := 59520

private theorem splitNecessary : ∀ x ∈ splitInputs,
    separated [12] (splitInputs.filter (· != x)) splitTarget = false := by
  simp only [splitInputs, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true]
  decide +kernel

theorem splitNoFullReach : ¬ Reach splitAvailable 6 splitFullTarget := by
  intro h
  have hp := reach_pickRows h splitRows
  have hInputs : splitAvailable.image (pickRows splitRows) =
      (splitInputs ++ [0, BitVec.allOnes 24]).toFinset := by decide +kernel
  have hTarget : pickRows splitRows splitFullTarget = splitTarget := by decide +kernel
  rw [hInputs, hTarget] at hp
  have hClean := reach_nonconstant hp (by decide +kernel) (by decide +kernel)
  have hCleanInputs :
      nonconstant (splitInputs ++ [0, BitVec.allOnes 24]).toFinset =
        splitInputs.toFinset := by decide +kernel
  rw [hCleanInputs] at hClean
  have hs := runBudget_of_necessary (cut := splitCut)
    (fun _ _ hh => separated_of_reach [12] hh)
    (fun xs _ _ hl nd hh => tightFilter_ok 12 xs hl nd hh)
    (by decide +kernel) splitNecessary hClean
  rw [splitExclusion] at hs
  contradiction

theorem exclude (h : Reach (([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset) 6 (59520 : BitVec 16)) : False :=
  splitNoFullReach h

end AdaptiveCore59520_6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound0 {s : ℕ} (h : Reach adaptiveBasis0 s adaptiveTarget0) : 7 ≤ s := by
  by_contra! hSmall
  exact AdaptiveCore59520_6.exclude (raiseFuel h (by omega : s ≤ 6))

private def adaptiveBasis1 : Finset (BitVec 17) := ([130943, 87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset
private def adaptiveTarget1 : BitVec 17 := 119040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired1_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis1.erase (130943 : BitVec 17)) s adaptiveTarget1 := by
  have heq : ∀ y ∈ adaptiveBasis1.erase (130943 : BitVec 17),
      y.getLsbD 7 = y.getLsbD 8 := by
    have hErase : adaptiveBasis1.erase (130943 : BitVec 17) = ([87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 7) (j := 8) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows1 : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound1 {s : ℕ} (h : Reach adaptiveBasis1 s adaptiveTarget1) : 8 ≤ s := by
  have hz : pickRows adaptiveRows1 (130943 : BitVec 17) = 0 ∨
      pickRows adaptiveRows1 (130943 : BitVec 17) = BitVec.allOnes _ := Or.inr (by decide +kernel)
  have ht : adaptiveTarget1 ≠ (130943 : BitVec 17) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows1 hz h).resolve_left
    (adaptiveRequired1_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows1 adaptiveBasis1 = adaptiveBasis0 := by decide +kernel
  have hTarget : pickRows adaptiveRows1 adaptiveTarget1 = adaptiveTarget0 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound0 hr
  omega

private def adaptiveBasis2 : Finset (BitVec 16) := ([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset
private def adaptiveTarget2 : BitVec 16 := 59520

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound2 {s : ℕ} (h : Reach adaptiveBasis2 s adaptiveTarget2) : 7 ≤ s := by
  by_contra! hSmall
  exact AdaptiveCore59520_6.exclude (raiseFuel h (by omega : s ≤ 6))

private def adaptiveBasis3 : Finset (BitVec 17) := ([130943, 87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset
private def adaptiveTarget3 : BitVec 17 := 119040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired3_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis3.erase (130943 : BitVec 17)) s adaptiveTarget3 := by
  have heq : ∀ y ∈ adaptiveBasis3.erase (130943 : BitVec 17),
      y.getLsbD 7 = y.getLsbD 8 := by
    have hErase : adaptiveBasis3.erase (130943 : BitVec 17) = ([87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 7) (j := 8) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows3 : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound3 {s : ℕ} (h : Reach adaptiveBasis3 s adaptiveTarget3) : 8 ≤ s := by
  have hz : pickRows adaptiveRows3 (130943 : BitVec 17) = 0 ∨
      pickRows adaptiveRows3 (130943 : BitVec 17) = BitVec.allOnes _ := Or.inr (by decide +kernel)
  have ht : adaptiveTarget3 ≠ (130943 : BitVec 17) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows3 hz h).resolve_left
    (adaptiveRequired3_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows3 adaptiveBasis3 = adaptiveBasis2 := by decide +kernel
  have hTarget : pickRows adaptiveRows3 adaptiveTarget3 = adaptiveTarget2 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound2 hr
  omega

private def adaptiveBasis4 : Finset (BitVec 36) := ([45812984490, 67914121215, 55619865804, 64487682288, 68652629760, 68719214592, 0, 68719476735] : List (BitVec 36)).toFinset
private def adaptiveTarget4 : BitVec 36 := 68233134080

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired4_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis4.erase (45812984490 : BitVec 36)) s adaptiveTarget4 := by
  have heq : ∀ y ∈ adaptiveBasis4.erase (45812984490 : BitVec 36),
      y.getLsbD 28 = y.getLsbD 29 := by
    have hErase : adaptiveBasis4.erase (45812984490 : BitVec 36) = ([67914121215, 55619865804, 64487682288, 68652629760, 68719214592, 0, 68719476735] : List (BitVec 36)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 28) (j := 29) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows4 : Bool → List (Fin 36)
  | false => [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 30, 32, 34]
  | true => [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound4 {s : ℕ} (h : Reach adaptiveBasis4 s adaptiveTarget4) : 10 ≤ s := by
  have hZero : pickRows (adaptiveRows4 false) (45812984490 : BitVec 36) = 0 := by decide +kernel
  have hOne : pickRows (adaptiveRows4 true) (45812984490 : BitVec 36) = BitVec.allOnes _ := by decide +kernel
  have hLabels : ∀ b, pickRows (adaptiveRows4 b) adaptiveTarget4 ≠ 0 ∧
      pickRows (adaptiveRows4 b) adaptiveTarget4 ≠ BitVec.allOnes _ := by
    intro b
    cases b <;> decide +kernel
  obtain ⟨b, l, hl, hr⟩ := (reach_save_two adaptiveRows4 hZero hOne hLabels h).resolve_left
    (adaptiveRequired4_0 (s := s))
  cases b
  · have hBasis : constantProjection (adaptiveRows4 false) adaptiveBasis4 = adaptiveBasis1 := by decide +kernel
    have hTarget : pickRows (adaptiveRows4 false) adaptiveTarget4 = adaptiveTarget1 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound1 hr
    omega
  · have hBasis : constantProjection (adaptiveRows4 true) adaptiveBasis4 = adaptiveBasis3 := by decide +kernel
    have hTarget : pickRows (adaptiveRows4 true) adaptiveTarget4 = adaptiveTarget3 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound3 hr
    omega

private def adaptiveBasis5 : Finset (BitVec 16) := ([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset
private def adaptiveTarget5 : BitVec 16 := 59520

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound5 {s : ℕ} (h : Reach adaptiveBasis5 s adaptiveTarget5) : 7 ≤ s := by
  by_contra! hSmall
  exact AdaptiveCore59520_6.exclude (raiseFuel h (by omega : s ≤ 6))

private def adaptiveBasis6 : Finset (BitVec 17) := ([130943, 87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset
private def adaptiveTarget6 : BitVec 17 := 119040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired6_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis6.erase (130943 : BitVec 17)) s adaptiveTarget6 := by
  have heq : ∀ y ∈ adaptiveBasis6.erase (130943 : BitVec 17),
      y.getLsbD 7 = y.getLsbD 8 := by
    have hErase : adaptiveBasis6.erase (130943 : BitVec 17) = ([87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 7) (j := 8) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows6 : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound6 {s : ℕ} (h : Reach adaptiveBasis6 s adaptiveTarget6) : 8 ≤ s := by
  have hz : pickRows adaptiveRows6 (130943 : BitVec 17) = 0 ∨
      pickRows adaptiveRows6 (130943 : BitVec 17) = BitVec.allOnes _ := Or.inr (by decide +kernel)
  have ht : adaptiveTarget6 ≠ (130943 : BitVec 17) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows6 hz h).resolve_left
    (adaptiveRequired6_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows6 adaptiveBasis6 = adaptiveBasis5 := by decide +kernel
  have hTarget : pickRows adaptiveRows6 adaptiveTarget6 = adaptiveTarget5 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound5 hr
  omega

private def adaptiveBasis7 : Finset (BitVec 16) := ([43690, 52428, 61680, 65280, 0, 65535] : List (BitVec 16)).toFinset
private def adaptiveTarget7 : BitVec 16 := 59520

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound7 {s : ℕ} (h : Reach adaptiveBasis7 s adaptiveTarget7) : 7 ≤ s := by
  by_contra! hSmall
  exact AdaptiveCore59520_6.exclude (raiseFuel h (by omega : s ≤ 6))

private def adaptiveBasis8 : Finset (BitVec 17) := ([130943, 87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset
private def adaptiveTarget8 : BitVec 17 := 119040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired8_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis8.erase (130943 : BitVec 17)) s adaptiveTarget8 := by
  have heq : ∀ y ∈ adaptiveBasis8.erase (130943 : BitVec 17),
      y.getLsbD 7 = y.getLsbD 8 := by
    have hErase : adaptiveBasis8.erase (130943 : BitVec 17) = ([87466, 104908, 123376, 130560, 0, 131071] : List (BitVec 17)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 7) (j := 8) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows8 : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound8 {s : ℕ} (h : Reach adaptiveBasis8 s adaptiveTarget8) : 8 ≤ s := by
  have hz : pickRows adaptiveRows8 (130943 : BitVec 17) = 0 ∨
      pickRows adaptiveRows8 (130943 : BitVec 17) = BitVec.allOnes _ := Or.inr (by decide +kernel)
  have ht : adaptiveTarget8 ≠ (130943 : BitVec 17) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows8 hz h).resolve_left
    (adaptiveRequired8_0 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows8 adaptiveBasis8 = adaptiveBasis7 := by decide +kernel
  have hTarget : pickRows adaptiveRows8 adaptiveTarget8 = adaptiveTarget7 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound7 hr
  omega

private def adaptiveBasis9 : Finset (BitVec 36) := ([45812984490, 67914121215, 55619865804, 64487682288, 68652629760, 68719214592, 0, 68719476735] : List (BitVec 36)).toFinset
private def adaptiveTarget9 : BitVec 36 := 68233134080

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired9_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis9.erase (45812984490 : BitVec 36)) s adaptiveTarget9 := by
  have heq : ∀ y ∈ adaptiveBasis9.erase (45812984490 : BitVec 36),
      y.getLsbD 28 = y.getLsbD 29 := by
    have hErase : adaptiveBasis9.erase (45812984490 : BitVec 36) = ([67914121215, 55619865804, 64487682288, 68652629760, 68719214592, 0, 68719476735] : List (BitVec 36)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 28) (j := 29) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows9 : Bool → List (Fin 36)
  | false => [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 30, 32, 34]
  | true => [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 31, 33, 35]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound9 {s : ℕ} (h : Reach adaptiveBasis9 s adaptiveTarget9) : 10 ≤ s := by
  have hZero : pickRows (adaptiveRows9 false) (45812984490 : BitVec 36) = 0 := by decide +kernel
  have hOne : pickRows (adaptiveRows9 true) (45812984490 : BitVec 36) = BitVec.allOnes _ := by decide +kernel
  have hLabels : ∀ b, pickRows (adaptiveRows9 b) adaptiveTarget9 ≠ 0 ∧
      pickRows (adaptiveRows9 b) adaptiveTarget9 ≠ BitVec.allOnes _ := by
    intro b
    cases b <;> decide +kernel
  obtain ⟨b, l, hl, hr⟩ := (reach_save_two adaptiveRows9 hZero hOne hLabels h).resolve_left
    (adaptiveRequired9_0 (s := s))
  cases b
  · have hBasis : constantProjection (adaptiveRows9 false) adaptiveBasis9 = adaptiveBasis6 := by decide +kernel
    have hTarget : pickRows (adaptiveRows9 false) adaptiveTarget9 = adaptiveTarget6 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound6 hr
    omega
  · have hBasis : constantProjection (adaptiveRows9 true) adaptiveBasis9 = adaptiveBasis8 := by decide +kernel
    have hTarget : pickRows (adaptiveRows9 true) adaptiveTarget9 = adaptiveTarget8 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound8 hr
    omega

private def adaptiveBasis10 : Finset (BitVec 74) := ([12592977287652387236522, 15067300559405961759948, 18833044835342856749055, 17727253235926633083120, 18871023673481015394048, 18889461427947672895488, 18889465931409861378048, 0, 18889465931478580854783] : List (BitVec 74)).toFinset
private def adaptiveTarget10 : BitVec 74 := 18870735179217794760704

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired10_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis10.erase (12592977287652387236522 : BitVec 74)) s adaptiveTarget10 := by
  have heq : ∀ y ∈ adaptiveBasis10.erase (12592977287652387236522 : BitVec 74),
      y.getLsbD 64 = y.getLsbD 65 := by
    have hErase : adaptiveBasis10.erase (12592977287652387236522 : BitVec 74) = ([15067300559405961759948, 18833044835342856749055, 17727253235926633083120, 18871023673481015394048, 18889461427947672895488, 18889465931409861378048, 0, 18889465931478580854783] : List (BitVec 74)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 64) (j := 65) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows10 : Bool → List (Fin 74)
  | false => [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 66, 68, 70, 72]
  | true => [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 67, 69, 71, 73]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound10 {s : ℕ} (h : Reach adaptiveBasis10 s adaptiveTarget10) : 12 ≤ s := by
  have hZero : pickRows (adaptiveRows10 false) (12592977287652387236522 : BitVec 74) = 0 := by decide +kernel
  have hOne : pickRows (adaptiveRows10 true) (12592977287652387236522 : BitVec 74) = BitVec.allOnes _ := by decide +kernel
  have hLabels : ∀ b, pickRows (adaptiveRows10 b) adaptiveTarget10 ≠ 0 ∧
      pickRows (adaptiveRows10 b) adaptiveTarget10 ≠ BitVec.allOnes _ := by
    intro b
    cases b <;> decide +kernel
  obtain ⟨b, l, hl, hr⟩ := (reach_save_two adaptiveRows10 hZero hOne hLabels h).resolve_left
    (adaptiveRequired10_0 (s := s))
  cases b
  · have hBasis : constantProjection (adaptiveRows10 false) adaptiveBasis10 = adaptiveBasis4 := by decide +kernel
    have hTarget : pickRows (adaptiveRows10 false) adaptiveTarget10 = adaptiveTarget4 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound4 hr
    omega
  · have hBasis : constantProjection (adaptiveRows10 true) adaptiveBasis10 = adaptiveBasis9 := by decide +kernel
    have hTarget : pickRows (adaptiveRows10 true) adaptiveTarget10 = adaptiveTarget9 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound9 hr
    omega

private abbrev adaptiveRootRows : List (Fin 128) := [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31, 36, 37, 38, 39, 44, 45, 46, 47, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 68, 69, 70, 71, 76, 77, 78, 79, 84, 85, 86, 87, 92, 93, 94, 95, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 124, 125, 126, 127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveLower (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096385498861220063091163886780416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s) : 12 ≤ s := by
  have hr := reach_pickRows (reach_of_hasCircuitSize h) adaptiveRootRows
  rw [← frontierBasis_toFinset] at hr
  have hBasis : (frontierBasis 7).toFinset.image (pickRows adaptiveRootRows) =
      adaptiveBasis10 := by
    rw [frontierBasis_seven]
    decide +kernel
  have hTarget : pickRows adaptiveRootRows (BitVec.ofNat 128 338927096385498861220063091163886780416) =
      adaptiveTarget10 := by decide +kernel
  rw [hBasis] at hr
  change Reach adaptiveBasis10 s
    (pickRows adaptiveRootRows (BitVec.ofNat 128 338927096385498861220063091163886780416)) at hr
  rw [hTarget] at hr
  exact adaptiveBound10 hr

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit where
  gates :=
    [⟨.and, [5, 6]⟩,
     ⟨.and, [4, 7]⟩,
     ⟨.or, [5, 6]⟩,
     ⟨.and, [4, 9]⟩,
     ⟨.or, [7, 10]⟩,
     ⟨.and, [2, 11]⟩,
     ⟨.and, [1, 7]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.and, [3, 14]⟩,
     ⟨.or, [0, 2]⟩,
     ⟨.and, [8, 16]⟩,
     ⟨.or, [15, 17]⟩]
  output := 18

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem witnessBits (a b c d e f g : Bool) :
    witness.eval [a, b, c, d, e, f, g] =
      (338927096385498861220063091163886780416 : ℕ).testBit
        ((if a then 1 else 0) +
       (if b then 2 else 0) +
       (if c then 4 else 0) +
       (if d then 8 else 0) +
       (if e then 16 else 0) +
       (if f then 32 else 0) +
       (if g then 64 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096385498861220063091163886780416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · intro x
    simpa [List.ofFn_succ, tableIndex, Fin.sum_univ_succ, Nat.add_assoc] using
      witnessBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end PEqualNP.Outside.V_meta_110610__k12

theorem PEqualNP.Outside.V_meta_110610__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096385498861220063091163886780416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927096385498861220063091163886780416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_110610__k12.upper, PEqualNP.Outside.V_meta_110610__k12.adaptiveLower⟩
