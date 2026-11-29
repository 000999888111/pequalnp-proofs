import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder
open Finset
open Finset Real Complex

def direction (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def score (h : ℕ) (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, direction (moves i)

def boundaryResidue (n : ℕ) : ℤ := 3*(n:ℤ)-3

def acceptedWord (n : ℕ) (w : Fin (3*n) → Fin 3) : Prop :=
  score (3*n) w % 6 = boundaryResidue n % 6

instance (n : ℕ) (w : Fin (3*n) → Fin 3) : Decidable (acceptedWord n w) :=
  inferInstanceAs (Decidable (score (3*n) w % 6 = boundaryResidue n % 6))

def sideIndex (n : ℕ) (w : Fin (3*n) → Fin 3) : ℤ :=
  (score (3*n) w - boundaryResidue n) / 6

abbrev Color := Fin 3
abbrev Rung := Color × Color

def step (a b : Color) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def potential (r : Rung) : ℤ := if step r.1 r.2 = 1 then 0 else -1

def rotation (r s : Rung) : ℤ :=
  if potential r = potential s then step r.2 s.2 else 0

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_bounds (a b : Color) : -1 ≤ step a b ∧ step a b ≤ 1 := by
  unfold step
  split <;> omega

lemma step_parity (a b : Color) : step a b % 2 = 1 := by
  unfold step
  split <;> decide

lemma step_color : ∀ a b : Color, a ≠ b → step a b % 3 = ((b.val : ℤ) - a.val) % 3 := by
  decide +kernel

lemma rung_transition : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    (potential r = potential s ∨ s = r.swap) ∧
    (step r.2 s.2 = rotation r s + (potential s - potential r)) := by
  unfold rungProper consecutive
  decide +kernel

lemma rotation_bounds (r s : Rung) : -1 ≤ rotation r s ∧ rotation r s ≤ 1 := by
  unfold rotation
  split
  · exact step_bounds _ _
  · omega

lemma rotation_change {r s : Rung} (h : potential r ≠ potential s) : rotation r s = 0 := by
  simp [rotation,h]

lemma potential_eq (r : Rung) : potential r = 0 ∨ potential r = -1 := by
  unfold potential
  split <;> simp

lemma difference_bound {n : ℕ} (f : ℕ → ℤ)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ) ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ) := by
  have lower : ∑ _j ∈ range n, (-1:ℤ) ≤ ∑ j ∈ range n, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).1)
  have upper : ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).2)
  exact ⟨by simpa using lower, by simpa using upper⟩

lemma difference_bound_with_zero {n k : ℕ} (f : ℕ → ℤ)
    (inside : k < n) (zero : f k = 0)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ)+1 ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ)-1 := by
  have atK : k ∈ range n := mem_range.mpr inside
  have eq := sum_erase_add (range n) f atK
  rw [zero, add_zero] at eq
  have lower : ∑ _j ∈ (range n).erase k, (-1:ℤ) ≤ ∑ j ∈ (range n).erase k, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).1)
  have upper : ∑ j ∈ (range n).erase k, f j ≤ ∑ _j ∈ (range n).erase k, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).2)
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at lower
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at upper
  simp only [nsmul_eq_mul, Int.mul_neg, mul_one] at lower upper
  omega

lemma changed_on_path {p : ℕ → ℤ} (h : ℕ) (diff : p 0 ≠ p h) :
    ∃ j < h, p j ≠ p (j+1) := by
  contrapose! diff
  induction h with
  | zero => rfl
  | succ h ih =>
    have early : p 0 = p h := ih (fun j hj => diff j (by omega))
    exact early.trans (diff h (by omega))

lemma telescope (p : ℕ → ℤ) (h : ℕ) :
    ∑ j ∈ range h, (p (j+1) - p j) = p h - p 0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih]; abel

lemma innerSum_normal {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    innerSum h shaft =
      (∑ j ∈ range h, rotation (shaft j) (shaft (j+1))) + (potential (shaft h) - potential (shaft 0)) := by
  unfold innerSum
  rw [← telescope (fun j => potential (shaft j)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain hj := mem_range.mp hj
  exact (rung_transition _ _ (proper.1 j (by omega)) (proper.1 (j+1) (by omega)) (proper.2 j hj)).2

lemma innerSum_bounds {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    let loss : ℤ := if potential (shaft 0) = potential (shaft h) then 0 else 1
    let adjusted := innerSum h shaft - (potential (shaft h) - potential (shaft 0))
    (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss) := by
  dsimp
  rw [innerSum_normal proper]
  rw [Int.add_sub_cancel]
  split_ifs with same
  · simpa using difference_bound (n:=h) _ (fun j _ => rotation_bounds (shaft j) (shaft (j+1)))
  · obtain ⟨j,hj,gap⟩ := changed_on_path (p := fun i => potential (shaft i)) h same
    exact difference_bound_with_zero _ hj (rotation_change gap) (fun i _ => rotation_bounds (shaft i) (shaft (i+1)))

lemma innerSum_parity (h : ℕ) (shaft : ℕ → Rung) :
    innerSum h shaft % 2 = (h:ℤ) % 2 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    unfold innerSum at *
    rw [sum_range_succ]
    have oneStep := step_parity (shaft h).2 (shaft (h+1)).2
    omega

lemma innerSum_color {h : ℕ} {shaft : ℕ → Rung}
    (proper : ∀ j < h, consecutive (shaft j) (shaft (j+1))) :
    innerSum h shaft % 3 = (((shaft h).2.val:ℤ) - (shaft 0).2.val) % 3 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    have before := ih (fun j hj => proper j (by omega))
    unfold innerSum at before ⊢
    rw [sum_range_succ]
    have next := step_color _ _ (proper h (by omega)).2
    omega

def shiftColor (z : ℤ) (a : Color) : Color :=
  ⟨(((a.val:ℤ) + z) % 3).toNat, by omega⟩

def shiftRung (z : ℤ) (r : Rung) : Rung :=
  (shiftColor z r.1, shiftColor z r.2)

lemma shiftColor_val (z : ℤ) (a : Color) :
    ((shiftColor z a).val:ℤ) = ((a.val:ℤ) + z) % 3 := by
  unfold shiftColor
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma shiftColor_zero (a : Color) : shiftColor 0 a = a := by
  apply Fin.ext
  have v := shiftColor_val 0 a
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)] at v
  exact_mod_cast v

lemma shiftColor_injective (z : ℤ) : Function.Injective (shiftColor z) := by
  intro a b eq
  have aRange := a.isLt
  have bRange := b.isLt
  have A := shiftColor_val z a
  have B := shiftColor_val z b
  rw [eq] at A
  apply Fin.ext
  omega

lemma shiftRung_proper (z : ℤ) {r : Rung} (good : rungProper r) :
    rungProper (shiftRung z r) := by
  intro eq
  exact good (shiftColor_injective z eq)

lemma shiftRung_zero (r : Rung) : shiftRung 0 r = r := by
  simp [shiftRung,shiftColor_zero]

lemma shift_step (a : Color) (z d : ℤ) (delta : d = 1 ∨ d = -1) :
    shiftColor z a ≠ shiftColor (z+d) a ∧
      step (shiftColor z a) (shiftColor (z+d) a) = d := by
  have valOld := shiftColor_val z a
  have valNew := shiftColor_val (z+d) a
  have distinct : shiftColor z a ≠ shiftColor (z+d) a := by
    intro eq
    rw [eq] at valOld
    omega
  refine ⟨distinct,?_⟩
  have residue := step_color _ _ distinct
  obtain ⟨lo,hi⟩ := step_bounds (shiftColor z a) (shiftColor (z+d) a)
  omega

lemma shiftRung_potential (z : ℤ) {r : Rung} (good : rungProper r) :
    potential (shiftRung z r) = potential r := by
  have lo := step_bounds r.1 r.2
  have hi := step_bounds (shiftColor z r.1) (shiftColor z r.2)
  have R := step_color _ _ good
  have S := step_color _ _ (shiftRung_proper z good)
  change step (shiftColor z r.1) (shiftColor z r.2) % 3 =
    (((shiftColor z r.2).val:ℤ) - (shiftColor z r.1).val) % 3 at S
  have A := shiftColor_val z r.1
  have B := shiftColor_val z r.2
  have same : step (shiftColor z r.1) (shiftColor z r.2) = step r.1 r.2 := by omega
  unfold potential shiftRung
  rw [same]

lemma translatedWalk (r : Rung) (good : rungProper r) (h : ℕ) (total : ℤ)
    (lower : -(h:ℤ) ≤ total) (upper : total ≤ (h:ℤ)) (parity : total % 2 = (h:ℤ) % 2) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = r ∧
      shaft h = shiftRung total r ∧ innerSum h shaft = total := by
  let rises : ℤ := ((h:ℤ) + total) / 2
  have risesBounds : 0 ≤ rises ∧ rises ≤ (h:ℤ) := by dsimp [rises]; omega
  have endOffset : 2 * rises - (h:ℤ) = total := by dsimp [rises]; omega
  let offset : ℕ → ℤ := fun j => if (j:ℤ) ≤ rises then (j:ℤ) else 2*rises - (j:ℤ)
  have start : offset 0 = 0 := by simp [offset,risesBounds.1]
  have last : offset h = total := by
    unfold offset
    split <;> omega
  have compare (j : ℕ) : offset (j+1) - offset j = 1 ∨ offset (j+1) - offset j = -1 := by
    dsimp [offset]
    split_ifs <;> omega
  let shaft := fun j => shiftRung (offset j) r
  have moves (j : ℕ) (v : Color) :
      shiftColor (offset j) v ≠ shiftColor (offset (j+1)) v ∧
        step (shiftColor (offset j) v) (shiftColor (offset (j+1)) v) = offset (j+1)-offset j := by
    have t := shift_step v (offset j) (offset (j+1)-offset j) (compare j)
    rwa [show offset j + (offset (j+1) - offset j) = offset (j+1) by omega] at t
  refine ⟨shaft, ⟨fun j _ => shiftRung_proper _ good, fun j _ => ⟨(moves j r.1).1,(moves j r.2).1⟩⟩,
    by simp [shaft,start,shiftRung_zero], by simp [shaft,last], ?_⟩
  unfold innerSum
  trans ∑ j ∈ range h, (offset (j+1) - offset j)
  · exact sum_congr rfl (fun j _ => (moves j r.2).2)
  · rw [telescope, last, start, sub_zero]

lemma sameColor_sameRung : ∀ r s : Rung, rungProper r → rungProper s →
    potential r = potential s → r.2 = s.2 → r = s := by
  unfold rungProper
  decide +kernel

lemma shiftRung_to {a b : Rung} {z : ℤ} (aGood : rungProper a) (bGood : rungProper b)
    (orient : potential a = potential b) (color : z % 3 = ((b.2.val:ℤ) - a.2.val) % 3) :
    shiftRung z a = b := by
  apply sameColor_sameRung _ _ (shiftRung_proper z aGood) bGood
    ((shiftRung_potential z aGood).trans orient)
  change shiftColor z a.2 = b.2
  apply Fin.ext
  have value := shiftColor_val z a.2
  have bound := b.2.isLt
  omega

lemma swapped_orientation : ∀ a b : Rung, rungProper a → potential a ≠ potential b →
    potential a.swap = potential b ∧ step a.2 a.1 = potential b - potential a := by
  unfold rungProper
  decide +kernel

lemma innerSum_cons (r : Rung) (shaft : ℕ → Rung) (h : ℕ) :
    innerSum (h+1) (fun j => match j with | 0 => r | k+1 => shaft k) =
      step r.2 (shaft 0).2 + innerSum h shaft := by
  unfold innerSum
  rw [sum_range_succ']
  exact add_comm _ _

lemma ladder_exists (a b : Rung) (aGood : rungProper a) (bGood : rungProper b)
    (h : ℕ) (positive : 0 < h) (score : ℤ)
    (parity : score % 2 = (h:ℤ) % 2)
    (color : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3)
    (fits : let loss : ℤ := if potential a = potential b then 0 else 1
            let adjusted := score - (potential b - potential a)
            (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss)) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = a ∧
      shaft h = b ∧ innerSum h shaft = score := by
  by_cases same : potential a = potential b
  · have fits' : -(h:ℤ) ≤ score ∧ score ≤ (h:ℤ) := by simpa [same] using fits
    obtain ⟨shaft,proper,start,finish,value⟩ := translatedWalk a aGood h score fits'.1 fits'.2 parity
    exact ⟨shaft,proper,start,finish.trans (shiftRung_to aGood bGood same color),value⟩
  · have aSwapGood : rungProper a.swap := fun eq => aGood eq.symm
    have aSwapSteps : consecutive a a.swap := ⟨aGood,Ne.symm aGood⟩
    obtain ⟨newOrient,flipCost⟩ := swapped_orientation a b aGood same
    let d := h-1
    have len : d+1=h := by dsimp [d]; omega
    have lenInt : (d:ℤ)+1 = (h:ℤ) := by exact_mod_cast len
    let rest := score - step a.2 a.1
    have restFits : -(d:ℤ) ≤ rest ∧ rest ≤ (d:ℤ) := by
      have inequality : -(h:ℤ)+1 ≤ rest ∧ rest ≤ (h:ℤ)-1 := by
        simpa [same,rest,flipCost] using fits
      omega
    have restParity : rest % 2 = (d:ℤ) % 2 := by
      have e := step_parity a.2 a.1
      dsimp [rest]; omega
    have restColor : rest % 3 = ((b.2.val:ℤ) - a.swap.2.val) % 3 := by
      have e := step_color a.2 a.1 (Ne.symm aGood)
      change (score - step a.2 a.1) % 3 = ((b.2.val:ℤ) - a.1.val) % 3
      omega
    obtain ⟨tail,tailGood,tailStart,tailFinish,tailValue⟩ :=
      translatedWalk a.swap aSwapGood d rest restFits.1 restFits.2 restParity
    have last : tail d = b :=
      tailFinish.trans (shiftRung_to aSwapGood bGood newOrient restColor)
    let shaft : ℕ → Rung := fun j => match j with | 0 => a | k+1 => tail k
    have good : pathProper (d+1) shaft := by
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact aGood
        | succ k => exact tailGood.1 k (by omega)
      · intro j hj
        cases j with
        | zero =>
          change consecutive a (tail 0)
          rw [tailStart]
          exact aSwapSteps
        | succ k => exact tailGood.2 k (by omega)
    refine ⟨shaft,len ▸ good,rfl,?_ ,?_⟩
    · rw [← len]
      exact last
    · rw [← len]
      change innerSum (d+1) (fun j => match j with | 0 => a | k+1 => tail k) = score
      rw [innerSum_cons,tailStart,tailValue]
      dsimp [rest]
      omega

def increment (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def advance (r : Rung) (move : Fin 3) : Rung :=
  if move = 0 then r.swap else shiftRung (increment move) r

lemma advance_valid : ∀ (r : Rung) (m : Fin 3), rungProper r →
    rungProper (advance r m) ∧ consecutive r (advance r m) := by
  unfold rungProper consecutive
  decide +kernel

lemma advance_unique : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    ∃! m : Fin 3, advance r m = s := by
  unfold rungProper consecutive ExistsUnique
  decide +kernel

lemma advance_equations : ∀ (r : Rung) (m : Fin 3), rungProper r →
    step r.2 (advance r m).2 = increment m + (potential (advance r m) - potential r) ∧
    (potential (advance r m) - potential r) % 2 = (1 - increment m) % 2 := by
  unfold rungProper
  decide +kernel

def follow (moves : ℕ → Fin 3) (start : Rung) : ℕ → Rung
  | 0 => start
  | i+1 => advance (follow moves start i) (moves i)

lemma follow_rungs {moves : ℕ → Fin 3} {start : Rung} (good : rungProper start) (i : ℕ) :
    rungProper (follow moves start i) := by
  induction i with
  | zero => exact good
  | succ i ih => exact (advance_valid _ _ ih).1

lemma follow_proper (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    pathProper h (follow moves start) :=
  ⟨fun i _ => follow_rungs good i,
    fun i _ => (advance_valid _ _ (follow_rungs good i)).2⟩

def wordScore (moves : ℕ → Fin 3) (h : ℕ) : ℤ :=
  ∑ i ∈ range h, increment (moves i)

lemma follow_score (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    innerSum h (follow moves start) = wordScore moves h +
      (potential (follow moves start h) - potential start) := by
  induction h with
  | zero => simp [innerSum,wordScore,follow]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).1
    change step (follow moves start i).2 (follow moves start (i+1)).2 =
      increment (moves i) + (potential (follow moves start (i+1)) - potential (follow moves start i)) at once
    unfold innerSum wordScore at *
    rw [sum_range_succ,sum_range_succ,ih,once]
    abel

lemma follow_orientation (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    (potential (follow moves start h) - potential start) % 2 = ((h:ℤ)-wordScore moves h) % 2 := by
  induction h with
  | zero => simp [follow,wordScore]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).2
    change (potential (follow moves start (i+1)) - potential (follow moves start i)) % 2 =
      (1 - increment (moves i)) % 2 at once
    unfold wordScore at *
    rw [sum_range_succ]
    omega

def markedLow : Rung := (1,0)
def markedHigh : Rung := (0,1)

lemma markedLow_proper : rungProper markedLow := by unfold rungProper markedLow; decide
lemma markedHigh_proper : rungProper markedHigh := by unfold rungProper markedHigh; decide
lemma low_potential : potential markedLow = -1 := by decide
lemma high_potential : potential markedHigh = 0 := by decide

lemma over_three (n : ℕ) (moves : ℕ → Fin 3) :
    follow moves markedLow (3*n) = markedHigh ↔ wordScore moves (3*n) % 6 = (3*(n:ℤ)-3) % 6 := by
  have ori := follow_orientation moves markedLow_proper (3*n)
  have dis := follow_score moves markedLow_proper (3*n)
  have color := innerSum_color (follow_proper moves markedLow_proper (3*n)).2
  have good := follow_rungs (moves:=moves) markedLow_proper (3*n)
  have possible := potential_eq (follow moves markedLow (3*n))
  rw [low_potential] at ori dis
  change innerSum (3*n) (follow moves markedLow) % 3 =
    (((follow moves markedLow (3*n)).2.val:ℤ) - markedLow.2.val) % 3 at color
  rw [dis] at color
  have lowColor : markedLow.2.val = 0 := rfl
  have highColor : markedHigh.2.val = 1 := rfl
  rw [lowColor] at color
  constructor
  · intro same
    rw [same,high_potential] at ori color
    rw [highColor] at color
    omega
  · intro modSix
    have endPot : potential (follow moves markedLow (3*n)) = potential markedHigh := by
      rw [high_potential]
      omega
    have endColor : (follow moves markedLow (3*n)).2 = markedHigh.2 := by
      apply Fin.ext
      have small := (follow moves markedLow (3*n)).2.isLt
      rw [highColor]
      have endpoint := endPot.trans high_potential
      omega
    exact sameColor_sameRung _ _ good markedHigh_proper endPot endColor

def extendWord {h : ℕ} (moves : Fin h → Fin 3) (i : ℕ) : Fin 3 :=
  if hi : i<h then moves ⟨i,hi⟩ else 0

def readScore {h : ℕ} (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, increment (moves i)

lemma readScore_eq {h : ℕ} (moves : Fin h → Fin 3) :
    wordScore (extendWord moves) h = readScore moves := by
  unfold wordScore readScore
  rw [← Fin.sum_univ_eq_sum_range (fun j => increment (extendWord moves j))]
  apply sum_congr rfl
  intro i _
  simp [extendWord,i.isLt]

abbrev rungPath (h : ℕ) := Fin (h+1) → Rung

def track {h : ℕ} (moves : Fin h → Fin 3) : rungPath h :=
  fun j => follow (extendWord moves) markedLow j.val

structure fixedEnds (h : ℕ) (v : rungPath h) : Prop where
  good : ∀ i, rungProper (v i)
  steps : ∀ i : Fin h, consecutive (v i.castSucc) (v i.succ)
  beginAt : v 0 = markedLow
  endAt : v (Fin.last h) = markedHigh

def filteredWord (n : ℕ) (moves : Fin (3*n) → Fin 3) : Prop :=
  readScore moves % 6 = (3*(n:ℤ)-3) % 6

lemma track_good {n : ℕ} {moves : Fin (3*n) → Fin 3} (ok : filteredWord n moves) :
    fixedEnds (3*n) (track moves) := by
  constructor
  · intro i
    exact follow_rungs markedLow_proper i.val
  · intro i
    exact (advance_valid _ _ (follow_rungs markedLow_proper i.val)).2
  · rfl
  · apply (over_three n (extendWord moves)).mpr
    rw [readScore_eq]
    exact ok

lemma matching_move {h : ℕ} {v : rungPath h} (valid : fixedEnds h v) (i : Fin h) :
    ∃! m : Fin 3, advance (v i.castSucc) m = v i.succ :=
  advance_unique _ _ (valid.good _) (valid.good _) (valid.steps i)

noncomputable def decodeTrack {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) : Fin 3 :=
  Classical.choose (matching_move valid i)

lemma decodeTrack_step {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) :
    advance (v i.castSucc) (decodeTrack v valid i) = v i.succ :=
  (Classical.choose_spec (matching_move valid i)).1

lemma track_decode {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) :
    track (decodeTrack v valid) = v := by
  have align (j : ℕ) (inside : j ≤ h) :
      follow (extendWord (decodeTrack v valid)) markedLow j = v ⟨j, by omega⟩ := by
    induction j with
    | zero => exact valid.beginAt.symm
    | succ j ih =>
      let i : Fin h := ⟨j,by omega⟩
      change advance (follow (extendWord (decodeTrack v valid)) markedLow j)
        (extendWord (decodeTrack v valid) j) = v i.succ
      rw [ih (by omega)]
      change advance (v i.castSucc) (extendWord (decodeTrack v valid) j) = v i.succ
      have moves : extendWord (decodeTrack v valid) j = decodeTrack v valid i := by
        have ji : j < h := i.isLt
        simp [extendWord,ji,i]
      rw [moves]
      exact decodeTrack_step v valid i
  funext j
  exact align j.val (by have := j.isLt; omega)

lemma decode_filtered {n : ℕ} (v : rungPath (3*n)) (valid : fixedEnds (3*n) v) :
    filteredWord n (decodeTrack v valid) := by
  have right := congrFun (track_decode v valid) (Fin.last (3*n))
  rw [valid.endAt] at right
  have shape := (over_three n (extendWord (decodeTrack v valid))).mp right
  rw [readScore_eq] at shape
  exact shape

noncomputable def ladderWordsEquiv (n : ℕ) :
    {moves : Fin (3*n) → Fin 3 // filteredWord n moves} ≃
    {path : rungPath (3*n) // fixedEnds (3*n) path} where
  toFun w := ⟨track w.val,track_good w.property⟩
  invFun v := ⟨decodeTrack v.val v.property,decode_filtered v.val v.property⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    have identifies : advance (track w.val i.castSucc) (w.val i) = track w.val i.succ := by
      change advance (follow (extendWord w.val) markedLow i.val) (w.val i) =
        advance (follow (extendWord w.val) markedLow i.val) (extendWord w.val i.val)
      simp [extendWord,i.isLt]
    exact ((Classical.choose_spec (matching_move (track_good w.property) i)).2 _ identifies).symm
  right_inv := by
    intro p
    apply Subtype.ext
    exact track_decode p.val p.property

abbrev ColorGrid (h : ℕ) := Fin 5 → Fin (h+3) → Color

def gridAt {h : ℕ} (f : ColorGrid h) (x y : ℕ) : Color :=
  f (Fin.ofNat 5 x) (Fin.ofNat (h+3) y)

def gridLive (h x y : ℕ) : Prop := ¬ (x=2 ∧ 1<y ∧ y<1+h)

def gridRule {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, ∀ y≤h+2,
    (¬ gridLive h x y → gridAt f x y = 0) ∧
    (gridLive h x y →
      (x<4 → gridLive h (x+1) y → gridAt f x y ≠ gridAt f (x+1) y) ∧
      (y<h+2 → gridLive h x (y+1) → gridAt f x y ≠ gridAt f x (y+1)))

def bottomMark (x : ℕ) : Color := if x=0 ∨ x=4 then 1 else 0
def topMark (x : ℕ) : Color := if x=0 ∨ x=4 then 0 else 1

def gridMarks {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, x≠2 →
    gridAt f x 0 = topMark x ∧ gridAt f x (h+2) = bottomMark x ∧
      gridAt f x 1 = bottomMark x ∧ gridAt f x (1+h) = topMark x

def gridRise {h : ℕ} (f : ColorGrid h) : ℤ :=
  (∑ x ∈ range 2, (step (gridAt f (1+x) 1) (gridAt f (2+x) 1) -
    step (gridAt f (1+x) (1+h)) (gridAt f (2+x) (1+h)))) +
  (∑ j ∈ range h, (step (gridAt f 3 (1+j)) (gridAt f 3 (1+j+1)) -
    step (gridAt f 1 (1+j)) (gridAt f 1 (1+j+1))))

def leftTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 0 (1+j.val), gridAt f 1 (1+j.val))

def rightTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 4 (1+j.val), gridAt f 3 (1+j.val))

lemma grid_live_side {h x y : ℕ} (hx : x ≠ 2) : gridLive h x y :=
  fun h => hx h.1

lemma grid_edge_horizontal {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x<4) (yh : y≤h+2) (alive : gridLive h x y)
    (next : gridLive h (x+1) y) : gridAt f x y ≠ gridAt f (x+1) y :=
  ((good x (by omega) y yh).2 alive).1 xh next

lemma grid_edge_vertical {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x≤4) (yh : y<h+2) (alive : gridLive h x y)
    (next : gridLive h x (y+1)) : gridAt f x y ≠ gridAt f x (y+1) :=
  ((good x xh y (le_of_lt yh)).2 alive).2 yh next

lemma left_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (leftTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact grid_edge_horizontal legal (x:=0) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=0) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=1) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.1 (marks 1 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.2 (marks 1 (by decide) (by decide)).2.2.2

lemma right_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (rightTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact (grid_edge_horizontal legal (x:=3) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))).symm
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=4) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=3) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.1 (marks 3 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.2 (marks 3 (by decide) (by decide)).2.2.2

def midGood (m : Color × Color) : Prop := m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2

instance (m : Color × Color) : Decidable (midGood m) :=
  inferInstanceAs (Decidable (m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2))

abbrev MidPair := {m : Color × Color // midGood m}

lemma midPair_card : Fintype.card MidPair = 3 := by decide +kernel

lemma mid_low {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 0,gridAt f 2 1) := by
  have low := (marks 1 (by decide) (by decide)).1
  have high := (marks 1 (by decide) (by decide)).2.2.1
  have live0 : gridLive h 2 0 := fun a => by omega
  have live1 : gridLive h 2 1 := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=0) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=1) (by decide) (by omega)
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  exact ⟨e0.symm,e1.symm,grid_edge_vertical legal (x:=2) (y:=0)
    (by decide) (by omega) live0 live1⟩

lemma mid_high {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 (1+h),gridAt f 2 (h+2)) := by
  have low := (marks 1 (by decide) (by decide)).2.2.2
  have high := (marks 1 (by decide) (by decide)).2.1
  have live0 : gridLive h 2 (1+h) := fun a => by omega
  have live1 : gridLive h 2 (h+2) := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=1+h) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=h+2) (by decide) le_rfl
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  have next : gridLive h 2 (1+h+1) := by
    rwa [show 1+h+1=h+2 by omega]
  have e2 := grid_edge_vertical legal (x:=2) (y:=1+h) (by decide) (by omega) live0 next
  rw [show 1+h+1=h+2 by omega] at e2
  exact ⟨e0.symm,e1.symm,e2⟩

namespace Grid
open Finset
abbrev Color := Fin 3
abbrev Rung := Color × Color

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

structure Ends where
  leftBottom : Rung
  leftTop : Rung
  rightBottom : Rung
  rightTop : Rung

def bottom (H : ℕ → ℕ) (i : ℕ) : ℕ := 1 + ∑ j ∈ range i, (H j+1)
def top (H : ℕ → ℕ) (i : ℕ) : ℕ := bottom H i+H i

def X (i : Fin 4) : ℕ := if i.val < 2 then i.val else i.val+1

def Y (n : ℕ) (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 2*n+1 then bottom H n else
    bottom H ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)

def live (n : ℕ) (H : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i < n, ¬ (x = 2 ∧ bottom H i < y ∧ y < top H i)

def band (H : ℕ → ℕ) (i y : ℕ) : Prop :=
  bottom H i ≤ y ∧ y ≤ top H i

lemma bottom_zero (H : ℕ → ℕ) : bottom H 0 = 1 := by simp [bottom]
lemma bottom_succ (H : ℕ → ℕ) (i : ℕ) : bottom H (i+1) = top H i+1 := by
  simp only [bottom,top,sum_range_succ]
  omega

lemma bottom_pos (H : ℕ → ℕ) (i : ℕ) : 0 < bottom H i := by unfold bottom; omega

lemma bottom_mono (H : ℕ → ℕ) : Monotone (bottom H) :=
  monotone_nat_of_le_succ (fun i => by rw [bottom_succ]; unfold top; omega)

lemma band_short {H : ℕ → ℕ} {n i y : ℕ} (hi : i < n) (inBand : band H i y) :
    0 < y ∧ y < bottom H n := by
  have ceil := bottom_mono H (show i+1 ≤ n by omega)
  rw [bottom_succ] at ceil
  have pos := bottom_pos H i
  exact ⟨by have := inBand.1; omega, by have := inBand.2; omega⟩

lemma band_unique_of_order {H : ℕ → ℕ} {i j y : ℕ} (lt : i < j)
    (a : band H i y) (b : band H j y) : False := by
  have m := bottom_mono H (show i+1 ≤ j by omega)
  rw [bottom_succ] at m
  obtain ⟨_,a⟩ := a
  obtain ⟨b,_⟩ := b
  omega

lemma band_unique {H : ℕ → ℕ} {i j y : ℕ} (a : band H i y) (b : band H j y) : i = j := by
  rcases lt_trichotomy i j with lt | same | gt
  · exact (band_unique_of_order lt a b).elim
  · exact same
  · exact (band_unique_of_order gt b a).elim

lemma band_exists (H : ℕ → ℕ) {n y : ℕ} (lo : 0 < y) (hi : y < bottom H n) :
    ∃ i < n, band H i y := by
  induction n with
  | zero => rw [bottom_zero] at hi; omega
  | succ n ih =>
    by_cases lower : y < bottom H n
    · obtain ⟨i,hi,band⟩ := ih lower
      exact ⟨i,by omega,band⟩
    · rw [bottom_succ] at hi
      exact ⟨n,by omega,by unfold band; omega⟩

lemma bottom_band (H : ℕ → ℕ) (i : ℕ) : band H i (bottom H i) := by
  unfold band top; omega

lemma top_band (H : ℕ → ℕ) (i : ℕ) : band H i (top H i) := by
  unfold band top; omega

lemma Y_odd (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i+1) = bottom H i := by
  unfold Y
  rw [if_neg (by omega)]
  split_ifs with last even
  · congr 1; omega
  · omega
  · rw [show (2*i+1-1)/2 = i by omega,Nat.add_zero]

lemma Y_even (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i+1 ≤ n) :
    Y n H (2*i+2) = top H i := by
  unfold Y top
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (2*i+2-1)/2 = i by omega]

lemma Y_zero (n : ℕ) (H : ℕ → ℕ) : Y n H 0 = 0 := by simp [Y]

lemma marked_in_grid (n : ℕ) (H : ℕ → ℕ) {j : ℕ} (hj : j ≤ 2*n+1) :
    Y n H j ≤ bottom H n ∧ ∀ x, live n H x (Y n H j) := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [Y_zero]; refine ⟨by omega,?_⟩
    intro x k hk bad
    have positive := bottom_pos H k
    have below := bad.2.1
    omega
  · rw [Y_odd n H hi]
    refine ⟨bottom_mono H hi,?_⟩
    intro x k hk bad
    have eq := band_unique (bottom_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.1
  · rw [Y_even n H (by omega)]
    have reach := band_short hi (top_band H i)
    refine ⟨by omega,?_⟩
    intro x k hk bad
    have eq := band_unique (top_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.2

lemma strip_adjacent (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i) + 1 = Y n H (2*i+1) := by
  rw [Y_odd n H hi]
  cases i with
  | zero => simp [Y_zero,bottom_zero]
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega,Y_even n H hi,bottom_succ]

lemma live_in_band_iff {n : ℕ} {H : ℕ → ℕ} {i x y : ℕ} (hi : i < n)
    (inBand : band H i y) :
    live n H x y ↔ x ≠ 2 ∨ y = bottom H i ∨ y = top H i := by
  constructor
  · intro alive
    have never := alive i hi
    obtain ⟨low,high⟩ := inBand
    by_cases notTwo : x ≠ 2
    · exact Or.inl notTwo
    · right
      push_neg at notTwo
      by_contra! neither
      exact never ⟨notTwo,by omega,by omega⟩
  · intro added k hk bad
    have eq := band_unique inBand ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    rcases added with notTwo | rfl | rfl
    · exact notTwo bad.1
    · exact (lt_irrefl _) bad.2.1
    · exact (lt_irrefl _) bad.2.2

abbrev Marked := Fin 4 → ℕ → Color
abbrev Coloring := ℕ → ℕ → Color

def leftMark (C : Marked) (j : ℕ) : Rung := (C 0 j,C 1 j)
def rightMark (C : Marked) (j : ℕ) : Rung := (C 3 j,C 2 j)

def holeEnds (C : Marked) (i : ℕ) : Ends :=
  ⟨leftMark C (2*i+1), leftMark C (2*i+2), rightMark C (2*i+1), rightMark C (2*i+2)⟩

def markRow (C : Marked) (mid : ℕ → Color) (x j : ℕ) : Color :=
  match x with
  | 0 => C 0 j
  | 1 => C 1 j
  | 2 => mid j
  | 3 => C 2 j
  | _ => C 3 j

structure RowsGood (n : ℕ) (C : Marked) (mid : ℕ → Color) : Prop where
  rows : ∀ j ≤ 2*n+1, ∀ x < 4, markRow C mid x j ≠ markRow C mid (x+1) j
  joins : ∀ i ≤ n, ∀ x ≤ 4, markRow C mid x (2*i) ≠ markRow C mid x (2*i+1)

def stackProper (n : ℕ) (H : ℕ → ℕ) (f : Coloring) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ bottom H n, live n H x y →
    (x < 4 → live n H (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < bottom H n → live n H x (y+1) → f x y ≠ f x (y+1))

structure Pieces (n : ℕ) (H : ℕ → ℕ) (C : Marked) where
  left : ℕ → ℕ → Rung
  right : ℕ → ℕ → Rung
  leftProper : ∀ i < n, pathProper (H i) (left i)
  rightProper : ∀ i < n, pathProper (H i) (right i)
  leftBottom : ∀ i < n, left i 0 = (holeEnds C i).leftBottom
  leftTop : ∀ i < n, left i (H i) = (holeEnds C i).leftTop
  rightBottom : ∀ i < n, right i 0 = (holeEnds C i).rightBottom
  rightTop : ∀ i < n, right i (H i) = (holeEnds C i).rightTop

noncomputable def holeAt (n : ℕ) (H : ℕ → ℕ) (y : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if found : ∃ i < n, band H i y then Classical.choose found else 0

lemma holeAt_eq {n : ℕ} {H : ℕ → ℕ} {i y : ℕ} (hi : i < n) (hb : band H i y) :
    holeAt n H y = i := by
  classical
  have found : ∃ j < n, band H j y := ⟨i,hi,hb⟩
  unfold holeAt
  simp only [dif_pos found]
  exact band_unique (Classical.choose_spec found).2 hb

def paintRow (l r : Rung) (mid : Color) (x : ℕ) : Color :=
  match x with
  | 0 => l.1
  | 1 => l.2
  | 2 => mid
  | 3 => r.2
  | _ => r.1

def piecesMid (H : ℕ → ℕ) (mid : ℕ → Color) (i j : ℕ) : Color :=
  if j=0 then mid (2*i+1) else if j=H i then mid (2*i+2) else 0

noncomputable def filled {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) (x y : ℕ) : Color :=
  if y=0 then markRow C mid x 0
  else if y=bottom H n then markRow C mid x (2*n+1)
  else
    let i := holeAt n H y
    let j := y-bottom H i
    paintRow (P.left i j) (P.right i j) (piecesMid H mid i j) x

lemma filled_band {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i y : ℕ} (hi : i < n) (hb : band H i y) (x : ℕ) :
    filled P mid x y = paintRow (P.left i (y-bottom H i)) (P.right i (y-bottom H i))
      (piecesMid H mid i (y-bottom H i)) x := by
  have inside := band_short hi hb
  unfold filled
  rw [if_neg (by omega), if_neg (by omega), holeAt_eq hi hb]

lemma paint_marks (C : Marked) (mid : ℕ → Color) (j x : ℕ) :
    paintRow (leftMark C j) (rightMark C j) (mid j) x = markRow C mid x j := by
  rcases x with _ | _ | _ | _ | x <;> rfl

lemma filled_bottom {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (x : ℕ) :
    filled P mid x (bottom H i) = markRow C mid x (2*i+1) := by
  rw [filled_band P mid hi (bottom_band H i), Nat.sub_self, P.leftBottom i hi, P.rightBottom i hi]
  simp only [piecesMid,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_top {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (height : 0 < H i) (x : ℕ) :
    filled P mid x (top H i) = markRow C mid x (2*i+2) := by
  rw [filled_band P mid hi (top_band H i),show top H i-bottom H i = H i by unfold top; omega,
    P.leftTop i hi,P.rightTop i hi]
  simp only [piecesMid,show H i ≠ 0 by omega,ite_false,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_marks {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C) (mid : ℕ → Color)
    (height : ∀ i < n, 2 ≤ H i) {j : ℕ} (hj : j ≤ 2*n+1) (x : ℕ) :
    filled P mid x (Y n H j) = markRow C mid x j := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp [Y_zero,filled]
  · rw [Y_odd n H hi]
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact filled_bottom P mid lt x
    · simp [filled,(bottom_pos H i).ne']
  · rw [Y_even n H (by omega)]
    have wide := height i hi
    exact filled_top P mid hi (by omega) x

lemma local_marks_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {j x : ℕ} (hj : j ≤ 2*n+1) (hx : x < 4) :
    filled P mid x (Y n H j) ≠ filled P mid (x+1) (Y n H j) := by
  rw [filled_marks P mid size hj x, filled_marks P mid size hj (x+1)]
  exact rows.rows j hj x hx

lemma strip_proper_step {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {i x : ℕ} (hi : i ≤ n) (hx : x ≤ 4) :
    filled P mid x (Y n H (2*i)) ≠ filled P mid x (Y n H (2*i)+1) := by
  rw [strip_adjacent n H hi, filled_marks P mid size (by omega), filled_marks P mid size (by omega)]
  exact rows.joins i hi x hx

lemma filled_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i) :
    stackProper n H (filled P mid) := by
  intro x hx y hy alive
  constructor
  · intro hx' neighbor
    by_cases y0 : y = 0
    · rw [y0,←Y_zero n H]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yc : y = bottom H n
    · rw [yc,←Y_odd n H (i:=n) le_rfl]
      exact local_marks_proper rows size (by omega) hx'
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) (show y < bottom H n by omega)
    by_cases yb : y = bottom H i
    · rw [yb,←Y_odd n H (show i ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yt : y = top H i
    · rw [yt,←Y_even n H (show i+1 ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    have noCenter : x ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp alive with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have nextNoCenter : x+1 ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp neighbor with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have depth : y-bottom H i ≤ H i := by have high := inBand.2; unfold top at high; omega
    rw [filled_band P mid hi inBand, filled_band P mid hi inBand]
    have sides : x=0 ∨ x=3 := by omega
    rcases sides with rfl | rfl
    · exact (P.leftProper i hi).1 _ depth
    · exact ((P.rightProper i hi).1 _ depth).symm
  · intro hy' neighbor
    by_cases y0 : y=0
    · rw [y0,←Y_zero n H]
      exact strip_proper_step rows size (i:=0) (by omega) hx
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) hy'
    by_cases yt : y = top H i
    · have even := Y_even n H (show i+1 ≤ n by omega)
      have geom : y = Y n H (2*(i+1)) := by
        rw [show 2*(i+1)=2*i+2 by omega,even,yt]
      rw [geom]
      exact strip_proper_step rows size (i:=i+1) (by omega) hx
    have head := inBand.1
    have tail := inBand.2
    have nextInBand : band H i (y+1) := ⟨by omega,by omega⟩
    have depth : y-bottom H i < H i := by unfold top at tail yt; omega
    have noCenter : x ≠ 2 := by
      intro equal
      have cur : y=bottom H i ∨ y=top H i :=
        ((live_in_band_iff hi inBand).mp alive).resolve_left (fun nope => nope equal)
      have succ : y+1=bottom H i ∨ y+1=top H i :=
        ((live_in_band_iff hi nextInBand).mp neighbor).resolve_left (fun nope => nope equal)
      have width := size i hi
      unfold top at cur succ
      omega
    rw [filled_band P mid hi inBand, filled_band P mid hi nextInBand,
      show y+1-bottom H i = y-bottom H i+1 by omega]
    have L := (P.leftProper i hi).2 _ depth
    have R := (P.rightProper i hi).2 _ depth
    interval_cases x
    · exact L.1
    · exact L.2
    · exact (noCenter rfl).elim
    · exact R.2
    · exact R.1

lemma read_piece {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j ≤ H i) :
    (filled P mid 0 (bottom H i+j), filled P mid 1 (bottom H i+j)) = P.left i j ∧
    (filled P mid 4 (bottom H i+j), filled P mid 3 (bottom H i+j)) = P.right i j := by
  have inside : band H i (bottom H i+j) := by unfold band top; omega
  simp [filled_band P mid hi inside,paintRow]

end Grid
def constantHeight (h : ℕ) : ℕ → ℕ := fun _ => h

def prescribed : Grid.Marked :=
  fun i j => if j%2=0 then topMark (Grid.X i) else bottomMark (Grid.X i)

def centers (before after : MidPair) : ℕ → Color
  | 0 => before.val.1
  | 1 => before.val.2
  | 2 => after.val.1
  | _ => after.val.2

lemma prescribed_rows_good (before after : MidPair) :
    Grid.RowsGood 1 prescribed (centers before after) := by
  obtain ⟨lowAway,firstAway,lowPair⟩ := before.property
  obtain ⟨highAway,lastAway,highPair⟩ := after.property
  constructor
  · intro j hj x hx
    interval_cases j <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowAway | exact lowAway.symm | exact firstAway | exact firstAway.symm |
        exact highAway | exact highAway.symm | exact lastAway | exact lastAway.symm
  · intro i hi x hx
    interval_cases i <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowPair | exact highPair

lemma ofNat_fin_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma pathOfNat {h : ℕ} {l : rungPath h} (good : fixedEnds h l) :
    Grid.pathProper h (fun j => l (Fin.ofNat (h+1) j)) := by
  constructor
  · intro j hj
    exact good.good _
  · intro j hj
    let i : Fin h := ⟨j,hj⟩
    have a : Fin.ofNat (h+1) j = i.castSucc := ofNat_fin_val i.castSucc
    have b : Fin.ofNat (h+1) (j+1) = i.succ := ofNat_fin_val i.succ
    change Grid.consecutive (l (Fin.ofNat (h+1) j)) (l (Fin.ofNat (h+1) (j+1)))
    rw [a,b]
    exact good.steps i

def piecesOf {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r) :
    Grid.Pieces 1 (constantHeight h) prescribed where
  left := fun _ j => l (Fin.ofNat (h+1) j)
  right := fun _ j => r (Fin.ofNat (h+1) j)
  leftProper := fun _ _ => pathOfNat vL
  rightProper := fun _ _ => pathOfNat vR
  leftBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vL.beginAt
  leftTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change l (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vL.endAt
  rightBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vR.beginAt
  rightTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change r (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vR.endAt

noncomputable def writeGrid {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) : ColorGrid h :=
  fun x y => Grid.filled (piecesOf l r vL vR) (centers before after) x.val y.val

lemma at_write {h : ℕ} {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r} {before after : MidPair}
    {x y : ℕ} (xh : x≤4) (yh : y≤h+2) :
    gridAt (writeGrid l r vL vR before after) x y =
      Grid.filled (piecesOf l r vL vR) (centers before after) x y := by
  unfold gridAt writeGrid
  have xl : x<5 := by omega
  have yl : y<h+3 := by omega
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl]

lemma one_bottom {h : ℕ} : Grid.bottom (constantHeight h) 0 = 1 := Grid.bottom_zero _
lemma one_top {h : ℕ} : Grid.top (constantHeight h) 0 = 1+h := by simp [Grid.top,one_bottom,constantHeight]
lemma one_ceiling {h : ℕ} : Grid.bottom (constantHeight h) 1 = h+2 := by
  rw [show (1:ℕ)=0+1 by decide,Grid.bottom_succ,one_top]
  omega

lemma one_live {h x y : ℕ} : Grid.live 1 (constantHeight h) x y ↔ gridLive h x y := by
  constructor
  · intro good
    simpa only [one_bottom,one_top,gridLive] using good 0 (by decide)
  · intro good i hi
    have eq : i=0 := by omega
    subst i
    simpa only [one_bottom,one_top,gridLive] using good

lemma write_rules {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridRule (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have proper : Grid.stackProper 1 (constantHeight h) (Grid.filled P mid) :=
    Grid.filled_proper (prescribed_rows_good before after) (fun _ _ => height)
  intro x hx y hy
  constructor
  · intro missing
    have excluded : x=2 ∧ 1<y ∧ y<1+h := by simpa only [gridLive,not_not] using missing
    obtain ⟨rfl,low,high⟩ := excluded
    have band : Grid.band (constantHeight h) 0 y := by
      unfold Grid.band
      rw [one_bottom,one_top]
      omega
    rw [at_write (by decide) hy,Grid.filled_band _ _ (i:=0) (by decide) band,one_bottom]
    have not0 : y-1≠0 := by omega
    have notH : y-1≠h := by omega
    simp [Grid.paintRow,Grid.piecesMid,not0,notH,constantHeight]
  · intro alive
    have point := proper x hx y (by rw [one_ceiling]; exact hy) (one_live.mpr alive)
    constructor
    · intro side next
      rw [at_write hx hy,at_write (by omega) hy]
      exact point.1 side (one_live.mpr next)
    · intro below next
      rw [at_write hx hy,at_write hx (by omega)]
      exact point.2 (by rw [one_ceiling]; exact below) (one_live.mpr next)

lemma write_marks {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridMarks (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have rule (j x : ℕ) (hj : j≤3) (hx : x≤4) :
      gridAt (writeGrid l r vL vR before after) x (Grid.Y 1 (constantHeight h) j) =
        Grid.markRow prescribed mid x j := by
    have inside := (Grid.marked_in_grid 1 (constantHeight h) (j:=j) (by omega)).1
    rw [one_ceiling] at inside
    rw [at_write hx inside]
    exact Grid.filled_marks P mid (fun _ _ => height) (by omega) x
  have z0 := Grid.Y_zero 1 (constantHeight h)
  have z1 : Grid.Y 1 (constantHeight h) 1 = 1 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=0) (by decide),one_bottom]
  have z2 : Grid.Y 1 (constantHeight h) 2 = 1+h := by
    rw [Grid.Y_even 1 (constantHeight h) (i:=0) (by decide),one_top]
  have z3 : Grid.Y 1 (constantHeight h) 3 = h+2 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=1) (by decide),one_ceiling]
  intro x hx different
  have r0 := rule 0 x (by decide) hx
  have r1 := rule 1 x (by decide) hx
  have r2 := rule 2 x (by decide) hx
  have r3 := rule 3 x (by decide) hx
  rw [z0] at r0
  rw [z1] at r1
  rw [z2] at r2
  rw [z3] at r3
  interval_cases x <;> first
    | exact ⟨r0,r3,r1,r2⟩
    | exact (different rfl).elim

abbrev GoodGrid (h : ℕ) := {f : ColorGrid h // gridRule f ∧ gridMarks f}
abbrev EndTrack (h : ℕ) := {l : rungPath h // fixedEnds h l}
abbrev GridPayload (h : ℕ) := (EndTrack h × EndTrack h) × (MidPair × MidPair)

def readGrid {h : ℕ} (f : GoodGrid h) : GridPayload h :=
  (⟨⟨leftTrack f.val,left_fixed f.property.1 f.property.2⟩,
    ⟨rightTrack f.val,right_fixed f.property.1 f.property.2⟩⟩,
    ⟨⟨(gridAt f.val 2 0,gridAt f.val 2 1),mid_low f.property.1 f.property.2⟩,
    ⟨(gridAt f.val 2 (1+h),gridAt f.val 2 (h+2)),mid_high f.property.1 f.property.2⟩⟩)

noncomputable def writePayload {h : ℕ} (height : 2≤h) (data : GridPayload h) : GoodGrid h :=
  ⟨writeGrid data.1.1.val data.1.2.val data.1.1.property data.1.2.property data.2.1 data.2.2,
    write_rules height _ _,write_marks height _ _⟩

lemma written_tracks {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) :
    leftTrack (writeGrid l r vL vR before after) = l ∧
    rightTrack (writeGrid l r vL vR before after) = r := by
  have cells (j : Fin (h+1)) :=
    Grid.read_piece (piecesOf l r vL vR) (centers before after) (i:=0) (by decide)
      (j:=j.val) (by have := j.isLt; change j.val ≤ h; omega)
  rw [one_bottom] at cells
  have went (j : Fin (h+1)) (x : ℕ) (hx : x≤4) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=x) (y:=1+j.val) hx (by have := j.isLt; omega)
  constructor
  · funext j
    unfold leftTrack
    rw [went j 0 (by decide),went j 1 (by decide)]
    exact (cells j).1.trans (by change l (Fin.ofNat (h+1) j.val) = l j; rw [ofNat_fin_val])
  · funext j
    unfold rightTrack
    rw [went j 4 (by decide),went j 3 (by decide)]
    exact (cells j).2.trans (by change r (Fin.ofNat (h+1) j.val) = r j; rw [ofNat_fin_val])

lemma written_mids {h : ℕ} (height : 2≤h) (l r : rungPath h) (vL : fixedEnds h l)
    (vR : fixedEnds h r) (before after : MidPair) :
    let f := writeGrid l r vL vR before after
    (gridAt f 2 0,gridAt f 2 1) = before.val ∧
      (gridAt f 2 (1+h),gridAt f 2 (h+2)) = after.val := by
  dsimp
  have written (y : ℕ) (bound : y≤h+2) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=2) (y:=y) (by decide) bound
  rw [written 0 (by omega),written 1 (by omega),written (1+h) (by omega),written (h+2) le_rfl]
  have lo := Grid.filled_bottom (piecesOf l r vL vR) (centers before after) (i:=0) (by decide) 2
  have hi := Grid.filled_top (piecesOf l r vL vR) (centers before after) (i:=0)
    (by decide) (by change 0<h; omega) 2
  rw [one_bottom] at lo
  rw [one_top] at hi
  rw [lo,hi]
  simp [Grid.filled,Grid.markRow,one_ceiling,centers]

lemma read_written {h : ℕ} (height : 2≤h) (data : GridPayload h) :
    readGrid (writePayload height data) = data := by
  obtain ⟨⟨l,r⟩,before,after⟩ := data
  have ladders := written_tracks l.val r.val l.property r.property before after
  have middle := written_mids height l.val r.val l.property r.property before after
  exact Prod.ext (Prod.ext (Subtype.ext ladders.1) (Subtype.ext ladders.2))
    (Prod.ext (Subtype.ext middle.1) (Subtype.ext middle.2))

lemma write_read {h : ℕ} (height : 2≤h) (g : GoodGrid h) :
    writePayload height (readGrid g) = g := by
  apply Subtype.ext
  funext col row
  let f := g.val
  let x := col.val
  let y := row.val
  have xh : x≤4 := by dsimp [x]; have := col.isLt; omega
  have yh : y≤h+2 := by dsimp [y]; have := row.isLt; omega
  have value : gridAt f x y = f col row := by
    unfold gridAt
    rw [ofNat_fin_val col, ofNat_fin_val row]
  let data := readGrid g
  let P := piecesOf data.1.1.val data.1.2.val data.1.1.property data.1.2.property
  let mid := centers data.2.1 data.2.2
  change Grid.filled P mid x y = f col row
  rw [←value]
  by_cases zero : y=0
  · rw [zero]
    simp only [Grid.filled,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).1.symm
    · exact (m 1 (by decide) (by decide)).1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).1.symm
    · exact (m 4 (by decide) (by decide)).1.symm
  by_cases last : y=h+2
  · rw [last]
    simp only [Grid.filled,one_ceiling,show h+2 ≠ 0 by omega,ite_false,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).2.1.symm
    · exact (m 1 (by decide) (by decide)).2.1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).2.1.symm
    · exact (m 4 (by decide) (by decide)).2.1.symm
  have band : Grid.band (constantHeight h) 0 y := by unfold Grid.band; rw [one_bottom,one_top]; omega
  rw [Grid.filled_band P mid (i:=0) (by decide) band x,one_bottom]
  have depth : y-1<h+1 := by omega
  have lifted : (Fin.ofNat (h+1) (y-1)).val = y-1 := Nat.mod_eq_of_lt depth
  have place : 1+(y-1)=y := by omega
  have L : P.left 0 (y-1) = (gridAt f 0 y,gridAt f 1 y) := by
    change leftTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [leftTrack,lifted,place]
  have R : P.right 0 (y-1) = (gridAt f 4 y,gridAt f 3 y) := by
    change rightTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [rightTrack,lifted,place]
  rw [L,R]
  interval_cases x
  · rfl
  · rfl
  · by_cases lower : y=1
    · rw [lower]
      rfl
    · by_cases upper : y=1+h
      · rw [upper]
        have offset : 1+h-1=h := by omega
        rcases h with _ | h
        · omega
        · simp [Grid.paintRow,Grid.piecesMid,constantHeight,offset]
          rfl
      · have absent : ¬gridLive h 2 y := by
          intro yes
          exact yes ⟨rfl,by omega,by omega⟩
        have no0 : y-1≠0 := by omega
        have noH : y-1≠h := by omega
        have noEnd : y - 1 ≠ constantHeight h 0 := noH
        simp only [Grid.paintRow,Grid.piecesMid,if_neg no0,if_neg noEnd]
        exact ((g.property.1 2 (by decide) y yh).1 absent).symm
  · rfl
  · rfl

noncomputable def gridPiecesEquiv (h : ℕ) (height : 2≤h) : GoodGrid h ≃ GridPayload h where
  toFun := readGrid
  invFun := writePayload height
  left_inv := write_read height
  right_inv := read_written height

lemma step_opposite (a b : Color) (different : a≠b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma winding_cross_zero {h : ℕ} (f : GoodGrid h) {y : ℕ} (bound : y≤h+2)
    (alive : gridLive h 2 y) (sides : gridAt f.val 3 y = gridAt f.val 1 y) :
    ∑ x ∈ range 2, step (gridAt f.val (1+x) y) (gridAt f.val (2+x) y) = 0 := by
  have edge := grid_edge_horizontal f.property.1 (x:=1) (y:=y)
    (by decide) bound (grid_live_side (by decide)) alive
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  change step (gridAt f.val 1 y) (gridAt f.val 2 y) +
    step (gridAt f.val 2 y) (gridAt f.val 3 y) = 0
  rw [sides]
  exact step_opposite _ _ edge

lemma track_inner_score {h : ℕ} (l : rungPath h) (valid : fixedEnds h l) :
    (∑ j : Fin h, step (l j.castSucc).2 (l j.succ).2) = readScore (decodeTrack l valid) + 1 := by
  have compare := follow_score (extendWord (decodeTrack l valid)) markedLow_proper h
  rw [readScore_eq,low_potential] at compare
  have lastRung : follow (extendWord (decodeTrack l valid)) markedLow h = markedHigh :=
    (congrFun (track_decode l valid) (Fin.last h)).trans valid.endAt
  rw [lastRung,high_potential,show (0:ℤ)-(-1)=1 by decide] at compare
  rw [←compare]
  unfold innerSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have fits := track_decode l valid
  rw [←congrFun fits j.castSucc,←congrFun fits j.succ]
  rfl

lemma winding_by_words {n : ℕ} (f : GoodGrid (3*n)) :
    gridRise f.val = score (3*n) (decodeTrack (readGrid f).1.2.val (readGrid f).1.2.property) -
      score (3*n) (decodeTrack (readGrid f).1.1.val (readGrid f).1.1.property) := by
  have marks (x : ℕ) (bound : x≤4) (side : x≠2) := f.property.2 x bound side
  have lower : gridAt f.val 3 1 = gridAt f.val 1 1 :=
    (marks 3 (by decide) (by decide)).2.2.1.trans (marks 1 (by decide) (by decide)).2.2.1.symm
  have upper : gridAt f.val 3 (1+3*n) = gridAt f.val 1 (1+3*n) :=
    (marks 3 (by decide) (by decide)).2.2.2.trans (marks 1 (by decide) (by decide)).2.2.2.symm
  have lo := winding_cross_zero f (y:=1) (by omega) (fun dead => (Nat.lt_irrefl 1) dead.2.1) lower
  have hi := winding_cross_zero f (y:=1+3*n) (by omega)
    (fun dead => (Nat.lt_irrefl (1+3*n)) dead.2.2) upper
  unfold gridRise
  rw [sum_sub_distrib,lo,hi,sub_self,zero_add,sum_sub_distrib]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (3*n), step ((rightTrack f.val) j.castSucc).2 ((rightTrack f.val) j.succ).2) -
    (∑ j : Fin (3*n), step ((leftTrack f.val) j.castSucc).2 ((leftTrack f.val) j.succ).2) = _
  have R := track_inner_score (rightTrack f.val) (right_fixed f.property.1 f.property.2)
  have L := track_inner_score (leftTrack f.val) (left_fixed f.property.1 f.property.2)
  rw [R,L]
  change _ = readScore (decodeTrack (rightTrack f.val) _) - readScore (decodeTrack (leftTrack f.val) _)
  omega

abbrev SideWord (n : ℕ) := {w : Fin (3*n) → Fin 3 // acceptedWord n w}
abbrev TwoWords (n : ℕ) := SideWord n × SideWord n

noncomputable def gridWordEquiv (n : ℕ) (positive : 0<n) :
    GoodGrid (3*n) ≃ TwoWords n × (MidPair × MidPair) :=
  (gridPiecesEquiv (3*n) (by omega)).trans
    (Equiv.prodCongr (Equiv.prodCongr (ladderWordsEquiv n).symm (ladderWordsEquiv n).symm) (Equiv.refl _))

def wordCharge (n : ℕ) (w : SideWord n) : ZMod (2*n) := sideIndex n w.val

lemma grid_winding_mod (n : ℕ) (positive : 0<n) (f : GoodGrid (3*n)) (a : ℤ) :
    gridRise f.val % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ)) ↔
      let w := (gridWordEquiv n positive f).1
      wordCharge n w.2 - wordCharge n w.1 = (a:ZMod (2*n)) := by
  let left := (gridWordEquiv n positive f).1.1
  let right := (gridWordEquiv n positive f).1.2
  have gridFormula := winding_by_words f
  change gridRise f.val = score (3*n) right.val - score (3*n) left.val at gridFormula
  have exactScore (w : SideWord n) : 6 * sideIndex n w.val = score (3*n) w.val - boundaryResidue n := by
    have valid := w.property
    unfold sideIndex acceptedWord at *
    omega
  have rise : gridRise f.val = 6*(sideIndex n right.val - sideIndex n left.val) := by
    rw [gridFormula,mul_sub,exactScore,exactScore]
    omega
  change _ ↔ (sideIndex n right.val : ZMod (2*n))-(sideIndex n left.val : ZMod (2*n)) = (a:ZMod (2*n))
  rw [rise,←Int.cast_sub,ZMod.intCast_eq_intCast_iff]
  change 6 * _ ≡ 6 * a [ZMOD 6 * ((2*n:ℕ):ℤ)] ↔ _ ≡ a [ZMOD ((2*n:ℕ):ℤ)]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,←mul_sub,mul_dvd_mul_iff_left (by decide : (6:ℤ)≠0)]

abbrev ChargedWord (n : ℕ) (c : ZMod (2*n)) :=
  {w : SideWord n // wordCharge n w = c}

abbrev WordDifference (n : ℕ) (c : ZMod (2*n)) :=
  {w : TwoWords n // wordCharge n w.2 - wordCharge n w.1 = c}

lemma winding_normalize_ite {A : Type} (q : Prop) (dec : Decidable q) (x y : A) :
    @ite A q dec x y = @ite A q (Classical.propDecidable q) x y :=
  congrArg (fun d => @ite A q d x y) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Descartes

open Polynomial

theorem sv_bound : ∀ (k : ℕ) (P : Polynomial ℝ), P ≠ 0 → P.support.card = k + 1 →
    P.signVariations + 1 ≤ P.support.card := by
  intro k
  induction k with
  | zero =>
    intro P hP hk
    have h0 : P.eraseLead = 0 := by
      have hc : P.eraseLead.support.card = 0 := by rw [card_support_eraseLead, hk]
      rwa [Finset.card_eq_zero, support_eq_empty] at hc
    have hm := eraseLead_add_monomial_natDegree_leadingCoeff P
    rw [h0, zero_add] at hm
    rw [← hm, signVariations_monomial, hm, hk]
  | succ k ih =>
    intro P hP hk
    have hE : P.eraseLead.support.card = k + 1 := by
      rw [card_support_eraseLead, hk]; rfl
    have hE0 : P.eraseLead ≠ 0 := by
      intro h; rw [h] at hE; simp at hE
    have h1 := signVariations_le_eraseLead_succ P
    have h2 := ih P.eraseLead hE0 hE
    omega

end PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Descartes

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Descartes in
theorem positive_roots : ∀ (p : Polynomial ℝ), p ≠ 0 →
  (p.roots.toFinset.filter (fun x => 0 < x)).card + 1 ≤ p.support.card := by
  intro p hp
  have hc : 0 < p.support.card := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)
  have hs := sv_bound (p.support.card - 1) p hp (by omega)
  have hr := Polynomial.roots_countP_pos_le_signVariations p
  have ht : (p.roots.toFinset.filter (fun x => 0 < x)).card ≤ p.roots.countP (fun x => 0 < x) := by
    rw [← Multiset.toFinset_filter, Multiset.countP_eq_card_filter]
    exact Multiset.toFinset_card_le _
  omega

end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open Polynomial Matrix
open scoped BigOperators
theorem expZeros {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (base wt : I → ℝ) (hp : ∀ i, 0 < base i) (hinj : Function.Injective base)
    (hn : ∀ i, wt i ≠ 0) (Z : Finset ℕ)
    (hz : ∀ s ∈ Z, ∑ i, wt i * base i ^ s = 0) : Z.card < Fintype.card I := by
  classical
  by_contra! bad
  obtain ⟨U,hUZ,hU⟩ := Finset.exists_subset_card_eq bad
  let iso : I ≃ U := Fintype.equivOfCardEq (by simpa using hU.symm)
  let expn : I → ℕ := fun i => (iso i).val
  have he : Function.Injective expn := Subtype.val_injective.comp iso.injective
  let M : Matrix I I ℝ := fun i j => base j ^ expn i
  have out : M *ᵥ wt = 0 := by
    ext i
    simpa [Matrix.mulVec,dotProduct,M,mul_comm] using hz (expn i) (hUZ (iso i).property)
  have nw : wt ≠ 0 := fun eq => hn (Classical.arbitrary I) (congrFun eq _)
  obtain ⟨v,hv,hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨wt,nw,out⟩)
  let P : Polynomial ℝ := ∑ i, Polynomial.monomial (expn i) (v i)
  have coeffP (k : ℕ) : P.coeff k = ∑ i, if expn i = k then v i else 0 := by
    simp [P,Finsupp.single_apply,Polynomial.coeff_monomial]
  have coeffAt (i : I) : P.coeff (expn i) = v i := by
    rw [coeffP]
    simpa [he.eq_iff]
  have hP : P ≠ 0 := by
    intro eq
    apply hv
    funext i
    simpa [eq] using (coeffAt i).symm
  have deg : P.support.card ≤ Fintype.card I := by
    have sub : P.support ⊆ Finset.univ.image expn := by
      intro k hk
      by_contra! miss
      have hm : ∀ i, expn i ≠ k := by simpa using miss
      exact (Polynomial.mem_support_iff.mp hk) (by simp [coeffP,hm])
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have many : Fintype.card I ≤ (P.roots.toFinset.filter (fun x => 0 < x)).card := by
    have sub : Finset.univ.image base ⊆ P.roots.toFinset.filter (fun x => 0 < x) := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_filter.mpr
      refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ?_),hp j⟩
      have h := congrFun hvM j
      simpa [Polynomial.IsRoot,P,Polynomial.eval_finsetSum,Matrix.vecMul,dotProduct,M] using h
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card sub
  have bound := PEqualNP.Outside.L_lib_2709_aux.Support.Bank.positive_roots P hP
  omega
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open Finset
noncomputable section
abbrev Seq := ℤ → ℝ
def minor (f : Seq) (x y u v : ℤ) :=
  f (u-x)*f (v-y) - f (v-x)*f (u-y)
def TP (f : Seq) := ∀ x y u v : ℤ, x ≤ y → u ≤ v → 0 ≤ minor f x y u v
def center (f : Seq) (j : ℤ) := f j * f j - f (j+1) * f (j-1)
def bounded (L : ℤ) (f : Seq) := ∀ j, j < 0 ∨ L < j → f j = 0
def conv (L : ℤ) (f g : Seq) (t : ℤ) : ℝ := ∑ i ∈ Icc 0 L, f i*g (t-i)
lemma center_eq (f : Seq) (k j : ℤ) : minor f k (k+1) (j+k) (j+k+1) = center f j := by
  simp [minor,center,show j+k+1-(k+1)=j by omega,show j+k+1-k=j+1 by omega,
    show j+k-(k+1)=j-1 by omega]
lemma transConv {L : ℤ} {f : Seq} (bf : bounded L f) (g : Seq)
    {x lo hi : ℤ} (a : lo ≤ x) (b : x ≤ hi) (u : ℤ) :
    (∑ i ∈ Icc lo (hi+L), f (i-x)*g (u-i)) = conv L f g (u-x) := by
  classical
  calc
    _ = ∑ i ∈ Icc x (x+L), f (i-x)*g (u-i) := by
      symm
      apply sum_subset
      · exact Icc_subset_Icc a (by omega)
      · intro i _ hn
        rw [bf (i-x) (by simp only [mem_Icc,not_and_or,not_le] at hn; omega),zero_mul]
    _ = ∑ i ∈ Icc 0 L, f i*g (u-x-i) := by
      apply sum_bij (fun i _ => i-x)
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi j hj eq
        omega
      · intro i hi
        refine ⟨i+x,?_,by omega⟩
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi
        rw [show u-x-(i-x)=u-i by omega]
lemma doubleDet {ι : Type} (S : Finset ι) (a b c d : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (a i*b j-a j*b i)*(c i*d j-c j*d i) =
      2*((∑ i ∈ S, a i*c i)*(∑ i ∈ S,b i*d i) -
        (∑ i ∈ S,a i*d i)*(∑ i ∈ S,b i*c i)) := by
  classical
  have expand (w x y z : ι → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S, (w i*x i)*(y j*z j)) =
        (∑ i ∈ S, w i*x i)*(∑ j ∈ S,y j*z j) := by
    simp only [←mul_sum,←sum_mul]
  simp_rw [show ∀ i j, (a i*b j-a j*b i)*(c i*d j-c j*d i) =
    (a i*c i)*(b j*d j) - (a i*d i)*(b j*c j) - (b i*c i)*(a j*d j) +
    (b i*d i)*(a j*c j) by intros; ring]
  simp only [sum_add_distrib,sum_sub_distrib,expand]
  ring
lemma convMin {L : ℤ} {f : Seq} (bf : bounded L f) (g : Seq) (x y u v : ℤ)
    (xy : x ≤ y) :
    2 * minor (conv L f g) x y u v =
    ∑ i ∈ Icc x (y+L), ∑ j ∈ Icc x (y+L), minor f x y i j * minor g i j u v := by
  let S := Icc x (y+L)
  have h := doubleDet S (fun i => f (i-x)) (fun i => f (i-y)) (fun i => g (u-i)) (fun i => g (v-i))
  dsimp only [S] at h
  rw [transConv bf g le_rfl xy, transConv bf g xy le_rfl,
    transConv bf g le_rfl xy, transConv bf g xy le_rfl] at h
  simpa [minor,mul_comm] using h.symm
lemma minProd {f g : Seq} (hf : TP f) (hg : TP g) {x y u v : ℤ}
    (xy : x ≤ y) (uv : u ≤ v) (i j : ℤ) :
    0 ≤ minor f x y i j * minor g i j u v := by
  rcases le_total i j with h|h
  · exact mul_nonneg (hf _ _ _ _ xy h) (hg _ _ _ _ h uv)
  · have a := hf _ _ _ _ xy h
    have b := hg _ _ _ _ h uv
    have rev₁ : minor f x y i j = -minor f x y j i := by unfold minor; ring
    have rev₂ : minor g i j u v = -minor g j i u v := by unfold minor; ring
    rw [rev₁,rev₂,neg_mul_neg]
    exact mul_nonneg a b
lemma tpConv {L : ℤ} {f g : Seq} (bf : bounded L f) (hf : TP f) (hg : TP g) :
    TP (conv L f g) := by
  intro x y u v xy uv
  have h := convMin bf g x y u v xy
  have pos := sum_nonneg (s:=Icc x (y+L)) (fun i _ =>
    sum_nonneg (s:=Icc x (y+L)) (fun j _ => minProd hf hg xy uv i j))
  linarith
lemma strictConv {L : ℤ} {f g : Seq} (bf : bounded L f) (hf : TP f) (hg : TP g)
    {i t : ℤ} (hi : 0 ≤ i) (hiL : i ≤ L) (a : 0 < center f i)
    (b : 0 < center g (t-i)) : 0 < center (conv L f g) t := by
  let S := Icc (0:ℤ) (1+L)
  have he := convMin bf g 0 1 t (t+1) (by decide)
  have prod (j k : ℤ) := minProd hf hg (x:=0) (y:=1) (u:=t) (v:=t+1) (by decide) (by omega) j k
  have A : minor f 0 1 i (i+1) = center f i := by simpa using center_eq f 0 i
  have B : minor g i (i+1) t (t+1) = center g (t-i) := by simpa using center_eq g i (t-i)
  have C : minor (conv L f g) 0 1 t (t+1) = center (conv L f g) t := by simpa using center_eq (conv L f g) 0 t
  have m₁ : i ∈ S := by simp [S]; omega
  have m₂ : i+1 ∈ S := by simp [S]; omega
  have row : 0 < ∑ k ∈ S, minor f 0 1 i k * minor g i k t (t+1) := by
    apply sum_pos' (fun k _ => prod i k)
    exact ⟨i+1,m₂,by rw [A,B]; exact mul_pos a b⟩
  have allpos := sum_pos' (s:=S) (fun j _ => sum_nonneg (s:=S) (fun k _ => prod j k)) ⟨i,m₁,row⟩
  rw [C] at he
  change 0 < ∑ j ∈ Icc (0:ℤ) (1+L), ∑ k ∈ Icc (0:ℤ) (1+L), _ at allpos
  linarith
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open Finset
noncomputable section
def box (L : ℤ) : Seq := fun j => if 0 ≤ j ∧ j ≤ L then 1 else 0
lemma boxBound (L : ℤ) : bounded L (box L) := by
  intro j hj
  simp only [box,ite_eq_right_iff]
  omega
lemma boxTP (L : ℤ) : TP (box L) := by
  intro x y u v xy uv
  unfold minor box
  split_ifs <;> norm_num at * <;> omega
def triPow : ℕ → Seq
  | 0 => box 0
  | n+1 => conv 2 (box 2) (triPow n)
lemma tri_step (n : ℕ) (j : ℤ) :
    triPow (n+1) j = triPow n j + triPow n (j-1) + triPow n (j-2) := by
  have h : Icc (0:ℤ) 2 = {0,1,2} := by decide
  simp [triPow,conv,h,box]
  ring
lemma tri_bound (n : ℕ) : bounded (2*n) (triPow n) := by
  induction n with
  | zero => simpa [triPow] using boxBound 0
  | succ n ih =>
    intro j hj
    rw [tri_step,ih j (by omega),ih (j-1) (by omega),ih (j-2) (by omega)]
    ring
lemma tri_nonneg (n : ℕ) (j : ℤ) : 0 ≤ triPow n j := by
  induction n generalizing j with
  | zero => simp [triPow,box]; split <;> norm_num
  | succ n ih =>
    rw [tri_step]
    exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)
lemma tri_pos (n : ℕ) {j : ℤ} (a : 0 ≤ j) (b : j ≤ 2*n) : 0 < triPow n j := by
  induction n generalizing j with
  | zero =>
    have : j=0 := by omega
    subst j
    norm_num [triPow,box]
  | succ n ih =>
    rw [tri_step]
    rcases le_or_gt j (2*n) with h|h
    · linarith [ih a h,tri_nonneg n (j-1),tri_nonneg n (j-2)]
    · by_cases h1 : j=2*n+1
      · have h2 := ih (j:=j-1) (by omega) (by omega)
        linarith [tri_nonneg n j,tri_nonneg n (j-2)]
      · have h2 := ih (j:=j-2) (by omega) (by omega)
        linarith [tri_nonneg n j,tri_nonneg n (j-1)]
lemma triTP (n : ℕ) : TP (triPow n) := by
  induction n with
  | zero => exact boxTP 0
  | succ n ih => exact tpConv (boxBound 2) (boxTP 2) ih
lemma triStrict (n : ℕ) (hn : 2 ≤ n) {j : ℤ} (a : 0 ≤ j) (b : j ≤ 2*n) :
    0 < center (triPow n) j := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    have bound : j≤4 := by omega
    interval_cases j <;> norm_num [center,tri_step,triPow,box,conv,
      show Icc (0:ℤ) 2 = {0,1,2} by decide]
  | succ n hn ih =>
    by_cases low : j ≤ 2*n
    · apply strictConv (i:=0) (boxBound 2) (boxTP 2) (triTP n) (by decide) (by decide)
      · norm_num [center,box]
      · simpa using ih a low
    · apply strictConv (i:=2) (boxBound 2) (boxTP 2) (triTP n) (by decide) (by decide)
      · norm_num [center,box]
      · exact ih (by omega) (by omega)
def rail (n : ℕ) : Seq := fun j => triPow (3*n) (3+6*j)
lemma rail_bounded (n : ℕ) : bounded (n-1) (rail n) := by
  intro j hj
  apply tri_bound
  omega
lemma rail_tp (n : ℕ) : TP (rail n) := by
  intro x y u v xy uv
  have h := triTP (3*n) (6*x) (6*y) (3+6*u) (3+6*v) (by omega) (by omega)
  convert h using 1 <;> unfold minor rail <;> ring_nf
lemma rail_pos (n : ℕ) {j : ℤ} (a : 0 ≤ j) (b : j ≤ n-1) : 0 < rail n j := by
  apply tri_pos <;> omega
lemma rail_strict (n : ℕ) (hn : 0<n) {j : ℤ} (a : 0 ≤ j) (b : j ≤ n-1) :
    0 < center (rail n) j := by
  let f := triPow (3*n)
  let t : ℤ := 3+6*j
  have c : 0 < center f t := triStrict _ (by omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
  have p := triTP (3*n) 0 5 (t-1) (t+6) (by decide) (by omega)
  change 0 ≤ f ((t-1)-0)*f ((t+6)-5) - f ((t+6)-0)*f ((t-1)-5) at p
  simp only [sub_zero,show t+6-5=t+1 by omega,show t-1-5=t-6 by omega] at p
  change 0 < f t*f t-f (3+6*(j+1))*f (3+6*(j-1))
  rw [show 3+6*(j+1)=t+6 by dsimp [t];ring, show 3+6*(j-1)=t-6 by dsimp [t];ring]
  unfold center at c
  linarith
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
noncomputable section
def total {h : ℕ} (w : Fin h → Fin 3) : ℤ := score h w+h
def tally (h : ℕ) (j : ℤ) : ℝ := ∑ w : Fin h → Fin 3, if total w=j then 1 else 0
lemma total_cons {h : ℕ} (a : Fin 3) (w : Fin h → Fin 3) :
    total (Fin.cons a w) = total w + (direction a+1) := by
  simp [total,score,Fin.sum_univ_succ]
  ring
lemma tally_eq (h : ℕ) (j : ℤ) : tally h j = triPow h j := by
  induction h generalizing j with
  | zero =>
    simp [tally,total,score,triPow,box]
    split_ifs <;> norm_num at * <;> omega
  | succ h ih =>
    let e := Fin.consEquiv (fun _ : Fin (h+1) => Fin 3)
    have eq : tally (h+1) j = ∑ a : Fin 3, tally h (j-(direction a+1)) := by
      unfold tally
      rw [←Fintype.sum_prod_type (fun (p : Fin 3 × (Fin h → Fin 3)) =>
        if total p.2 = j - (direction p.1 + 1) then (1:ℝ) else 0)]
      symm
      apply Fintype.sum_equiv e
      rintro ⟨a,w⟩
      change (if total w = j - (direction a+1) then _ else _) =
        (if total (Fin.cons a w) = j then _ else _)
      rw [total_cons]
      by_cases v : total w = j-(direction a+1)
      · rw [if_pos v,if_pos (by omega)]
      · rw [if_neg v,if_neg (by omega)]
    rw [eq,tri_step]
    simp only [Fin.sum_univ_three,ih]
    norm_num [direction]
    ring
lemma total_bounds {h : ℕ} (w : Fin h → Fin 3) : 0 ≤ total w ∧ total w ≤ 2*h := by
  have step (i : Fin h) : -1 ≤ direction (w i) ∧ direction (w i) ≤ 1 := by
    unfold direction
    split_ifs <;> decide
  have lo := sum_le_sum (s:=univ) (fun i _ => (step i).1)
  have hi := sum_le_sum (s:=univ) (fun i _ => (step i).2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg,mul_one] at lo hi
  unfold total score
  omega
def idx {n : ℕ} (w : SideWord n) : ℤ := sideIndex n w.val+n-1
lemma score_idx {n : ℕ} (w : SideWord n) : total w.val = 3+6*idx w := by
  have hw := w.property
  unfold total idx sideIndex acceptedWord boundaryResidue at *
  push_cast
  omega
lemma idx_bounds {n : ℕ} (w : SideWord n) : 0 ≤ idx w ∧ idx w ≤ (n:ℤ)-1 := by
  have h := total_bounds w.val
  have eq := score_idx w
  omega
abbrev SideAt (n : ℕ) (j : ℤ) := {w : SideWord n // idx w=j}
lemma rail_card (n : ℕ) (j : ℤ) [Fintype (SideAt n j)] :
    (Fintype.card (SideAt n j):ℝ) = rail n j := by
  classical
  let e : SideAt n j ≃ {w : Fin (3*n) → Fin 3 // total w=3+6*j} := {
    toFun := fun w => ⟨w.val.val,by rw [score_idx w.val,w.property]⟩
    invFun := fun w => by
      have hw := w.property
      have ok : acceptedWord n w.val := by
        unfold total at hw
        unfold acceptedWord boundaryResidue
        omega
      refine ⟨⟨w.val,ok⟩,?_⟩
      have eq := score_idx (⟨w.val,ok⟩ : SideWord n)
      change total w.val = _ at eq
      omega
    left_inv := by intro w; rfl
    right_inv := by intro w; rfl }
  rw [Fintype.card_congr e,Fintype.card_subtype,←sum_boole,rail,←tally_eq]
  rfl
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
def off (h i : ℕ) := i*(h+1)
def topY (h m : ℕ) := 1+off h m
lemma off_succ (h i : ℕ) : off h (i+1) = off h i+h+1 := by unfold off; ring
lemma off_mono (h : ℕ) : Monotone (off h) := fun i j hij => Nat.mul_le_mul_right _ hij
lemma off_gap (h : ℕ) {i j : ℕ} (lt : i<j) : off h i+h+1 ≤ off h j := by
  rw [←off_succ]
  exact off_mono h lt
lemma covered {h m : ℕ} (hm : 0<m) {y : ℕ} (hy : y≤topY h m) :
    ∃ i : Fin m, off h i.val ≤ y ∧ y ≤ off h i.val+h+2 ∧
      (y<topY h m → y+1 ≤ off h i.val+h+2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hlast : off h m ≤ y
    · refine ⟨Fin.last m,hlast,?_,?_⟩ <;> simp only [Fin.val_last]
      · unfold topY at hy
        rw [off_succ] at hy
        omega
      · unfold topY
        rw [off_succ]
        omega
    · have prev : y < topY h m := by unfold topY; omega
      have mp : 0<m := by
        by_contra! he
        have eq : m=0 := by omega
        simpa [eq,off] using hlast
      obtain ⟨i,a,b,c⟩ := ih mp prev.le
      exact ⟨i.castSucc,a,b,fun _ => c prev⟩
abbrev Stack (h m : ℕ) := Fin 5 → Fin (topY h m+1) → Fin 3
def atS {h m : ℕ} (f : Stack h m) (x y : ℕ) := f (Fin.ofNat 5 x) (Fin.ofNat (topY h m+1) y)
def slab {h m : ℕ} (f : Stack h m) (i : Fin m) : ColorGrid h :=
  fun col row => f col (Fin.ofNat (topY h m+1) (off h i.val+row.val))
lemma slab_at {h m : ℕ} (f : Stack h m) (i : Fin m) (x y : ℕ) (hy : y≤h+2) :
    gridAt (slab f i) x y = atS f x (off h i.val+y) := by
  simp [slab,gridAt,atS,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : y<h+3)]
def alive (h m x y : ℕ) := ∀ i<m, ¬(x=2 ∧ 1+off h i<y ∧ y<1+off h i+h)
lemma alive_slab {h m : ℕ} (i : Fin m) (x y : ℕ) (hy : y≤h+2) :
    alive h m x (off h i.val+y) ↔ gridLive h x y := by
  constructor
  · intro a dead
    exact a i.val i.isLt ⟨dead.1,by have := dead.2.1;omega,by have := dead.2.2;omega⟩
  · intro good j hj dead
    obtain ⟨xx,bot,top⟩ := dead
    rcases lt_trichotomy i.val j with lt|eq|gt
    · have := off_gap h lt
      omega
    · subst j
      exact good ⟨xx,by omega,by omega⟩
    · have := off_gap h gt
      omega
def proper {h m : ℕ} (f : Stack h m) :=
  ∀ x≤4, ∀ y≤topY h m, (¬alive h m x y → atS f x y=0) ∧
    (alive h m x y → (x<4 → alive h m (x+1) y → atS f x y ≠ atS f (x+1) y) ∧
      (y<topY h m → alive h m x (y+1) → atS f x y ≠ atS f x (y+1)))
lemma end_slab {h m : ℕ} (i : Fin m) : off h i.val+h+2 ≤ topY h m := by
  have := off_gap h i.isLt
  unfold topY
  omega
lemma proper_iff {h m : ℕ} (hm : 0<m) (f : Stack h m) :
    proper f ↔ ∀ i, gridRule (slab f i) := by
  constructor
  · intro ok i x hx y hy
    have here := ok x hx (off h i.val+y) (by have := end_slab (h:=h) i; omega)
    rw [alive_slab i x y hy] at here
    rw [slab_at f i x y hy]
    refine ⟨here.1,fun live => ⟨?_,?_⟩⟩
    · intro hx' live'
      rw [slab_at f i (x+1) y hy]
      exact (here.2 live).1 hx' ((alive_slab i _ _ hy).2 live')
    · intro hy' live'
      rw [slab_at f i x (y+1) (by omega)]
      exact (here.2 live).2 (by have := end_slab (h:=h) i; omega) ((alive_slab i _ _ (by omega)).2 live')
  · intro ok x hx y hy
    obtain ⟨i,lo,hi,nxt⟩ := covered hm hy
    let j := y-off h i.val
    have eq : off h i.val+j=y := by dsimp [j];omega
    have bound : j≤h+2 := by omega
    have here := ok i x hx j bound
    rw [slab_at f i x j bound,←alive_slab i x j bound,eq] at here
    refine ⟨here.1,fun live => ⟨?_,?_⟩⟩
    · intro hx' live'
      have atx := (here.2 live).1 hx'
      rw [slab_at f i (x+1) j bound,←alive_slab i (x+1) j bound,eq] at atx
      exact atx live'
    · intro hy' live'
      have jh : j<h+2 := by have := nxt hy';omega
      have aty := (here.2 live).2 jh
      rw [slab_at f i x (j+1) (by omega),←alive_slab i x (j+1) (by omega),
        show off h i.val+(j+1)=y+1 by omega] at aty
      exact aty live'
def marked {h m : ℕ} (f : Stack h m) := ∀ x≤4, x≠2 →
  atS f x 0=topMark x ∧ atS f x (topY h m)=bottomMark x ∧
  ∀ i<m, atS f x (1+off h i)=bottomMark x ∧ atS f x (1+off h i+h)=topMark x
lemma marks_iff {h m : ℕ} (hm : 0<m) (f : Stack h m) :
    marked f ↔ ∀ i, gridMarks (slab f i) := by
  constructor
  · intro ok i x hx xx
    obtain ⟨first,last,each⟩ := ok x hx xx
    rw [slab_at f i x 0 (by omega), slab_at f i x (h+2) (by omega),
      slab_at f i x 1 (by omega),slab_at f i x (1+h) (by omega),Nat.add_zero]
    refine ⟨?_,?_,by convert (each i.val i.isLt).1 using 2 <;> omega,
      by convert (each i.val i.isLt).2 using 2 <;> omega⟩
    · cases eq : i.val with
      | zero => simpa [off] using first
      | succ j =>
        rw [off_succ]
        convert (each j (by have := i.isLt;omega)).2 using 2 <;> omega
    · have eq : off h i.val+(h+2)=1+off h (i.val+1) := by rw [off_succ];omega
      rw [eq]
      by_cases lt : i.val+1<m
      · exact (each _ lt).1
      · simpa [show i.val+1=m by have := i.isLt;omega,topY] using last
  · intro ok x hx xx
    have each (i : Fin m) := ok i x hx xx
    simp only [slab_at f _ _ 0 (by omega),slab_at f _ _ (h+2) (by omega),
      slab_at f _ _ 1 (by omega),slab_at f _ _ (1+h) (by omega),Nat.add_zero] at each
    refine ⟨by simpa [off] using (each ⟨0,hm⟩).1,?_,?_⟩
    · have eq : m-1+1=m := by omega
      have hlast := (each ⟨m-1,by omega⟩).2.1
      change atS f x (off h (m-1)+(h+2))=_ at hlast
      have htop : topY h m = off h (m-1)+(h+2) := by
        unfold topY
        conv_lhs => rw [←eq,off_succ]
        omega
      rwa [htop]
    · intro j hj
      have a := (each ⟨j,hj⟩).2.2
      convert a using 3 <;> dsimp <;> omega
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open Finset
noncomputable section
def reflectRail (n : ℕ) : Seq := fun j => rail n ((n:ℤ)-1-j)
def J (n : ℕ) : Seq := conv ((n:ℤ)-1) (rail n) (reflectRail n)
lemma reflTP (n : ℕ) : TP (reflectRail n) := by
  intro x y u v xy uv
  have b := rail_tp n u v ((n:ℤ)-1+x) ((n:ℤ)-1+y) uv (by omega)
  convert b using 1 <;> unfold minor reflectRail <;> ring_nf
lemma reflStrict (n : ℕ) (hn : 0<n) {j : ℤ} (a : 0≤j) (b : j≤n-1) :
    0 < center (reflectRail n) j := by
  have p := rail_strict n hn (j:=(n:ℤ)-1-j) (by omega) (by omega)
  convert p using 1 <;> unfold center reflectRail <;> ring_nf
lemma jNonneg (n : ℕ) (t : ℤ) : 0 ≤ J n t := by
  unfold J conv reflectRail rail
  exact sum_nonneg (fun _ _ => mul_nonneg (tri_nonneg _ _) (tri_nonneg _ _))
lemma jPos (n : ℕ) {t : ℤ} (a : 0≤t) (b : t≤2*n-2) : 0 < J n t := by
  let i := min t ((n:ℤ)-1)
  have hi : 0 ≤ i ∧ i ≤ n-1 ∧ 0≤t-i ∧ t-i≤n-1 := by dsimp [i];omega
  unfold J conv
  apply sum_pos'
  · intro k hk
    exact mul_nonneg (tri_nonneg _ _) (tri_nonneg _ _)
  exact ⟨i,mem_Icc.mpr ⟨hi.1,hi.2.1⟩,mul_pos (rail_pos n hi.1 hi.2.1)
    (rail_pos n (by omega) (by omega))⟩
lemma jStrict (n : ℕ) (hn : 0<n) {t : ℤ} (a : 0≤t) (b : t≤2*n-2) :
    0 < center (J n) t := by
  let i := min t ((n:ℤ)-1)
  have hi : 0 ≤ i ∧ i ≤ n-1 ∧ 0≤t-i ∧ t-i≤n-1 := by dsimp [i];omega
  exact strictConv (rail_bounded n) (rail_tp n) (reflTP n) hi.1 hi.2.1
    (rail_strict n hn hi.1 hi.2.1) (reflStrict n hn hi.2.2.1 hi.2.2.2)
lemma jVan (n : ℕ) {t : ℤ} (a : t<0 ∨ 2*n-2<t) : J n t=0 := by
  unfold J conv
  apply sum_eq_zero
  intro k hk
  obtain ⟨ka,kb⟩ := mem_Icc.mp hk
  change rail n k*rail n (↑n-1-(t-k))=0
  rw [rail_bounded n (↑n-1-(t-k)) (by omega),mul_zero]
def rate (n : ℕ) (u : ℕ) := J n ((u:ℤ)-2) / J n ((u:ℤ)-1)
lemma rate_pos {n u : ℕ} (lo : 2≤u) (hi : u<2*n) : 0<rate n u :=
  div_pos (jPos n (by omega) (by omega)) (jPos n (by omega) (by omega))
lemma rate_lt {n u v : ℕ} (lo : 2≤u) (lt : u<v) (hi : v<2*n) :
    rate n u < rate n v := by
  have next (s : ℕ) (sl : 2≤s) (sh : s+1<2*n) : rate n s < rate n (s+1) := by
    have mid : 0 < J n ((s:ℤ)-1) := jPos n (by omega) (by omega)
    have right : 0 < J n s := jPos n (by omega) (by omega)
    have strict := jStrict n (by omega) (t:=(s:ℤ)-1) (by omega) (by omega)
    unfold center at strict
    unfold rate
    push_cast
    rw [show (s:ℤ)+1-2=s-1 by omega,show (s:ℤ)+1-1=s by omega,
      div_lt_div_iff₀ mid right]
    rwa [show (s:ℤ)-1+1=s by omega,show (s:ℤ)-1-1=s-2 by omega,sub_pos,mul_comm (J n s)] at strict
  induction v,lt using Nat.le_induction with
  | base => exact next u lo hi
  | succ v h ih => exact (ih (by omega)).trans (next v (by omega) hi)
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder
noncomputable section
abbrev Payload (n m : ℕ) := (Fin m → TwoWords n) × (Fin (m+1) → MidPair)
abbrev Legal (h m : ℕ) := {f : Stack h m // proper f ∧ marked f}
def pieces {n m : ℕ} (hn : 0<n) (d : Payload n m) (i : Fin m) : GoodGrid (3*n) :=
  (gridWordEquiv n hn).symm (d.1 i,d.2 i.castSucc,d.2 i.succ)
lemma pieces_read {n m : ℕ} (hn : 0<n) (d : Payload n m) (i : Fin m) :
    gridWordEquiv n hn (pieces hn d i) = (d.1 i,d.2 i.castSucc,d.2 i.succ) :=
  Equiv.apply_symm_apply _ _
def observed {h m : ℕ} (hm : 0<m) (f : Legal h m) (i : Fin m) : GoodGrid h :=
  ⟨slab f.val i,(proper_iff hm f.val).1 f.property.1 i,(marks_iff hm f.val).1 f.property.2 i⟩
lemma clamped_low {n : ℕ} (hn : 0<n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.1).val = (gridAt f.val 2 0,gridAt f.val 2 1) := rfl
lemma clamped_high {n : ℕ} (hn : 0<n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.2).val = (gridAt f.val 2 (1+3*n),gridAt f.val 2 (3*n+2)) := rfl
lemma shared {n m : ℕ} (hn : 0<n) (hm : 0<m) (f : Legal (3*n) m)
    (i j : Fin m) (eq : i.val+1=j.val) :
    (gridWordEquiv n hn (observed hm f i)).2.2 = (gridWordEquiv n hn (observed hm f j)).2.1 := by
  apply Subtype.ext
  rw [clamped_high,clamped_low]
  change (gridAt (slab f.val i) 2 _,gridAt (slab f.val i) 2 _) =
    (gridAt (slab f.val j) 2 _,gridAt (slab f.val j) 2 _)
  simp only [slab_at f.val i 2 (1+3*n) (by omega),slab_at f.val i 2 (3*n+2) (by omega),
    slab_at f.val j 2 0 (by omega),slab_at f.val j 2 1 (by omega),←eq,off_succ]
  exact Prod.ext (congrArg (atS f.val 2) (by omega)) (congrArg (atS f.val 2) (by omega))
def extract {n m : ℕ} (hn : 0<n) (hm : 0<m) (f : Legal (3*n) m) : Payload n m :=
  (fun i => (gridWordEquiv n hn (observed hm f i)).1, fun j =>
    if hj : j.val<m then (gridWordEquiv n hn (observed hm f ⟨j.val,hj⟩)).2.1
    else (gridWordEquiv n hn (observed hm f ⟨m-1,by omega⟩)).2.2)
lemma extract_low {n m : ℕ} (hn : 0<n) (hm : 0<m) (f : Legal (3*n) m) (i : Fin m) :
    (extract hn hm f).2 i.castSucc = (gridWordEquiv n hn (observed hm f i)).2.1 := by
  simp [extract,i.isLt]
lemma extract_high {n m : ℕ} (hn : 0<n) (hm : 0<m) (f : Legal (3*n) m) (i : Fin m) :
    (extract hn hm f).2 i.succ = (gridWordEquiv n hn (observed hm f i)).2.2 := by
  simp only [extract,Fin.val_succ]
  split
  next h => exact (shared hn hm f i _ rfl).symm
  next h =>
    have eq : (⟨m-1,by omega⟩ : Fin m)=i := Fin.ext (by change m-1=i.val;have := i.isLt;omega)
    rw [eq]
lemma adjacent {n m : ℕ} (hn : 0<n) (d : Payload n m) (i j : Fin m) (eq : i.val+1=j.val)
    {x : ℕ} (hx : x≤4) (v : ℕ) (hv : v≤1) :
    gridAt (pieces hn d i).val x (1+3*n+v) = gridAt (pieces hn d j).val x v := by
  let I := pieces hn d i
  let Jj := pieces hn d j
  have seam : (gridWordEquiv n hn I).2.2 = (gridWordEquiv n hn Jj).2.1 := by
    rw [pieces_read hn d i,pieces_read hn d j]
    exact congrArg d.2 (Fin.ext eq)
  have coords := congrArg Subtype.val seam
  rw [clamped_high,clamped_low] at coords
  by_cases mid : x=2
  · subst x
    interval_cases v
    · simpa [I,Jj] using congrArg Prod.fst coords
    · simpa [I,Jj,show 1+3*n+1=3*n+2 by omega] using congrArg Prod.snd coords
  · have l := I.property.2 x hx mid
    have r := Jj.property.2 x hx mid
    interval_cases v
    · exact l.2.2.2.trans r.1.symm
    · simpa only [show 1+3*n+1=3*n+2 by omega] using l.2.1.trans r.2.2.1.symm
lemma agrees {n m : ℕ} (hn : 0<n) (d : Payload n m) (i j : Fin m) (x u v : ℕ)
    (hx : x≤4) (hu : u≤3*n+2) (hv : v≤3*n+2)
    (eq : off (3*n) i.val+u=off (3*n) j.val+v) :
    gridAt (pieces hn d i).val x u = gridAt (pieces hn d j).val x v := by
  have forward (s t : Fin m) (a b : ℕ) (h : s.val<t.val) (ha : a≤3*n+2)
      (e : off (3*n) s.val+a=off (3*n) t.val+b) :
      gridAt (pieces hn d s).val x a = gridAt (pieces hn d t).val x b := by
    have close : s.val+1=t.val := by
      by_contra! ne
      have two := off_gap (3*n) (i:=s.val+1) (j:=t.val) (by omega)
      rw [off_succ] at two
      omega
    have de : off (3*n) t.val = off (3*n) s.val+3*n+1 := by rw [←close,off_succ]
    rw [de] at e
    rw [show a=1+3*n+b by omega]
    exact adjacent hn d s t close hx b (by omega)
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact forward i j u v h hu eq
  · have ij : i=j := Fin.ext h
    subst j
    rw [show u=v by omega]
  · exact (forward j i v u h hv eq.symm).symm
def owner {h m : ℕ} (hm : 0<m) (y : Fin (topY h m+1)) : Fin m :=
  Classical.choose (covered hm (by have := y.isLt;omega : y.val≤topY h m))
lemma owner_bounds {h m : ℕ} (hm : 0<m) (y : Fin (topY h m+1)) :
    off h (owner hm y).val≤y.val ∧ y.val≤off h (owner hm y).val+h+2 := by
  have p := Classical.choose_spec (covered hm (by have := y.isLt;omega : y.val≤topY h m))
  exact ⟨p.1,p.2.1⟩
def paste {n m : ℕ} (hn : 0<n) (hm : 0<m) (d : Payload n m) : Stack (3*n) m :=
  fun x y => gridAt (pieces hn d (owner hm y)).val x.val (y.val-off (3*n) (owner hm y).val)
lemma paste_slab {n m : ℕ} (hn : 0<n) (hm : 0<m) (d : Payload n m) (i : Fin m) :
    slab (paste hn hm d) i = (pieces hn d i).val := by
  funext x y
  let z := Fin.ofNat (topY (3*n) m+1) (off (3*n) i.val+y.val)
  have vy : y.val≤3*n+2 := by have := y.isLt;omega
  have vz : z.val=off (3*n) i.val+y.val := by
    dsimp [z,Fin.ofNat]
    apply Nat.mod_eq_of_lt
    have := end_slab (h:=3*n) i
    omega
  have bounds := owner_bounds hm z
  have a := agrees hn d (owner hm z) i x.val (z.val-off (3*n) (owner hm z).val) y.val
    (by have := x.isLt;omega) (by omega) vy (by omega)
  change gridAt (pieces hn d (owner hm z)).val x.val (z.val-off (3*n) (owner hm z).val) = _
  simpa only [gridAt,ofNat_fin_val] using a
def build {n m : ℕ} (hn : 0<n) (hm : 0<m) (d : Payload n m) : Legal (3*n) m :=
  ⟨paste hn hm d,(proper_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.1),
    (marks_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.2)⟩
lemma obs_build {n m : ℕ} (hn : 0<n) (hm : 0<m) (d : Payload n m) (i : Fin m) :
    observed hm (build hn hm d) i=pieces hn d i := Subtype.ext (paste_slab hn hm d i)
lemma local_extract {n m : ℕ} (hn : 0<n) (hm : 0<m) (f : Legal (3*n) m) (i : Fin m) :
    pieces hn (extract hn hm f) i = observed hm f i := by
  apply (gridWordEquiv n hn).injective
  rw [pieces_read,extract_low,extract_high]
  rfl
lemma slab_injective {h m : ℕ} (hm : 0<m) {f g : Stack h m} (eq : ∀ i, slab f i=slab g i) : f=g := by
  funext x y
  obtain ⟨i,a,b,_⟩ := covered hm (by have := y.isLt;omega : y.val≤topY h m)
  let j := y.val-off h i.val
  have hj : j≤h+2 := by dsimp [j];omega
  have p := congrArg (fun l => gridAt l x.val j) (eq i)
  simp only [slab_at _ _ _ _ hj,show off h i.val+j=y.val by dsimp [j];omega,atS,ofNat_fin_val] at p
  exact p
def stackEquiv {n m : ℕ} (hn : 0<n) (hm : 0<m) : Legal (3*n) m ≃ Payload n m where
  toFun := extract hn hm
  invFun := build hn hm
  left_inv f := by
    apply Subtype.ext
    apply slab_injective hm
    intro i
    exact congrArg Subtype.val ((obs_build hn hm _ i).trans (local_extract hn hm f i))
  right_inv d := by
    apply Prod.ext
    · funext i
      change (gridWordEquiv n hn (observed hm (build hn hm d) i)).1=_
      rw [obs_build,pieces_read]
    · funext j
      by_cases h : j.val<m
      · let i : Fin m := ⟨j.val,h⟩
        have e : i.castSucc=j := Fin.ext rfl
        rw [←e,extract_low,obs_build,pieces_read]
      · let i : Fin m := ⟨m-1,by omega⟩
        have e : i.succ=j := Fin.ext (by dsimp [i];have := j.isLt;omega)
        rw [←e,extract_high,obs_build,pieces_read]
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
def shift {p : ℕ} (a t : Fin p) := ((t.val : ZMod p) - a.val).val
lemma shift_lt {p : ℕ} [NeZero p] (a t : Fin p) : shift a t<p := ZMod.val_lt _
lemma shift_cast {p : ℕ} [NeZero p] (a t : Fin p) :
    ((shift a t : ℕ) : ZMod p) = t.val-a.val := ZMod.natCast_zmod_val _
lemma val_inj {p : ℕ} {a b : Fin p} (eq : (a.val : ZMod p)=b.val) : a=b := by
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] using congrArg ZMod.val eq
lemma shift_inj {p : ℕ} [NeZero p] (a : Fin p) : Function.Injective (shift a) := by
  intro t s eq
  have h := congrArg (fun j : ℕ => (j:ZMod p)) eq
  simp only [shift_cast,sub_left_inj] at h
  exact val_inj h
lemma shift_self {p : ℕ} [NeZero p] (a : Fin p) : shift a a=0 := by simp [shift]
def adj {p : ℕ} [NeZero p] (a : Fin p) := Fin.ofNat p (a.val+1)
lemma adj_cast {p : ℕ} [NeZero p] (a : Fin p) : ((adj a).val : ZMod p)=a.val+1 := by
  simp only [adj,Fin.val_ofNat,ZMod.natCast_mod,Nat.cast_add,Nat.cast_one]
lemma shift_adj {p : ℕ} [NeZero p] (hp : 1<p) (a : Fin p) : shift a (adj a)=1 := by
  have eq : ((shift a (adj a):ℕ):ZMod p)=(1:ℕ) := by rw [shift_cast,adj_cast];push_cast;ring
  simpa only [ZMod.val_natCast_of_lt (shift_lt _ _),ZMod.val_natCast_of_lt hp] using congrArg ZMod.val eq
lemma shift_prev {p : ℕ} [NeZero p] (a t : Fin p) (h : 1≤shift a t) :
    shift (adj a) t=shift a t-1 := by
  have eq : ((shift (adj a) t:ℕ):ZMod p)=((shift a t-1:ℕ):ZMod p) := by
    rw [Nat.cast_sub h,shift_cast,shift_cast,adj_cast,Nat.cast_one]
    ring
  have lt : shift a t-1<p := by have := shift_lt a t;omega
  simpa only [ZMod.val_natCast_of_lt (shift_lt _ _), ZMod.val_natCast_of_lt lt] using congrArg ZMod.val eq
lemma charge_exact {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) (l r : SideWord n) :
    wordCharge n r-wordCharge n l = (((n:ℤ)-a.val+t.val):ZMod (2*n)) ↔
      idx r-idx l=(shift a t:ℤ)-n := by
  have mod0 : (2:ZMod (2*n))*(n:ZMod (2*n))=0 := by exact_mod_cast ZMod.natCast_self (2*n)
  have left : wordCharge n r-wordCharge n l+(n:ZMod (2*n)) = ((idx r-idx l+n:ℤ):ZMod (2*n)) := by
    unfold wordCharge idx
    push_cast
    ring
  have right : (((n:ℤ)-a.val+t.val):ZMod (2*n))+(n:ZMod (2*n)) = (shift a t:ℕ) := by
    rw [shift_cast]
    push_cast
    linear_combination mod0
  rw [←add_left_inj (n:ZMod (2*n)),left,right]
  have boundsL := idx_bounds l
  have boundsR := idx_bounds r
  have st := shift_lt a t
  have range : 0 ≤ idx r-idx l+n ∧ idx r-idx l+n < (2*n:ℕ) := by omega
  change ((↑(idx r-idx l+n):ZMod (2*n)) = ((shift a t:ℕ):ZMod (2*n))) ↔ _
  rw [←Int.cast_natCast (R:=ZMod (2*n)),ZMod.intCast_eq_intCast_iff]
  change (idx r-idx l+n)%((2*n:ℕ):ℤ)=(shift a t:ℤ)%((2*n:ℕ):ℤ) ↔ _
  rw [Int.emod_eq_of_lt range.1 range.2,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast st)]
  omega
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
noncomputable section
abbrev charges {n : ℕ} (a t : Fin (2*n)) := WordDifference n (((n:ℤ)-a.val+t.val):ZMod (2*n))
abbrev sector (n : ℕ) := ↥(Icc (0:ℤ) (n-1))
abbrev splitPair (n : ℕ) (d : ℤ) := Σ k : sector n, SideAt n k.val × SideAt n (k.val-d)
def splitCharge {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) :
    charges a t ≃ splitPair n ((shift a t:ℤ)-n) where
  toFun w := by
    let l := w.val.1
    let r := w.val.2
    have bounds := idx_bounds r
    have hd := (charge_exact a t l r).mp w.property
    exact ⟨⟨idx r,mem_Icc.mpr bounds⟩,⟨r,rfl⟩,⟨l,by dsimp;omega⟩⟩
  invFun v := ⟨(v.2.2.val,v.2.1.val),(charge_exact a t _ _).mpr (by
    rw [v.2.1.property,v.2.2.property]; ring)⟩
  left_inv w := rfl
  right_inv v := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨l,hl⟩⟩ := v
    cases hr
    rfl
lemma charge_card {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) [Fintype (charges a t)] :
    (Fintype.card (charges a t):ℝ)=J n ((shift a t:ℤ)-1) := by
  classical
  let d : ℤ := (shift a t:ℤ)-n
  have card := Fintype.card_congr (splitCharge a t)
  rw [Fintype.card_sigma] at card
  push_cast [card,Fintype.card_prod]
  change (∑ k : sector n, (Fintype.card (SideAt n k.val):ℝ) *
    (Fintype.card (SideAt n (k.val-d)):ℝ))=_
  simp only [rail_card]
  unfold J conv reflectRail
  rw [sum_subtype (Icc (0:ℤ) (n-1)) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro k hk
  dsimp [d]
  rw [show k.val-((shift a t:ℤ)-n)=(n:ℤ)-1-((shift a t:ℤ)-1-k.val) by omega]
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
noncomputable section
def riseAt {h m : ℕ} (f : Stack h m) (i : ℕ) :=
  let y := 1+off h i
  (∑ x ∈ range 2, (step (atS f (1+x) y) (atS f (2+x) y) -
    step (atS f (1+x) (y+h)) (atS f (2+x) (y+h)))) +
  (∑ j ∈ range h, (step (atS f 3 (y+j)) (atS f 3 (y+j+1)) -
    step (atS f 1 (y+j)) (atS f 1 (y+j+1))))
lemma slab_rise {h m : ℕ} (f : Stack h m) (i : Fin m) :
    gridRise (slab f i)=riseAt f i.val := by
  unfold gridRise riseAt
  dsimp only
  congr 1
  · apply sum_congr rfl
    intro x hx
    simp only [slab_at f i _ 1 (by omega),slab_at f i _ (1+h) (by omega)]
    rw [show off h i.val+1=1+off h i.val by omega,show off h i.val+(1+h)=1+off h i.val+h by omega]
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp only [slab_at f i _ (1+j) (by omega),slab_at f i _ (1+j+1) (by omega)]
    rw [show off h i.val+(1+j)=1+off h i.val+j by omega,
      show off h i.val+(1+j+1)=1+off h i.val+j+1 by omega]
def requested {n m : ℕ} (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (f : Stack (3*n) m) :=
  ∀ i : Fin m, riseAt f i.val % (6*((2*n:ℕ):ℤ)) =
    (6*((n:ℤ)-(w i).val+t.val)) % (6*((2*n:ℕ):ℤ))
def mass {n m : ℕ} (w : Fin m → Fin (2*n)) (t : Fin (2*n)) := by
  classical
  exact (univ.filter (fun f : Stack (3*n) m => proper f ∧ marked f ∧ requested w t f)).card
def allowed {n m : ℕ} (w : Fin m → Fin (2*n)) (t : Fin (2*n)) (d : Payload n m) :=
  ∀ i, wordCharge n (d.1 i).2 - wordCharge n (d.1 i).1 =
    (((n:ℤ)-(w i).val+t.val):ZMod (2*n))
lemma requested_iff {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m) (w : Fin m → Fin (2*n))
    (t : Fin (2*n)) (f : Legal (3*n) m) :
    requested w t f.val ↔ allowed w t (stackEquiv hn hm f) := by
  unfold requested allowed
  apply forall_congr'
  intro i
  rw [←slab_rise]
  change (gridRise (observed hm f i).val % _ = _) ↔
    wordCharge n ((gridWordEquiv n hn (observed hm f i)).1.2) -
      wordCharge n ((gridWordEquiv n hn (observed hm f i)).1.1) = _
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_natCast] using grid_winding_mod n hn (observed hm f i) ((n:ℤ)-(w i).val+t.val)
def splitWords {n m : ℕ} (w : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    {d : Payload n m // allowed w t d} ≃ ((i : Fin m) → charges (w i) t) × (Fin (m+1) → MidPair) where
  toFun d := (fun i => ⟨d.val.1 i,d.property i⟩,d.val.2)
  invFun v := ⟨(fun i => (v.1 i).val,v.2),fun i => (v.1 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma mass_eq {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m) (w : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    (mass w t:ℝ) = (3:ℝ)^(m+1)*∏ i, J n ((shift (w i) t:ℤ)-1) := by
  classical
  let S := univ.filter (fun f : Stack (3*n) m => proper f ∧ marked f ∧ requested w t f)
  let e : ↥S ≃ {f : Legal (3*n) m // requested w t f.val} := {
    toFun := fun f => by
      obtain ⟨P,M,Q⟩ := (mem_filter.mp f.property).2
      exact ⟨⟨f.val,P,M⟩,Q⟩
    invFun := fun f => ⟨f.val.val,mem_filter.mpr ⟨mem_univ _,f.val.property.1,f.val.property.2,f.property⟩⟩
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl }
  let iso := e.trans (((stackEquiv hn hm).subtypeEquiv (requested_iff hn hm w t)).trans (splitWords w t))
  change (S.card:ℝ) = _
  rw [←Fintype.card_coe S,Fintype.card_congr iso,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,midPair_card,Fintype.card_pi]
  push_cast
  simp only [charge_card]
  ring
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open Finset
noncomputable section
def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ := J n ((shift a t:ℤ)-1)
def splitName {p : ℕ} [NeZero p] (a : Fin p) (m s : ℕ) (i : Fin m) : Fin p :=
  if i.val<s then adj a else a
lemma mass_split {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m) (a t : Fin (2*n)) {s : ℕ} (le : s≤m) :
    (mass (splitName a m s) t:ℝ) = (3:ℝ)^(m+1)* (kernel (adj a) t)^s*(kernel a t)^(m-s) := by
  rw [mass_eq hn hm]
  change _ * (∏ i : Fin m, kernel (if i.val<s then adj a else a) t)=_
  simp_rw [apply_ite (fun v => kernel v t)]
  rw [prod_ite]
  simp only [prod_const]
  have c : (univ.filter (fun i : Fin m => i.val<s)).card=s := by
    rw [Fin.card_filter_val_lt,Nat.min_eq_right le]
  have t' := card_filter_add_card_filter_not (s:=univ) (fun i : Fin m => i.val<s)
  rw [c,card_univ,Fintype.card_fin] at t'
  rw [c,show (univ.filter fun i : Fin m => ¬i.val<s).card=m-s by omega]
  ring
lemma kernel_blind {n : ℕ} [NeZero (2*n)] (a : Fin (2*n)) : kernel a a=0 := by
  unfold kernel
  rw [shift_self]
  apply jVan
  norm_num
lemma shift_other {n : ℕ} [NeZero (2*n)] (hn : 0<n) {a t : Fin (2*n)}
    (ha : t ≠ a) (hb : t ≠ adj a) : 2 ≤ shift a t := by
  have h0 := shift_self a
  have h1 := shift_adj (p:=2*n) (by omega) a
  by_contra! h
  rcases (show shift a t=shift a a ∨ shift a t=shift a (adj a) by omega) with eq|eq
  · exact ha (shift_inj a eq)
  · exact hb (shift_inj a eq)
lemma kernel_pos {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) (lo : 1≤shift a t) : 0<kernel a t := by
  have hi := shift_lt a t
  exact jPos n (by omega) (by omega)
lemma scaled_mass {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m) (a t : Fin (2*n))
    (lo : 2≤shift a t) {s : ℕ} (le : s≤m) :
    (mass (splitName a m s) t:ℝ) = (3:ℝ)^(m+1)*(kernel a t)^m * rate n (shift a t)^s := by
  have nz := (kernel_pos a t (by omega)).ne'
  have div : rate n (shift a t)=kernel (adj a) t / kernel a t := by
    unfold rate kernel
    rw [shift_prev a t (by omega),Nat.cast_sub (by omega : 1≤shift a t),Nat.cast_one]
    rw [show (shift a t:ℤ)-1-1=(shift a t:ℤ)-2 by omega]
  rw [mass_split hn hm a t le,div,div_pow]
  have eq : (kernel a t)^m=(kernel a t)^s*(kernel a t)^(m-s) := by rw [←pow_add,show s+(m-s)=m by omega]
  rw [eq]
  field_simp
def supp {p : ℕ} [NeZero p] (a : Fin p) (x : Fin p → ℝ) : Finset (Fin p) := by
  classical
  exact univ.filter (fun t => t≠a ∧ t≠adj a ∧ x t≠0)
def zeroSplits {n : ℕ} [NeZero (2*n)] (m : ℕ) (a : Fin (2*n)) (x : Fin (2*n) → ℝ) : Finset ℕ := by
  classical
  exact (range m).filter (fun s => 0<s ∧ ∑ t, x t*(mass (splitName a m s) t:ℝ)=0)
lemma histogram {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m) (a : Fin (2*n)) (x : Fin (2*n) → ℝ)
    (pos : 0<(supp a x).card) : (zeroSplits m a x).card<(supp a x).card := by
  classical
  let S := supp a x
  letI : Nonempty ↥S := Finset.Nonempty.coe_sort (card_pos.mp pos)
  have facts (t : ↥S) : t.val≠a ∧ t.val≠adj a ∧ x t.val≠0 := (mem_filter.mp t.property).2
  have low (t : ↥S) : 2≤shift a t.val := shift_other hn (facts t).1 (facts t).2.1
  let base (t : Fin (2*n)) := rate n (shift a t)
  let wt (t : Fin (2*n)) := x t * ((3:ℝ)^(m+1)*(kernel a t)^m)
  rw [←Fintype.card_coe S]
  apply expZeros (fun t : ↥S => base t.val) (fun t : ↥S => wt t.val)
  · intro t
    exact rate_pos (low t) (shift_lt a t.val)
  · intro t u eq
    apply Subtype.ext
    apply shift_inj a
    rcases lt_trichotomy (shift a t.val) (shift a u.val) with h|h|h
    · exact False.elim ((rate_lt (low t) h (shift_lt _ _)).ne eq)
    · exact h
    · exact False.elim ((rate_lt (low u) h (shift_lt _ _)).ne eq.symm)
  · intro t
    have p := kernel_pos a t.val (by have := low t;omega)
    exact mul_ne_zero (facts t).2.2 (by positivity)
  · intro s hs
    obtain ⟨hsRange,hpos,eq⟩ := mem_filter.mp hs
    have hsm := mem_range.mp hsRange
    rw [←sum_subtype S (fun _ => Iff.rfl) (fun t => wt t * base t ^s)]
    calc
      _ = ∑ t ∈ S, x t*(mass (splitName a m s) t:ℝ) := by
        apply sum_congr rfl
        intro t ht
        rw [scaled_mass hn hm a t (low ⟨t,ht⟩) hsm.le]
        dsimp [wt,base]
        ring
      _ = ∑ t, x t*(mass (splitName a m s) t:ℝ) := by
        apply sum_subset (subset_univ _)
        intro t _ ht
        by_cases ha : t=a
        · subst t
          rw [mass_split hn hm a a hsm.le,kernel_blind,zero_pow (by omega : m-s≠0),mul_zero,mul_zero]
        by_cases hb : t=adj a
        · subst t
          rw [mass_split hn hm a (adj a) hsm.le,kernel_blind,zero_pow (by omega : s≠0),mul_zero,zero_mul,mul_zero]
        have xz : x t=0 := by
          by_contra! nz
          exact ht (mem_filter.mpr ⟨mem_univ _,ha,hb,nz⟩)
        rw [xz,zero_mul]
      _ = 0 := eq
end
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support.Bank
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder Finset
noncomputable def posted (k length : ℕ) :
    (Fin (length+2) → Fin (2*(k+1))) → Fin (2*(k+1)) → ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let m := length+2
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let raw := fun (word : Fin m → Fin p) (t : Fin p) =>
    let Y := bottom (m)
    let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < m,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
  raw
lemma iteFun {A : Type} (p : Prop) (d e : Decidable p) : @ite A p d = @ite A p e :=
  congrArg (fun v => @ite A p v) (Subsingleton.elim d e)
lemma countingCongr {A : Type} (P Q : A → Prop) (p : DecidablePred P) (q : DecidablePred Q)
    (u v : Fintype A) (h : ∀ x, P x ↔ Q x) :
    (@Finset.filter A P p (@Finset.univ A u)).card = (@Finset.filter A Q q (@Finset.univ A v)).card := by
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  rw [@Finset.mem_filter A P p, @Finset.mem_filter A Q q]
  exact and_congr (iff_of_true (@Finset.mem_univ _ u _) (@Finset.mem_univ _ v _)) (h x)
set_option maxHeartbeats 1600000 in
lemma posted_eq (k length : ℕ) (w : Fin (length+2) → Fin (2*(k+1))) (t : Fin (2*(k+1))) :
    posted k length w t = mass w t := by
  classical
  unfold posted mass
  apply countingCongr
  intro f
  simp only [proper,marked,alive,topY,atS,requested,riseAt,off,step,topMark,bottomMark]
  simp (config := { singlePass := true }) only [winding_normalize_ite]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro some i
    have H := some i.val i.isLt
    simp only [riseAt,step,atS,off,topY,ofNat_fin_val] at H ⊢
    first | exact H | (convert! H using 1 <;> congr! 16 <;> exact iteFun _ _ _)
  · intro some i hi
    have e : Fin.ofNat (length+2) i = (⟨i,hi⟩ : Fin (length+2)) := Fin.ext (Nat.mod_eq_of_lt hi)
    have H := some ⟨i,hi⟩
    simp only [riseAt,step,atS,off,topY,e,Fin.val_mk] at H ⊢
    first | exact H | (convert! H using 1 <;> congr! 16 <;> exact iteFun _ _ _)
end PEqualNP.Outside.L_lib_2709_aux.Support.Bank

namespace PEqualNP.Outside.L_lib_2709_aux.Support
open Finset
noncomputable section
abbrev Row (p : ℕ) := Fin p → ℝ
def read {p : ℕ} (r x : Row p) := ∑ t, x t*r t
def assign {p slots : ℕ} (I : Finset (Fin slots)) (row : Fin slots → Row p) : Prop :=
  ∀ y : Fin slots → ℝ, ∃ x : Row p, (∑ t, x t)=0 ∧ ∀ i∈I, read (row i) x=y i
def coord {p : ℕ} (v : Fin p) : Row p := fun t => if v=t then 1 else 0
lemma read_coord {p : ℕ} (v : Fin p) (x : Row p) : read (coord v) x=x v := by
  classical
  unfold read coord
  simp_rw [mul_ite,mul_one,mul_zero]
  simp
lemma read_add {p : ℕ} (r x v : Row p) (c : ℝ) :
    read r (fun t => x t+c*v t) = read r x+c*read r v := by
  unfold read
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
lemma witness {p slots : ℕ} {I : Finset (Fin slots)} {row : Fin slots → Row p} (fit : assign I row)
    (j : Fin slots) : ∃ v : Row p, (∑ t, v t)=0 ∧
      ∀ i∈I, read (row i) v=if i=j then 1 else 0 := fit _
lemma change_row {p slots : ℕ} {I : Finset (Fin slots)} {row : Fin slots → Row p}
    {j : Fin slots} (fit : assign I row) {v w : Row p}
    (zv : (∑ t,v t)=0) (zero : ∀ i∈I, i≠j → read (row i) v=0)
    (nz : read w v≠0) : assign I (Function.update row j w) := by
  intro y
  obtain ⟨x,zx,hx⟩ := fit y
  let c := (y j-read w x)/read w v
  refine ⟨fun t => x t+c*v t,by rw [sum_add_distrib,←mul_sum,zx,zv,mul_zero,add_zero],?_⟩
  intro i hi
  by_cases eq : i=j
  · subst i
    rw [Function.update_self,read_add]
    dsimp [c]
    field_simp
    ring
  · rw [Function.update_of_ne eq,read_add,zero i hi eq,mul_zero,add_zero,hx i hi]
lemma agree_rows {p slots : ℕ} {I : Finset (Fin slots)} {r q : Fin slots → Row p}
    (eq : ∀ i∈I,r i=q i) (fit : assign I r) : assign I q := by
  intro y
  obtain ⟨x,z,h⟩ := fit y
  exact ⟨x,z,fun i hi => (congrArg (fun v => read v x) (eq i hi)).symm.trans (h i hi)⟩
def visible {p slots : ℕ} (names : Fin slots → Finset (Fin p)) (I : Finset (Fin slots)) : Finset (Fin p) :=
  univ.filter (fun t => ∃ i ∈ I, t ∉ names i)
def hall {p slots : ℕ} (names : Fin slots → Finset (Fin p)) :=
  ∀ I : Finset (Fin slots), I.card≤p-1 → I.card≤(visible names I).card
lemma matching {p slots : ℕ} {names : Fin slots → Finset (Fin p)} (H : hall names)
    {I : Finset (Fin slots)} (hc : I.card≤p-1) :
    ∃ rep : ↥I → Fin p, Function.Injective rep ∧ ∀ i, rep i∉names i.val := by
  classical
  let sets (i : ↥I) := (names i.val)ᶜ
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective sets).mp (by
    intro T
    let U := T.image Subtype.val
    have sub : U ⊆ I := by
      rintro _ hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have eq : U.card=T.card := card_image_of_injective _ Subtype.val_injective
    have un : visible names U = T.biUnion sets := by
      ext t
      simp [visible,U,sets]
    have q := H U ((card_le_card sub).trans hc)
    rwa [eq,un] at q)
  exact ⟨f,hf,fun i => mem_compl.mp (hm i)⟩
lemma coords_assign {p slots : ℕ} {I : Finset (Fin slots)} (hc : I.card<p)
    (rep : ↥I → Fin p) (inj : Function.Injective rep)
    {row : Fin slots → Row p} (eq : ∀ i : ↥I, row i.val=coord (rep i)) : assign I row := by
  classical
  let used := univ.image rep
  have hcard : used.card=I.card := by simp [used,card_image_of_injective _ inj]
  obtain ⟨sp,_,out⟩ := exists_mem_notMem_of_card_lt_card (s:=used) (t:=univ) (by simpa [hcard] using hc)
  intro y
  let x₀ (t : Fin p) : ℝ := ∑ i : ↥I, if rep i=t then y i.val else 0
  let x (t : Fin p) : ℝ := x₀ t - if t=sp then ∑ u, x₀ u else 0
  refine ⟨x,?_,?_⟩
  · simp [x,sum_sub_distrib]
  · intro i hi
    let j : ↥I := ⟨i,hi⟩
    have avoid : rep j≠sp := by
      intro e
      exact out (mem_image.mpr ⟨j,mem_univ _,e⟩)
    change read (row j.val) x=_
    rw [eq j,read_coord]
    simp [x,avoid,x₀,inj.eq_iff,j]
end
end PEqualNP.Outside.L_lib_2709_aux.Support

namespace PEqualNP.Outside.L_lib_2709_aux.Support
open Finset PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma necessary {p slots : ℕ} {names : Fin slots → Finset (Fin p)} {rows : Fin slots → Row p}
    (blind : ∀ i t, t∈names i → rows i t=0)
    (fits : ∀ I : Finset (Fin slots), I.card≤p-1 → assign I rows) : hall names := by
  classical
  intro I hi
  let T := visible names I
  let M : Matrix ↥I ↥T ℝ := fun i t => rows i.val t.val
  have onto : Function.Surjective M.mulVecLin := by
    intro target
    let y (i : Fin slots) := if hi : i∈I then target ⟨i,hi⟩ else 0
    obtain ⟨x,_,hit⟩ := fits I hi y
    refine ⟨fun t => x t.val,?_⟩
    funext i
    change (∑ t : ↥T, rows i.val t.val*x t.val) = target i
    rw [←sum_subtype T (fun _ => Iff.rfl) (fun t => rows i.val t*x t)]
    have eq : (∑ t ∈ T,rows i.val t*x t) = ∑ t,rows i.val t*x t := by
      apply sum_subset (subset_univ _)
      intro t _ ht
      have inn : t ∈ names i.val := by
        by_contra! no
        exact ht (mem_filter.mpr ⟨mem_univ _,i.val,i.property,no⟩)
      rw [blind i.val t inn,zero_mul]
    rw [eq]
    simpa [read,y,i.property,mul_comm] using hit i.val i.property
  have le := LinearMap.finrank_le_finrank_of_surjective onto
  simpa only [Module.finrank_pi,Fintype.card_coe] using le
lemma names_blind {n m slots : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Fin slots → Fin m → Fin (2*n)) (i : Fin slots) (t : Fin (2*n))
    (mem : t∈univ.image (w i)) : (mass (w i) t:ℝ)=0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  rw [mass_eq hn hm,prod_eq_zero (mem_univ j) (kernel_blind _),mul_zero]
end
end PEqualNP.Outside.L_lib_2709_aux.Support

namespace PEqualNP.Outside.L_lib_2709_aux.Support
open Finset PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
def leadWord {p : ℕ} (N : Finset (Fin p)) (a t : Fin p) := if t∈N then t else a
def formWord {p : ℕ} [NeZero p] (N : Finset (Fin p)) (a : Fin p) (q s : ℕ) :=
  Fin.append (leadWord N a) (splitName a q s)
lemma form_names {p : ℕ} [NeZero p] {N : Finset (Fin p)} {a : Fin p}
    (ha : a∈N) (hb : adj a∈N) (q s : ℕ) :
    univ.image (formWord N a q s)=N := by
  ext t
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine Fin.addCases (motive:=fun i => formWord N a q s i∈N) ?_ ?_ i
    · intro j
      simp only [formWord,Fin.append_left,leadWord]
      split <;> assumption
    · intro j
      simp only [formWord,Fin.append_right,splitName]
      split <;> assumption
  · intro ht
    exact mem_image.mpr ⟨t.castAdd q,mem_univ _,by simp [formWord,leadWord,ht]⟩
def prefixWeight {n : ℕ} (N : Finset (Fin (2*n))) (a t : Fin (2*n)) :=
  ∏ i, kernel (leadWord N a i) t
lemma positive_off {n : ℕ} [NeZero (2*n)] {a t : Fin (2*n)} (ne : t≠a) : 0<kernel a t := by
  apply kernel_pos
  by_contra! h
  have eq : shift a t=shift a a := by rw [shift_self];omega
  exact ne (shift_inj a eq)
lemma prefix_pos {n : ℕ} [NeZero (2*n)] {N : Finset (Fin (2*n))} {a t : Fin (2*n)}
    (ha : a∈N) (ht : t∉N) : 0<prefixWeight N a t := by
  apply prod_pos
  intro i _
  apply positive_off
  intro eq
  apply ht
  rw [eq]
  unfold leadWord
  split <;> assumption
lemma prefix_zero {n : ℕ} [NeZero (2*n)] {N : Finset (Fin (2*n))} {a t : Fin (2*n)}
    (ht : t∈N) : prefixWeight N a t=0 := by
  apply prod_eq_zero (mem_univ t)
  rw [leadWord,if_pos ht,kernel_blind]
lemma product_split {n : ℕ} [NeZero (2*n)] (hn : 0<n) (q : ℕ) (hq : 0<q)
    (N : Finset (Fin (2*n))) (a t : Fin (2*n)) {s : ℕ} (le : s≤q) :
    (mass (formWord N a q s) t:ℝ) =
      (3:ℝ)^(2*n+q+1)*prefixWeight N a t*((kernel (adj a) t)^s*(kernel a t)^(q-s)) := by
  have pairs := mass_split hn hq a t le
  rw [mass_eq hn hq] at pairs
  change (3:ℝ)^(q+1)*(∏ i,kernel (splitName a q s i) t) = _ at pairs
  rw [mul_assoc] at pairs
  have prod := mul_left_cancel₀ (by positivity : (3:ℝ)^(q+1)≠0) pairs
  rw [mass_eq hn (by omega)]
  change _*(∏ i,kernel (formWord N a q s i) t)=_
  rw [Fin.prod_univ_add]
  simp only [formWord,Fin.append_left,Fin.append_right,prod,prefixWeight]
  ring
def factor {n : ℕ} (N : Finset (Fin (2*n))) (a t : Fin (2*n)) (q : ℕ) :=
  (3:ℝ)^(2*n+q+1)*prefixWeight N a t*kernel a t^q
lemma form_exp {n : ℕ} [NeZero (2*n)] (hn : 0<n) (q : ℕ) (hq : 0<q)
    {N : Finset (Fin (2*n))} {a t : Fin (2*n)}
    (ha : a∈N) (hb : adj a∈N) (ht : t∉N) {s : ℕ} (le : s≤q) :
    (mass (formWord N a q s) t:ℝ)=factor N a t q * rate n (shift a t)^s := by
  have na : t≠a := fun e => ht (e ▸ ha)
  have nb : t≠adj a := fun e => ht (e ▸ hb)
  have low := shift_other hn na nb
  have split := scaled_mass hn hq a t low le
  rw [mass_split hn hq a t le] at split
  have div : kernel (adj a) t ^ s * kernel a t ^ (q-s) = kernel a t ^ q * rate n (shift a t) ^ s := by
    apply mul_left_cancel₀ (a:=(3:ℝ)^(q+1)) (by positivity)
    simpa only [mul_assoc] using split
  rw [product_split hn q hq _ _ _ le,div]
  unfold factor
  ring
end
end PEqualNP.Outside.L_lib_2709_aux.Support

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset Matrix Submodule PEqualNP.Outside.L_lib_2709_aux.Support
noncomputable section
lemma onto_minor {U T : Type} [Fintype U] [Fintype T] [DecidableEq U]
    (A : Matrix U T ℝ) :
    Function.Surjective A.mulVecLin ↔ ∃ col : U → T, (A.submatrix id col).det ≠ 0 := by
  classical
  constructor
  · intro onto
    have span_top : span ℝ (Set.range A.col) = ⊤ := by
      rw [← Matrix.range_mulVecLin,LinearMap.range_eq_top.mpr onto]
    have h := exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
    rw [span_top,finrank_top,Module.finrank_pi] at h
    obtain ⟨b,hb,_,ind⟩ := h
    choose cols hc using hb
    let e := Fintype.equivFin U
    refine ⟨fun i => cols (e i),?_⟩
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    have eq : (A.submatrix id (fun i => cols (e i))).col = b ∘ e := by
      funext i
      exact hc (e i)
    rw [eq]
    exact ind.comp e e.injective
  · rintro ⟨col,det⟩
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
    have onto := Matrix.mulVec_surjective_iff_isUnit.mpr unit
    have all : span ℝ (Set.range (A.submatrix id col).col) = ⊤ :=
      (Matrix.range_mulVecLin _).symm.trans (LinearMap.range_eq_top.mpr onto)
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin,eq_top_iff,←all]
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨col j,rfl⟩
def augmented {p slots : ℕ} (I : Finset (Fin slots)) (row : Fin slots → Row p) :
    Matrix (Option ↥I) (Fin p) ℝ := fun j t => j.elim 1 (fun i => row i.val t)
lemma augment_none {p slots : ℕ} (I : Finset (Fin slots)) (row : Fin slots → Row p) (x : Row p) :
    ((augmented I row).mulVecLin x) none=∑ t,x t := by simp [augmented,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
lemma augment_some {p slots : ℕ} (I : Finset (Fin slots)) (row : Fin slots → Row p) (x : Row p) (i : ↥I) :
    ((augmented I row).mulVecLin x) (some i)=PEqualNP.Outside.L_lib_2709_aux.Support.read (row i.val) x := by
  simp [augmented,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,PEqualNP.Outside.L_lib_2709_aux.Support.read,mul_comm]
lemma fit_onto {p slots : ℕ} [NeZero p] (I : Finset (Fin slots)) (row : Fin slots → Row p) :
    assign I row ↔ Function.Surjective (augmented I row).mulVecLin := by
  classical
  constructor
  · intro fit y
    let u (t : Fin p) : ℝ := if t=0 then y none else 0
    let v (i : Fin slots) := if h : i∈I then y (some ⟨i,h⟩)-PEqualNP.Outside.L_lib_2709_aux.Support.read (row i) u else 0
    obtain ⟨x,zx,obs⟩ := fit v
    refine ⟨x+u,?_⟩
    rw [map_add]
    funext j
    cases j with
    | none =>
      simp only [Pi.add_apply,augment_none,zx,zero_add]
      simp [u]
    | some i =>
      simp only [Pi.add_apply,augment_some,obs i.val i.property,v,dif_pos i.property,sub_add_cancel]
  · intro onto y
    obtain ⟨x,hit⟩ := onto (fun j => j.elim 0 (fun i => y i.val))
    exact ⟨x,by simpa only [augment_none,Option.elim_none] using congrFun hit none,
      fun i hi => by simpa only [augment_some,Option.elim_some] using congrFun hit (some ⟨i,hi⟩)⟩
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset Matrix PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma zero_bound {J : Type} [Fintype J] (w b : J → ℝ) (pos : ∀ j,0<b j)
    {s : ℕ} (one : ∑ j,w j*b j^s≠0)
    (Z : Finset ℕ) (hz : ∀ q∈Z,∑ j,w j*b j^q=0) : Z.card < Fintype.card J := by
  classical
  let bs := univ.image b
  let coef (v : ℝ) := ∑ j ∈ univ.filter (fun j => b j=v),w j
  let U := bs.filter (fun v => coef v ≠ 0)
  have hsum (q : ℕ) : ∑ u : ↥U,coef u.val*u.val^q=∑ j,w j*b j^q := by
    rw [←sum_subtype U (fun _ => Iff.rfl) (fun v => coef v*v^q)]
    calc
      _ = ∑ v ∈ bs,coef v*v^q := by
        apply sum_subset (filter_subset _ _)
        intro v hv h
        have z : coef v=0 := by by_contra! ne;exact h (mem_filter.mpr ⟨hv,ne⟩)
        rw [z,zero_mul]
      _ = ∑ v ∈ bs, ∑ j ∈ univ.filter (fun j => b j=v), w j*b j^q := by
        apply sum_congr rfl
        intro v hv
        simp only [coef,sum_mul]
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = _ := sum_fiberwise_of_maps_to (fun j _ => mem_image.mpr ⟨j,mem_univ _,rfl⟩) _
  have hne : U.Nonempty := by
    by_contra! em
    apply one
    rw [←hsum]
    haveI : IsEmpty ↥U := ⟨fun i => by simpa [em] using i.property⟩
    exact sum_of_isEmpty _
  letI : Nonempty ↥U := hne.coe_sort
  have zeros := expZeros (fun u : ↥U => u.val) (fun u => coef u.val)
    (fun u => by obtain ⟨j,_,e⟩ := mem_image.mp (mem_filter.mp u.property).1; exact e ▸ pos j)
    Subtype.val_injective (fun u => (mem_filter.mp u.property).2) Z (fun q hq => (hsum q).trans (hz q hq))
  exact zeros.trans_le (by simpa [U,bs] using (card_filter_le bs (fun v => coef v≠0)).trans (card_image_le (s:=univ) (f:=b)))
lemma power_range {J : Type} [Fintype J] (w b : J → ℝ) (pos : ∀ j,0<b j)
    {s : ℕ} (one : ∑ j,w j*b j^s≠0) :
    (∃ q, 0<q ∧ q≤Fintype.card J ∧ ∑ j,w j*b j^q≠0) ∧
    ∃ M, ∀ m≥M, ∑ j,w j*b j^m≠0 := by
  classical
  constructor
  · by_contra! all
    have bad := zero_bound w b pos one (Icc 1 (Fintype.card J)) (fun q hq => all q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2)
    simpa using bad
  · let failures := {m : ℕ | ∑ j,w j*b j^m=0}
    have fin : failures.Finite := by
      by_contra inf
      obtain ⟨Z,hz,card⟩ := Set.Infinite.exists_subset_card_eq inf (Fintype.card J)
      have bound := zero_bound w b pos one Z (fun q hq => hz hq)
      omega
    obtain ⟨bound,hb⟩ := fin.bddAbove
    exact ⟨bound+1,fun m hm bad => by have le := hb (show m∈failures from bad);omega⟩
lemma power_minor {J : Type} [Fintype J] [DecidableEq J] (C B : Matrix J J ℝ)
    (pos : ∀ i j,0<B i j) {s : ℕ} (one : (Matrix.of (fun i j => C i j*(B i j)^s)).det≠0) :
    (∃ q,0<q ∧ q≤(Fintype.card J).factorial ∧ (Matrix.of (fun i j => C i j*(B i j)^q)).det≠0) ∧
      ∃ M, ∀ m≥M,(Matrix.of (fun i j => C i j*(B i j)^m)).det≠0 := by
  classical
  let w (σ : Equiv.Perm J) : ℝ := (Equiv.Perm.sign σ:ℤ) * ∏ j,C (σ j) j
  let b (σ : Equiv.Perm J) := ∏ j,B (σ j) j
  have eq (m : ℕ) : (Matrix.of (fun i j => C i j*(B i j)^m)).det = ∑ σ,w σ*b σ^m := by
    rw [Matrix.det_apply']
    apply sum_congr rfl
    intro σ _
    simp [w,b,prod_mul_distrib,prod_pow,mul_assoc]
  simp_rw [eq] at one ⊢
  simpa only [Fintype.card_perm] using power_range w b (fun σ => prod_pos (fun j _ => pos _ _)) one
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support.Bank PEqualNP.Outside.L_lib_2709_aux.Support
noncomputable section
def score {n : ℕ} (a t : Fin (2*n)) : ℝ := (mass (fun _ : Fin 1 => a) t:ℝ)
lemma score_eq {n : ℕ} [NeZero (2*n)] (hn : 0<n) (a t : Fin (2*n)) :
    score a t=9*kernel a t := by
  rw [score,mass_eq hn (by decide)]
  change _*(∏ _ : Fin 1,kernel a t)=_
  norm_num [Fin.prod_univ_one]
lemma score_pos {n : ℕ} [NeZero (2*n)] (hn : 0<n) {a t : Fin (2*n)} (ne : t≠a) : 0<score a t := by
  rw [score_eq hn]
  exact mul_pos (by norm_num) (positive_off ne)
def scale (m : ℕ) : ℝ := (3:ℝ)^(m+1)/9^m
lemma scale_pos (m : ℕ) : 0<scale m := by unfold scale;positivity
lemma word_eq {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Fin m → Fin (2*n)) (t : Fin (2*n)) : (mass w t:ℝ)=scale m * ∏ j,score (w j) t := by
  rw [mass_eq hn hm]
  simp only [score_eq hn,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  change (3:ℝ)^(m+1)*_ = scale m*((9:ℝ)^m*_)
  unfold scale
  field_simp
  rfl
def profile {n : ℕ} (N : Finset (Fin (2*n))) (a t u : Fin (2*n)) : ℝ :=
  if u∈N then score u t/score a t else 0
def classRow {n : ℕ} (N : Finset (Fin (2*n))) (a r : Fin (2*n)) (q : ℕ) : Row (2*n) := fun t =>
  if t∉N ∧ profile N a t=profile N a r then score a t^q else 0
lemma profile_iff {n : ℕ} [NeZero (2*n)] (hn : 0<n) {N : Finset (Fin (2*n))} {a t r : Fin (2*n)}
    (ha : a∈N) (ht : t∉N) (hr : r∉N) :
    profile N a t=profile N a r ↔ ∀ u∈N,score u t*score a r=score u r*score a t := by
  have pt := score_pos hn (a:=a) (t:=t) (fun e => ht (e ▸ ha))
  have pr := score_pos hn (a:=a) (t:=r) (fun e => hr (e ▸ ha))
  constructor
  · intro same u hu
    have eq := congrFun same u
    simpa [profile,hu,div_eq_div_iff pt.ne' pr.ne'] using eq
  · intro eq
    funext u
    by_cases hu : u∈N
    · simpa [profile,hu,div_eq_div_iff pt.ne' pr.ne'] using eq u hu
    · simp [profile,hu]
lemma word_off {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Fin m → Fin (2*n)) {N : Finset (Fin (2*n))} {a t : Fin (2*n)}
    (ha : a∈N) (ht : t∉N) (names : ∀ j,w j∈N) :
    (mass w t:ℝ)=scale m*(∏ j,profile N a t (w j))*score a t^m := by
  have ne := (score_pos hn (a:=a) (t:=t) (fun e => ht (e ▸ ha))).ne'
  rw [word_eq hn hm]
  simp only [profile,if_pos (names _),prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  field_simp
lemma class_detect {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Fin m → Fin (2*n)) {N : Finset (Fin (2*n))} {a : Fin (2*n)} (ha : a∈N)
    (names : univ.image w=N) (v : Row (2*n))
    (nz : PEqualNP.Outside.L_lib_2709_aux.Support.read (fun t => (mass w t:ℝ)) v≠0) :
    ∃ r∉N,PEqualNP.Outside.L_lib_2709_aux.Support.read (classRow N a r m) v≠0 := by
  classical
  by_contra! blind
  apply nz
  let V := Nᶜ
  let pr := profile N a
  let classes := V.image pr
  have wordNames (j : Fin m) : w j∈N := names ▸ mem_image_of_mem _ (mem_univ j)
  have outside : (∑ t∈V,v t*(mass w t:ℝ))=∑ t,v t*(mass w t:ℝ) := by
    apply sum_subset (subset_univ _)
    intro t _ ht
    have inn : t∈N := by simpa [V] using ht
    have killed := names_blind hn hm (fun _ : Fin 1 => w) 0 t (by simpa [names] using inn)
    simp only [killed,mul_zero]
  have regroup := sum_fiberwise_of_maps_to (s:=V) (t:=classes) (g:=pr)
    (fun t ht => mem_image_of_mem _ ht) (fun t => v t*(mass w t:ℝ))
  change (∑ t,v t*(mass w t:ℝ))=0
  rw [←outside,←regroup]
  apply sum_eq_zero
  intro c hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  have hrN : r∉N := mem_compl.mp hr
  let T := V.filter (fun t => pr t=pr r)
  have zr : (∑ t∈T,v t*score a t^m)=0 := by
    have b := blind r hrN
    unfold PEqualNP.Outside.L_lib_2709_aux.Support.read classRow at b
    simp only [mul_ite,mul_zero] at b
    rw [←sum_filter] at b
    have eq : T=univ.filter (fun t => t∉N ∧ profile N a t=profile N a r) := by ext t;simp [T,V,pr]
    rwa [eq]
  let cst := scale m * ∏ j,pr r (w j)
  calc
    _ = ∑ t∈T,cst*(v t*score a t^m) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hv,hpr⟩ := mem_filter.mp ht
      rw [word_off hn hm w ha (mem_compl.mp hv) wordNames]
      change v t*(scale m*(∏ j,pr t (w j))*_) = _
      rw [hpr]
      dsimp [cst]
      ring
    _ = 0 := by rw [←mul_sum,zr,mul_zero]
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset Matrix PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma class_time {n slots : ℕ} [NeZero (2*n)] (hn : 0<n) (I : Finset (Fin slots))
    (hi : I.card≤2*n-1) (N : Fin slots → Finset (Fin (2*n))) (a r : Fin slots → Fin (2*n))
    (ha : ∀ i, a i∈N i) {s : ℕ} (fit : assign I (fun i => classRow (N i) (a i) (r i) s)) :
    (∃ q,0<q ∧ q≤(2*n).factorial ∧ assign I (fun i => classRow (N i) (a i) (r i) q)) ∧
      ∃ M,∀ m≥M,assign I (fun i => classRow (N i) (a i) (r i) m) := by
  classical
  let row (q : ℕ) (i : Fin slots) := classRow (N i) (a i) (r i) q
  obtain ⟨col,orig⟩ := (onto_minor _).mp ((fit_onto I _).mp fit)
  let good (i : ↥I) (j : Option ↥I) := col j∉N i.val ∧ profile (N i.val) (a i.val) (col j)=profile (N i.val) (a i.val) (r i.val)
  let C : Matrix (Option ↥I) (Option ↥I) ℝ := fun i j => i.elim 1 (fun v => if good v j then 1 else 0)
  let B : Matrix (Option ↥I) (Option ↥I) ℝ := fun i j => i.elim 1 (fun v => if good v j then score (a v.val) (col j) else 1)
  have pos (i j) : 0<B i j := by
    cases i with
    | none => exact zero_lt_one
    | some v =>
      change 0<(if good v j then _ else 1)
      split
      next h => exact score_pos hn (fun e => h.1 (e ▸ ha v.val))
      next => exact zero_lt_one
  have eq (m : ℕ) : (augmented I (row m)).submatrix id col = Matrix.of (fun i j => C i j*(B i j)^m) := by
    ext i j
    cases i with
    | none => simp [augmented,C,B]
    | some v =>
      by_cases h : good v j
      · have hh := h
        dsimp only [good] at hh
        simp [augmented,submatrix,of_apply,row,C,B,classRow,h,hh]
      · have hh := h
        dsimp only [good] at hh
        simp [augmented,submatrix,of_apply,row,C,B,classRow,h,hh]
  change ((augmented I (row s)).submatrix id col).det ≠ 0 at orig
  rw [eq] at orig
  obtain ⟨⟨q,hq,bq,detq⟩,M,all⟩ := power_minor C B pos orig
  have carry (m : ℕ) (det : (Matrix.of (fun i j => C i j*(B i j)^m)).det≠0) : assign I (row m) :=
    (fit_onto I _).mpr ((onto_minor _).mpr ⟨col,by rwa [eq]⟩)
  exact ⟨⟨q,hq,bq.trans (Nat.factorial_le (by simp;omega)),carry q detq⟩,M,fun m hm => carry m (all _ hm)⟩
lemma choose_classes {n m slots : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (I : Finset (Fin slots)) (N : Fin slots → Finset (Fin (2*n))) (a : Fin slots → Fin (2*n))
    (ha : ∀ i, a i∈N i) (w : Fin slots → Fin m → Fin (2*n)) (names : ∀ i,univ.image (w i)=N i)
    (fit : assign I (fun i t => (mass (w i) t:ℝ))) :
    ∃ r : Fin slots → Fin (2*n), (∀ i∈I,r i∉N i) ∧ assign I (fun i => classRow (N i) (a i) (r i) m) := by
  classical
  let stage (k : ℕ) (r : Fin slots → Fin (2*n)) (i : Fin slots) : Row (2*n) :=
    if i.val<k then classRow (N i) (a i) (r i) m else fun t => (mass (w i) t:ℝ)
  have solve (k : ℕ) (le : k≤slots) :
      ∃ r, (∀ i∈I,i.val<k → r i∉N i) ∧ assign I (stage k r) := by
    induction k with
    | zero => exact ⟨a,by simp,by simpa [stage] using fit⟩
    | succ k ih =>
      obtain ⟨r,old,live⟩ := ih (by omega)
      let j : Fin slots := ⟨k,by omega⟩
      have stable (u) (i : Fin slots) (ne : i≠j) :
          stage (k+1) (Function.update r j u) i=stage k r i := by
        have neq : i.val≠k := fun e => ne (Fin.ext e)
        have eq : i.val<k+1 ↔ i.val<k := by omega
        simp [stage,eq,ne]
      by_cases hj : j∈I
      · obtain ⟨v,zv,obs⟩ := witness live j
        have ob := obs j hj
        simp only [stage,show ¬j.val<k from Nat.lt_irrefl k,if_neg,if_pos rfl] at ob
        obtain ⟨u,hu,nz⟩ := class_detect hn hm (w j) (ha j) (names j) v (ne_zero_of_eq_one ob)
        refine ⟨Function.update r j u,?_,?_⟩
        · intro i hi h
          by_cases eq : i=j
          · subst i;simpa using hu
          · rw [Function.update_of_ne eq]
            exact old i hi (by have : i.val≠k := fun e => eq (Fin.ext e);omega)
        · have change := change_row (j:=j) live zv (fun i hi ne => by simpa [ne] using obs i hi) nz
          apply agree_rows _ change
          intro i hi
          by_cases eq : i=j
          · subst i;simp [stage,j]
          · rw [stable u i eq,Function.update_of_ne eq]
      · refine ⟨Function.update r j (a j),?_,?_⟩
        · intro i hi h
          have ne : i≠j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne ne]
          exact old i hi (by have : i.val≠k := fun e => ne (Fin.ext e);omega)
        · exact agree_rows (fun i hi => (stable _ i (fun e => hj (e ▸ hi))).symm) live
  obtain ⟨r,hr,fit'⟩ := solve slots le_rfl
  exact ⟨r,fun i hi => hr i hi i.isLt,agree_rows (fun i _ => by simp [stage,i.isLt]) fit'⟩
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma eventually_separate {A B u v : ℝ} (a : 0<A) (b : 0<B) (pu : 0<u) (pv : 0<v)
    (dif : A≠B ∨ u≠v) : ∃ M : ℕ,∀ e≥M,A*u^e≠B*v^e := by
  let w (i : Bool) : ℝ := if i then A else -B
  let c (i : Bool) : ℝ := if i then u else v
  have eq (q : ℕ) : (∑ i,w i*c i^q)=A*u^q-B*v^q := by simp [Fintype.sum_bool,w,c];ring
  have one : ∃ s : ℕ,(∑ i,w i*c i^s)≠0 := by
    by_cases h : A=B
    · obtain une := dif.resolve_left (not_ne_iff.mpr h)
      refine ⟨1,?_⟩
      rw [eq,pow_one,pow_one,sub_ne_zero]
      exact fun e => une (mul_left_cancel₀ a.ne' (h ▸ e))
    · exact ⟨0,by rw [eq];simpa only [pow_zero,mul_one,sub_ne_zero] using h⟩
  obtain ⟨s,hs⟩ := one
  obtain ⟨M,hm⟩ := (power_range w c (fun i => by cases i <;> assumption) hs).2
  exact ⟨M,fun e he => sub_ne_zero.mp ((eq e) ▸ hm e he)⟩
def gains {n : ℕ} (N : Finset (Fin (2*n))) (a t : Fin (2*n)) (word : List (Fin (2*n))) :=
  (word.map (profile N a t)).prod
lemma gain_pos {n : ℕ} [NeZero (2*n)] (hn : 0<n) {N : Finset (Fin (2*n))} {a t : Fin (2*n)}
    (ha : a∈N) (ht : t∉N) (word : List (Fin (2*n))) (letters : ∀ j∈word,j∈N) : 0<gains N a t word := by
  unfold gains
  apply List.prod_pos
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have inn := letters j hj
  simp only [profile,if_pos inn]
  exact div_pos (score_pos hn (fun e => ht (e ▸ inn))) (score_pos hn (fun e => ht (e ▸ ha)))
lemma separating {n : ℕ} [NeZero (2*n)] (hn : 0<n) (N : Finset (Fin (2*n))) {a : Fin (2*n)} (ha : a∈N) :
    ∃ word : List (Fin (2*n)), (∀ j∈word,j∈N) ∧ ∀ t∉N,∀ u∉N,
      gains N a t word=gains N a u word → profile N a t=profile N a u := by
  classical
  have build (S : Finset (Fin (2*n))) (sub : S⊆N) :
      ∃ w : List (Fin (2*n)), (∀ j∈w,j∈N) ∧ ∀ t∉N,∀ u∉N,
        gains N a t w=gains N a u w → ∀ j∈S,profile N a t j=profile N a u j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨w,hw,dist⟩ := ih (fun v hv => sub (mem_insert_of_mem hv))
      have jN : j∈N := sub (mem_insert_self _ _)
      let G (t : Fin (2*n)) := gains N a t w
      let C (t : Fin (2*n)) := profile N a t j
      have bounds (t u : Fin (2*n)) : ∃ M : ℕ, ∀ e≥M, t∉N → u∉N →
          G t*C t^e=G u*C u^e → G t=G u ∧ C t=C u := by
        by_cases ht : t∈N
        · exact ⟨0,by simp [ht]⟩
        by_cases hu : u∈N
        · exact ⟨0,by simp [hu]⟩
        by_cases ok : G t=G u ∧ C t=C u
        · exact ⟨0,fun _ _ _ _ _ => ok⟩
        have pos (v : Fin (2*n)) (hv : v∉N) : 0<C v := by
          simp only [C,profile,if_pos jN]
          exact div_pos (score_pos hn (fun e => hv (e ▸ jN))) (score_pos hn (fun e => hv (e ▸ ha)))
        obtain ⟨M,hM⟩ := eventually_separate (gain_pos hn ha ht w hw) (gain_pos hn ha hu w hw)
          (pos _ ht) (pos _ hu) (not_and_or.mp ok)
        exact ⟨M,fun e he _ _ same => (hM e he same).elim⟩
      choose bound hb using bounds
      let e := ∑ t,∑ u,bound t u
      have large (t u) : bound t u≤e := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ u)).trans
        (single_le_sum (f:=fun z => ∑ u,bound z u) (fun _ _ => Nat.zero_le _) (mem_univ t))
      refine ⟨w++List.replicate e j,?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with l|r
        · exact hw _ l
        · exact (List.eq_of_mem_replicate r) ▸ jN
      · intro t ht u hu h
        have calcG (v : Fin (2*n)) : gains N a v (w++List.replicate e j)=G v*C v^e := by
          simp [G,C,gains,List.prod_replicate]
        rw [calcG,calcG] at h
        obtain ⟨hg,hc⟩ := hb t u e (large t u) ht hu h
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact hc
        · exact dist _ ht _ hu hg z hz
  obtain ⟨w,hw,inj⟩ := build N (subset_refl _)
  refine ⟨w,hw,fun t ht u hu same => ?_⟩
  funext j
  by_cases hj : j∈N
  · exact inj _ ht _ hu same _ hj
  · simp [profile,hj]
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
def nameList {p : ℕ} (N : Finset (Fin p)) (a : Fin p) := List.ofFn (leadWord N a)
lemma prefix_names {p : ℕ} {N : Finset (Fin p)} {a : Fin p} (ha : a∈N) (t : Fin p) :
    t∈nameList N a ↔ t∈N := by
  rw [nameList,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    unfold leadWord
    split <;> assumption
  · intro ht
    exact ⟨t,by simp [leadWord,ht]⟩
lemma encode_list {A : Type} (L : List A) {m : ℕ} (len : L.length=m) : ∃ w : Fin m → A,List.ofFn w=L := by
  subst m
  exact ⟨L.get,List.ofFn_get L⟩
lemma build_word {n : ℕ} [NeZero (2*n)] (hn : 0<n) {m : ℕ} (hm : 0<m)
    (N : Finset (Fin (2*n))) {a : Fin (2*n)} (ha : a∈N) (B : List (Fin (2*n))) (letters : ∀ j∈B,j∈N)
    (s : ℕ) (room : 2*n+s*B.length≤m) :
    ∃ w : Fin m → Fin (2*n), univ.image w=N ∧ ∀ t∉N,
      (mass w t:ℝ) = (scale m*gains N a t (nameList N a)*score a t^m)*(gains N a t B)^s := by
  classical
  let pad := m-(2*n+s*B.length)
  let rep := (List.replicate s B).flatten
  let L := nameList N a ++ rep ++ List.replicate pad a
  have rlen : rep.length = s*B.length := by simp [rep,List.length_flatten,Nat.mul_comm]
  have len : L.length=m := by simp [L,nameList,rlen,pad];omega
  obtain ⟨w,encode⟩ := encode_list L len
  have names : univ.image w=N := by
    ext t
    have lt : t∈L ↔ t∈N := by
      simp only [L,List.mem_append,prefix_names ha]
      constructor
      · rintro ((h|h)|h)
        · exact h
        · obtain ⟨q,hq,inn⟩ := List.mem_flatten.mp h
          have eq := List.eq_of_mem_replicate hq
          exact letters _ (eq ▸ inn)
        · exact List.eq_of_mem_replicate h ▸ ha
      · exact fun h => Or.inl (Or.inl h)
    rw [←encode,List.mem_ofFn] at lt
    simpa using lt
  refine ⟨w,names,?_⟩
  intro t ht
  have each (i : Fin m) : w i∈N := names ▸ mem_image_of_mem _ (mem_univ i)
  rw [word_off hn hm w ha ht each]
  have prod : (∏ j,profile N a t (w j))=gains N a t L := by
    rw [gains,←encode,List.map_ofFn,List.prod_ofFn]
    rfl
  have pa : profile N a t a=1 := by
    simp [profile,ha,(score_pos hn (a:=a) (t:=t) (fun e => ht (e ▸ ha))).ne']
  have blocks : gains N a t rep=(gains N a t B)^s := by
    simp [rep,gains,List.map_flatten,List.prod_flatten,List.prod_replicate,Function.comp_def]
  have calcL : gains N a t L=gains N a t (nameList N a)*gains N a t rep := by
    simp [L,gains,pa,List.prod_replicate]
  rw [prod,calcL,blocks]
  ring
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma grouped_zeros {T : Type} [DecidableEq T] (V : Finset T) (w b : T → ℝ)
    (pos : ∀ t∈V,0<b t) {r : T} (hr : r∈V) (nz : ∑ t∈V.filter (fun t => b t=b r),w t≠0)
    (Z : Finset ℕ) (hz : ∀ q∈Z,∑ t∈V,w t*b t^q=0) : Z.card<V.card := by
  classical
  let vals := V.image b
  let c (v : ℝ) := ∑ t∈V.filter (fun t => b t=v),w t
  let S := vals.filter (fun v => c v≠0)
  have hne : b r∈S := mem_filter.mpr ⟨mem_image_of_mem _ hr,nz⟩
  letI : Nonempty ↥S := ⟨⟨b r,hne⟩⟩
  have eq (q : ℕ) : ∑ v : ↥S,c v.val*v.val^q=∑ t∈V,w t*b t^q := by
    rw [←sum_subtype S (fun _ => Iff.rfl) (fun v => c v*v^q)]
    calc
      _ = ∑ v∈vals,c v*v^q := by
        apply sum_subset (filter_subset _ _)
        intro v hv h
        have z : c v=0 := by by_contra! ne;exact h (mem_filter.mpr ⟨hv,ne⟩)
        rw [z,zero_mul]
      _ = ∑ v∈vals,∑ t∈V.filter (fun t => b t=v),w t*b t^q := by
        apply sum_congr rfl
        intro v _
        simp only [c,sum_mul]
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]
      _ = _ := sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _
  have bound := expZeros (fun v : ↥S => v.val) (fun v => c v.val)
    (fun v => by obtain ⟨t,ht,e⟩ := mem_image.mp (mem_filter.mp v.property).1;exact e ▸ pos t ht)
    Subtype.val_injective (fun v => (mem_filter.mp v.property).2) Z (fun q hq => (eq q).trans (hz q hq))
  exact bound.trans_le (by simpa only [Fintype.card_coe] using (card_filter_le vals (fun v => c v≠0)).trans (card_image_le (s:=V) (f:=b)))
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma avoid_bound {n m q : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (N : Finset (Fin (2*n))) {a : Fin (2*n)} (ha : a∈N) (B : List (Fin (2*n))) (letters : ∀ j∈B,j∈N)
    (sep : ∀ t∉N,∀ u∉N,gains N a t B=gains N a u B → profile N a t=profile N a u)
    (w : Fin q → Fin m → Fin (2*n)) (names : ∀ s,univ.image (w s)=N)
    (formula : ∀ s t,t∉N → (mass (w s) t:ℝ) =
      (scale m*gains N a t (nameList N a)*score a t^m)*(gains N a t B)^s.val)
    {r : Fin (2*n)} (hr : r∉N) (v : Row (2*n))
    (nz : PEqualNP.Outside.L_lib_2709_aux.Support.read (classRow N a r m) v≠0) :
    (univ.filter (fun s : Fin q => PEqualNP.Outside.L_lib_2709_aux.Support.read (fun t => (mass (w s) t:ℝ)) v=0)).card<2*n := by
  classical
  let V := Nᶜ
  let rate (t : Fin (2*n)) := gains N a t B
  let coef (t : Fin (2*n)) := v t*(scale m*gains N a t (nameList N a)*score a t^m)
  let F := V.filter (fun t => rate t=rate r)
  have cls (t) (ht : t∈V) (eq : rate t=rate r) : profile N a t=profile N a r :=
    sep t (mem_compl.mp ht) r hr eq
  have eqF : F=univ.filter (fun t => t∉N ∧ profile N a t=profile N a r) := by
    ext t
    simp only [F,V,mem_filter,mem_compl,mem_univ,true_and]
    refine and_congr_right (fun h => ⟨fun e => sep t h _ hr e,fun e => ?_⟩)
    simp [rate,gains,e]
  have nonzero : (∑ t∈F,coef t)≠0 := by
    have h' := nz
    unfold PEqualNP.Outside.L_lib_2709_aux.Support.read classRow at h'
    simp only [mul_ite,mul_zero] at h'
    rw [←sum_filter,←eqF] at h'
    have ppos := gain_pos hn ha hr (nameList N a) (fun t ht => (prefix_names ha t).mp ht)
    have eq : ∑ t∈F,coef t=(scale m*gains N a r (nameList N a))*(∑ t∈F,v t*score a t^m) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      obtain ⟨ht,eq⟩ := mem_filter.mp ht
      have prof := cls t ht eq
      simp only [coef,gains,prof]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (scale_pos m).ne' ppos.ne') h'
  let bad := univ.filter (fun s : Fin q => PEqualNP.Outside.L_lib_2709_aux.Support.read (fun t => (mass (w s) t:ℝ)) v=0)
  have zeros (e) (he : e∈bad.image Fin.val) : ∑ t∈V,coef t*rate t^e=0 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    have ob := (mem_filter.mp hs).2
    change (∑ t,v t*(mass (w s) t:ℝ))=0 at ob
    calc
      _ = ∑ t∈V,v t*(mass (w s) t:ℝ) := by
        apply sum_congr rfl
        intro t ht
        rw [formula _ _ (mem_compl.mp ht)]
        simp [rate,coef,mul_assoc]
      _ = ∑ t,v t*(mass (w s) t:ℝ) := by
        apply sum_subset (subset_univ _)
        intro t _ ht
        have inn : t∈N := by simpa [V] using ht
        have killed := names_blind hn hm w s t (by rwa [names s])
        rw [killed,mul_zero]
      _ = 0 := ob
  have bound := grouped_zeros V coef rate (fun t ht => gain_pos hn ha (mem_compl.mp ht) B letters)
    (mem_compl.mpr hr) nonzero _ zeros
  rw [card_image_of_injective _ Fin.val_injective] at bound
  exact bound.trans_le (by simpa using card_le_univ V)
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
abbrev Small (p slots : ℕ) := {I : Finset (Fin slots) // I.card≤p-1}
def criterion {n slots : ℕ} (N : Fin slots → Finset (Fin (2*n))) (a : Fin slots → Fin (2*n)) :=
  (2*n=2 → Function.Injective N) ∧ ∀ I : Small (2*n) slots, ∃ q : ℕ,0<q ∧ q≤(2*n).factorial ∧
    ∃ r : Fin slots → Fin (2*n), (∀ i∈I.val,r i∉N i) ∧ assign I.val (fun i => classRow (N i) (a i) (r i) q)
def physical {n slots : ℕ} (N : Fin slots → Finset (Fin (2*n))) (m : ℕ) :=
  ∃ w : Fin slots → Fin m → Fin (2*n),Function.Injective w ∧ (∀ i,univ.image (w i)=N i) ∧
    ∀ I : Small (2*n) slots,assign I.val (fun i t => (mass (w i) t:ℝ))
lemma inject_words {n slots m : ℕ} (hn : 0<n) (N : Fin slots → Finset (Fin (2*n)))
    (special : 2*n=2 → Function.Injective N) (w : Fin slots → Fin m → Fin (2*n))
    (names : ∀ i,univ.image (w i)=N i)
    (fit : ∀ I : Small (2*n) slots,assign I.val (fun i t => (mass (w i) t:ℝ))) : Function.Injective w := by
  classical
  intro i j same
  by_cases two : 2*n=2
  · apply special two
    rw [←names i,←names j,same]
  · by_contra diff
    let I : Finset (Fin slots) := {i,j}
    have ci : I.card≤2 := by simp [I,diff]
    obtain ⟨v,_,obs⟩ := fit ⟨I,by omega⟩ (fun u => if u=i then 1 else 0)
    have L := obs i (by simp [I])
    have R := obs j (by simp [I])
    dsimp only at L R
    rw [same] at L
    simp at L
    simp only [if_neg (Ne.symm diff)] at R
    linarith
lemma sufficient {n slots : ℕ} [NeZero (2*n)] (hn : 0<n) (N : Fin slots → Finset (Fin (2*n)))
    (a : Fin slots → Fin (2*n)) (ha : ∀ i,a i∈N i) (test : criterion N a) :
    ∃ M : ℕ,∀ m, M≤m → physical N m := by
  classical
  let p := 2*n
  let Q := 2^slots*p+1
  have Qpos : 0<Q := by dsimp [Q];omega
  letI : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨two,H⟩ := test
  choose q hq bq rep member init using H
  choose bound atAll using fun I : Small p slots =>
    (class_time hn I.val I.property N a (rep I) ha (init I)).2
  choose B letters sep using fun i => separating hn (N i) (ha i)
  let total := ∑ i,(B i).length
  let caps := ∑ I,bound I
  refine ⟨1+caps+p+Q*total,?_⟩
  intro m room
  have hm : 0<m := by omega
  have roomI (I : Small p slots) : bound I≤m := by
    have : bound I≤caps := single_le_sum (fun i _ => Nat.zero_le (bound i)) (mem_univ I)
    omega
  have roomW (i : Fin slots) (s : Fin Q) : p+s.val*(B i).length≤m := by
    have le : (B i).length≤total := single_le_sum (fun i _ => Nat.zero_le (B i).length) (mem_univ i)
    have h := Nat.mul_le_mul s.isLt.le le
    omega
  choose words names formula using fun i (s : Fin Q) => build_word hn hm (N i) (ha i) (B i) (letters i) s.val (roomW i s)
  let row (i : Fin slots) (s : Fin Q) : Row p := fun t => (mass (words i s) t:ℝ)
  let seed (I : Small p slots) (i : Fin slots) := classRow (N i) (a i) (rep I i) m
  let stage (I : Small p slots) (k : ℕ) (s : Fin slots → Fin Q) (i : Fin slots) :=
    if i.val<k then row i (s i) else seed I i
  have solve (k : ℕ) (hk : k≤slots) : ∃ s,∀ I : Small p slots,assign I.val (stage I k s) := by
    induction k with
    | zero =>
      exact ⟨fun _ => 0,fun I => by simpa [stage,seed] using atAll I m (roomI I)⟩
    | succ k ih =>
      obtain ⟨s,old⟩ := ih (by omega)
      let j : Fin slots := ⟨k,by omega⟩
      choose v zv obs using (fun I : Small p slots => witness (old I) j)
      let forbid (I : Small p slots) := if j∈I.val then
        univ.filter (fun u => PEqualNP.Outside.L_lib_2709_aux.Support.read (row j u) (v I)=0) else ∅
      have little (I : Small p slots) : (forbid I).card≤p := by
        dsimp only [forbid]
        split
        next hj =>
          have ob := obs I j hj
          have sr : stage I k s j=seed I j := by simp [stage,j]
          rw [sr,if_pos rfl] at ob
          exact (avoid_bound hn hm (N j) (ha j) (B j) (letters j) (sep j)
            (words j) (names j) (formula j) (member I j hj) (v I) (ne_zero_of_eq_one ob)).le
        next => simp
      let blocked := univ.biUnion forbid
      have limit : blocked.card<Q := by
        have gc : Fintype.card (Small p slots)≤2^slots := by
          simpa [Small] using Fintype.card_le_of_injective (Subtype.val : Small p slots → Finset (Fin slots)) Subtype.val_injective
        calc
          blocked.card ≤ ∑ I,(forbid I).card := card_biUnion_le
          _ ≤ ∑ _I : Small p slots,p := sum_le_sum (fun I _ => little I)
          _ = Fintype.card (Small p slots)*p := by simp
          _ ≤ 2^slots*p := Nat.mul_le_mul_right _ gc
          _ < Q := Nat.lt_succ_self _
      obtain ⟨u,_,free⟩ := exists_mem_notMem_of_card_lt_card (s:=blocked) (t:=univ) (by simpa using limit)
      let next := Function.update s j u
      refine ⟨next,fun I => ?_⟩
      have stable (i : Fin slots) (ne : i≠j) : stage I (k+1) next i=stage I k s i := by
        have dif : i.val≠k := fun e => ne (Fin.ext e)
        have eq : i.val<k+1 ↔ i.val<k := by omega
        simp [stage,eq,next,ne]
      by_cases hj : j∈I.val
      · have nz : PEqualNP.Outside.L_lib_2709_aux.Support.read (row j u) (v I)≠0 := by
          intro z
          apply free
          exact mem_biUnion.mpr ⟨I,mem_univ _,by simp [forbid,hj,z]⟩
        have change := change_row (j:=j) (old I) (zv I) (fun i hi ne => by simpa [ne] using obs I i hi) nz
        apply agree_rows _ change
        intro i hi
        by_cases eq : i=j
        · subst i;simp [stage,j,next]
        · rw [stable i eq,Function.update_of_ne eq]
      · exact agree_rows (fun i hi => (stable i (fun e => hj (e ▸ hi))).symm) (old I)
  obtain ⟨s,hs⟩ := solve slots le_rfl
  let word (i : Fin slots) := words i (s i)
  have fits (I : Small p slots) : assign I.val (fun i t => (mass (word i) t:ℝ)) :=
    agree_rows (fun i _ => by simp only [stage,if_pos i.isLt];rfl) (hs I)
  exact ⟨word,inject_words hn N two word (fun i => names i _) fits,fun i => names i _,fits⟩
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open Finset PEqualNP.Outside.L_lib_2709_aux.Support PEqualNP.Outside.L_lib_2709_aux.Support.Bank
noncomputable section
lemma forward {n m slots : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (N : Fin slots → Finset (Fin (2*n))) (a : Fin slots → Fin (2*n)) (ha : ∀ i,a i∈N i)
    (real : physical N m) : criterion N a := by
  classical
  obtain ⟨w,inj,names,fit⟩ := real
  constructor
  · intro two
    have hallN : hall N := necessary (rows:=fun i t => (mass (w i) t:ℝ))
      (fun i t ht => names_blind hn hm w i t (by rwa [names i])) (fun I hi => fit ⟨I,hi⟩)
    intro i j same
    apply inj
    funext z
    obtain ⟨rep,_,out⟩ := matching hallN (I:={i}) (by simp;omega)
    let t := rep ⟨i,by simp⟩
    have ht : t∉N i := out ⟨i,by simp⟩
    have h₁ : w i z≠t := fun e => ht (e ▸ (names i ▸ mem_image_of_mem _ (mem_univ z)))
    have h₂ : w j z≠t := fun e => ht (same ▸ e ▸ (names j ▸ mem_image_of_mem _ (mem_univ z)))
    apply Fin.ext
    have va := (w i z).isLt
    have vb := (w j z).isLt
    have vc := t.isLt
    have na : (w i z).val≠t.val := fun e => h₁ (Fin.ext e)
    have nb : (w j z).val≠t.val := fun e => h₂ (Fin.ext e)
    omega
  · intro I
    obtain ⟨r,out,fitr⟩ := choose_classes hn hm I.val N a ha w names (fit I)
    obtain ⟨q,hq,bq,hfit⟩ := (class_time hn I.val I.property N a r ha fitr).1
    exact ⟨q,hq,bq,r,out,hfit⟩
end
end PEqualNP.Outside.L_lib_2709_aux

namespace PEqualNP.Outside.L_lib_2709_aux
open PEqualNP.Outside.L_lib_2709_aux.Support.Bank.Ladder PEqualNP.Outside.L_lib_2709_aux.Support.Bank Finset
noncomputable def postedOne (k length : ℕ) :
    (Fin (length+1) → Fin (2*(k+1))) → Fin (2*(k+1)) → ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let m := length+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let raw := fun (word : Fin m → Fin p) (t : Fin p) =>
    let Y := bottom (m)
    let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < m,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
  raw
lemma itePosted {A : Type} (p : Prop) (d e : Decidable p) : @ite A p d = @ite A p e :=
  congrArg (fun v => @ite A p v) (Subsingleton.elim d e)
lemma countingPosted {A : Type} (P Q : A → Prop) (p : DecidablePred P) (q : DecidablePred Q)
    (u v : Fintype A) (h : ∀ x, P x ↔ Q x) :
    (@Finset.filter A P p (@Finset.univ A u)).card = (@Finset.filter A Q q (@Finset.univ A v)).card := by
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  rw [@Finset.mem_filter A P p, @Finset.mem_filter A Q q]
  exact and_congr (iff_of_true (@Finset.mem_univ _ u _) (@Finset.mem_univ _ v _)) (h x)
set_option maxHeartbeats 1600000 in
lemma postedOne_eq (k length : ℕ) (w : Fin (length+1) → Fin (2*(k+1))) (t : Fin (2*(k+1))) :
    postedOne k length w t = mass w t := by
  classical
  unfold postedOne mass
  apply countingPosted
  intro f
  simp only [proper,marked,alive,topY,atS,requested,riseAt,off,step,topMark,bottomMark]
  simp (config := { singlePass := true }) only [winding_normalize_ite]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro some i
    have H := some i.val i.isLt
    simp only [riseAt,step,atS,off,topY,ofNat_fin_val] at H ⊢
    first | exact H | (convert! H using 1 <;> congr! 16 <;> exact itePosted _ _ _)
  · intro some i hi
    have e : Fin.ofNat (length+1) i = (⟨i,hi⟩ : Fin (length+1)) := Fin.ext (Nat.mod_eq_of_lt hi)
    have H := some ⟨i,hi⟩
    simp only [riseAt,step,atS,off,topY,e,Fin.val_mk] at H ⊢
    first | exact H | (convert! H using 1 <;> congr! 16 <;> exact itePosted _ _ _)
end PEqualNP.Outside.L_lib_2709_aux

open PEqualNP.Outside.L_lib_2709_aux PEqualNP.Outside.L_lib_2709_aux.Support.Bank PEqualNP.Outside.L_lib_2709_aux.Support in
theorem PEqualNP.Outside.L_lib_2709 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k slots : Nat,
  let n := k+1
  let p := 2*n
  ∀ (names : Fin slots → Finset (Fin p)) (anchor : Fin slots → Fin p),
    (∀ i, anchor i ∈ names i) →
    let h := 3*n
    let bottom := fun (i : Nat) => 1+i*(h+1)
    let mass := fun (ell : Nat) (word : Fin (ell+1) → Fin p) (t : Fin p) =>
      let m := ell+1
      let Y := bottom (m)
      let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
      let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
      let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
        let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
        (∀ x ≤ 4, ∀ y ≤ Y,
          (¬ live x y → c x y = 0) ∧
          (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
            (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
        (∀ x ≤ 4, x ≠ 2 →
          let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
          let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
          c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
        (∀ i < m,
          let y := bottom i
          let rise :=
            (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
              step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
            (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
              step (c 1 (y+j)) (c 1 (y+j+1))))
          rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
      (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
    let one := fun (a t : Fin p) => mass 0 (fun _ => a) t
    let rowTest := fun (I : Finset (Fin slots)) (rows : Fin slots → Fin p → ℝ) =>
      ∀ y : Fin slots → ℝ, ∃ x : Fin p → ℝ, (∑ t, x t) = 0 ∧
        ∀ i ∈ I, (∑ t, rows i t * x t) = y i
    let criterion := (p = 2 → Function.Injective names) ∧
      ∀ I : Finset (Fin slots), I.card ≤ p-1 →
        ∃ q : Nat, 0 < q ∧ q ≤ Nat.factorial p ∧ ∃ r : Fin slots → Fin p,
          (∀ i ∈ I, r i ∉ names i) ∧ rowTest I (fun i t =>
            if t ∉ names i ∧ ∀ a ∈ names i,
              one a t * one (anchor i) (r i) = one a (r i) * one (anchor i) t
            then (one (anchor i) t : ℝ)^q else 0)
    let realizable := fun (ell : Nat) =>
      ∃ word : Fin slots → (Fin (ell+1) → Fin p), Function.Injective word ∧
        (∀ i, Finset.univ.image (word i) = names i) ∧
        ∀ I : Finset (Fin slots), I.card ≤ p-1 →
          rowTest I (fun i t => (mass ell (word i) t : ℝ))
    (∀ ell, realizable ell → criterion) ∧
      (criterion → ∃ M : Nat, ∀ ell : Nat, M ≤ ell+1 → realizable ell)) := by
  intro k slots n p N a anchors h bottom raw one rowTest finiteTest realizable
  letI : NeZero (2*n) := ⟨by dsimp [n];omega⟩
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hn : 0<n := Nat.zero_lt_succ k
  have raw_eq (ell : ℕ) (w : Fin (ell+1) → Fin p) (t : Fin p) : raw ell w t=postedOne k ell w t := rfl
  have one_eq (b t : Fin p) : (one b t:ℝ)=score b t := by
    change (raw 0 (fun _ => b) t:ℝ)=_
    exact congrArg (fun z : ℕ => (z:ℝ)) ((raw_eq 0 (fun _ => b) t).trans (postedOne_eq k 0 (fun _ => b) t))
  have rt (I : Finset (Fin slots)) (rows : Fin slots → Fin p → ℝ) :
      rowTest I rows ↔ assign I rows := by
    simp only [rowTest,assign,PEqualNP.Outside.L_lib_2709_aux.Support.read,mul_comm]
  let postedRow (q : ℕ) (r : Fin slots → Fin p) (i : Fin slots) (t : Fin p) : ℝ :=
    if t∉N i ∧ ∀ b∈N i,one b t*one (a i) (r i)=one b (r i)*one (a i) t then (one (a i) t:ℝ)^q else 0
  have equalRow (q : ℕ) (r : Fin slots → Fin p) (i : Fin slots) (hr : r i∉N i) :
      postedRow q r i=classRow (N i) (a i) (r i) q := by
    funext t
    by_cases ht : t∈N i
    · simp [postedRow,classRow,ht]
    · have prof := profile_iff hn (anchors i) ht hr
      simp only [←one_eq,←Nat.cast_mul,Nat.cast_inj] at prof
      unfold postedRow classRow
      by_cases same : profile (N i) (a i) t=profile (N i) (a i) (r i)
      · rw [if_pos ⟨ht,prof.mp same⟩,if_pos ⟨ht,same⟩,one_eq]
      · rw [if_neg (fun hh => same (prof.mpr hh.2)),if_neg (fun hh => same hh.2)]
  have tests (I : Finset (Fin slots)) (q : ℕ) (r : Fin slots → Fin p) (valid : ∀ i∈I,r i∉N i) :
      rowTest I (postedRow q r) ↔ assign I (fun i => classRow (N i) (a i) (r i) q) := by
    rw [rt]
    exact ⟨agree_rows (fun i hi => equalRow q r i (valid i hi)),
      agree_rows (fun i hi => (equalRow q r i (valid i hi)).symm)⟩
  have criterion_eq : finiteTest ↔ criterion N a := by
    constructor
    · rintro ⟨two,H⟩
      refine ⟨two,fun I => ?_⟩
      obtain ⟨q,hq,bq,r,valid,ok⟩ := H I.val I.property
      exact ⟨q,hq,bq,r,valid,(tests _ _ r valid).mp ok⟩
    · rintro ⟨two,H⟩
      refine ⟨two,fun I hi => ?_⟩
      obtain ⟨q,hq,bq,r,valid,ok⟩ := H ⟨I,hi⟩
      exact ⟨q,hq,bq,r,valid,(tests _ _ r valid).mpr ok⟩
  have phy (ell : ℕ) : realizable ell ↔ physical N (ell+1) := by
    have rows (w : Fin slots → Fin (ell+1) → Fin p) (I : Finset (Fin slots)) :
        rowTest I (fun i t => (raw ell (w i) t:ℝ)) ↔ assign I (fun i t => (mass (w i) t:ℝ)) := by
      rw [rt]
      simp only [raw_eq,postedOne_eq]
      rfl
    constructor
    · rintro ⟨w,inj,names,fit⟩
      refine ⟨w,inj,?_,fun I => (rows w I.val).mp (fit I.val I.property)⟩
      simpa only [Finset.ext_iff,Finset.mem_image,Finset.mem_univ,true_and] using names
    · rintro ⟨w,inj,names,fit⟩
      refine ⟨w,inj,?_,fun I hi => (rows w I).mpr (fit ⟨I,hi⟩)⟩
      simpa only [Finset.ext_iff,Finset.mem_image,Finset.mem_univ,true_and] using names
  constructor
  · exact fun ell hw => criterion_eq.mpr (forward hn (Nat.zero_lt_succ ell) N a anchors ((phy ell).mp hw))
  · intro good
    obtain ⟨M,all⟩ := sufficient hn N a anchors (criterion_eq.mp good)
    exact ⟨M,fun ell large => (phy ell).mpr (all _ large)⟩
