import PEqualNP.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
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

namespace PEqualNP.Outside.L_lib_2668_aux.Split.Ladder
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

end PEqualNP.Outside.L_lib_2668_aux.Split.Ladder

namespace PEqualNP.Outside.L_lib_2668_aux.Split.Descartes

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

end PEqualNP.Outside.L_lib_2668_aux.Split.Descartes

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Descartes in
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

end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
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
  have bound := PEqualNP.Outside.L_lib_2668_aux.Split.positive_roots P hP
  omega
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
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
end PEqualNP.Outside.L_lib_2668_aux.Split

namespace PEqualNP.Outside.L_lib_2668_aux.Split
open PEqualNP.Outside.L_lib_2668_aux.Split.Ladder Finset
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
end PEqualNP.Outside.L_lib_2668_aux.Split


namespace PEqualNP.Outside.L_lib_2668_aux

open Finset Module PEqualNP.Outside.L_lib_2668_aux.Split

noncomputable def sumLinear (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j,x j
  map_add' x y := by simp [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' r x := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

noncomputable abbrev Bal (p : ℕ) := LinearMap.ker (sumLinear p)
noncomputable abbrev Form (p : ℕ) := Module.Dual ℝ (Bal p)

lemma bal_sum {p : ℕ} (x : Bal p) : ∑ j,x.val j=0 := x.property

lemma bal_dim {p : ℕ} [NeZero p] : finrank ℝ (Bal p)=p-1 := by
  classical
  have surj : Function.Surjective (sumLinear p) := by
    intro y
    let t : Fin p := ⟨0,NeZero.pos p⟩
    refine ⟨Pi.single t y,?_⟩
    change (∑ j,Pi.single t y j)=y
    simp [Pi.single_apply]
  have h := (sumLinear p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,Module.finrank_pi,Fintype.card_fin] at h
  change 1 + finrank ℝ (Bal p) = p at h
  omega

noncomputable def coord {p : ℕ} (t : Fin p) : Form p where
  toFun x := x.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def diff {p : ℕ} (a b : Fin p) : Bal p := by
  classical
  let left : Fin p → ℝ := Pi.single a 1
  let right : Fin p → ℝ := Pi.single b 1
  refine ⟨left-right,?_⟩
  change (∑ j : Fin p, (left j-right j))=0
  simp [left,right,Finset.sum_sub_distrib,Pi.single_apply]

lemma diff_a {p : ℕ} {a b : Fin p} (ne : a≠b) : (diff a b).val a=1 := by
  classical
  simp [diff,Pi.single_apply,ne]

lemma diff_b {p : ℕ} {a b : Fin p} (ne : a≠b) : (diff a b).val b=(-1:ℝ) := by
  classical
  simp [diff,Pi.single_apply,ne.symm]

lemma diff_off {p : ℕ} {a b t : Fin p} (ha : t≠a) (hb : t≠b) : (diff a b).val t=0 := by
  classical
  simp [diff,Pi.single_apply,ha,hb]

lemma adj_ne {p : ℕ} [NeZero p] (hp : 1<p) (a : Fin p) : a≠adj a := by
  intro e
  have h0 := shift_self a
  have h1 := shift_adj hp a
  rw [←e,h0] at h1
  omega

lemma adj_twice_ne {p : ℕ} [NeZero p] (hp : 2<p) (a : Fin p) : adj (adj a)≠a := by
  intro e
  have h := congrArg (fun j : Fin p => (j.val:ZMod p)) e
  rw [adj_cast,adj_cast] at h
  have two : (2:ZMod p)=0 := by linear_combination h
  have v := congrArg ZMod.val two
  rw [←Nat.cast_two,ZMod.val_natCast_of_lt hp,ZMod.val_zero] at v
  omega

noncomputable def wall {p : ℕ} [NeZero p] (a : Fin p) : Submodule ℝ (Form p) :=
  LinearMap.ker (Module.Dual.eval ℝ (Bal p) (diff a (adj a)))

lemma wall_mem {p : ℕ} [NeZero p] {a : Fin p} {f : Form p} :
    f ∈ wall a ↔ f (diff a (adj a))=0 := Iff.rfl

lemma wall_dim {p : ℕ} [NeZero p] (hp : 1<p) (a : Fin p) :
    finrank ℝ (wall a) = p-2 := by
  let ev := Module.Dual.eval ℝ (Bal p) (diff a (adj a))
  have surj : Function.Surjective ev := by
    intro r
    refine ⟨r • coord a,?_⟩
    change r * (diff a (adj a)).val a = r
    rw [diff_a (adj_ne hp a),mul_one]
  have h := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,Subspace.dual_finrank_eq,bal_dim] at h
  change 1 + finrank ℝ (wall a) = p-1 at h
  omega

lemma between_walls {p : ℕ} [NeZero p] (hp : 2<p) (a b : Fin p) (distinct : a≠b) :
    ¬ wall a ≤ wall b := by
  intro contain
  obtain ⟨t,ta,ta',inB⟩ : ∃ t : Fin p, t≠a ∧ t≠adj a ∧ (t=b ∨ t=adj b) := by
    by_cases e : b=adj a
    · subst b
      exact ⟨adj (adj a),adj_twice_ne hp a,(adj_ne (by omega) (adj a)).symm,Or.inr rfl⟩
    · exact ⟨b,distinct.symm,e,Or.inl rfl⟩
  have aZero : coord t ∈ wall a := wall_mem.mpr (diff_off ta ta')
  have both := wall_mem.mp (contain aZero)
  change (diff b (adj b)).val t=0 at both
  rcases inB with hi | hi
  · rw [hi,diff_a (adj_ne (by omega) b)] at both
    norm_num at both
  · rw [hi,diff_b (adj_ne (by omega) b)] at both
    norm_num at both

lemma wall_support {p : ℕ} [NeZero p] (hp : 1<p) (a : Fin p) (x : Bal p)
    (f : Form p) (inWall : f ∈ wall a) (live : f x≠0) :
    0 < (supp a x.val).card := by
  classical
  by_contra! missing
  let b := adj a
  have ne : a≠b := adj_ne hp a
  have only (t : Fin p) (ta : t≠a) (tb : t≠b) : x.val t=0 := by
    by_contra bad
    have hit : t∈supp a x.val := mem_filter.mpr ⟨mem_univ _,ta,tb,bad⟩
    exact Nat.not_lt_of_ge missing (card_pos.mpr ⟨t,hit⟩)
  have sumPair : x.val a+x.val b=0 := by
    have full := bal_sum x
    have subset : ({a,b}:Finset (Fin p)) ⊆ univ := subset_univ _
    have same := sum_subset subset (f:=x.val) (fun t _ absent => by
      rw [Finset.mem_insert,Finset.mem_singleton] at absent
      exact only t (fun e => absent (Or.inl e)) (fun e => absent (Or.inr e)))
    rw [sum_insert (by simpa using ne),sum_singleton,full] at same
    exact same
  have form : x = x.val a • diff a b := by
    apply Subtype.ext
    funext t
    change x.val t=x.val a*(diff a b).val t
    by_cases ta : t=a
    · rw [ta,diff_a ne,mul_one]
    by_cases tb : t=b
    · rw [tb,diff_b ne]
      linarith
    rw [diff_off ta tb,only t ta tb,mul_zero]
  exact live (by rw [form,map_smul,wall_mem.mp inWall,smul_zero])

lemma separating {p : ℕ} [NeZero p] (hp : 1<p) (a : Fin p) (P : Submodule ℝ (Form p))
    (miss : ¬wall a ≤ P) :
    ∃ x : Bal p, 0<(supp a x.val).card ∧ ∀ f ∈ P, f x=0 := by
  obtain ⟨h,hw,hp'⟩ : ∃ h, h∈wall a ∧ h∉P := by
    by_contra! bad
    exact miss bad
  obtain ⟨φ,nonzero,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp' inferInstance
  let x := (Module.evalEquiv ℝ (Bal p)).symm φ
  have eval (f : Form p) : f x=φ f := Module.apply_evalEquiv_symm_apply ℝ (Bal p) f φ
  refine ⟨x,wall_support hp a x h hw (by rwa [eval]),fun f hf => ?_⟩
  rw [eval,←Submodule.mem_bot ℝ,←kill]
  exact Submodule.mem_map.mpr ⟨f,hf,rfl⟩

end PEqualNP.Outside.L_lib_2668_aux

namespace PEqualNP.Outside.L_lib_2668_aux

open Finset Module PEqualNP.Outside.L_lib_2668_aux.Split

abbrev Word (n m : ℕ) := Fin m → Fin (2*n)

noncomputable def row {n m : ℕ} (w : Word n m) : Form (2*n) where
  toFun x := ∑ j,x.val j*(mass w j:ℝ)
  map_add' x y := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def allowedAt {n m : ℕ} [NeZero (2*n)] (w : Word n m) (a : Fin (2*n)) : Prop :=
  (∃ i,w i=a) ∧ (∃ i,w i=adj a) ∧ ∀ i,w i=a ∨ w i=adj a

def able {n m : ℕ} (A : Finset (Word n m)) : Prop :=
  ∀ S : Finset (Word n m), S⊆A → S.card≤2*n-1 →
    ∀ y : Word n m → ℝ, ∃ x : Bal (2*n), ∀ w∈S, row w x = y w

def valid {n m : ℕ} [NeZero (2*n)] (A : Finset (Word n m)) : Prop :=
  (∀ w∈A, ∃ a, allowedAt w a) ∧ able A

lemma used_name_zero {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Word n m) (a : Fin (2*n)) (use : ∃ i,w i=a) : (mass w a:ℝ)=0 := by
  obtain ⟨i,hi⟩ := use
  rw [mass_eq hn hm]
  change (3:ℝ)^(m+1) * (∏ j : Fin m, kernel (w j) a)=0
  have product : (∏ j : Fin m, kernel (w j) a)=0 := by
    rw [←Finset.prod_erase_mul _ _ (mem_univ i),hi,kernel_blind,mul_zero]
  rw [product,mul_zero]

lemma row_in_wall {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (w : Word n m) (a : Fin (2*n)) (belongs : allowedAt w a) : row w ∈ wall a := by
  apply wall_mem.mpr
  classical
  change (∑ j,(diff a (adj a)).val j*(mass w j:ℝ))=0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases one : j=a
  · rw [one,used_name_zero hn hm w a belongs.1,mul_zero]
  by_cases two : j=adj a
  · rw [two,used_name_zero hn hm w (adj a) belongs.2.1,mul_zero]
  rw [diff_off one two,zero_mul]

lemma split_allowed {n m : ℕ} [NeZero (2*n)] (a : Fin (2*n)) {s : ℕ} (lo : 0<s) (hi : s<m) :
    allowedAt (splitName a m s) a := by
  refine ⟨⟨⟨s,hi⟩,?_⟩,⟨⟨0,by omega⟩,?_⟩,fun i => ?_⟩
  · simp [splitName]
  · simp [splitName,lo]
  · unfold splitName
    split_ifs <;> simp

lemma peak_per_wall {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (A : Finset (Word n m)) (ok : able A) (B : Finset (Word n m)) (sub : B⊆A) (a : Fin (2*n))
    (cover : ∀ w∈B, allowedAt w a) : B.card ≤ 2*n-2 := by
  classical
  by_contra! over
  obtain ⟨S,SB,card⟩ := Finset.exists_subset_card_eq (s:=B) (n:=2*n-1) (by omega)
  let f : Bal (2*n) →ₗ[ℝ] (↥S → ℝ) := LinearMap.pi (fun w : ↥S => row w.val)
  have onto : Function.Surjective f := by
    intro target
    let y (w : Word n m) : ℝ := if h : w∈S then target ⟨w,h⟩ else 0
    obtain ⟨x,solve⟩ := ok S (SB.trans sub) card.le y
    refine ⟨x,?_⟩
    funext w
    have eq := solve w.val w.property
    change row w.val x = target w
    simpa [y,w.property] using eq
  have rk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_coe,bal_dim,card] at rk
  have kz : finrank ℝ f.ker=0 := by omega
  have kb := Submodule.finrank_eq_zero.mp kz
  have inside : diff a (adj a) ∈ f.ker := by
    change f (diff a (adj a)) = 0
    funext w
    change row w.val (diff a (adj a))=0
    exact wall_mem.mp (row_in_wall hn hm w.val a (cover w.val (SB w.property)))
  rw [kb,Submodule.mem_bot] at inside
  have value := congrArg (fun x : Bal (2*n) => x.val a) inside
  rw [diff_a (adj_ne (by omega) a)] at value
  norm_num at value

theorem upper {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0<m)
    (A : Finset (Word n m)) (h : valid A) : A.card ≤ (2*n)*(2*n-2) := by
  classical
  let bins (a : Fin (2*n)) := A.filter (fun w => allowedAt w a)
  have incl : A ⊆ univ.biUnion bins := by
    intro w hw
    obtain ⟨a,ha⟩ := h.1 w hw
    exact Finset.mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hw,ha⟩⟩
  calc
    A.card ≤ (univ.biUnion bins).card := card_le_card incl
    _ ≤ ∑ a, (bins a).card := card_biUnion_le
    _ ≤ ∑ _a : Fin (2*n), (2*n-2) := Finset.sum_le_sum fun a _ =>
      peak_per_wall hn hm A h.2 _ (Finset.filter_subset _ _) a (fun w hw => (Finset.mem_filter.mp hw).2)
    _ = _ := by simp [mul_comm]

end PEqualNP.Outside.L_lib_2668_aux

namespace PEqualNP.Outside.L_lib_2668_aux

open Finset Module PEqualNP.Outside.L_lib_2668_aux.Split

noncomputable def tagBin {n m : ℕ} (A : Finset (Word n m)) (tag : Word n m → Fin (2*n))
    (a : Fin (2*n)) : Finset (Word n m) :=
  A.filter (fun w => tag w=a)

def designated {n m : ℕ} [NeZero (2*n)] (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)) : Prop :=
  (∀ w ∈ A, allowedAt w (tag w) ∧ ∀ b, b≠tag w → row w ∉ wall b) ∧
    ∀ a, (tagBin A tag a).card ≤ 2*n-2

lemma tag_card {n m : ℕ} (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)) :
    (∑ a, (tagBin A tag a).card)=A.card := by
  classical
  simpa only [tagBin,mem_univ,true_and,filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter A (univ : Finset (Fin (2*n))) tag

noncomputable def spanRows {n m : ℕ} (S : Finset (Word n m)) : Submodule ℝ (Form (2*n)) :=
  Submodule.span ℝ (Set.range (fun w : ↥S => row w.val))

lemma row_mem_span {n m : ℕ} {S : Finset (Word n m)} {w : Word n m} (hw : w∈S) :
    row w ∈ spanRows S := Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩

lemma spanRows_dim {n m : ℕ} (S : Finset (Word n m)) :
    finrank ℝ (spanRows S)≤S.card := by
  calc
    _ ≤ Fintype.card ↥S := finrank_range_le_card (R:=ℝ) (fun w : ↥S => row w.val)
    _ = _ := Fintype.card_coe S

lemma missing_span {n m : ℕ} [NeZero (2*n)] (hn : 0<n)
    (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)) (keep : designated A tag)
    (a : Fin (2*n)) (space : (tagBin A tag a).card < 2*n-2)
    (S : Finset (Word n m)) (sub : S⊆A) (hs : S.card≤2*n-2) :
    ¬wall a ≤ spanRows S := by
  classical
  intro incl
  have dim1 := Submodule.finrank_mono incl
  have dim2 := spanRows_dim S
  rw [wall_dim (by omega)] at dim1
  have eq := Submodule.eq_of_le_of_finrank_le incl (by
    rw [wall_dim (by omega)]
    exact dim2.trans hs)
  have contains : S⊆tagBin A tag a := by
    intro w hw
    have inA : w∈A := sub hw
    have wallW := row_mem_span hw
    rw [←eq] at wallW
    apply Finset.mem_filter.mpr
    refine ⟨inA,?_⟩
    by_contra bad
    exact (keep.1 w inA).2 a (Ne.symm bad) wallW
  have cnt := Finset.card_le_card contains
  omega

def uniformBound (p : ℕ) : ℕ := (2^(p*(p-2))+p)*p+2

lemma find_split {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (large : 2<2*n) (hm : uniformBound (2*n) ≤ m)
    (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)) (keep : designated A tag)
    (cap : A.card≤(2*n)*(2*n-2)) (a : Fin (2*n)) (space : (tagBin A tag a).card<2*n-2) :
    ∃ s : ℕ, 0<s ∧ s<m ∧
      (∀ b, b≠a → row (splitName a m s) ∉ wall b) ∧
      ∀ S : Finset (Word n m), S⊆A → S.card≤2*n-2 →
        ∃ x : Bal (2*n), (∀ w∈S, row w x=0) ∧ row (splitName a m s) x≠0 := by
  classical
  let p := 2*n
  let old := A.powerset.filter (fun S => S.card≤p-2)
  let other := (univ : Finset (Fin p)).erase a
  have h0 : 0<m := by unfold uniformBound at hm; omega
  have fromOld (T : ↥old) :
      ∃ x : Bal p, 0<(supp a x.val).card ∧ ∀ f∈spanRows T.val, f x=0 := by
    have data := (Finset.mem_filter.mp T.property)
    exact separating (by omega) a _ (missing_span hn A tag keep a space T.val
      (Finset.mem_powerset.mp data.1) data.2)
  have fromWalls (b : ↥other) :
      ∃ x : Bal p, 0<(supp a x.val).card ∧ ∀ f∈wall b.val, f x=0 :=
    separating (by omega) a _ (between_walls large a b.val (Finset.ne_of_mem_erase b.2).symm)
  choose x hx vanish using fromOld
  choose z hz vanishW using fromWalls
  let F := old.attach.biUnion (fun T => zeroSplits m a (x T).val)
  let G := other.attach.biUnion (fun b => zeroSplits m a (z b).val)
  have size_x (v : Bal p) (pos : 0<(supp a v.val).card) : (zeroSplits m a v.val).card≤p := by
    have lt := histogram hn h0 a v.val pos
    have cap := Finset.card_filter_le (univ : Finset (Fin p))
      (fun t => t≠a ∧ t≠adj a ∧ v.val t≠0)
    rw [card_univ,Fintype.card_fin] at cap
    exact lt.le.trans cap
  have countF : F.card≤old.card*p := by
    calc
      _ ≤ ∑ T ∈ old.attach, (zeroSplits m a (x T).val).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ old.attach, p := Finset.sum_le_sum fun T _ => size_x _ (hx T)
      _ = _ := by simp
  have countG : G.card≤other.card*p := by
    calc
      _ ≤ ∑ b ∈ other.attach, (zeroSplits m a (z b).val).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ other.attach, p := Finset.sum_le_sum fun b _ => size_x _ (hz b)
      _ = _ := by simp
  have oldCap : old.card≤2^(p*(p-2)) := by
    calc
      _ ≤ A.powerset.card := Finset.card_filter_le _ _
      _ = 2^A.card := Finset.card_powerset _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) cap
  have otherCap : other.card≤p := by
    unfold other
    exact Finset.card_erase_le.trans (by simp)
  have bad : (F∪G).card ≤ (2^(p*(p-2))+p)*p := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (countF.trans (Nat.mul_le_mul_right _ oldCap))
      (countG.trans (Nat.mul_le_mul_right _ otherCap))
  let keys := (Finset.range m).erase 0
  have countKey : keys.card=m-1 := by
    rw [Finset.card_erase_of_mem (s:=Finset.range m) (a:=0) (Finset.mem_range.mpr h0),Finset.card_range]
  have chooseKey : ∃ s∈keys, s∉F∪G := by
    by_contra! no
    have impossible := (Finset.card_le_card no).trans bad
    rw [countKey] at impossible
    unfold uniformBound at hm
    change (2^(p*(p-2))+p)*p+2≤m at hm
    omega
  obtain ⟨s, hs,good⟩ := chooseKey
  have key := Finset.mem_erase.mp hs
  have bounds : 0<s ∧ s<m := ⟨Nat.pos_of_ne_zero key.1,mem_range.mp key.2⟩
  let w : Word n m := splitName a m s
  have outside (b : Fin p) (ne : b≠a) : row w ∉ wall b := by
    intro hit
    have bb : b∈other := Finset.mem_erase.mpr ⟨ne,mem_univ _⟩
    let idx : ↥other := ⟨b,bb⟩
    have eq := vanishW idx (row w) hit
    have zero : s∈zeroSplits m a (z idx).val := by
      exact Finset.mem_filter.mpr ⟨key.2,bounds.1,eq⟩
    have Gs : s∈G := Finset.mem_biUnion.mpr ⟨idx,Finset.mem_attach _ _,zero⟩
    exact good (Finset.mem_union_right _ Gs)
  refine ⟨s,bounds.1,bounds.2,outside,?_⟩
  intro S sub size
  have Sgood : S∈old := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,size⟩
  let idx : ↥old := ⟨S,Sgood⟩
  refine ⟨x idx,fun w hw => vanish idx _ (row_mem_span hw),?_⟩
  intro eq
  have zero : s∈zeroSplits m a (x idx).val := Finset.mem_filter.mpr ⟨key.2,bounds.1,eq⟩
  exact good (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨idx,Finset.mem_attach _ _,zero⟩))

end PEqualNP.Outside.L_lib_2668_aux

namespace PEqualNP.Outside.L_lib_2668_aux

open Finset Module PEqualNP.Outside.L_lib_2668_aux.Split

lemma able_empty (n m : ℕ) : able (∅ : Finset (Word n m)) := by
  intro S sub _ y
  refine ⟨0,?_⟩
  intro w hw
  exact False.elim (notMem_empty _ (sub hw))

lemma able_insert {n m : ℕ} [NeZero (2*n)] (big : 2<2*n)
    (A : Finset (Word n m)) (ok : able A) (w : Word n m)
    (correction : ∀ S : Finset (Word n m), S⊆A → S.card≤2*n-2 →
      ∃ x : Bal (2*n), (∀ z∈S,row z x=0) ∧ row w x≠0) :
    able (insert w A) := by
  classical
  intro S sub size y
  by_cases present : w∈S
  · let T := S.erase w
    have allowed : T⊆A := by
      intro z hz
      obtain ⟨away,hz'⟩ := Finset.mem_erase.mp hz
      exact (Finset.mem_insert.mp (sub hz')).resolve_left away
    have cap : T.card≤2*n-2 := by
      unfold T
      rw [Finset.card_erase_of_mem present]
      omega
    obtain ⟨x,old⟩ := ok T allowed (by omega) y
    obtain ⟨delta,zero,own⟩ := correction T allowed cap
    let c := (y w-row w x)/(row w delta)
    refine ⟨x+c • delta,?_⟩
    intro z hz
    by_cases same : z=w
    · subst z
      rw [map_add,map_smul,smul_eq_mul]
      change row w x+((y w-row w x)/(row w delta))*(row w delta)=y w
      rw [div_mul_cancel₀ _ own]
      ring
    · have hz' : z∈T := Finset.mem_erase.mpr ⟨same,hz⟩
      rw [map_add,map_smul,zero z hz',smul_zero,add_zero]
      exact old z hz'
  · exact ok S (by
      intro z hz
      exact (Finset.mem_insert.mp (sub hz)).resolve_left (fun e => present (e ▸ hz))) size y

lemma add_entry {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (big : 2<2*n)
    (hm : uniformBound (2*n) ≤ m)
    (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)) (ok : able A) (keep : designated A tag)
    (cap : A.card < (2*n)*(2*n-2)) :
    ∃ (B : Finset (Word n m)) (next : Word n m → Fin (2*n)), B.card=A.card+1 ∧ able B ∧ designated B next := by
  classical
  have space : ∃ a : Fin (2*n), (tagBin A tag a).card<2*n-2 := by
    by_contra! full
    have atLeast : (2*n)*(2*n-2) ≤ ∑ a, (tagBin A tag a).card := by
      calc
        _ = ∑ _a : Fin (2*n), (2*n-2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun a _ => full a
    rw [tag_card] at atLeast
    omega
  obtain ⟨a,room⟩ := space
  obtain ⟨s,lo,hi,avoid,correction⟩ := find_split hn big hm A tag keep cap.le a room
  let w : Word n m := splitName a m s
  have fresh : w∉A := by
    intro belongs
    have sub : ({w}:Finset (Word n m))⊆A := Finset.singleton_subset_iff.mpr belongs
    have cnt : ({w}:Finset (Word n m)).card≤2*n-2 := by simp; omega
    obtain ⟨x,bad,yes⟩ := correction _ sub cnt
    exact yes (bad w (by simp))
  let B := insert w A
  let next (z : Word n m) : Fin (2*n) := if z=w then a else tag z
  refine ⟨B,next,Finset.card_insert_of_notMem fresh,able_insert big A ok w correction,?_⟩
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | old
    · have nv : next w=a := by simp [next]
      rw [nv]
      exact ⟨split_allowed a lo hi,avoid⟩
    · have away : z≠w := fun e => fresh (e ▸ old)
      have nv : next z=tag z := by simp [next,away]
      rw [nv]
      exact keep.1 z old
  · intro b
    have updated : tagBin B next b =
        if b=a then insert w (tagBin A tag a) else tagBin A tag b := by
      ext z
      by_cases za : z=w <;> by_cases ba : b=a
      · subst z; subst b; simp [B,next,tagBin]
      · subst z; simp [B,next,tagBin,ba,Ne.symm ba,fresh]
      · subst b; simp [B,next,tagBin,za]
      · simp [B,next,tagBin,za,ba]
    rw [updated]
    by_cases h : b=a
    · have notBin : w∉tagBin A tag a := fun hw => fresh (Finset.mem_filter.mp hw).1
      rw [if_pos h,Finset.card_insert_of_notMem notBin]
      omega
    · rw [if_neg h]
      exact keep.2 b

theorem attain {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : uniformBound (2*n) ≤ m) :
    ∃ A : Finset (Word n m), valid A ∧ A.card=(2*n)*(2*n-2) := by
  classical
  by_cases big : 2<2*n
  · have build : ∀ r≤(2*n)*(2*n-2),
        ∃ (A : Finset (Word n m)) (tag : Word n m → Fin (2*n)), A.card=r ∧ able A ∧ designated A tag := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨∅,fun _ => ⟨0,by omega⟩,rfl,able_empty _ _,?_⟩
        constructor
        · simp
        · intro a
          unfold tagBin
          rw [Finset.filter_empty,Finset.card_empty]
          exact Nat.zero_le _
      | succ r ih =>
        intro room
        obtain ⟨A,tag,card,ok,keep⟩ := ih (by omega)
        obtain ⟨B,next,bCard,bOk,bKeep⟩ := add_entry hn big hm A tag ok keep (by omega)
        exact ⟨B,next,bCard.trans (by rw [card]),bOk,bKeep⟩
    obtain ⟨A,tag,sz,good,keep⟩ := build _ le_rfl
    exact ⟨A,⟨fun w hw => ⟨tag w,(keep.1 w hw).1⟩,good⟩,sz⟩
  · have eq : (2*n)*(2*n-2)=0 := by
      have h : 2*n-2=0 := by omega
      simp [h]
    exact ⟨∅,⟨by simp,able_empty _ _⟩,by simp [eq]⟩

end PEqualNP.Outside.L_lib_2668_aux

open PEqualNP.Outside.L_lib_2668_aux in
theorem PEqualNP.Outside.L_lib_2668 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  ∃ M : Nat, ∀ length : Nat,
    let m := length+2
    let h := 3*n
    let bottom := fun (i : Nat) => 1+i*(h+1)
    let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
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
    let readOut := fun (w : Fin m → Fin p) (x : Fin p → ℝ) =>
      ∑ t : Fin p, x t * (mass w t : ℝ)
    let allowed := fun (w : Fin m → Fin p) =>
      ∃ a : Fin p, let b := Fin.ofNat p (a.val+1)
                   (∃ i, w i = a) ∧ (∃ i, w i = b) ∧ ∀ i, w i = a ∨ w i = b
    let valid := fun (A : Finset (Fin m → Fin p)) =>
      (∀ w ∈ A, allowed w) ∧
      ∀ S : Finset (Fin m → Fin p), S ⊆ A → S.card ≤ p-1 →
        ∀ y : (Fin m → Fin p) → ℝ, ∃ x : Fin p → ℝ,
          (∑ t, x t) = 0 ∧ ∀ w ∈ S, readOut w x = y w
    (∀ A, valid A → A.card ≤ p*(p-2)) ∧
      (M ≤ m → ∃ A, valid A ∧ A.card = p*(p-2))) := by
  intro k n p
  letI : NeZero (2*n) := ⟨by dsimp [n]; omega⟩
  refine ⟨uniformBound p, ?_⟩
  intro length m h bottom raw readOut allowed isValid
  have nn : 0<n := by dsimp [n]; omega
  have mm : 0<m := by dsimp [m]; omega
  have massEq (w : Fin m → Fin p) (t : Fin p) : raw w t = Split.posted k length w t := rfl
  have rEq (w : Fin m → Fin p) (x : Bal p) : readOut w x.val = row w x := by
    dsimp only [readOut, row, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro j _
    rw [massEq, Split.posted_eq]
  have allowedEq (w : Fin m → Fin p) : allowed w ↔ ∃ a, allowedAt w a := Iff.rfl
  have validEq (A : Finset (Fin m → Fin p)) : isValid A ↔ valid A := by
    constructor
    · intro hA
      refine ⟨fun w hw => (allowedEq w).mp (hA.1 w hw), ?_⟩
      intro S sub card y
      obtain ⟨x,sum,solve⟩ := hA.2 S sub card y
      let z : Bal p := ⟨x,sum⟩
      refine ⟨z,fun w hw => ?_⟩
      exact (rEq w z).symm.trans (solve w hw)
    · intro hA
      refine ⟨fun w hw => (allowedEq w).mpr (hA.1 w hw), ?_⟩
      intro S sub card y
      obtain ⟨x,solve⟩ := hA.2 S sub card y
      exact ⟨x.val,bal_sum x,fun w hw => (rEq w x).trans (solve w hw)⟩
  constructor
  · intro A ha
    exact upper nn mm A ((validEq A).mp ha)
  · intro large
    obtain ⟨A,ok,card⟩ := attain nn (m:=m) large
    exact ⟨A,(validEq A).mpr ok,card⟩
