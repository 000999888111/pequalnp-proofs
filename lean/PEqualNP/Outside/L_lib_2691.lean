import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Algebra.Polynomial.Reverse

namespace PEqualNP.Outside.L_lib_2691_aux
namespace Poly

open Finset

def direction (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def score (h : ℕ) (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, direction (moves i)

def boundaryResidue (n : ℕ) : ℤ := 3*(n:ℤ)-3

def acceptedWord (n : ℕ) (w : Fin (3*n) → Fin 3) : Prop :=
  score (3*n) w % 6 = boundaryResidue n % 6

instance (n : ℕ) (w : Fin (3*n) → Fin 3) : Decidable (acceptedWord n w) :=
  inferInstanceAs (Decidable (score (3*n) w % 6 = boundaryResidue n % 6))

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

def digit (move : Fin 3) : ℕ := if move=0 then 1 else if move=1 then 2 else 0

def digitTotal {h : ℕ} (moves : Fin h → Fin 3) : ℕ := ∑ i : Fin h, digit (moves i)

lemma digit_direction (move : Fin 3) : (digit move:ℤ) = direction move+1 := by
  fin_cases move <;> decide

lemma digit_le_two (move : Fin 3) : digit move≤2 := by
  fin_cases move <;> decide

lemma score_from_digits {h : ℕ} (w : Fin h → Fin 3) :
    (digitTotal w:ℤ) = score h w+h := by
  unfold digitTotal score
  push_cast
  simp only [digit_direction,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma total_bound {h : ℕ} (w : Fin h → Fin 3) : digitTotal w≤2*h := by
  unfold digitTotal
  calc
    _ ≤ ∑ _ : Fin h, (2:ℕ) := sum_le_sum fun i _ => digit_le_two (w i)
    _ = 2*h := by simp [mul_comm]

lemma accepted_digits (n : ℕ) (w : Fin (3*n) → Fin 3) :
    acceptedWord n w ↔ digitTotal w%6=3 := by
  unfold acceptedWord boundaryResidue
  have scores := score_from_digits w
  have residue : ((digitTotal w:ℕ):ℤ) % 6 = (digitTotal w%6 : ℕ) := by simp
  omega

def wordLevel {n : ℕ} (w : SideWord n) : Fin n :=
  ⟨digitTotal w.val/6,by
    have residue := (accepted_digits n w.val).mp w.property
    have cap := total_bound w.val
    omega⟩

lemma total_on_level {n : ℕ} (w : SideWord n) :
    digitTotal w.val=6*(wordLevel w).val+3 := by
  have residue := (accepted_digits n w.val).mp w.property
  change digitTotal w.val=6*(digitTotal w.val/6)+3
  omega

lemma score_on_level {n : ℕ} (w : SideWord n) :
    score (3*n) w.val=6*((wordLevel w).val:ℤ)+3-3*(n:ℤ) := by
  have sum := score_from_digits w.val
  rw [total_on_level] at sum
  push_cast at sum
  omega

lemma winding_by_levels (n : ℕ) (positive : 0<n) (f : GoodGrid (3*n)) :
    let w := (gridWordEquiv n positive f).1
    gridRise f.val = 6*(((wordLevel w.2).val:ℤ)-(wordLevel w.1).val) := by
  dsimp only
  have byMoves := winding_by_words f
  let w := (gridWordEquiv n positive f).1
  change gridRise f.val=score (3*n) w.2.val-score (3*n) w.1.val at byMoves
  rw [score_on_level,score_on_level] at byMoves
  change gridRise f.val=6*(((wordLevel w.2).val:ℤ)-(wordLevel w.1).val)
  omega

lemma all_digit_values {R : Type*} [Semiring R] (x : R) :
    (∑ m : Fin 3, x^(digit m)) = 1+x+x^2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  have v0 : digit (0:Fin 3)=1 := by decide
  have v1 : digit (1:Fin 3)=2 := by decide
  have v2 : digit (2:Fin 3)=0 := by decide
  change x^(digit (0:Fin 3)) + (x^(digit (1:Fin 3)) + x^(digit (2:Fin 3))) = _
  simp [v0,v1,v2,add_comm,add_left_comm,add_assoc]

lemma all_words_generating {R : Type*} [CommSemiring R] (h : ℕ) (x : R) :
    (∑ w : Fin h → Fin 3, x^(digitTotal w)) = (1+x+x^2)^h := by
  classical
  unfold digitTotal
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [←Fintype.prod_sum (fun (_ : Fin h) (m : Fin 3) => x^(digit m))]
  simp only [all_digit_values,Finset.prod_const,card_univ,Fintype.card_fin]
open Polynomial Complex

lemma derivative_degree (P : ℂ[X]) (nz : P≠0) (j : ℕ) (enough : j≤P.natDegree) :
    (derivative^[j] P).natDegree = P.natDegree-j := by
  apply le_antisymm (natDegree_iterate_derivative P j)
  apply le_natDegree_of_ne_zero
  rw [coeff_iterate_derivative,Nat.sub_add_cancel enough,nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) (leadingCoeff_ne_zero.mpr nz)
  exact (Nat.descFactorial_pos.mpr enough).ne'

lemma convex_derivative_roots (S : Set ℂ) (convex : Convex ℝ S) (P : ℂ[X]) (nz : P≠0)
    (roots : ∀ z, P.eval z=0 → z∈S) (j : ℕ) (enough : j≤P.natDegree) :
    ∀ z, (derivative^[j] P).eval z=0 → z∈S := by
  induction j with
  | zero => exact roots
  | succ j ih =>
    intro z hz
    rw [Function.iterate_succ_apply'] at hz
    let Q := derivative^[j] P
    have qdegree : Q.natDegree = P.natDegree-j := derivative_degree P nz j (by omega)
    have qnzDegree : Q.natDegree≠0 := by omega
    have qdegreePos : 0<Q.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero qnzDegree)
    have dq : Q.derivative≠0 := derivative_ne_zero.mpr qnzDegree
    have inside : z∈Q.derivative.rootSet ℂ := by
      rw [mem_rootSet,coe_aeval_eq_eval]
      exact ⟨dq,hz⟩
    have inclusion : Q.rootSet ℂ ⊆ S := by
      intro w h
      rw [mem_rootSet,coe_aeval_eq_eval] at h
      exact ih (by omega) w h.2
    exact convexHull_min inclusion convex (rootSet_derivative_subset_convexHull_rootSet qdegreePos inside)

lemma coefficient_from_convex_roots (S : Set ℂ) (convex : Convex ℝ S) (origin : 0∉S)
    (P : ℂ[X]) (nz : P≠0) (roots : ∀ z, P.eval z=0 → z∈S)
    (j : ℕ) (enough : j≤P.natDegree) : P.coeff j≠0 := by
  intro absent
  apply origin
  apply convex_derivative_roots S convex P nz roots j enough 0
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,absent,smul_zero]

def negativeReal (z : ℂ) : Prop := z.im=0 ∧ z.re<0

def sectorForm (a : ℝ) (z : ℂ) : ℝ := -z.re+a*z.im

lemma sector_convex (a : ℝ) : Convex ℝ {z : ℂ | 0<sectorForm a z} := by
  intro x hx y hy r s hr hs hsums
  change 0<sectorForm a x at hx
  change 0<sectorForm a y at hy
  change 0<sectorForm a (r • x+s • y)
  have equals : sectorForm a (r • x+s • y) = r*sectorForm a x+s*sectorForm a y := by
    simp [sectorForm,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
    ring
  rw [equals]
  by_cases first : r=0
  · subst r
    simp at hsums
    simp [hsums,hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hr (Ne.symm first)) hx)
      (mul_nonneg hs hy.le)

lemma sector_negative (a : ℝ) {z : ℂ} (hz : negativeReal z) : 0<sectorForm a z := by
  unfold negativeReal at hz
  simp [sectorForm,hz.1,hz.2]

lemma sector_scaled (z w : ℂ) (hz : z.im≠0) (hw : negativeReal (z*w)) :
    0<sectorForm ((|z.re|+1)/z.im) w := by
  have zz : 0 < Complex.normSq z := by
    rw [Complex.normSq_pos]
    intro zero
    simp [zero] at hz
  have identity : w=(z*w)/z := by
    have notZero : z≠0 := by
      intro h
      simp [h] at hz
    field_simp
  obtain ⟨imzero,negative⟩ := hw
  have reOf : w.re=(z*w).re*z.re/Complex.normSq z := by
    conv_lhs => rw [identity]
    rw [div_eq_mul_inv,Complex.mul_re,Complex.inv_re,Complex.inv_im,imzero]
    ring
  have imOf : w.im=-(z*w).re*z.im/Complex.normSq z := by
    conv_lhs => rw [identity]
    rw [div_eq_mul_inv,Complex.mul_im,Complex.inv_re,Complex.inv_im,imzero]
    ring
  unfold sectorForm
  rw [reOf,imOf]
  have transform : -((z*w).re*z.re/Complex.normSq z)+
      ((|z.re|+1)/z.im)*(-(z*w).re*z.im/Complex.normSq z) =
      (-(z*w).re)*(z.re+|z.re|+1)/Complex.normSq z := by
    field_simp
    ring
  rw [transform]
  exact div_pos (mul_pos (by linarith) (by have := neg_abs_le z.re; linarith)) zz
noncomputable def finitePolynomial (terms : ℕ) (value : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ range terms, monomial i (value i)

lemma finitePolynomial_eval (terms : ℕ) (value : ℕ → ℂ) (z : ℂ) :
    (finitePolynomial terms value).eval z = ∑ i ∈ range terms, value i * z^i := by
  simp [finitePolynomial,eval_finsetSum,eval_monomial]

lemma finitePolynomial_coeff (terms : ℕ) (value : ℕ → ℂ) (i : ℕ) :
    (finitePolynomial terms value).coeff i = if i<terms then value i else 0 := by
  classical
  unfold finitePolynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_monomial]
  simp [Finsupp.single_apply,eq_comm]

lemma finitePolynomial_degree {d : ℕ} {value : ℕ → ℂ} (lead : value d≠0) :
    (finitePolynomial (d+1) value).natDegree=d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i large
    simp [finitePolynomial_coeff,show ¬i<d+1 by omega]
  · simpa [finitePolynomial_coeff] using lead

lemma reverse_root {Q : ℂ[X]} (nz : Q≠0) (roots : ∀ z, Q.eval z=0 → negativeReal z) :
    ∀ w, Q.reverse.eval w=0 → negativeReal w := by
  intro w hw
  have nonzero : w≠0 := by
    rintro rfl
    rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse] at hw
    exact leadingCoeff_ne_zero.mpr nz hw
  letI : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero nonzero)
  have eq := eval₂_reflect_eq_zero_iff (RingHom.id ℂ) w⁻¹ Q.natDegree Q le_rfl
  rw [invOf_eq_inv,inv_inv] at eq
  have fromRoot : Q.eval w⁻¹=0 := by
    simpa only [eval₂_id] using eq.mp (by simpa only [reverse,eval₂_id] using hw)
  have p := roots _ fromRoot
  have pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr nonzero
  unfold negativeReal at *
  rw [Complex.inv_im,Complex.inv_re,div_eq_zero_iff] at p
  refine ⟨neg_eq_zero.mp (p.1.resolve_right pos.ne'), ?_⟩
  exact ((div_neg_iff.mp p.2).resolve_left (fun h => (not_lt_of_ge pos.le) h.2)).1

noncomputable def scaledVariable (d : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ[X] :=
  finitePolynomial (d+1) (fun i => Q.coeff i*z^i)

lemma scaledVariable_eval (d : ℕ) (Q : ℂ[X]) (le : Q.natDegree≤d) (z w : ℂ) :
    (scaledVariable d Q z).eval w = Q.eval (z*w) := by
  rw [scaledVariable,finitePolynomial_eval]
  conv_rhs => rw [Q.as_sum_range' (d+1) (by omega)]
  simp [eval_finsetSum,eval_monomial,mul_pow,mul_assoc]

noncomputable def coefficientwise (d : ℕ) (A B : ℂ[X]) : ℂ[X] :=
  finitePolynomial (d+1) (fun i => A.coeff i*B.coeff i)

lemma coefficient_from_scaled_product (d : ℕ) (A B : ℂ[X]) (degB : B.natDegree=d) (z : ℂ) :
    (scaledVariable d A z * B.reverse).coeff d = (coefficientwise d A B).eval z := by
  rw [coefficientwise,finitePolynomial_eval,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i inside
  have ilt := mem_range.mp inside
  have suble : d-i≤d := Nat.sub_le _ _
  simp only [scaledVariable,finitePolynomial_coeff,if_pos ilt,coeff_reverse,degB,revAt_le suble]
  rw [show d-(d-i)=i by omega]
  ring

lemma coefficientwise_excludes_nonreal (d : ℕ) (A B : ℂ[X]) (degA : A.natDegree=d)
    (degB : B.natDegree=d) (nonzeroA : A≠0) (nonzeroB : B≠0)
    (rootsA : ∀ w, A.eval w=0 → negativeReal w) (rootsB : ∀ w, B.eval w=0 → negativeReal w)
    (z : ℂ) (imaginary : z.im≠0) : (coefficientwise d A B).eval z≠0 := by
  have znz : z≠0 := by
    rintro rfl
    exact imaginary rfl
  let P := scaledVariable d A z * B.reverse
  let S := {w : ℂ | 0<sectorForm ((|z.re|+1)/z.im) w}
  have origin : 0∉S := by simp [S,sectorForm]
  have lead : A.coeff d*z^d≠0 :=
    mul_ne_zero (by rw [←degA,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nonzeroA) (pow_ne_zero _ znz)
  have degree : (scaledVariable d A z).natDegree=d := finitePolynomial_degree lead
  have hasDegree : (scaledVariable d A z).coeff d≠0 := by
    simpa [scaledVariable,finitePolynomial_coeff] using lead
  have nonzeroScale : scaledVariable d A z≠0 := by
    intro eq
    exact hasDegree (by simp [eq])
  have nonzeroReversed : B.reverse≠0 := fun eq => nonzeroB (reverse_eq_zero.mp eq)
  have nz : P≠0 := mul_ne_zero nonzeroScale nonzeroReversed
  have degP : d≤P.natDegree := by
    rw [show P=scaledVariable d A z*B.reverse from rfl,
      natDegree_mul nonzeroScale nonzeroReversed,degree]
    omega
  have roots : ∀ w, P.eval w=0 → w∈S := by
    intro w hw
    change (scaledVariable d A z*B.reverse).eval w=0 at hw
    rw [eval_mul,scaledVariable_eval d A (by omega),mul_eq_zero] at hw
    rcases hw with hw | hw
    · exact sector_scaled z w imaginary (rootsA _ hw)
    · exact sector_negative _ (reverse_root nonzeroB rootsB w hw)
  have result := coefficient_from_convex_roots S (sector_convex _) origin P nz roots d degP
  rwa [←coefficient_from_scaled_product d A B degB]
noncomputable def poweredPolynomial (d m : ℕ) (entries : ℕ → ℕ) : ℂ[X] :=
  finitePolynomial (d+1) (fun i => (entries i:ℂ)^m)

lemma powered_degree (d m : ℕ) (entries : ℕ → ℕ) (leading : 0<entries d) :
    (poweredPolynomial d m entries).natDegree=d :=
  finitePolynomial_degree (pow_ne_zero _ (Nat.cast_ne_zero.mpr leading.ne'))

lemma powered_nonzero (d m : ℕ) (entries : ℕ → ℕ) (constant : 0<entries 0) :
    poweredPolynomial d m entries≠0 := by
  intro h
  have eq := congrArg (fun P : ℂ[X] => P.coeff 0) h
  simp [poweredPolynomial,finitePolynomial_coeff,Nat.ne_of_gt constant] at eq

lemma powered_nonroot_nonneg (d m : ℕ) (entries : ℕ → ℕ) (constant : 0<entries 0)
    (z : ℂ) (imaginary : z.im=0) (realNonneg : 0≤z.re) : (poweredPolynomial d m entries).eval z≠0 := by
  have zreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp [imaginary]
  rw [zreal,poweredPolynomial,finitePolynomial_eval]
  have sum_real :
      (∑ i ∈ range (d+1), (entries i:ℂ)^m*(z.re:ℂ)^i) =
        ((∑ i ∈ range (d+1), (entries i:ℝ)^m*z.re^i:ℝ):ℂ) := by push_cast; rfl
  rw [sum_real]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg realNonneg _)
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    simpa using (pow_pos (by exact_mod_cast constant : (0:ℝ)<(entries 0:ℝ)) m)

lemma powered_successor (d m : ℕ) (entries : ℕ → ℕ) :
    poweredPolynomial d (m+1) entries =
      coefficientwise d (poweredPolynomial d m entries) (poweredPolynomial d 1 entries) := by
  ext i
  unfold coefficientwise poweredPolynomial
  simp only [finitePolynomial_coeff]
  split_ifs <;> simp [pow_succ]

lemma negative_powered_roots (d : ℕ) (entries : ℕ → ℕ) (constant : 0<entries 0)
    (leading : 0<entries d) (base : ∀ z, (poweredPolynomial d 1 entries).eval z=0 → negativeReal z) :
    ∀ m, 0<m → ∀ z, (poweredPolynomial d m entries).eval z=0 → negativeReal z := by
  intro m positive
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  clear positive
  induction j with
  | zero => exact base
  | succ j ih =>
    intro z hz
    have ordinary : z.im=0 := by
      by_contra nz
      rw [powered_successor] at hz
      exact coefficientwise_excludes_nonreal d _ _
        (powered_degree d _ _ leading) (powered_degree d _ _ leading)
        (powered_nonzero d _ _ constant) (powered_nonzero d _ _ constant) ih base z nz hz
    exact ⟨ordinary,lt_of_not_ge fun pos => powered_nonroot_nonneg d _ _ constant z ordinary pos hz⟩
open Real Complex

noncomputable def phaseVector (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)

lemma phase_re (θ : ℝ) : (phaseVector θ).re = Real.cos θ := by
  simp [phaseVector,Complex.exp_ofReal_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

lemma phase_im (θ : ℝ) : (phaseVector θ).im = Real.sin θ := by
  simp [phaseVector,Complex.exp_ofReal_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

lemma phaseVector_pow (θ : ℝ) (m : ℕ) : phaseVector θ^m = phaseVector ((m:ℝ)*θ) := by
  unfold phaseVector
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma phaseVector_neg (θ : ℝ) : phaseVector (-θ) = (phaseVector θ)⁻¹ := by
  unfold phaseVector
  push_cast
  rw [neg_mul,Complex.exp_neg]

lemma phaseVector_conj (θ : ℝ) : starRingEnd ℂ (phaseVector θ) = phaseVector (-θ) := by
  apply Complex.ext
  · simp [phase_re,Real.cos_neg]
  · simp [phase_im,Real.sin_neg]

lemma phaseVector_pi : phaseVector π = -1 := Complex.exp_pi_mul_I

lemma phaseVector_two_pi : phaseVector (2*π) = 1 := by
  apply Complex.ext
  · simp [phase_re,Real.cos_two_pi]
  · simp [phase_im,Real.sin_two_pi]

noncomputable def turnAngle : ℝ := 2*π/3

lemma turnAngle_pos : 0 < turnAngle := by unfold turnAngle; positivity
lemma turnAngle_lt_pi : turnAngle < π := by unfold turnAngle; linarith [Real.pi_pos]

noncomputable def cubePhase : ℂ := phaseVector turnAngle

lemma cubePhase_cubed : cubePhase^3=1 := by
  rw [cubePhase,phaseVector_pow,show (3:ℕ)*(turnAngle)=2*π by unfold turnAngle; ring]
  exact phaseVector_two_pi

lemma cubePhase_ne_one : cubePhase≠1 := by
  intro one
  have eq := congrArg Complex.im one
  have above := Real.sin_pos_of_pos_of_lt_pi turnAngle_pos turnAngle_lt_pi
  simp [cubePhase,phase_im] at eq
  linarith

lemma cubePhase_complement : 1+cubePhase+cubePhase^2=0 := by
  have eq : (cubePhase-1)*(1+cubePhase+cubePhase^2)=0 := by
    calc
      _ = cubePhase^3-1 := by ring
      _ = 0 := by rw [cubePhase_cubed,sub_self]
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr cubePhase_ne_one)

lemma cubePhase_conjugate : cubePhase^2=starRingEnd ℂ cubePhase := by
  rw [cubePhase,phaseVector_conj,phaseVector_neg]
  have unit : phaseVector turnAngle^3=1 := cubePhase_cubed
  apply eq_inv_of_mul_eq_one_right
  simpa [pow_succ,mul_assoc] using unit

noncomputable def rayRadius (θ : ℝ) : ℝ := Real.sin θ / Real.sin (turnAngle-θ)
noncomputable def rayAmplitude (θ : ℝ) : ℝ := Real.sin turnAngle / Real.sin (turnAngle-θ)

lemma ray_denominator {θ : ℝ} (low : 0≤θ) (high : θ<turnAngle) :
    0 < Real.sin (turnAngle-θ) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith
  · linarith [turnAngle_lt_pi]

lemma rayRadius_nonneg {θ : ℝ} (low : 0≤θ) (high : θ<turnAngle) : 0≤rayRadius θ :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi low (high.trans turnAngle_lt_pi).le)
    (ray_denominator low high).le

lemma rayRadius_pos {θ : ℝ} (low : 0<θ) (high : θ<turnAngle) : 0<rayRadius θ :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi low (high.trans turnAngle_lt_pi))
    (ray_denominator low.le high)

lemma rayAmplitude_pos {θ : ℝ} (low : 0≤θ) (high : θ<turnAngle) : 0<rayAmplitude θ :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi turnAngle_pos turnAngle_lt_pi) (ray_denominator low high)

lemma rayRadius_increases {a b : ℝ} (low : 0≤a) (less : a<b) (high : b<turnAngle) :
    rayRadius a < rayRadius b := by
  have denA := ray_denominator low (less.trans high)
  have denB := ray_denominator (low.trans less.le) high
  unfold rayRadius
  apply (div_lt_div_iff₀ denA denB).2
  have det : Real.sin b*Real.sin (turnAngle-a)-Real.sin a*Real.sin (turnAngle-b) =
      Real.sin turnAngle*Real.sin (b-a) := by
    simp only [Real.sin_sub]
    ring
  have right : 0<Real.sin (b-a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [turnAngle_lt_pi])
  have pos : 0<Real.sin turnAngle*Real.sin (b-a) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi turnAngle_pos turnAngle_lt_pi) right
  linarith

lemma ray_exact {θ : ℝ} (low : 0≤θ) (high : θ<turnAngle) :
    1+(rayRadius θ:ℂ)*cubePhase = (rayAmplitude θ:ℂ)*phaseVector θ := by
  have den := ray_denominator low high
  apply Complex.ext
  · simp only [rayRadius,rayAmplitude,cubePhase,Complex.add_re,Complex.one_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_re]
    field_simp
    rw [Real.sin_sub]
    ring
  · simp only [rayRadius,rayAmplitude,cubePhase,Complex.add_im,Complex.one_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,phase_im]
    ring

lemma phaseVector_norm (θ : ℝ) : ‖phaseVector θ‖=1 := by
  simp [phaseVector,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

lemma rayAmplitude_lt {θ : ℝ} (low : 0<θ) (high : θ<turnAngle) :
    rayAmplitude θ < 1+rayRadius θ := by
  let r := rayRadius θ
  let a := rayAmplitude θ
  have rpos : 0<r := rayRadius_pos low high
  have apos : 0<a := rayAmplitude_pos low.le high
  have normEq : ‖1+(r:ℂ)*cubePhase‖ = a := by
    rw [ray_exact low.le high,norm_mul,phaseVector_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos apos]
  have sq : Complex.normSq (1+(r:ℂ)*cubePhase) = 1+2*r*Real.cos turnAngle+r^2 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero,
      cubePhase,phase_re,phase_im]
    linear_combination r^2 * Real.sin_sq_add_cos_sq turnAngle
  rw [Complex.normSq_eq_norm_sq,normEq] at sq
  have coslt : Real.cos turnAngle < 1 := by
    rw [←Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
      ⟨turnAngle_pos.le,turnAngle_lt_pi.le⟩ turnAngle_pos
  have delta : 0 < r*(1-Real.cos turnAngle) := mul_pos rpos (sub_pos.mpr coslt)
  nlinarith
noncomputable def trinomial : ℂ[X] := 1+X+X^2
noncomputable def triPoly (h : ℕ) : ℂ[X] := trinomial^h

lemma trinomial_degree : trinomial.natDegree=2 := by
  unfold trinomial
  have small : (1+X:ℂ[X]).natDegree≤1 := (natDegree_add_le _ _).trans (by simp)
  rw [natDegree_add_eq_right_of_natDegree_lt (small.trans_lt (by simp)),natDegree_X_pow]

lemma trinomial_monic : trinomial.Monic := by
  unfold Monic leadingCoeff
  rw [trinomial_degree]
  change ((1+X+X^2:ℂ[X]).coeff 2) = 1
  rw [coeff_add,coeff_add,coeff_X_pow_self]
  have one : (1:ℂ[X]).coeff 2=0 := by rw [Polynomial.coeff_one]; norm_num
  have var : (X:ℂ[X]).coeff 2=0 := by rw [coeff_X]; norm_num
  rw [one,var,zero_add,zero_add]

lemma tri_degree (h : ℕ) : (triPoly h).natDegree=2*h := by
  rw [triPoly,trinomial_monic.natDegree_pow,trinomial_degree,mul_comm]

lemma tri_monic (h : ℕ) : (triPoly h).Monic := trinomial_monic.pow h

lemma tri_coeff_count (h j : ℕ) :
    (triPoly h).coeff j =
      ((univ.filter (fun w : Fin h → Fin 3 => digitTotal w=j)).card:ℂ) := by
  classical
  rw [triPoly,trinomial,←all_words_generating h (X:ℂ[X]),Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [←sum_filter]
  simp [eq_comm]

noncomputable def thirdSection (n : ℕ) : ℂ[X] :=
  finitePolynomial (2*n+1) (fun j => (triPoly (3*n)).coeff (3*j))

lemma thirdSection_degree (n : ℕ) : (thirdSection n).natDegree=2*n := by
  apply finitePolynomial_degree
  rw [show 3*(2*n)=(triPoly (3*n)).natDegree by rw [tri_degree]; omega,coeff_natDegree]
  simp [(tri_monic (3*n)).leadingCoeff]

lemma thirdSection_monic (n : ℕ) : (thirdSection n).Monic := by
  unfold Monic leadingCoeff
  rw [thirdSection_degree,thirdSection,finitePolynomial_coeff,if_pos (by omega),
    show 3*(2*n)=(triPoly (3*n)).natDegree by rw [tri_degree]; omega,coeff_natDegree]
  exact (tri_monic (3*n)).leadingCoeff

lemma thirdSection_eval (n : ℕ) (x : ℂ) :
    (thirdSection n).eval x = ∑ w : Fin (3*n) → Fin 3,
      if digitTotal w%3=0 then x^(digitTotal w/3) else 0 := by
  classical
  rw [thirdSection,finitePolynomial_eval]
  calc
    _ = ∑ i ∈ range (2*n+1), ∑ w : Fin (3*n) → Fin 3,
        if digitTotal w=3*i then x^i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [tri_coeff_count,←sum_filter]
      simp [sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      have cap := total_bound w
      let q := digitTotal w / 3
      have inRange : q ∈ range (2*n+1) := mem_range.mpr (by dsimp [q]; omega)
      rw [sum_eq_single_of_mem q inRange]
      · by_cases d : digitTotal w%3=0
        · have valid : digitTotal w=3*q := by dsimp [q]; omega
          rw [if_pos valid,if_pos d]
        · have invalid : digitTotal w≠3*q := by dsimp [q]; omega
          rw [if_neg invalid,if_neg d]
      · intro b _ diff
        have absent : digitTotal w≠3*b := by
          intro eq
          apply diff
          dsimp [q]
          omega
        simp [absent]

lemma cubePhase_filter (d : ℕ) :
    1+cubePhase^d+(cubePhase^2)^d = (if d%3=0 then 3 else 0 : ℂ) := by
  have decompose : d=d/3*3+d%3 := by omega
  have w₂ : (cubePhase^2)^3=1 := by
    rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,cubePhase_cubed,one_pow]
  conv_lhs => rw [decompose,pow_add,pow_add,mul_comm (d/3) 3,pow_mul,pow_mul,
    cubePhase_cubed,w₂,one_pow,one_mul,one_mul]
  have bounds : d%3<3 := Nat.mod_lt _ (by decide)
  generalize d%3=t at *
  interval_cases t
  · norm_num
  · simpa using cubePhase_complement
  · have powFour : (cubePhase^2)^2=cubePhase := by
      rw [←pow_mul,show 2*2=3+1 by decide,pow_add,cubePhase_cubed,pow_one,one_mul]
    simp only [powFour,show ¬(2:ℕ)=0 by decide,if_false]
    simpa [add_comm,add_left_comm,add_assoc] using cubePhase_complement

lemma thirdSection_filter (n : ℕ) (a : ℂ) :
    3*(thirdSection n).eval (a^3) =
      (triPoly (3*n)).eval a + (triPoly (3*n)).eval (a*cubePhase) +
        (triPoly (3*n)).eval (a*cubePhase^2) := by
  classical
  have wordEval (x : ℂ) : (triPoly (3*n)).eval x =
      ∑ w : Fin (3*n) → Fin 3, x^(digitTotal w) := by
    rw [triPoly,trinomial]
    simp only [eval_pow,eval_add,eval_one,eval_X]
    exact (all_words_generating (3*n) x).symm
  rw [thirdSection_eval,wordEval,wordEval,wordEval,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  let d := digitTotal w
  change 3*(if d%3=0 then (a^3)^(d/3) else 0) = a^d+(a*cubePhase)^d+(a*cubePhase^2)^d
  have factor : a^d+(a*cubePhase)^d+(a*cubePhase^2)^d =
      a^d*(1+cubePhase^d+(cubePhase^2)^d) := by
    rw [mul_pow,mul_pow]
    ring
  rw [factor,cubePhase_filter]
  split_ifs with valid
  · rw [←pow_mul,show 3*(d/3)=d by omega]
    ring
  · simp
lemma root_between_signs {f : ℝ → ℝ} (continuous : Continuous f) {a b : ℝ}
    (ordered : a<b) (differentSigns : f a*f b<0) :
    ∃ x, a<x ∧ x<b ∧ f x=0 := by
  have different : (f a<0 ∧ 0<f b) ∨ (0<f a ∧ f b<0) := by
    simpa [and_comm,or_comm] using mul_neg_iff.mp differentSigns
  have existsClosed : ∃ x ∈ Set.Icc a b, f x=0 := by
    rcases different with ⟨left,right⟩ | ⟨left,right⟩
    · exact intermediate_value_Icc ordered.le continuous.continuousOn ⟨left.le,right.le⟩
    · exact intermediate_value_Icc' ordered.le continuous.continuousOn ⟨right.le,left.le⟩
  obtain ⟨x,inside,zero⟩ := existsClosed
  refine ⟨x,lt_of_le_of_ne inside.1 ?_,lt_of_le_of_ne inside.2 ?_,zero⟩
  · intro equal
    rw [equal,zero,zero_mul] at differentSigns
    exact (lt_irrefl _) differentSigns
  · intro equal
    rw [←equal,zero,mul_zero] at differentSigns
    exact (lt_irrefl _) differentSigns

lemma all_roots_from_locations (P : ℂ[X]) (N : ℕ) (nz : P≠0) (degree : P.natDegree≤N)
    (root : Fin N → ℝ) (root_inj : Function.Injective root) (below : ∀ i, root i<0)
    (each : ∀ i, P.eval (root i:ℂ)=0) : ∀ z, P.eval z=0 → negativeReal z := by
  classical
  let seen := univ.image (fun i : Fin N => (root i:ℂ))
  have seen_card : seen.card=N := by
    rw [show seen.card=(univ : Finset (Fin N)).card from card_image_of_injective _ (Complex.ofReal_injective.comp root_inj)]
    simp
  have seen_roots : seen⊆P.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    exact each i
  intro z hz
  by_contra missing
  have notSeen : z∉seen := by
    intro inSeen
    apply missing
    obtain ⟨i,_,rfl⟩ := mem_image.mp inSeen
    exact ⟨Complex.ofReal_im _,below i⟩
  have present : z∈P.roots.toFinset := by
    rwa [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
  have limit := (card_le_card (insert_subset present seen_roots)).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans degree))
  rw [card_insert_of_notMem notSeen,seen_card] at limit
  omega

lemma all_roots_from_negative_samples (P : ℂ[X]) (N : ℕ) (nz : P≠0) (degree : P.natDegree≤N)
    (sample : Fin (N+1) → ℝ) (decreasing : StrictAnti sample) (leftOfZero : ∀ i, sample i≤0)
    (isReal : ∀ x : ℝ, (P.eval (x:ℂ)).im=0)
    (signs : ∀ i : Fin N,
      (P.eval (sample i.castSucc:ℂ)).re*(P.eval (sample i.succ:ℂ)).re<0) :
    ∀ z, P.eval z=0 → negativeReal z := by
  classical
  let f : ℝ → ℝ := fun x => (P.eval (x:ℂ)).re
  have cont : Continuous f := Complex.continuous_re.comp (P.continuous.comp Complex.continuous_ofReal)
  have each (i : Fin N) : ∃ x, sample i.succ<x ∧ x<sample i.castSucc ∧ f x=0 := by
    have dec : sample i.succ<sample i.castSucc := decreasing (show i.castSucc < i.succ by
      exact Fin.lt_iff_val_lt_val.mpr (by simp))
    apply root_between_signs cont dec
    change (P.eval (sample i.succ:ℂ)).re*(P.eval (sample i.castSucc:ℂ)).re<0
    rw [mul_comm]
    exact signs i
  choose root hroot using each
  have root_inj : Function.Injective root := by
    apply (show StrictAnti root from ?_).injective
    intro i j lt
    have before : i.succ≤j.castSucc := Fin.le_iff_val_le_val.mpr
      (by exact Nat.lt_iff_add_one_le.mp (Fin.lt_iff_val_lt_val.mp lt))
    exact (hroot j).2.1.trans_le ((decreasing.antitone before).trans (hroot i).1.le)
  apply all_roots_from_locations P N nz degree root root_inj
  · exact fun i => (hroot i).2.1.trans_le (leftOfZero _)
  · intro i
    apply Complex.ext
    · exact (hroot i).2.2
    · exact isReal (root i)
lemma tri_eval_conj (m : ℕ) (z : ℂ) :
    starRingEnd ℂ ((triPoly m).eval z) = (triPoly m).eval (starRingEnd ℂ z) := by
  simp [triPoly,trinomial,eval_add,eval_pow,eval_X,map_add,map_pow]

lemma tri_eval_formula (m : ℕ) (r : ℝ) (z : ℂ) (radiusCube : z^3=-(r:ℂ)^3)
    (notOne : z≠1) :
    (triPoly m).eval z = (((1:ℂ)+(r:ℂ)^3)/(1-z))^m := by
  simp only [triPoly,trinomial,eval_pow,eval_add,eval_one,eval_X]
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr notOne.symm)).2
  calc
    (1+z+z^2)*(1-z) = 1-z^3 := by ring
    _ = _ := by rw [radiusCube,sub_neg_eq_add]

lemma third_sample_formula (n : ℕ) (θ : ℝ) (low : 0≤θ) (high : θ<turnAngle) :
    let r := rayRadius θ
    let a := rayAmplitude θ
    let m := 3*n
    3*((thirdSection n).eval ((-r^3:ℝ):ℂ)).re =
      (1+r^3)^m/(1+r)^m + 2*((1+r^3)^m/a^m)*Real.cos ((m:ℝ)*θ) := by
  dsimp only
  let r := rayRadius θ
  let a := rayAmplitude θ
  let m := 3*n
  have r0 : 0≤r := rayRadius_nonneg low high
  have a0 : 0<a := rayAmplitude_pos low high
  have ray : 1+(r:ℂ)*cubePhase = (a:ℂ)*phaseVector θ := ray_exact low high
  have basic : (triPoly m).eval (-(r:ℂ)) =
      (((1+r^3)^m/(1+r)^m:ℝ):ℂ) := by
    rw [tri_eval_formula m r (-(r:ℂ)) (by ring) (by
      intro eq
      have re := congrArg Complex.re eq
      simp at re
      linarith)]
    push_cast
    rw [sub_neg_eq_add,div_pow]
  have rayNbr : -(r:ℂ)*cubePhase≠1 := by
    intro eq
    have contradiction : (a:ℂ)*phaseVector θ = 0 := by
      rw [←ray]
      have eq' : (r:ℂ)*cubePhase = -1 := by
        rw [neg_mul] at eq
        exact eq_neg_of_add_eq_zero_left (by rw [←eq]; ring)
      rw [eq',add_neg_cancel]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr a0.ne') (Complex.exp_ne_zero _) contradiction
  have angled : (triPoly m).eval (-(r:ℂ)*cubePhase) =
      (((1+r^3)^m/a^m:ℝ):ℂ)*phaseVector (-((m:ℝ)*θ)) := by
    have cubed : (-(r:ℂ)*cubePhase)^3 = -(r:ℂ)^3 := by
      rw [mul_pow,cubePhase_cubed,mul_one]
      ring
    rw [tri_eval_formula m r _ cubed rayNbr]
    rw [neg_mul,sub_neg_eq_add,ray,div_pow,mul_pow,phaseVector_pow,phaseVector_neg]
    push_cast
    simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm]
  have reflected : (triPoly m).eval (-(r:ℂ)*cubePhase^2) =
      starRingEnd ℂ ((triPoly m).eval (-(r:ℂ)*cubePhase)) := by
    rw [tri_eval_conj,cubePhase_conjugate]
    simp
  have full := thirdSection_filter n (-(r:ℂ))
  have cubic : (-(r:ℂ))^3 = ((-r^3:ℝ):ℂ) := by push_cast; ring
  rw [cubic,basic,reflected,angled] at full
  have re := congrArg Complex.re full
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,phase_re,Real.cos_neg] at re
  push_cast at re
  norm_num at re
  change 3*((thirdSection n).eval ((-r^3:ℝ):ℂ)).re =
    (1+r^3)^m/(1+r)^m + 2*((1+r^3)^m/a^m)*Real.cos ((m:ℝ)*θ)
  push_cast
  linarith
noncomputable def sampleLevel (n : ℕ) (i : Fin (2*n+1)) : ℝ :=
  if i.val=2*n then (i.val:ℝ)-1/4 else (i.val:ℝ)

noncomputable def samplePhase (n : ℕ) (i : Fin (2*n+1)) : ℝ :=
  sampleLevel n i * π / (3*(n:ℝ))

lemma sampleLevel_nonnegative (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) :
    0≤sampleLevel n i := by
  unfold sampleLevel
  split_ifs with final
  · have big : 1 ≤ i.val := by omega
    have realBig : (1:ℝ) ≤ i.val := by exact_mod_cast big
    linarith
  · positivity

lemma sampleLevel_upper (n : ℕ) (i : Fin (2*n+1)) : sampleLevel n i < 2*(n:ℝ) := by
  unfold sampleLevel
  split_ifs with final
  · have eq : (i.val:ℝ)=2*(n:ℝ) := by exact_mod_cast final
    linarith
  · have small : i.val<2*n := by have := i.isLt; omega
    exact_mod_cast small

lemma samplePhase_bounds (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) :
    0≤samplePhase n i ∧ samplePhase n i<turnAngle := by
  have n0 : (0:ℝ)<n := by exact_mod_cast positive
  unfold samplePhase turnAngle
  constructor
  · exact div_nonneg (mul_nonneg (sampleLevel_nonnegative n positive i) Real.pi_pos.le) (by positivity)
  · apply (div_lt_iff₀ (by positivity : 0<3*(n:ℝ))).2
    have bound := mul_lt_mul_of_pos_right (sampleLevel_upper n i) Real.pi_pos
    linarith only [bound]

lemma samplePhase_strict (n : ℕ) (positive : 0<n) : StrictMono (samplePhase n) := by
  intro i j lt
  have small : i.val<j.val := lt
  have before : i.val≠2*n := by have := j.isLt; omega
  have spacing : (i.val:ℝ)+1≤j.val := by exact_mod_cast (Nat.succ_le_of_lt small)
  have lower : sampleLevel n i < sampleLevel n j := by
    unfold sampleLevel
    rw [if_neg before]
    split_ifs <;> linarith
  have n0 : (0:ℝ)<n := by exact_mod_cast positive
  unfold samplePhase
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right lower Real.pi_pos) (by positivity)

lemma third_original_real (n : ℕ) (x : ℝ) :
    ((thirdSection n).eval (x:ℂ)).im=0 := by
  rw [thirdSection,finitePolynomial_eval]
  simp [Complex.im_sum,tri_coeff_count,←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul]

noncomputable def samplePoint (n : ℕ) (i : Fin (2*n+1)) : ℝ := -(rayRadius (samplePhase n i))^3

lemma samplePoint_strict (n : ℕ) (positive : 0<n) : StrictAnti (samplePoint n) := by
  intro i j order
  have a := samplePhase_bounds n positive i
  have b := samplePhase_bounds n positive j
  have lt := rayRadius_increases a.1 (samplePhase_strict n positive order) b.2
  have nonneg := rayRadius_nonneg a.1 a.2
  exact neg_lt_neg (pow_lt_pow_left₀ lt nonneg (by decide))

lemma samplePoint_nonpositive (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) :
    samplePoint n i≤0 := by
  obtain ⟨low,high⟩ := samplePhase_bounds n positive i
  exact neg_nonpos.mpr (pow_nonneg (rayRadius_nonneg low high) _)

lemma sample_cos_interior (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) (interior : i.val≠2*n) :
    Real.cos ((3*(n:ℝ))*samplePhase n i) = (-1:ℝ)^i.val := by
  have n0 : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
  have angle : (3*(n:ℝ))*samplePhase n i = (i.val:ℝ)*π := by
    unfold samplePhase sampleLevel
    rw [if_neg interior]
    field_simp
  rw [angle,Real.cos_nat_mul_pi]

lemma sample_cos_last (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) (last : i.val=2*n) :
    0<Real.cos ((3*(n:ℝ))*samplePhase n i) := by
  have n0 : (n:ℝ)≠0 := by exact_mod_cast positive.ne'
  have angle : (3*(n:ℝ))*samplePhase n i = ((2*n:ℕ):ℝ)*π - π/4 := by
    unfold samplePhase sampleLevel
    rw [if_pos last,last]
    field_simp
  rw [angle,Real.cos_nat_mul_pi_sub,pow_mul]
  norm_num

lemma third_sample_sign (n : ℕ) (positive : 0<n) (i : Fin (2*n+1)) :
    0<(-1:ℝ)^i.val*((thirdSection n).eval (samplePoint n i:ℂ)).re := by
  let θ := samplePhase n i
  let v := ((thirdSection n).eval (samplePoint n i:ℂ)).re
  let r := rayRadius θ
  let a := rayAmplitude θ
  let m := 3*n
  obtain ⟨low,high⟩ := samplePhase_bounds n positive i
  have r0 := rayRadius_nonneg low high
  have a0 := rayAmplitude_pos low high
  let U : ℝ := (1+r^3)^m/a^m
  let L : ℝ := (1+r^3)^m/(1+r)^m
  have plus : 0<(1+r^3)^m := pow_pos (by
    have : 0≤r^3 := pow_nonneg r0 _
    linarith) _
  have L0 : 0<L := div_pos plus (pow_pos (by linarith) _)
  have U0 : 0<U := div_pos plus (pow_pos a0 _)
  have formula : 3*v = L+2*U*Real.cos ((m:ℝ)*θ) := third_sample_formula n θ low high
  have castM : (m:ℝ)=3*(n:ℝ) := by simp [m]
  change 0<(-1:ℝ)^i.val * v
  by_cases final : i.val=2*n
  · have cos0 := sample_cos_last n positive i final
    rw [castM] at formula
    have term0 : 0<2*U*Real.cos (3*(n:ℝ)*θ) := mul_pos (mul_pos (by norm_num) U0) cos0
    rw [final,pow_mul]
    norm_num
    linarith
  have cosEq := sample_cos_interior n positive i final
  rw [castM,cosEq] at formula
  have sign : (-1:ℝ)^i.val = 1 ∨ (-1:ℝ)^i.val = -1 := by
    rcases Nat.even_or_odd i.val with good | bad
    · exact Or.inl (good.neg_one_pow)
    · exact Or.inr (bad.neg_one_pow)
  rcases sign with plusOne | minusOne
  · rw [plusOne,mul_one] at formula
    rw [plusOne,one_mul]
    linarith
  · have iPos : 0 < i.val := by
      by_contra zero
      have iZero : i.val=0 := by omega
      norm_num [iZero] at minusOne
    have θPos : 0<θ := by
      have n0 : (0:ℝ)<n := by exact_mod_cast positive
      have i0 : (0:ℝ) < i.val := by exact_mod_cast iPos
      unfold θ samplePhase sampleLevel
      simp only [if_neg final]
      positivity
    have rMore := rayAmplitude_lt θPos high
    have denom : a^m < (1+r)^m := pow_lt_pow_left₀ rMore a0.le (by omega)
    have less : L<U := (div_lt_div_iff_of_pos_left plus (pow_pos (by linarith) _)
      (pow_pos a0 _)).mpr denom
    rw [minusOne] at formula ⊢
    linarith

lemma thirdSection_negative_roots (n : ℕ) (positive : 0<n) :
    ∀ z, (thirdSection n).eval z=0 → negativeReal z := by
  apply all_roots_from_negative_samples (thirdSection n) (2*n)
    (thirdSection_monic n).ne_zero (thirdSection_degree n).le (samplePoint n)
    (samplePoint_strict n positive) (samplePoint_nonpositive n positive) (third_original_real n)
  intro i
  have a := third_sample_sign n positive i.castSucc
  have b := third_sample_sign n positive i.succ
  let left := ((thirdSection n).eval (samplePoint n i.castSucc:ℂ)).re
  let right := ((thirdSection n).eval (samplePoint n i.succ:ℂ)).re
  change 0<(-1:ℝ)^i.val*left at a
  change 0<(-1:ℝ)^(i.val+1)*right at b
  have both := mul_pos a b
  have unit : ((-1:ℝ)^i.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  rw [pow_succ] at both
  have simplified : ((-1:ℝ)^i.val*left)*((-1:ℝ)^i.val*(-1)*right) =
      -((((-1:ℝ)^i.val)^2)* (left*right)) := by ring
  rw [simplified,unit,one_mul] at both
  exact neg_pos.mp both
lemma rootWord_low (h : ℕ) (tall : 3≤h) : ∃ w : Fin h → Fin 3, digitTotal w=3 := by
  let w : Fin h → Fin 3 := fun i => if i.val<3 then 0 else 2
  refine ⟨w,?_⟩
  unfold digitTotal
  have digit_w (i : Fin h) : digit (w i) = if i.val<3 then 1 else 0 := by
    by_cases small : i.val<3 <;> simp [w,small,digit]
  simp only [digit_w]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<3 then 1 else 0),←sum_filter]
  have filtered : (range h).filter (fun j => j<3) = range 3 := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [filtered]
  simp

def flipMove (m : Fin 3) : Fin 3 := if m=0 then 0 else if m=1 then 2 else 1

lemma digit_flip (m : Fin 3) : digit m + digit (flipMove m)=2 := by
  fin_cases m <;> decide

lemma rootWord_high (h : ℕ) (tall : 3≤h) : ∃ w : Fin h → Fin 3, digitTotal w=2*h-3 := by
  obtain ⟨lo,scored⟩ := rootWord_low h tall
  let hi := fun i => flipMove (lo i)
  refine ⟨hi,?_⟩
  have addScore : digitTotal lo+digitTotal hi=2*h := by
    unfold digitTotal
    rw [←sum_add_distrib]
    simp [hi,digit_flip,mul_comm]
  omega

lemma tri_coeff_positive_of_word (h j : ℕ) (w : Fin h → Fin 3) (size : digitTotal w=j) :
    (triPoly h).coeff j≠0 := by
  rw [tri_coeff_count]
  apply Nat.cast_ne_zero.mpr
  apply ne_of_gt
  apply card_pos.mpr
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,size⟩⟩

noncomputable def oddSection (n : ℕ) : ℂ[X] :=
  finitePolynomial n (fun i => (triPoly (3*n)).coeff (6*i+3))

lemma odd_degree (n : ℕ) (positive : 0<n) : (oddSection n).natDegree=n-1 := by
  unfold oddSection
  rw [show n=n-1+1 by omega]
  apply finitePolynomial_degree
  obtain ⟨w,hw⟩ := rootWord_high (3*(n-1+1)) (by omega)
  apply tri_coeff_positive_of_word _ _ w
  omega

lemma odd_const_ne_zero (n : ℕ) (positive : 0<n) : (oddSection n).coeff 0≠0 := by
  rw [oddSection,finitePolynomial_coeff,if_pos positive]
  obtain ⟨w,hw⟩ := rootWord_low (3*n) (by omega)
  exact tri_coeff_positive_of_word _ _ w (by simpa using hw)

lemma odd_nonzero (n : ℕ) (positive : 0<n) : oddSection n≠0 := by
  intro z
  exact odd_const_ne_zero n positive (by simp [z])

lemma odd_eval_real (n : ℕ) (x : ℝ) : ((oddSection n).eval (x:ℂ)).im=0 := by
  rw [oddSection,finitePolynomial_eval]
  simp [Complex.im_sum,tri_coeff_count,←Complex.ofReal_natCast,←Complex.ofReal_pow,←Complex.ofReal_mul]

lemma pair_summation {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ range (2*n+1), f i) = f (2*n)+(∑ j ∈ range n, (f (2*j)+f (2*j+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    have index : 2*(n+1)=2*n+1+1 := by omega
    rw [index]
    abel

lemma even_imaginary_power (r : ℝ) (i : ℕ) : ((r:ℂ)*Complex.I)^(2*i) = ((-r^2:ℝ)^i:ℂ) := by
  rw [pow_mul,mul_pow,Complex.I_sq]
  push_cast
  ring

lemma odd_imaginary_power (r : ℝ) (i : ℕ) :
    ((r:ℂ)*Complex.I)^(2*i+1) = ((-r^2:ℝ)^i:ℂ)*((r:ℂ)*Complex.I) := by
  rw [pow_succ,even_imaginary_power]

lemma odd_imaginary_evaluation (n : ℕ) (r : ℝ) :
    ((thirdSection n).eval ((r:ℂ)*Complex.I)).im =
      r * ((oddSection n).eval ((-r^2:ℝ):ℂ)).re := by
  rw [thirdSection,oddSection,finitePolynomial_eval,finitePolynomial_eval,pair_summation]
  have evenTerm (j : ℕ) :
      ((triPoly (3*n)).coeff (3*(2*j))*((r:ℂ)*Complex.I)^(2*j)).im=0 := by
    rw [even_imaginary_power,tri_coeff_count]
    simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.natCast_im,Complex.ofReal_im,mul_zero,zero_mul,zero_add]
  have oddTerm (j : ℕ) :
      ((triPoly (3*n)).coeff (3*(2*j+1))*((r:ℂ)*Complex.I)^(2*j+1)).im =
        r*((triPoly (3*n)).coeff (6*j+3)*((-r^2:ℝ):ℂ)^j).re := by
    rw [odd_imaginary_power,show 3*(2*j+1)=6*j+3 by omega,tri_coeff_count]
    push_cast
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      zero_add,add_zero,sub_zero]
    ring
  simp only [Complex.add_im,Complex.im_sum,Complex.re_sum,evenTerm,zero_add,oddTerm,mul_sum]
lemma phaseVector_add (x y : ℝ) : phaseVector (x+y)=phaseVector x*phaseVector y := by
  unfold phaseVector
  push_cast
  rw [add_mul,Complex.exp_add]

lemma factor_polar (a r : ℝ) (positive : 0<a) :
    (a:ℂ)+(r:ℂ)*Complex.I =
      ((a/Real.cos (Real.arctan (r/a)):ℝ):ℂ)*phaseVector (Real.arctan (r/a)) := by
  let θ := Real.arctan (r/a)
  have cos0 : 0<Real.cos θ := Real.cos_arctan_pos _
  have ratio : Real.sin θ / Real.cos θ = r/a := by
    rw [←Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,phase_re]
    change a = a/Real.cos θ * Real.cos θ
    field_simp
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,mul_one,mul_zero,zero_mul,zero_add,add_zero,phase_im]
    change r = a/Real.cos θ*Real.sin θ
    calc
      r = a*(r/a) := by field_simp
      _ = a*(Real.sin θ/Real.cos θ) := by rw [ratio]
      _ = _ := by ring

noncomputable def polarAngle (roots : Multiset ℂ) (r : ℝ) : ℝ :=
  (roots.map fun z => Real.arctan (r/(-z.re))).sum

noncomputable def polarScale (roots : Multiset ℂ) (r : ℝ) : ℝ :=
  (roots.map fun z => (-z.re)/Real.cos (Real.arctan (r/(-z.re)))).prod

lemma polar_product (roots : Multiset ℂ) (negative : ∀ z∈roots, negativeReal z) (r : ℝ) :
    (roots.map (fun z => (r:ℂ)*Complex.I-z)).prod =
      (polarScale roots r:ℂ)*phaseVector (polarAngle roots r) ∧ 0<polarScale roots r := by
  induction roots using Multiset.induction_on with
  | empty =>
    simp [polarScale,polarAngle,phaseVector]
  | cons x xs ih =>
    have one := negative x (by simp)
    have tail : ∀ z∈xs, negativeReal z := fun z hz => negative z (by simp [hz])
    obtain ⟨same,positive⟩ := ih tail
    have a0 : 0 < -x.re := neg_pos.mpr one.2
    have declared : (r:ℂ)*Complex.I-x = ((-x.re:ℝ):ℂ)+(r:ℂ)*Complex.I := by
      have real : x=(x.re:ℂ) := by apply Complex.ext <;> simp [one.1]
      rw [real]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    constructor
    · simp only [Multiset.map_cons,Multiset.prod_cons,declared,factor_polar _ _ a0,same,
        polarAngle,polarScale,Multiset.sum_cons,phaseVector_add]
      push_cast
      ring
    · simp only [polarScale,Multiset.map_cons,Multiset.prod_cons]
      exact mul_pos (div_pos a0 (Real.cos_arctan_pos _)) positive

lemma polar_angle_continuous (roots : Multiset ℂ) : Continuous (polarAngle roots) := by
  induction roots using Multiset.induction_on with
  | empty =>
    have empty : polarAngle (0:Multiset ℂ) = fun _ => 0 := by funext r; simp [polarAngle]
    rw [empty]
    exact continuous_const
  | cons x xs ih =>
    have cons : polarAngle (x::ₘxs) = fun r => Real.arctan (r/(-x.re))+polarAngle xs r := by
      funext r
      simp [polarAngle]
    rw [cons]
    exact (Real.continuous_arctan.comp (continuous_id.div_const (-x.re))).add ih

lemma polar_angle_zero (roots : Multiset ℂ) : polarAngle roots 0=0 := by
  induction roots using Multiset.induction_on with
  | empty => simp [polarAngle]
  | cons x xs ih => simpa [polarAngle] using ih

lemma polar_angle_eventually_above (roots : Multiset ℂ) (negative : ∀ z∈roots, negativeReal z)
    (nonempty : roots ≠ 0) (target : ℝ) (positive : 0<target)
    (limit : target<(roots.card:ℝ)*(π/2)) :
    ∃ r : ℝ, 0<r ∧ polarAngle roots r=target := by
  let φ := target/(roots.card:ℝ)
  have count0 : 0<(roots.card:ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr nonempty)
  have phi0 : 0<φ := div_pos positive count0
  have phiBound : φ<π/2 := by
    apply (div_lt_iff₀ count0).2
    linarith
  have tan0 : 0<Real.tan φ := by
    have := Real.tan_pos_of_pos_of_lt_pi_div_two phi0 phiBound
    exact this
  let total := (roots.map (fun z => -z.re)).sum
  have eachNonnegative : ∀ z∈roots, 0≤-z.re := fun z hz => (neg_pos.mpr (negative z hz).2).le
  have totalNonneg : 0≤total :=
    Multiset.sum_nonneg (by intro y hy; rcases Multiset.mem_map.mp hy with ⟨z,hz,rfl⟩; exact eachNonnegative z hz)
  let bound := (total+1)*(Real.tan φ+1)
  have bound0 : 0<bound := by dsimp [bound]; positivity
  have surpass (z : ℂ) (hz : z∈roots) : φ<Real.arctan (bound/(-z.re)) := by
    have az : 0 < -z.re := neg_pos.mpr (negative z hz).2
    have leTotal : -z.re≤total := by
      apply Multiset.single_le_sum
      · intro y hy
        obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hy
        exact eachNonnegative w hw
      · exact Multiset.mem_map.mpr ⟨z,hz,rfl⟩
    rw [←Real.arctan_tan (by linarith [Real.pi_pos] : -(π/2)<φ) phiBound]
    apply Real.arctan_strictMono
    apply (lt_div_iff₀ az).2
    dsimp [bound]
    nlinarith [mul_nonneg tan0.le (sub_nonneg.mpr leTotal)]
  have larger : (roots.card:ℝ)*φ < polarAngle roots bound := by
    have numberSum (s : Multiset ℂ) (good : ∀ z∈s, φ < Real.arctan (bound/(-z.re))) :
        (s.card:ℝ)*φ ≤ polarAngle s bound := by
      induction s using Multiset.induction_on with
      | empty => simp [polarAngle]
      | cons x xs ih =>
        have top := good x (by simp)
        have tail := ih (fun z hz => good z (by simp [hz]))
        simp only [polarAngle,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
          Multiset.map_cons,Multiset.sum_cons] at *
        linarith
    induction roots using Multiset.induction_on with
    | empty => exact (nonempty rfl).elim
    | cons x xs _ =>
      have top := surpass x (by simp)
      have tail := numberSum xs (fun z hz => surpass z (by simp [hz]))
      simp only [polarAngle,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
        Multiset.map_cons,Multiset.sum_cons] at *
      linarith
  have eq : (roots.card:ℝ)*φ=target := by dsimp [φ]; field_simp
  have inInterval : target ∈ Set.Icc (polarAngle roots 0) (polarAngle roots bound) := by
    rw [polar_angle_zero]
    rw [eq] at larger
    exact ⟨positive.le,larger.le⟩
  obtain ⟨r,inside,found⟩ := intermediate_value_Icc bound0.le
    (polar_angle_continuous roots).continuousOn inInterval
  refine ⟨r,lt_of_le_of_ne inside.1 ?_,found⟩
  intro zero
  rw [←zero,polar_angle_zero] at found
  linarith
lemma odd_negative_roots (n : ℕ) (positive : 0<n) :
    ∀ z, (oddSection n).eval z=0 → negativeReal z := by
  classical
  let roots := (thirdSection n).roots
  have split : (thirdSection n).Splits := IsAlgClosed.splits _
  have count : roots.card=2*n :=
    split.natDegree_eq_card_roots.symm.trans (thirdSection_degree n)
  have notEmpty : roots≠0 := by
    intro zero
    rw [zero,Multiset.card_zero] at count
    omega
  have allNegative (z : ℂ) (mem : z∈roots) : negativeReal z :=
    thirdSection_negative_roots n positive z (Polynomial.isRoot_of_mem_roots mem)
  have rootAt (i : Fin (n-1)) : ∃ r : ℝ, 0<r ∧ polarAngle roots r = ((i.val+1:ℕ):ℝ)*π := by
    have p : 0 < (((i.val+1:ℕ):ℝ)*π) := mul_pos (by positivity) Real.pi_pos
    have index : i.val+1<n := by have := i.isLt; omega
    have realIndex : ((i.val+1:ℕ):ℝ)<(n:ℝ) := by exact_mod_cast index
    have bound := mul_lt_mul_of_pos_right realIndex Real.pi_pos
    apply polar_angle_eventually_above roots allNegative notEmpty _ p
    rw [count]
    push_cast
    push_cast at bound
    nlinarith only [bound]
  choose radius good using rootAt
  let coordinate (i : Fin (n-1)) : ℝ := -(radius i)^2
  have injective : Function.Injective coordinate := by
    intro i j eq
    have sq : (radius i)^2=(radius j)^2 := neg_injective eq
    have same : radius i=radius j := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with yes | no
      · exact yes
      · linarith [(good i).1,(good j).1]
    apply Fin.ext
    have angles := congrArg (polarAngle roots) same
    rw [(good i).2,(good j).2,mul_left_inj' Real.pi_pos.ne'] at angles
    exact Nat.add_right_cancel (by exact_mod_cast angles)
  apply all_roots_from_locations (oddSection n) (n-1)
    (odd_nonzero n positive) (odd_degree n positive).le coordinate injective
  · intro i
    exact neg_lt_zero.mpr (pow_pos (good i).1 _)
  · intro i
    let r := radius i
    have phase := polar_product roots allNegative r
    have value : ((thirdSection n).eval ((r:ℂ)*Complex.I)).im=0 := by
      rw [split.eval_eq_prod_roots_of_monic (thirdSection_monic n)]
      change ((roots.map (fun z => (r:ℂ)*Complex.I-z)).prod).im=0
      rw [phase.1]
      change _ = _
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero,phase_im]
      have assigned : polarAngle roots r = ((i.val+1:ℕ):ℝ)*π := (good i).2
      rw [assigned,Real.sin_nat_mul_pi,mul_zero,zero_mul,zero_add]
    rw [odd_imaginary_evaluation] at value
    apply Complex.ext
    · exact (mul_eq_zero.mp value).resolve_left (good i).1.ne'
    · exact odd_eval_real n (coordinate i)
abbrev LevelWord (n : ℕ) (i : Fin n) := {w : SideWord n // wordLevel w=i}

lemma level_fiber_card (n : ℕ) (i : Fin n) [Fintype (LevelWord n i)] :
    (Fintype.card (LevelWord n i):ℂ) = (triPoly (3*n)).coeff (6*i.val+3) := by
  classical
  let s := univ.filter (fun w : Fin (3*n) → Fin 3 => digitTotal w=6*i.val+3)
  have members (w : Fin (3*n) → Fin 3) : w∈s ↔ digitTotal w=6*i.val+3 := by simp [s]
  let e : LevelWord n i ≃ ↥s := {
    toFun w := ⟨w.val.val,(members _).2 (by rw [total_on_level w.val,w.property])⟩
    invFun w := by
      have value := (members w.val).mp w.property
      have accepted : acceptedWord n w.val := (accepted_digits n w.val).2 (by omega)
      refine ⟨⟨w.val,accepted⟩,Fin.ext ?_⟩
      change digitTotal w.val/6 = i.val
      omega
    left_inv _ := rfl
    right_inv _ := rfl }
  have cardEq := (Fintype.card_congr e).trans (Fintype.card_coe s)
  rw [tri_coeff_count]
  change (Fintype.card (LevelWord n i):ℂ) = (s.card:ℂ)
  exact congrArg (fun t : ℕ => (t:ℂ)) cardEq

lemma grouped_words (n : ℕ) (toIndex : Fin n → ℕ) :
    (∑ w : SideWord n, (X:ℂ[X])^(toIndex (wordLevel w))) =
      ∑ i : Fin n, monomial (toIndex i) ((triPoly (3*n)).coeff (6*i.val+3)) := by
  classical
  rw [←Fintype.sum_fiberwise (fun w : SideWord n => wordLevel w)]
  apply sum_congr rfl
  intro i _
  have term (w : LevelWord n i) : (X:ℂ[X])^(toIndex (wordLevel w.val)) =
      monomial (toIndex i) (1:ℂ) := by
    rw [w.property,←C_mul_X_pow_eq_monomial,C_1,one_mul]
  simp only [term,sum_const,card_univ]
  rw [←map_nsmul,nsmul_eq_mul,mul_one,level_fiber_card]

lemma odds_as_words (n : ℕ) :
    oddSection n = ∑ w : SideWord n, (X:ℂ[X])^(wordLevel w).val := by
  rw [grouped_words,oddSection,finitePolynomial]
  exact (Fin.sum_univ_eq_sum_range (fun i => monomial i ((triPoly (3*n)).coeff (6*i+3))) n).symm

lemma reverse_as_words (n : ℕ) (positive : 0<n) :
    (oddSection n).reverse =
      ∑ w : SideWord n, (X:ℂ[X])^(n-1-(wordLevel w).val) := by
  classical
  rw [grouped_words n (fun i => n-1-i.val)]
  ext i
  rw [Polynomial.finsetSum_coeff]
  by_cases small : i<n
  · have upto : i≤n-1 := by omega
    let j : Fin n := ⟨n-1-i,by omega⟩
    have index : n-1-j.val=i := by dsimp [j]; omega
    rw [coeff_reverse,odd_degree n positive,revAt_le upto,oddSection,finitePolynomial_coeff,
      if_pos (by omega),sum_eq_single_of_mem j (mem_univ _)]
    · rw [index,coeff_monomial_same]
    · intro j' _ neq
      have notIndex : n-1-j'.val≠i := by
        intro eq
        apply neq
        apply Fin.ext
        change j'.val=n-1-i
        have := j'.isLt
        omega
      simp [coeff_monomial,Finsupp.single_apply,notIndex,Ne.symm notIndex]
  · have big : (oddSection n).reverse.natDegree < i :=
      ((reverse_natDegree_le _).trans_eq (odd_degree n positive)).trans_lt (by omega)
    rw [coeff_eq_zero_of_natDegree_lt big]
    symm
    apply sum_eq_zero
    intro j _
    have notIndex : n-1-j.val≠i := by have := j.isLt; omega
    simp [coeff_monomial,Finsupp.single_apply,notIndex,Ne.symm notIndex]

noncomputable def autocorrelation (n : ℕ) : ℂ[X] := C 9 * ((oddSection n).reverse * oddSection n)

abbrev ExactDifference (n : ℕ) (q : ℤ) :=
    {w : TwoWords n // ((wordLevel w.2).val:ℤ)-(wordLevel w.1).val=q}

def negate_difference (n : ℕ) (q : ℤ) : ExactDifference n q ≃ ExactDifference n (-q) where
  toFun w := ⟨w.val.swap,by
    have h := w.property
    change ((wordLevel w.val.1).val:ℤ)-(wordLevel w.val.2).val = -q
    omega⟩
  invFun w := ⟨w.val.swap,by
    have h := w.property
    change ((wordLevel w.val.1).val:ℤ)-(wordLevel w.val.2).val = q
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma autocorrelation_coeff (n : ℕ) (positive : 0<n) (i : ℕ)
    [Fintype (ExactDifference n ((i:ℤ)-((n-1:ℕ):ℤ)))] :
    (autocorrelation n).coeff i = 9 * (Fintype.card (ExactDifference n ((i:ℤ)-((n-1:ℕ):ℤ))):ℂ) := by
  classical
  rw [autocorrelation,coeff_C_mul,reverse_as_words n positive,odds_as_words,
    sum_mul]
  congr 1
  simp only [mul_sum,←pow_add,Polynomial.finsetSum_coeff,coeff_X_pow]
  rw [←Fintype.sum_prod_type (fun w : TwoWords n =>
    if i=n-1-(wordLevel w.1).val+(wordLevel w.2).val then (1:ℂ) else 0)]
  let s := univ.filter (fun w : TwoWords n => i=n-1-(wordLevel w.1).val+(wordLevel w.2).val)
  have cardSum : (∑ w : TwoWords n, if i=n-1-(wordLevel w.1).val+(wordLevel w.2).val then (1:ℂ) else 0)
      = (s.card:ℂ) := by
    rw [←sum_filter]
    simp [s]
  rw [cardSum]
  let e : ↥s ≃ ExactDifference n ((i:ℤ)-((n-1:ℕ):ℤ)) :=
    Equiv.subtypeEquivRight (by
      intro w
      simp only [s,mem_filter,mem_univ,true_and]
      have := (wordLevel w.1).isLt
      omega)
  exact congrArg (fun t : ℕ => (t:ℂ)) ((Fintype.card_coe s).symm.trans (Fintype.card_congr e))

lemma grid_fiber_count (n : ℕ) (positive : 0<n) (q : ℤ) (s : Finset (ColorGrid (3*n)))
    (members : ∀ f, f∈s ↔ gridRule f ∧ gridMarks f ∧ gridRise f=6*q)
    [Fintype (ExactDifference n q)] :
    s.card = 9 * Fintype.card (ExactDifference n q) := by
  classical
  let first : ↥s ≃ {f : GoodGrid (3*n) // gridRise f.val=6*q} := {
    toFun f := ⟨⟨f.val,((members _).1 f.property).1,((members _).1 f.property).2.1⟩,
      ((members _).1 f.property).2.2⟩
    invFun f := ⟨f.val.val,(members _).2 ⟨f.val.property.1,f.val.property.2,f.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let regroup : {w : TwoWords n × (MidPair × MidPair) //
    ((wordLevel w.1.2).val:ℤ)-(wordLevel w.1.1).val=q} ≃
      ExactDifference n q × (MidPair × MidPair) := {
    toFun w := (⟨w.val.1,w.property⟩,w.val.2)
    invFun w := ⟨(w.1.val,w.2),w.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have each (f : GoodGrid (3*n)) :
      gridRise f.val=6*q ↔
        let w := (gridWordEquiv n positive f).1
        ((wordLevel w.2).val:ℤ)-(wordLevel w.1).val=q := by
    rw [winding_by_levels n positive f]
    dsimp only
    omega
  have e := first.trans (((gridWordEquiv n positive).subtypeEquiv each).trans regroup)
  have cardEq := (Fintype.card_coe s).symm.trans (Fintype.card_congr e)
  rw [Fintype.card_prod,Fintype.card_prod,midPair_card] at cardEq
  omega
lemma winding_only_zero (P : ℕ → Prop) : (∀ i < 1, P i) ↔ P 0 := by
  constructor
  · exact fun all => all 0 (by decide)
  · intro atZero i less
    have : i=0 := by omega
    subst i
    exact atZero

lemma winding_normalize_ite {A : Type} (q : Prop) (dec : Decidable q) (x y : A) :
    @ite A q dec x y = @ite A q (Classical.propDecidable q) x y :=
  congrArg (fun d => @ite A q d x y) (Subsingleton.elim _ _)

noncomputable def windingExactCount (h Y : ℕ) (a : ℤ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < 1,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise = 6*a))).card

lemma posted_count_formula (n : ℕ) (positive : 0<n) (q : ℤ) [Fintype (ExactDifference n q)] :
    windingExactCount (3*n) (1+1*(3*n+1)) q = 9*Fintype.card (ExactDifference n q) := by
  classical
  rw [show 1+1*(3*n+1)=3*n+2 by omega]
  unfold windingExactCount
  apply grid_fiber_count n positive q
  intro f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,winding_only_zero,Nat.zero_mul,Nat.add_zero,
    gridRule,gridMarks,gridLive,gridRise,topMark,bottomMark,step]
  simp (config := { singlePass := true }) only [winding_normalize_ite]
  rfl

lemma posted_count_symmetric (n : ℕ) (positive : 0<n) (q : ℤ) :
    windingExactCount (3*n) (1+1*(3*n+1)) (-q) =
      windingExactCount (3*n) (1+1*(3*n+1)) q := by
  classical
  rw [posted_count_formula n positive (-q),posted_count_formula n positive q]
  rw [Fintype.card_congr (negate_difference n q)]

noncomputable def exactEntries (n i : ℕ) : ℕ :=
  windingExactCount (3*n) (1+1*(3*n+1)) (((i:ℤ)-((n-1:ℕ):ℤ)).natAbs:ℤ)

lemma autocorrelation_entries (n : ℕ) (positive : 0<n) (i : ℕ) :
    (autocorrelation n).coeff i = (exactEntries n i:ℂ) := by
  classical
  let q : ℤ := (i:ℤ)-((n-1:ℕ):ℤ)
  have raw := autocorrelation_coeff n positive i
  change (autocorrelation n).coeff i = (windingExactCount (3*n) (1+1*(3*n+1)) (q.natAbs:ℤ):ℂ)
  have signed : windingExactCount (3*n) (1+1*(3*n+1)) (q.natAbs:ℤ) =
      windingExactCount (3*n) (1+1*(3*n+1)) q := by
    rw [Int.natCast_natAbs]
    by_cases h : 0≤q
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),posted_count_symmetric n positive q]
  rw [signed,posted_count_formula n positive q]
  push_cast
  exact raw

lemma reverse_odd_degree (n : ℕ) (positive : 0<n) : (oddSection n).reverse.natDegree=n-1 := by
  apply le_antisymm ((reverse_natDegree_le _).trans_eq (odd_degree n positive))
  apply le_natDegree_of_ne_zero
  rw [coeff_reverse,odd_degree n positive,revAt_le le_rfl,Nat.sub_self]
  exact odd_const_ne_zero n positive

lemma reverse_odd_nonzero (n : ℕ) (positive : 0<n) : (oddSection n).reverse≠0 :=
  fun eq => odd_nonzero n positive (reverse_eq_zero.mp eq)

lemma autocorrelation_degree (n : ℕ) (positive : 0<n) :
    (autocorrelation n).natDegree=2*n-2 := by
  rw [autocorrelation,natDegree_C_mul (by norm_num : (9:ℂ)≠0),
    natDegree_mul (reverse_odd_nonzero n positive) (odd_nonzero n positive),
    reverse_odd_degree n positive,odd_degree n positive]
  omega

lemma autocorrelation_nonzero (n : ℕ) (positive : 0<n) : autocorrelation n≠0 :=
  mul_ne_zero (C_ne_zero.mpr (by norm_num)) (mul_ne_zero (reverse_odd_nonzero n positive) (odd_nonzero n positive))

lemma autocorrelation_negative (n : ℕ) (positive : 0<n) (z : ℂ) :
    (autocorrelation n).eval z=0 → negativeReal z := by
  intro vanish
  rw [autocorrelation,eval_mul,eval_C,eval_mul,mul_eq_zero,mul_eq_zero] at vanish
  rcases vanish with bad | bad | bad
  · norm_num at bad
  · exact reverse_root (odd_nonzero n positive) (odd_negative_roots n positive) z bad
  · exact odd_negative_roots n positive z bad

lemma initial_power (n : ℕ) (positive : 0<n) :
    poweredPolynomial (2*n-2) 1 (exactEntries n) = autocorrelation n := by
  ext i
  unfold poweredPolynomial
  rw [finitePolynomial_coeff]
  by_cases small : i < 2*n-2+1
  · rw [if_pos small,pow_one,autocorrelation_entries n positive i]
  · rw [if_neg small,coeff_eq_zero_of_natDegree_lt (by rw [autocorrelation_degree n positive]; omega)]

lemma exact_entries_constant (n : ℕ) (positive : 0<n) : 0<exactEntries n 0 := by
  apply Nat.pos_of_ne_zero
  intro eq
  have value := autocorrelation_entries n positive 0
  rw [eq,Nat.cast_zero,coeff_zero_eq_eval_zero] at value
  have bad := (autocorrelation_negative n positive 0 value).2
  exact (lt_irrefl _) bad

lemma exact_entries_leading (n : ℕ) (positive : 0<n) : 0<exactEntries n (2*n-2) := by
  apply Nat.pos_of_ne_zero
  intro eq
  have value := autocorrelation_entries n positive (2*n-2)
  rw [eq,Nat.cast_zero,←autocorrelation_degree n positive,coeff_natDegree] at value
  exact (leadingCoeff_ne_zero.mpr (autocorrelation_nonzero n positive)) value

end Poly
end PEqualNP.Outside.L_lib_2691_aux

namespace PEqualNP.Outside.L_lib_2691_aux
namespace Geom

open Finset

def canonical {p : ℕ} (positive : 0 < p) (x : ℤ) : Fin p :=
  ⟨(x % (p:ℤ)).toNat, by
    have bound := Int.emod_lt_of_pos x (by exact_mod_cast positive : (0:ℤ) < (p:ℤ))
    omega⟩

lemma canonical_val {p : ℕ} (positive : 0 < p) (x : ℤ) :
    ((canonical positive x).val:ℤ) = x % (p:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def arc {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) : Finset (Fin p) :=
  (range len).image (fun j : ℕ => canonical positive (origin+(j:ℤ)))

lemma arc_card {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) :
    (arc positive origin len).card ≤ len := by
  simpa [arc] using card_image_le (s := range len)
    (f := fun j => canonical positive (origin+(j:ℤ)))

lemma shiftedCongruence {p : ℕ} (positive : 0 < p) (origin x : ℤ) (r : Fin p) :
    (origin + x) % (p:ℤ) = r.val ↔ x % (p:ℤ) = ((r.val:ℤ) - origin) % (p:ℤ) := by
  have low : (0:ℤ) ≤ (r.val:ℤ) := by omega
  have big : (r.val:ℤ) < (p:ℤ) := by exact_mod_cast r.isLt
  have modVal : (r.val:ℤ) % (p:ℤ) = r.val := Int.emod_eq_of_lt low big
  constructor
  · intro same
    calc
      x % (p:ℤ) = ((origin+x)-origin) % (p:ℤ) := by congr 1 <;> omega
      _ = (r.val-origin) % (p:ℤ) := by
        rw [Int.sub_emod (origin+x) origin, same, Int.sub_emod (r.val:ℤ) origin, modVal]
  · intro same
    calc
      (origin+x) % (p:ℤ) = (origin % (p:ℤ) + x % (p:ℤ)) % (p:ℤ) := Int.add_emod _ _ _
      _ = (origin + ((r.val:ℤ)-origin)) % (p:ℤ) := by
        rw [same]
        exact (Int.add_emod origin ((r.val:ℤ)-origin) (p:ℤ)).symm
      _ = r.val := by rw [show origin + ((r.val:ℤ)-origin) = r.val by omega,modVal]

lemma arc_mem_iff {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) (r : Fin p) :
    r ∈ arc positive origin len ↔ ((r.val:ℤ)-origin) % (p:ℤ) < len := by
  let residue := ((r.val:ℤ)-origin) % (p:ℤ)
  have low : 0 ≤ residue := Int.emod_nonneg _ (by omega)
  have high : residue < (p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    have eqMod : (origin+(j:ℤ)) % (p:ℤ) = r.val := by
      have value := canonical_val positive (origin+(j:ℤ))
      change canonical positive (origin+(j:ℤ)) = r at eq
      rw [eq] at value
      exact value.symm
    have hJ := mem_range.mp hj
    have same := (shiftedCongruence positive origin j r).mp eqMod
    by_cases lower : j < p
    · have key : (j:ℤ) % (p:ℤ) = j := Int.emod_eq_of_lt (by omega) (by exact_mod_cast lower)
      change (j:ℤ) % (p:ℤ) = residue at same
      rw [key] at same
      omega
    · change residue < len
      omega
  · intro small
    change residue < len at small
    refine mem_image.mpr ⟨residue.toNat, mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    suffices eq : (origin+(residue:ℤ)) % (p:ℤ) = r.val by
      apply Int.ofNat_inj.mp
      rw [canonical_val,Int.toNat_of_nonneg low]
      exact eq
    apply (shiftedCongruence positive origin residue r).mpr
    change residue % (p:ℤ) = residue
    exact Int.emod_eq_of_lt low high

lemma prefix_cover (n : ℕ) (length : ℕ → ℕ) (r : ℕ)
    (below : r < ∑ j ∈ range n, length j) :
    ∃ i < n, (∑ j ∈ range i, length j) ≤ r ∧
      r < (∑ j ∈ range i, length j) + length i := by
  induction n with
  | zero => simp at below
  | succ n ih =>
    rw [sum_range_succ] at below
    by_cases early : r < ∑ j ∈ range n, length j
    · obtain ⟨i,hi, hl,hu⟩ := ih early
      exact ⟨i,by omega,hl,hu⟩
    · exact ⟨n,by omega,by omega,below⟩

lemma small_union_missing {p : ℕ} (sets : ℕ → Finset (Fin p)) (n : ℕ)
    (small : (∑ j ∈ range n, (sets j).card) < p) :
    ∃ r : Fin p, ∀ j < n, r ∉ sets j := by
  let cover := (range n).biUnion sets
  have coverSize : cover.card ≤ ∑ j ∈ range n, (sets j).card := card_biUnion_le
  by_contra! bad
  have full : univ ⊆ cover := fun r _ => by
    obtain ⟨j, hj, mem⟩ := bad r
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem⟩
  have lower : p ≤ cover.card := by simpa using card_le_card full
  omega

lemma prefix_arcs_full {p : ℕ} (positive : 0 < p) (n : ℕ) (length : ℕ → ℕ)
    (full : p ≤ ∑ j ∈ range n, length j) (r : Fin p) :
    ∃ i < n, r ∈ arc positive (∑ j ∈ range i, (length j:ℤ)) (length i) := by
  have below : r.val < ∑ j ∈ range n, length j := lt_of_lt_of_le r.isLt full
  obtain ⟨i,hi,lo,up⟩ := prefix_cover n length r.val below
  refine ⟨i,hi,?_⟩
  rw [arc_mem_iff]
  have diffLow : (0:ℤ) ≤ (r.val:ℤ) - ∑ j ∈ range i, (length j:ℤ) := by
    push_cast at lo
    exact sub_nonneg.mpr (by exact_mod_cast lo)
  have diffHigh : (r.val:ℤ) - ∑ j ∈ range i, (length j:ℤ) < (p:ℤ) := by
    have pos : (0:ℤ) ≤ ∑ j ∈ range i, (length j:ℤ) := sum_nonneg (by simp)
    have rBound := r.isLt
    omega
  rw [Int.emod_eq_of_lt diffLow diffHigh]
  apply sub_lt_iff_lt_add.mpr
  have upInt : (r.val:ℤ) < (∑ j ∈ range i, (length j:ℤ)) + (length i:ℤ) := by exact_mod_cast up
  simpa [add_comm] using upInt

lemma arc_complement {p : ℕ} (positive : 0 < p) (origin : ℤ) (len : ℕ) (r : Fin p) :
    r ∉ arc positive origin len ↔ r ∈ arc positive (origin+(len:ℤ)) (p-len) := by
  let dist := ((r.val:ℤ)-origin) % (p:ℤ)
  have low : 0 ≤ dist := Int.emod_nonneg _ (by omega)
  have high : dist < (p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  by_cases width : len ≤ p
  · rw [arc_mem_iff, arc_mem_iff]
    change ¬ dist < (len:ℤ) ↔ ((r.val:ℤ) - (origin+(len:ℤ))) % (p:ℤ) < ((p-len:ℕ):ℤ)
    have rotate : ((r.val:ℤ) - (origin+(len:ℤ))) % (p:ℤ) = (dist - (len:ℤ)) % (p:ℤ) := by
      rw [show ((r.val:ℤ) - (origin+(len:ℤ))) = (((r.val:ℤ)-origin) - (len:ℤ)) by omega]
      calc
        (((r.val:ℤ)-origin) - (len:ℤ)) % (p:ℤ) = (dist - (len:ℤ) % (p:ℤ)) % (p:ℤ) :=
          Int.sub_emod _ _ _
        _ = (dist - (len:ℤ)) % (p:ℤ) := by
          rw [Int.sub_emod dist (len:ℤ), Int.emod_eq_of_lt low high]
    rw [rotate,Nat.cast_sub width]
    by_cases noWrap : (len:ℤ) ≤ dist
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have eq : (dist - (len:ℤ)) % (p:ℤ) = dist - (len:ℤ) + (p:ℤ) := by
        rw [← Int.add_emod_right (dist - (len:ℤ)) (p:ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
      rw [eq]
      omega
  · have all : r ∈ arc positive origin len := (arc_mem_iff _ _ _ _).mpr (by change dist < len; omega)
    constructor
    · intro no
      exact (no all).elim
    · intro none
      simp [arc,show p-len=0 by omega] at none

open Finset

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

def orientationLoss (a b : Rung) : ℕ :=
  if potential a = potential b then 0 else 1

def ladderBase (h : ℕ) (a b : Rung) : ℤ :=
  potential b - potential a - ((h:ℤ) - (orientationLoss a b : ℤ))

def ladderOffset (h : ℕ) (a b : Rung) : ℕ :=
  ((2 * ((b.2.val:ℤ) - a.2.val - ladderBase h a b)) % 3).toNat

def ladderStart (h : ℕ) (a b : Rung) : ℤ :=
  ladderBase h a b + 2 * (ladderOffset h a b : ℤ)

def ladderCount (h : ℕ) (a b : Rung) : ℕ :=
  (h - orientationLoss a b + 3 - ladderOffset h a b) / 3

lemma orientationLoss_bound (a b : Rung) : orientationLoss a b ≤ 1 := by
  unfold orientationLoss
  split <;> omega

lemma ladderOffset_val (h : ℕ) (a b : Rung) :
    (ladderOffset h a b : ℤ) = (2 * ((b.2.val:ℤ) - a.2.val - ladderBase h a b)) % 3 := by
  unfold ladderOffset
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma ladderOffset_bound (h : ℕ) (a b : Rung) : ladderOffset h a b < 3 := by
  have eq := ladderOffset_val h a b
  omega

lemma ladderBase_parity (h : ℕ) (a b : Rung) :
    ladderBase h a b % 2 = (h:ℤ) % 2 := by
  rcases potential_eq a with pa | pa <;> rcases potential_eq b with pb | pb <;>
    simp [ladderBase,orientationLoss,pa,pb] <;> omega

lemma exactLadderScores (h : ℕ) (positive : 0 < h) (a b : Rung)
    (aGood : rungProper a) (bGood : rungProper b) (score : ℤ) :
    (∃ shaft : ℕ → Rung, pathProper h shaft ∧
      shaft 0 = a ∧ shaft h = b ∧ innerSum h shaft = score) ↔
    ∃ j < ladderCount h a b, score = ladderStart h a b + 6 * (j:ℤ) := by
  let loss := orientationLoss a b
  let off := ladderOffset h a b
  let start := ladderBase h a b
  have lossBound : loss ≤ h := by have := orientationLoss_bound a b; omega
  have offBound : off < 3 := ladderOffset_bound h a b
  have offVal : (off:ℤ) = (2 * ((b.2.val:ℤ) - a.2.val - start)) % 3 := ladderOffset_val h a b
  have startVal : start = potential b - potential a - ((h:ℤ) - (loss:ℤ)) := rfl
  have startMod : start % 2 = (h:ℤ) % 2 := ladderBase_parity h a b
  have countVal : ladderCount h a b = ((h-loss+3-off)/3) := rfl
  have countSub : off ≤ h-loss+3 := by omega
  have countInt : (ladderCount h a b : ℤ) = ((h:ℤ) - (loss:ℤ) + 3 - (off:ℤ))/3 := by
    rw [countVal]
    push_cast [Nat.cast_sub lossBound, Nat.cast_sub countSub]
    rfl
  have firstVal : ladderStart h a b = start + 2 * (off:ℤ) := rfl
  have lossInt : (loss : ℤ) = if potential a = potential b then 0 else 1 := by
    by_cases eq : potential a = potential b <;> simp [loss,orientationLoss,eq]
  constructor
  · rintro ⟨shaft,proper,first,last,value⟩
    have bounds := innerSum_bounds proper
    have parity := innerSum_parity h shaft
    have colors := innerSum_color proper.2
    rw [first,last,value] at bounds colors
    rw [value] at parity
    rw [← lossInt] at bounds
    let k := (score - start - 2 * (off:ℤ))/6
    have nonnegative : 0 ≤ k := by dsimp [k]; omega
    have kInt : (k.toNat:ℤ) = k := Int.toNat_of_nonneg nonnegative
    refine ⟨k.toNat,?_,?_⟩
    · rw [← Int.ofNat_lt, kInt,countInt]
      dsimp [k]; omega
    · rw [kInt,firstVal]
      dsimp [k]; omega
  · rintro ⟨j,inRange,eq⟩
    have inRangeInt : (j:ℤ) < (ladderCount h a b : ℤ) := by exact_mod_cast inRange
    rw [countInt] at inRangeInt
    rw [firstVal] at eq
    have parity : score % 2 = (h:ℤ) % 2 := by omega
    have colors : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3 := by omega
    apply ladder_exists a b aGood bGood h positive score parity colors
    rw [←lossInt]
    omega

lemma ladderCount_floor {h : ℕ} (positive : 0 < h) (a b : Rung) :
    h/3 ≤ ladderCount h a b := by
  have loss := orientationLoss_bound a b
  have offset := ladderOffset_bound h a b
  unfold ladderCount
  omega

lemma ladderMinimized {h : ℕ} (positive : 0 < h) :
    ∃ a b : Rung, rungProper a ∧ rungProper b ∧ ladderCount h a b = h/3 := by
  let a : Rung := (0,1)
  let k : ℤ := 4 - (h:ℤ) + (a.2.val:ℤ) - (a.1.val:ℤ)
  let b := shiftRung k a.swap
  have aGood : rungProper a := by unfold rungProper a; decide
  have flipGood : rungProper a.swap := fun eq => aGood eq.symm
  refine ⟨a,b,aGood,shiftRung_proper k flipGood,?_⟩
  have aPot : potential a = 0 := by decide
  have flipPot : potential a.swap = -1 := by decide
  have bPot : potential b = -1 := (shiftRung_potential k flipGood).trans flipPot
  have loss : orientationLoss a b = 1 := by simp [orientationLoss, aPot, bPot]
  have base : ladderBase h a b = -(h:ℤ) := by simp [ladderBase, loss, aPot, bPot]; omega
  have bColor : (b.2.val:ℤ) = ((a.1.val:ℤ)+k)%3 := shiftColor_val k a.1
  have off := ladderOffset_val h a b
  have offIs : ladderOffset h a b = 2 := by dsimp [k] at bColor; omega
  simp only [ladderCount,loss,offIs]
  omega

structure Ends where
  leftBottom : Rung
  leftTop : Rung
  rightBottom : Rung
  rightTop : Rung

def cross (a c : Color) : ℤ := if a = c then 0 else -2 * step a c

lemma cross_exact : ∀ a b c : Color, a ≠ b → b ≠ c → step a b + step b c = cross a c := by
  decide +kernel

lemma cross_congruences : ∀ a c : Color,
    cross a c % 2 = 0 ∧ cross a c % 3 = ((c.val:ℤ) - a.val) % 3 := by
  decide +kernel

def Ends.good (e : Ends) : Prop :=
  rungProper e.leftBottom ∧ rungProper e.leftTop ∧
    rungProper e.rightBottom ∧ rungProper e.rightTop

def Ends.across (e : Ends) : ℤ :=
  cross e.leftBottom.2 e.rightBottom.2 - cross e.leftTop.2 e.rightTop.2

def Ends.leftCount (e : Ends) (h : ℕ) : ℕ := ladderCount h e.leftBottom e.leftTop
def Ends.rightCount (e : Ends) (h : ℕ) : ℕ := ladderCount h e.rightBottom e.rightTop
def Ends.leftStart (e : Ends) (h : ℕ) : ℤ := ladderStart h e.leftBottom e.leftTop
def Ends.rightStart (e : Ends) (h : ℕ) : ℤ := ladderStart h e.rightBottom e.rightTop

def Ends.span (e : Ends) (h : ℕ) : ℕ :=
  if e.leftCount h = 0 ∨ e.rightCount h = 0 then 0 else e.leftCount h + e.rightCount h - 1

def Ends.firstNumerator (e : Ends) (h : ℕ) : ℤ :=
  e.across + e.rightStart h - (e.leftStart h + 6 * (e.leftCount h - 1 : ℤ))

def Ends.first (e : Ends) (h : ℕ) : ℤ := e.firstNumerator h / 6

def Ends.realizes (e : Ends) (h : ℕ) (w : ℤ) : Prop :=
  ∃ l r : ℕ → Rung, pathProper h l ∧ pathProper h r ∧
    l 0 = e.leftBottom ∧ l h = e.leftTop ∧ r 0 = e.rightBottom ∧
    r h = e.rightTop ∧ e.across + innerSum h r - innerSum h l = 6*w

lemma hole_divisible {e : Ends} {h : ℕ} {l r : ℕ → Rung} (lp : pathProper h l) (rp : pathProper h r)
    (l0 : l 0 = e.leftBottom) (lH : l h = e.leftTop)
    (r0 : r 0 = e.rightBottom) (rH : r h = e.rightTop) :
    (e.across + innerSum h r - innerSum h l) % 6 = 0 := by
  have lp2 := innerSum_parity h l
  have rp2 := innerSum_parity h r
  have lp3 := innerSum_color lp.2
  have rp3 := innerSum_color rp.2
  rw [l0,lH] at lp3
  rw [r0,rH] at rp3
  have low := cross_congruences e.leftBottom.2 e.rightBottom.2
  have high := cross_congruences e.leftTop.2 e.rightTop.2
  unfold Ends.across
  omega

lemma first_exact {e : Ends} {h : ℕ} (height : 0 < h) (good : e.good)
    (hasL : 0 < e.leftCount h) (hasR : 0 < e.rightCount h) :
    e.firstNumerator h = 6 * e.first h := by
  obtain ⟨l, lp, l0, lH, lS⟩ :=
    (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1
      (e.leftStart h + 6 * ((e.leftCount h-1:ℕ):ℤ))).mpr
      ⟨e.leftCount h-1, by change _ < e.leftCount h; omega, rfl⟩
  obtain ⟨r, rp, r0, rH, rS⟩ :=
    (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2
      (e.rightStart h)).mpr ⟨0, hasR, by simp [Ends.rightStart]⟩
  have div := hole_divisible lp rp l0 lH r0 rH
  rw [lS,rS] at div
  change (e.across + e.rightStart h - (e.leftStart h + 6*((e.leftCount h-1:ℕ):ℤ))) % 6 = 0 at div
  push_cast [Nat.cast_sub (show 1 ≤ e.leftCount h by omega)] at div
  change e.firstNumerator h % 6 = 0 at div
  unfold Ends.first
  omega

lemma holeExact (e : Ends) (h : ℕ) (height : 0 < h) (good : e.good) (w : ℤ) :
    e.realizes h w ↔ ∃ j < e.span h, w = e.first h + (j:ℤ) := by
  constructor
  · rintro ⟨l,r,lp,rp,l0,lH,r0,rH,total⟩
    obtain ⟨i,hi,lS⟩ :=
      (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1 (innerSum h l)).mp
        ⟨l,lp,l0,lH,rfl⟩
    obtain ⟨j,hj,rS⟩ :=
      (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2 (innerSum h r)).mp
        ⟨r,rp,r0,rH,rfl⟩
    change i < e.leftCount h at hi
    change j < e.rightCount h at hj
    change innerSum h l = e.leftStart h + 6 * (i:ℤ) at lS
    change innerSum h r = e.rightStart h + 6 * (j:ℤ) at rS
    have hasL : 0 < e.leftCount h := by omega
    have hasR : 0 < e.rightCount h := by omega
    have exact := first_exact height good hasL hasR
    refine ⟨(e.leftCount h - 1 - i) + j, ?_, ?_⟩
    · unfold Ends.span
      simp only [show e.leftCount h ≠ 0 by omega, show e.rightCount h ≠ 0 by omega, false_or, ite_false]
      omega
    · rw [lS,rS] at total
      unfold Ends.firstNumerator at exact
      omega
  · rintro ⟨j,inRange,value⟩
    have hasL : 0 < e.leftCount h := by
      by_contra! zero
      simp [Ends.span,show e.leftCount h = 0 by omega] at inRange
    have hasR : 0 < e.rightCount h := by
      by_contra! zero
      simp [Ends.span,show e.rightCount h = 0 by omega] at inRange
    have size : e.span h = e.leftCount h + e.rightCount h - 1 := by
      simp [Ends.span,show e.leftCount h ≠ 0 by omega,show e.rightCount h ≠ 0 by omega]
    rw [size] at inRange
    let jR := min j (e.rightCount h - 1)
    let jL := e.leftCount h - 1 - (j-jR)
    have rIndex : jR < e.rightCount h := by
      have := min_le_right j (e.rightCount h - 1)
      dsimp [jR]
      omega
    have lIndex : jL < e.leftCount h := by dsimp [jL]; omega
    have difference : (e.leftCount h:ℤ)-1-(jL:ℤ)+(jR:ℤ) = (j:ℤ) := by
      dsimp [jL,jR]
      omega
    obtain ⟨l,lp,l0,lH,lS⟩ :=
      (exactLadderScores h height e.leftBottom e.leftTop good.1 good.2.1
        (e.leftStart h + 6*(jL:ℤ))).mpr ⟨jL,lIndex,rfl⟩
    obtain ⟨r,rp,r0,rH,rS⟩ :=
      (exactLadderScores h height e.rightBottom e.rightTop good.2.2.1 good.2.2.2
        (e.rightStart h + 6*(jR:ℤ))).mpr ⟨jR,rIndex,rfl⟩
    refine ⟨l,r,lp,rp,l0,lH,r0,rH,?_⟩
    rw [lS,rS]
    have first := first_exact height good hasL hasR
    unfold Ends.firstNumerator at first
    omega

lemma hole_span_floor (e : Ends) {h : ℕ} (height : 0 < h) : 2*(h/3)-1 ≤ e.span h := by
  have L : h/3 ≤ e.leftCount h := ladderCount_floor height _ _
  have R : h/3 ≤ e.rightCount h := ladderCount_floor height _ _
  unfold Ends.span
  split <;> omega

def symmetricEnds (a b : Rung) : Ends := ⟨a,b,a,b⟩

lemma symmetric_minimal {h : ℕ} {a b : Rung} (size : ladderCount h a b = h/3) :
    (symmetricEnds a b).span h = 2*(h/3)-1 := by
  simp only [Ends.span,symmetricEnds,Ends.leftCount,Ends.rightCount,size]
  split <;> omega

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

def writesMarks (n : ℕ) (H : ℕ → ℕ) (C : Marked) (f : Coloring) : Prop :=
  ∀ i : Fin 4, ∀ j ≤ 2*n+1, f (X i) (Y n H j) = C i j

def winding (H : ℕ → ℕ) (f : Coloring) (i : ℕ) : ℤ :=
  (∑ j ∈ range 2, (step (f (1+j) (bottom H i)) (f (2+j) (bottom H i)) -
    step (f (1+j) (top H i)) (f (2+j) (top H i)))) +
  (∑ j ∈ range (H i), (step (f 3 (bottom H i+j)) (f 3 (bottom H i+j+1)) -
    step (f 1 (bottom H i+j)) (f 1 (bottom H i+j+1))))

def stackFits (n : ℕ) {g : ℕ} (p : ℕ) (H : ℕ → ℕ)
    (group : ℕ → Fin g) (C : Marked) (z : ℕ → ℤ) : Prop :=
  ∃ f : Coloring, stackProper n H f ∧ writesMarks n H C f ∧
    ∃ shift : Fin g → ℤ, ∀ i < n, ∃ w : ℤ,
      (w-z i) % (p:ℤ) = (shift (group i)) % (p:ℤ) ∧ winding H f i = 6*w

def offsetFits (n : ℕ) {g : ℕ} (p : ℕ) (H : ℕ → ℕ)
    (group : ℕ → Fin g) (C : Marked) (z : ℕ → ℤ) : Prop :=
  ∃ mid, RowsGood n C mid ∧ ∃ shift : Fin g → ℤ, ∀ i < n, ∃ w : ℤ,
    (w-z i) % (p:ℤ) = (shift (group i)) % (p:ℤ) ∧ (holeEnds C i).realizes (H i) w

lemma markRow_X (C : Marked) (mid : ℕ → Color) (i : Fin 4) (j : ℕ) :
    markRow C mid (X i) j = C i j := by
  fin_cases i <;> rfl

lemma rows_good_ends {n : ℕ} {C : Marked} {mid : ℕ → Color}
    (rows : RowsGood n C mid) {i : ℕ} (hi : i < n) : (holeEnds C i).good :=
  ⟨rows.rows _ (by omega) 0 (by decide), rows.rows _ (by omega) 0 (by decide),
    (rows.rows _ (by omega) 3 (by decide)).symm, (rows.rows _ (by omega) 3 (by decide)).symm⟩

lemma winding_with_ends (H : ℕ → ℕ) (f : Coloring) (i : ℕ) (e : Ends)
    (lb : f 1 (bottom H i) = e.leftBottom.2) (lt : f 1 (top H i) = e.leftTop.2)
    (rb : f 3 (bottom H i) = e.rightBottom.2) (rt : f 3 (top H i) = e.rightTop.2)
    (bottom12 : f 1 (bottom H i) ≠ f 2 (bottom H i))
    (bottom23 : f 2 (bottom H i) ≠ f 3 (bottom H i))
    (top12 : f 1 (top H i) ≠ f 2 (top H i))
    (top23 : f 2 (top H i) ≠ f 3 (top H i)) :
    winding H f i = e.across +
      innerSum (H i) (fun j => (f 4 (bottom H i+j), f 3 (bottom H i+j))) -
      innerSum (H i) (fun j => (f 0 (bottom H i+j), f 1 (bottom H i+j))) := by
  have low := cross_exact _ _ _ bottom12 bottom23
  have high := cross_exact _ _ _ top12 top23
  rw [lb,rb] at low
  rw [lt,rt] at high
  unfold winding Ends.across innerSum
  simp only [sum_sub_distrib, sum_range_succ, sum_range_zero, zero_add,
    Nat.reduceAdd, Prod.snd, Nat.add_assoc]
  rw [lb,rb,lt,rt]
  omega

lemma stack_extract {n g p : ℕ} {H : ℕ → ℕ} {group : ℕ → Fin g}
    {C : Marked} {z : ℕ → ℤ} (source : stackFits n p H group C z) :
    offsetFits n p H group C z := by
  obtain ⟨f,proper,marks,shift,witness⟩ := source
  let mid := fun j => f 2 (Y n H j)
  have markEval (j : ℕ) (hj : j ≤ 2*n+1) (x : ℕ) (hx : x ≤ 4) :
      markRow C mid x j = f x (Y n H j) := by
    interval_cases x
    · exact (marks 0 j hj).symm
    · exact (marks 1 j hj).symm
    · rfl
    · exact (marks 2 j hj).symm
    · exact (marks 3 j hj).symm
  have rowGood : RowsGood n C mid := by
    constructor
    · intro j hj x hx
      have row := marked_in_grid n H hj
      rw [markEval j hj x (by omega),markEval j hj (x+1) (by omega)]
      exact (proper x (by omega) (Y n H j) row.1 (row.2 x)).1 hx (row.2 _)
    · intro j hj x hx
      have low := marked_in_grid n H (j:=2*j) (by omega)
      have high := marked_in_grid n H (j:=2*j+1) (by omega)
      have adjacent := strip_adjacent n H hj
      rw [markEval _ (by omega) x hx,markEval _ (by omega) x hx,←adjacent]
      rw [←adjacent] at high
      exact (proper x hx _ low.1 (low.2 x)).2 (by omega) (high.2 x)
  refine ⟨mid,rowGood,shift,?_⟩
  intro i hi
  obtain ⟨w,congruent,total⟩ := witness i hi
  refine ⟨w,congruent,?_⟩
  let l := fun j => (f 0 (bottom H i+j), f 1 (bottom H i+j))
  let r := fun j => (f 4 (bottom H i+j), f 3 (bottom H i+j))
  have inBand (j : ℕ) (hj : j ≤ H i) : band H i (bottom H i+j) := by unfold band top; omega
  have keep (j x : ℕ) (hj : j ≤ H i) (hx : x ≠ 2) :
      live n H x (bottom H i+j) := (live_in_band_iff hi (inBand j hj)).mpr (Or.inl hx)
  have inside (j : ℕ) (hj : j ≤ H i) : bottom H i+j < bottom H n :=
    (band_short hi (inBand j hj)).2
  have hLeft : pathProper (H i) l := by
    constructor
    · intro j hj
      exact (proper 0 (by decide) _ (by have := inside j hj; omega) (keep j 0 hj (by decide))).1
        (by decide) (keep j 1 hj (by decide))
    · intro j hj
      refine ⟨?_,?_⟩
      · have hor := proper 0 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 0 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 0 (by omega) (by decide))
      · have hor := proper 1 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 1 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 1 (by omega) (by decide))
  have hRight : pathProper (H i) r := by
    constructor
    · intro j hj
      exact ((proper 3 (by decide) _ (by have := inside j hj; omega) (keep j 3 hj (by decide))).1
        (by decide) (keep j 4 hj (by decide))).symm
    · intro j hj
      refine ⟨?_,?_⟩
      · have hor := proper 4 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 4 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 4 (by omega) (by decide))
      · have hor := proper 3 (by decide) (bottom H i+j) (by have := inside j (by omega); omega)
          (keep j 3 (by omega) (by decide))
        exact hor.2 (inside j (by omega)) (by simpa [Nat.add_assoc] using keep (j+1) 3 (by omega) (by decide))
  have atBottom (x : Fin 4) : f (X x) (bottom H i) = C x (2*i+1) := by
    rw [←Y_odd n H (show i ≤ n by omega)]
    exact marks _ _ (by omega)
  have atTop (x : Fin 4) : f (X x) (top H i) = C x (2*i+2) := by
    rw [←Y_even n H (show i+1 ≤ n by omega)]
    exact marks _ _ (by omega)
  have l0 : l 0 = (holeEnds C i).leftBottom :=
    Prod.ext (atBottom 0) (atBottom 1)
  have r0 : r 0 = (holeEnds C i).rightBottom :=
    Prod.ext (atBottom 3) (atBottom 2)
  have lH : l (H i) = (holeEnds C i).leftTop :=
    Prod.ext (atTop 0) (atTop 1)
  have rH : r (H i) = (holeEnds C i).rightTop :=
    Prod.ext (atTop 3) (atTop 2)
  refine ⟨l,r,hLeft,hRight,l0,lH,r0,rH,?_⟩
  rw [←total]
  symm
  apply winding_with_ends _ _ _ _ (atBottom 1) (atTop 1) (atBottom 2) (atTop 2)
  · rw [←Y_odd n H (show i ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+1) (by omega)
    exact (proper 1 (by decide) _ row.1 (row.2 1)).1 (by decide) (row.2 2)
  · rw [←Y_odd n H (show i ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+1) (by omega)
    exact (proper 2 (by decide) _ row.1 (row.2 2)).1 (by decide) (row.2 3)
  · rw [←Y_even n H (show i+1 ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+2) (by omega)
    exact (proper 1 (by decide) _ row.1 (row.2 1)).1 (by decide) (row.2 2)
  · rw [←Y_even n H (show i+1 ≤ n by omega)]
    have row := marked_in_grid n H (j:=2*i+2) (by omega)
    exact (proper 2 (by decide) _ row.1 (row.2 2)).1 (by decide) (row.2 3)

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

lemma innerSum_congr {h : ℕ} {p q : ℕ → Rung} (eq : ∀ j ≤ h, p j = q j) :
    innerSum h p = innerSum h q := by
  unfold innerSum
  apply sum_congr rfl
  intro j hj
  have inside := mem_range.mp hj
  rw [eq j (by omega),eq (j+1) (by omega)]

lemma filled_winding {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i)
    {i : ℕ} (hi : i < n) :
    winding H (filled P mid) i = (holeEnds C i).across +
      innerSum (H i) (P.right i) - innerSum (H i) (P.left i) := by
  let e := holeEnds C i
  have b x : filled P mid x (bottom H i) = markRow C mid x (2*i+1) :=
    filled_bottom P mid hi x
  have ht := size i hi
  have t x : filled P mid x (top H i) = markRow C mid x (2*i+2) :=
    filled_top P mid hi (by omega) x
  have b12 : filled P mid 1 (bottom H i) ≠ filled P mid 2 (bottom H i) := by
    rw [b 1,b 2]
    exact rows.rows _ (by omega) 1 (by decide)
  have b23 : filled P mid 2 (bottom H i) ≠ filled P mid 3 (bottom H i) := by
    rw [b 2,b 3]
    exact rows.rows _ (by omega) 2 (by decide)
  have t12 : filled P mid 1 (top H i) ≠ filled P mid 2 (top H i) := by
    rw [t 1,t 2]
    exact rows.rows _ (by omega) 1 (by decide)
  have t23 : filled P mid 2 (top H i) ≠ filled P mid 3 (top H i) := by
    rw [t 2,t 3]
    exact rows.rows _ (by omega) 2 (by decide)
  rw [winding_with_ends H (filled P mid) i e (b 1) (t 1) (b 3) (t 3) b12 b23 t12 t23,
    innerSum_congr (fun j hj => (read_piece P mid hi hj).2),
    innerSum_congr (fun j hj => (read_piece P mid hi hj).1)]

end Geom
end PEqualNP.Outside.L_lib_2691_aux

namespace PEqualNP.Outside.L_lib_2691_aux

open scoped BigOperators
noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ}

def reads (M : W → Fin p → ℝ) (w : W) (x : Fin p→ℝ) : ℝ :=
  ∑ t : Fin p, x t*M w t

def recovers (M : W → Fin p → ℝ) (A : Finset W) : Prop :=
  ∀ S : Finset W, S⊆A → S.card≤p-1 → ∀ y : W→ℝ,
    ∃ x : Fin p→ℝ, (∑ t, x t)=0 ∧ ∀ w∈S, reads M w x=y w

def misses (M : W → Fin p → ℝ) (A : Finset W) (i j : Fin p) : Finset W := by
  classical
  exact A.filter (fun w => M w i=0 ∧ M w j=0)

lemma misses_capacity {M : W → Fin p → ℝ} {A : Finset W} (recover : recovers M A) {i j : Fin p}
    (ne : i≠j) (pRoom : 2≤p) : (misses M A i j).card ≤ p-2 := by
  classical
  by_contra! many
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (s:=misses M A i j) (n:=p-1) (by omega)
  let remain : Finset (Fin p) := (Finset.univ.erase i).erase j
  let project : (remain→ℝ) →ₗ[ℝ] (S→ℝ) := {
    toFun := fun x w=>∑ t : remain, x t*M w.val t.val
    map_add' := by intro a b; ext w; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c a; ext w; simp [Finset.mul_sum,mul_assoc] }
  have capacity : remain.card=p-2 := by
    dsimp only [remain]
    rw [Finset.card_erase_of_mem (by simp [ne.symm]),Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
    omega
  have onto : Function.Surjective project := by
    intro y
    let Y (w : W) : ℝ := if h : w∈S then y ⟨w,h⟩ else 0
    have sA : S⊆A := sub.trans (Finset.filter_subset _ _)
    obtain ⟨x,_,yes⟩ := recover S sA (le_of_eq size) Y
    refine ⟨fun t=>x t.val,funext fun w=>?_⟩
    have color : M w.val i=0 ∧ M w.val j=0 := (Finset.mem_filter.mp (sub w.property)).2
    change (∑ t : remain, x t.val * M w.val t.val)=y w
    calc
      _ = ∑ t∈remain, x t*M w.val t := by
        rw [Finset.univ_eq_attach remain]
        exact Finset.sum_attach remain (fun t=>x t*M w.val t)
      _ = reads M w.val x := by
        unfold reads
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ missing
        have which : t=i ∨ t=j := by
          simp only [remain,Finset.mem_erase,Finset.mem_univ,and_true,not_and,not_not] at missing
          by_cases eq : t=j
          · exact Or.inr eq
          · exact Or.inl (missing eq)
        rcases which with rfl | rfl
        · simp [color.1]
        · simp [color.2]
      _ = y w := (yes w.val w.property).trans (dif_pos w.property)
  have dim := LinearMap.finrank_le_finrank_of_surjective (f:=project) onto
  have smaller : S.card≤remain.card := by simpa using dim
  omega

def cycleInterval (p w : ℕ) [NeZero p] (a : Fin p) : Finset (Fin p) :=
  (Finset.range w).image (fun j=>Fin.ofNat p (a.val+j))

def cycleNext (i : Fin p) [NeZero p] : Fin p := Fin.ofNat p (i.val+1)

lemma cycle_next_ne [NeZero p] (enough : 2≤p) (i : Fin p) : i≠cycleNext i := by
  intro eq
  have x := i.isLt
  have e := congrArg Fin.val eq
  change i.val=(i.val+1)%p at e
  by_cases h : i.val+1<p
  · rw [Nat.mod_eq_of_lt h] at e
    omega
  · have split : i.val+1=p := by omega
    rw [split,Nat.mod_self] at e
    omega

lemma cycle_succ_shift [NeZero p] (a : Fin p) (j : ℕ) :
    cycleNext (Fin.ofNat p (a.val+j))=Fin.ofNat p (a.val+(j+1)) := by
  apply Fin.ext
  change (((a.val+j)%p)+1)%p=(a.val+(j+1))%p
  rw [Nat.add_mod ((a.val+j)%p) 1,Nat.mod_mod,←Nat.add_mod,Nat.add_assoc]

lemma mod_one_wrap {a p : ℕ} (bound : a<2*p) :
    a%p=if a<p then a else a-p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : p≤a),Nat.mod_eq_of_lt (by omega : a-p<p)]

lemma interval_size [NeZero p] (a : Fin p) {w : ℕ} (bound : w≤p) :
    (cycleInterval p w a).card=w := by
  unfold cycleInterval
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj same
  have iLt := Finset.mem_range.mp hi
  have jLt := Finset.mem_range.mp hj
  have lim := a.isLt
  have eq := congrArg Fin.val same
  change (a.val+i)%p=(a.val+j)%p at eq
  rw [mod_one_wrap (by omega : a.val+i<2*p), mod_one_wrap (by omega : a.val+j<2*p)] at eq
  split_ifs at eq <;> omega

lemma consecutive_zeros_upper [NeZero p] {width : ℕ} (widthPos : 2≤width) (widthCap : width<p)
    {M : W→Fin p→ℝ} {A : Finset W} (recover : recovers M A)
    (coverage : ∀ w∈A, ∃ a : Fin p, ∀ i∈cycleInterval p width a, M w i=0) :
    A.card ≤ p*(p-2)/(width-1) := by
  classical
  let Bad (i : Fin p) := misses M A i (cycleNext i)
  let Used (w : W) := (Finset.univ : Finset (Fin p)).filter (fun i=>w∈Bad i)
  have perRow (w : W) (h : w∈A) : width-1 ≤ (Used w).card := by
    obtain ⟨a,takes⟩ := coverage w h
    have claim : cycleInterval p (width-1) a ⊆ Used w := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have less := Finset.mem_range.mp hi
      have first : Fin.ofNat p (a.val+i) ∈ cycleInterval p width a :=
        Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
      have second : Fin.ofNat p (a.val+(i+1)) ∈ cycleInterval p width a :=
        Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,takes _ first,?_⟩⟩
      rw [cycle_succ_shift]
      exact takes _ second
    simpa [interval_size a (by omega : width-1≤p)] using Finset.card_le_card claim
  have perPair (i : Fin p) : (Bad i).card≤p-2 :=
    misses_capacity recover (cycle_next_ne (by omega) i) (by omega)
  have swap : (∑ w∈A, (Used w).card) = ∑ i : Fin p, (Bad i).card := by
    have first (w : W) : (Used w).card = ∑ i : Fin p, (if w∈Bad i then 1 else 0) := by
      rw [Finset.sum_boole]
      simp [Used]
    have second (i : Fin p) :
        (Bad i).card = ∑ w∈A, (if w∈Bad i then 1 else 0) := by
      rw [Finset.sum_boole]
      have eq : A.filter (fun w=>w∈Bad i)=Bad i := by
        ext w
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h=>⟨(Finset.filter_subset _ _) h,h⟩⟩
      simp [eq]
    rw [Finset.sum_congr rfl (fun w _=>first w),Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>(second i).symm)
  apply (Nat.le_div_iff_mul_le (by omega : 0<width-1)).mpr
  calc
    A.card*(width-1) = ∑ _∈A, (width-1) := by simp
    _ ≤ ∑ w∈A, (Used w).card := Finset.sum_le_sum perRow
    _ = ∑ i : Fin p, (Bad i).card := swap
    _ ≤ ∑ _ : Fin p, (p-2) := Finset.sum_le_sum (fun i _=>perPair i)
    _ = p*(p-2) := by simp

section Zero
open scoped BigOperators

def compass (a b : Fin 3) : ℤ := if (a.val+1)%3=b.val then 1 else -1

lemma opposite (a b : Fin 3) (ne : a≠b) : compass a b+compass b a=0 := by
  revert a b
  decide

lemma step_lands (a b : Fin 3) (ne : a≠b) :
    ((a.val:ℤ)+compass a b)%3=b.val := by
  revert a b
  decide

def trackScore (f : ℕ→Fin 3) (h : ℕ) : ℤ :=
  ∑ j∈Finset.range h, compass (f j) (f (j+1))

lemma track_between (f : ℕ→Fin 3) (h : ℕ) : -(h:ℤ)≤trackScore f h ∧ trackScore f h≤h := by
  unfold trackScore
  have lower : ∀ j : ℕ, (-1:ℤ)≤compass (f j) (f (j+1)) := by intro j; unfold compass; split_ifs <;> norm_num
  have upper : ∀ j : ℕ, compass (f j) (f (j+1))≤(1:ℤ) := by intro j; unfold compass; split_ifs <;> norm_num
  constructor
  · calc
      _ = ∑ _ ∈ Finset.range h, (-1:ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _=>lower j)
  · calc
      _ ≤ ∑ _ ∈ Finset.range h, (1:ℤ) := Finset.sum_le_sum (fun j _=>upper j)
      _ = _ := by simp

lemma track_lands (f : ℕ→Fin 3) (h : ℕ) (proper : ∀ j<h, f j≠f (j+1)) :
    ((f 0).val+trackScore f h)%3=(f h).val := by
  induction h with
  | zero =>
      have bound := (f 0).isLt
      have bound' : (0:ℤ)≤(f 0).val ∧ ((f 0).val:ℤ)<3 := by omega
      simp [trackScore,Int.emod_eq_of_lt bound'.1 bound'.2]
  | succ h ih =>
      have prev := ih (fun j l=>proper j (by omega))
      unfold trackScore at prev ⊢
      have one := step_lands (f h) (f (h+1)) (proper h (by omega))
      rw [Finset.sum_range_succ,←add_assoc,Int.add_emod,prev]
      have reduced : ((f h).val:ℤ)%3=(f h).val :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (f h).isLt)
      rw [Int.add_emod,reduced] at one
      exact one

lemma bounded_winding_track (f : ℕ→Fin 3) (n : ℕ) (proper : ∀ j<3*n, f j≠f (j+1))
    (first : f 0=0) (last : f (3*n)=1) :
    -(3*(n:ℤ))<trackScore f (3*n) ∧ trackScore f (3*n)<3*(n:ℤ) := by
  have e := track_lands f (3*n) proper
  rw [first,last] at e
  norm_num at e
  have bound := track_between f (3*n)
  push_cast at bound
  omega

def rowBase (h i : ℕ) := 1+i*(h+1)

def liveSlot (h m x y : ℕ) : Prop :=
  ∀ j<m, ¬(x=2 ∧ rowBase h j<y ∧ y<rowBase h j+h)

abbrev Mesh (h m : ℕ) := Fin 5 → Fin (rowBase h m+1) → Fin 3

def atCell {h m : ℕ} (g : Mesh h m) (x y : ℕ) : Fin 3 :=
  g (Fin.ofNat 5 x) (Fin.ofNat (rowBase h m+1) y)

def meshProper {h m : ℕ} (g : Mesh h m) : Prop :=
  ∀ x≤4, ∀ y≤rowBase h m,
    (¬liveSlot h m x y → atCell g x y=0) ∧
    (liveSlot h m x y →
      (x<4 → liveSlot h m (x+1) y → atCell g x y≠atCell g (x+1) y) ∧
      (y<rowBase h m → liveSlot h m x (y+1) → atCell g x y≠atCell g x (y+1)))

def meshMarks {h m : ℕ} (g : Mesh h m) : Prop :=
  ∀ x≤4, x≠2 →
    let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
    let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
    atCell g x 0=u ∧ atCell g x (rowBase h m)=b ∧
      ∀ j<m, atCell g x (rowBase h j)=b ∧ atCell g x (rowBase h j+h)=u

def meshRise {h m : ℕ} (g : Mesh h m) (i : ℕ) : ℤ :=
  let y := rowBase h i
  (∑ x∈Finset.range 2, (compass (atCell g (1+x) y) (atCell g (2+x) y) -
    compass (atCell g (1+x) (y+h)) (atCell g (2+x) (y+h)))) +
    (∑ j∈Finset.range h, (compass (atCell g 3 (y+j)) (atCell g 3 (y+j+1)) -
      compass (atCell g 1 (y+j)) (atCell g 1 (y+j+1))))

lemma rowBase_adjacent (h i : ℕ) : rowBase h (i+1)=rowBase h i+h+1 := by
  simp [rowBase,Nat.add_mul]
  omega

lemma rowBase_mono (h : ℕ) : Monotone (rowBase h) := by
  intro i j order
  have le := Nat.mul_le_mul_right (h+1) order
  unfold rowBase
  omega

lemma base_live (h m i x : ℕ) : liveSlot h m x (rowBase h i) := by
  rintro j _ ⟨_,above,below⟩
  by_cases order : j < i
  · have diff := rowBase_mono h (show j+1 ≤ i by omega)
    rw [rowBase_adjacent] at diff
    omega
  · have diff := rowBase_mono h (show i ≤ j by omega)
    omega

lemma roof_live (h m i x : ℕ) : liveSlot h m x (rowBase h i+h) := by
  rintro j _ ⟨_,above,below⟩
  by_cases order : i < j
  · have diff := rowBase_mono h (show i+1 ≤ j by omega)
    rw [rowBase_adjacent] at diff
    omega
  · have diff := rowBase_mono h (show j ≤ i by omega)
    omega

lemma roof_below {h m i : ℕ} (atI : i<m) : rowBase h i+h<rowBase h m := by
  have diff := rowBase_mono h (show i+1≤m by omega)
  rw [rowBase_adjacent] at diff
  omega

lemma side_live {h m x y : ℕ} (side : x≠2) : liveSlot h m x y :=
  fun _ _ law=>side law.1

lemma mesh_winding_bound {m n : ℕ} {g : Mesh (3*n) m} (good : meshProper g)
    (marked : meshMarks g) {i : ℕ} (hi : i<m) :
    -(6*(n:ℤ))<meshRise g i ∧ meshRise g i<6*(n:ℤ) := by
  let y := rowBase (3*n) i
  have below := roof_below (h:=3*n) hi
  change y+3*n<rowBase (3*n) m at below
  have left := (marked 1 (by decide) (by decide)).2.2 i hi
  have right := (marked 3 (by decide) (by decide)).2.2 i hi
  change atCell g 1 y=0 ∧ atCell g 1 (y+3*n)=1 at left
  change atCell g 3 y=0 ∧ atCell g 3 (y+3*n)=1 at right
  have edges (x : ℕ) (cap : x≤4) (side : x≠2) (j : ℕ) (lt : j<3*n) :
      atCell g x (y+j)≠atCell g x (y+(j+1)) := by
    rw [←Nat.add_assoc]
    exact ((good x cap (y+j) (by omega)).2 (side_live side)).2 (by omega) (side_live side)
  have leftBound := bounded_winding_track (fun j=>atCell g 1 (y+j)) n
    (edges 1 (by decide) (by decide)) (by simpa using left.1) left.2
  have rightBound := bounded_winding_track (fun j=>atCell g 3 (y+j)) n
    (edges 3 (by decide) (by decide)) (by simpa using right.1) right.2
  have lowNe : atCell g 1 y≠atCell g 2 y :=
    ((good 1 (by decide) y (by omega)).2 (base_live _ _ _ _)).1 (by decide) (base_live _ _ _ _)
  have highNe : atCell g 1 (y+3*n)≠atCell g 2 (y+3*n) :=
    ((good 1 (by decide) (y+3*n) (by omega)).2 (roof_live _ _ _ _)).1 (by decide) (roof_live _ _ _ _)
  have low := opposite _ _ lowNe
  have high := opposite _ _ highNe
  rw [left.1] at low
  rw [left.2] at high
  have horizontal :
      (∑ x∈Finset.range 2, (compass (atCell g (1+x) y) (atCell g (2+x) y) -
        compass (atCell g (1+x) (y+3*n)) (atCell g (2+x) (y+3*n))))=0 := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceAdd]
    rw [left.1,left.2,right.1,right.2]
    omega
  have exactRise : meshRise g i =
      trackScore (fun j=>atCell g 3 (y+j)) (3*n) -
        trackScore (fun j=>atCell g 1 (y+j)) (3*n) := by
    unfold meshRise
    dsimp only
    rw [horizontal,zero_add,Finset.sum_sub_distrib]
    rfl
  rw [exactRise]
  omega

noncomputable def meshMass (n m : ℕ) [NeZero m] (w : Fin m→Fin (2*n)) (t : Fin (2*n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Mesh (3*n) m =>
    meshProper f ∧ meshMarks f ∧
      ∀ i<m, meshRise f i % (6*((2*n:ℕ):ℤ)) =
        (6*((n:ℤ)-(w (Fin.ofNat m i)).val+t.val)) % (6*((2*n:ℕ):ℤ)))).card

lemma zero_phase {n m : ℕ} [NeZero m] (positive : 0<n) (w : Fin m→Fin (2*n)) (t : Fin (2*n))
    (taken : t∈Finset.univ.image w) : meshMass n m w t=0 := by
  classical
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp taken
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨_,rule,marks,res⟩ := Finset.mem_filter.mp hg
  have bound := mesh_winding_bound rule marks i.isLt
  have rise := res i.val i.isLt
  have addr : Fin.ofNat m i.val=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  rw [addr,eq] at rise
  let N := (6:ℤ)*n
  have pos : 0<N := by dsimp [N]; positivity
  have sum : 6*((2*n:ℕ):ℤ)=2*N := by dsimp [N]; push_cast; ring
  rw [sum,show 6*((n:ℤ)-t.val+t.val)=N by dsimp [N]; ring, Int.emod_eq_of_lt pos.le (by omega : N<2*N)] at rise
  change -N<meshRise g i.val ∧ meshRise g i.val<N at bound
  by_cases raised : 0≤meshRise g i.val
  · rw [Int.emod_eq_of_lt raised (by omega : meshRise g i.val<2*N)] at rise
    omega
  · have lo : 0 ≤ meshRise g i.val+2*N := by omega
    have high : meshRise g i.val+2*N < 2*N := by omega
    have unwrapped : meshRise g i.val % (2*N)=meshRise g i.val+2*N := by
      calc
        _ = (meshRise g i.val+2*N) % (2*N) := by simp [Int.add_emod]
        _ = _ := Int.emod_eq_of_lt lo high
    rw [unwrapped] at rise
    omega

end Zero

namespace Stack

open PEqualNP.Outside.L_lib_2691_aux.Geom

def flat (h : ℕ) : ℕ→ℕ := fun _=>h

lemma flat_base (h i : ℕ) : bottom (flat h) i=rowBase h i := by
  induction i with
  | zero => simp [bottom_zero,rowBase]
  | succ i ih =>
    rw [bottom_succ,top,ih,rowBase_adjacent]
    rfl

lemma flat_roof (h i : ℕ) : top (flat h) i=rowBase h i+h := by
  rw [top,flat_base]
  rfl

lemma flat_live (h m x y : ℕ) :
    live m (flat h) x y ↔ liveSlot h m x y := by
  simp only [live,liveSlot,flat_base,flat_roof]

lemma actual_cell {h m : ℕ} (g : Mesh h m) (x : Fin 5) (y : Fin (rowBase h m+1)) :
    atCell g x.val y.val=g x y := by
  simp [atCell,Fin.ofNat_val_eq_self]

def upperMark (x : ℕ) : Fin 3 := if x=0 ∨ x=4 then 0 else 1
def lowerMark (x : ℕ) : Fin 3 := if x=0 ∨ x=4 then 1 else 0

def prescribed : Marked := fun i j=>if j%2=0 then upperMark (X i) else lowerMark (X i)

lemma marked_bottom (i : ℕ) :
    (holeEnds prescribed i).leftBottom=(1,0) ∧ (holeEnds prescribed i).rightBottom=(1,0) := by
  have odd : (2*i+1)%2≠0 := by omega
  simp [holeEnds,leftMark,rightMark,prescribed,odd,X,lowerMark]

lemma marked_top (i : ℕ) :
    (holeEnds prescribed i).leftTop=(0,1) ∧ (holeEnds prescribed i).rightTop=(0,1) := by
  have even : (2*i+2)%2=0 := by omega
  simp [holeEnds,leftMark,rightMark,prescribed,even,X,upperMark]

def borders (h : ℕ) (L : Fin (h+1)→Rung) : Prop :=
  pathProper h (fun j=>L (Fin.ofNat (h+1) j)) ∧
  L 0=(1,0) ∧ L (Fin.last h)=(0,1)

abbrev Track (h : ℕ) := {L : Fin (h+1)→Rung // borders h L}

noncomputable instance (h : ℕ) : Fintype (Track h) := Fintype.ofFinite _

lemma finite_offset {h : ℕ} {j : ℕ} (cap : j≤h) :
    (Fin.ofNat (h+1) j).val=j :=
  Nat.mod_eq_of_lt (by omega)

def outerLane : Bool→ℕ | false=>0 | true=>4
def innerLane : Bool→ℕ | false=>1 | true=>3

def sampleTrack {h m : ℕ} (g : Mesh h m) (i : Fin m) (right : Bool) :
    Fin (h+1)→Rung := fun j=>
  (atCell g (outerLane right) (rowBase h i.val+j.val),atCell g (innerLane right) (rowBase h i.val+j.val))

lemma track_reading {h m : ℕ} {g : Mesh h m} (rule : meshProper g) (marks : meshMarks g)
    (i : Fin m) (right : Bool) : borders h (sampleTrack g i right) := by
  classical
  have p := roof_below (h:=h) i.isLt
  have outer : outerLane right≤4 := by cases right <;> decide
  have inner : innerLane right≤4 := by cases right <;> decide
  have outerside : outerLane right≠2 := by cases right <;> decide
  have innerside : innerLane right≠2 := by cases right <;> decide
  have inside (j : ℕ) (cap : j≤h) : rowBase h i.val+j<rowBase h m := by omega
  have hEdge (j : ℕ) (cap : j≤h) :
      atCell g (outerLane right) (rowBase h i.val+j) ≠
        atCell g (innerLane right) (rowBase h i.val+j) := by
    cases right
    · exact ((rule 0 (by decide) _ (by have := inside j cap; omega)).2 (side_live (by decide))).1
        (by decide) (side_live (by decide))
    · exact (((rule 3 (by decide) _ (by have := inside j cap; omega)).2 (side_live (by decide))).1
        (by decide) (side_live (by decide))).symm
  have vEdge (x j : ℕ) (side : x≠2) (capX : x≤4) (capJ : j<h) :
      atCell g x (rowBase h i.val+j) ≠ atCell g x (rowBase h i.val+(j+1)) := by
    rw [←Nat.add_assoc]
    exact ((rule x capX _ (by have := inside j (by omega); omega)).2 (side_live side)).2
      (inside j (by omega)) (side_live side)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j cap
    change atCell g (outerLane right) (rowBase h i.val+(Fin.ofNat (h+1) j).val) ≠
      atCell g (innerLane right) (rowBase h i.val+(Fin.ofNat (h+1) j).val)
    rw [finite_offset cap]
    exact hEdge j cap
  · intro j cap
    unfold consecutive sampleTrack
    simp only [finite_offset (by omega : j≤h),finite_offset (by omega : j+1≤h)]
    exact ⟨vEdge _ _ outerside outer cap,vEdge _ _ innerside inner cap⟩
  · have a := (marks (outerLane right) outer outerside).2.2 _ i.isLt
    have b := (marks (innerLane right) inner innerside).2.2 _ i.isLt
    cases right <;> exact Prod.ext a.1 b.1
  · have a := (marks (outerLane right) outer outerside).2.2 _ i.isLt
    have b := (marks (innerLane right) inner innerside).2.2 _ i.isLt
    cases right <;> exact Prod.ext a.2 b.2

def centerGood (z : Fin 3×Fin 3) : Prop := z.1≠1 ∧ z.2≠0 ∧ z.1≠z.2

instance (z : Fin 3×Fin 3) : Decidable (centerGood z) := inferInstanceAs (Decidable (_∧_∧_))

abbrev Middle := {z : Fin 3×Fin 3 // centerGood z}

lemma center_card : Fintype.card Middle=3 := by decide

def sampleMid {h m : ℕ} (g : Mesh h m) (i : Fin (m+1)) : Fin 3×Fin 3 :=
  (atCell g 2 (rowBase h i.val-1),atCell g 2 (rowBase h i.val))

lemma center_reading {h m : ℕ} {g : Mesh h m} (rule : meshProper g) (marks : meshMarks g)
    (i : Fin (m+1)) : centerGood (sampleMid g i) := by
  have q := i.isLt
  let lower := rowBase h i.val-1
  let upper := rowBase h i.val
  have yUp : upper≤rowBase h m := rowBase_mono h (by omega)
  have above : lower+1=upper := by dsimp [lower,upper,rowBase]; omega
  have liveU : liveSlot h m 2 upper := base_live _ _ _ _
  have liveL : liveSlot h m 2 lower := by
    by_cases bottomGrid : i.val=0
    · have x : lower=0 := by simp [lower,bottomGrid,rowBase]
      rw [x]
      exact fun j _ e=>by omega
    · have natural : i.val-1+1=i.val := by omega
      have x : lower=rowBase h (i.val-1)+h := by
        have eq := rowBase_adjacent h (i.val-1)
        rw [natural] at eq
        dsimp [lower]
        omega
      rw [x]
      exact roof_live _ _ _ _
  have uColor : atCell g 1 upper=0 := by
    by_cases last : i.val=m
    · change atCell g 1 (rowBase h i.val)=0
      rw [last]
      exact (marks 1 (by decide) (by decide)).2.1
    · exact ((marks 1 (by decide) (by decide)).2.2 _ (by omega : i.val<m)).1
  have lColor : atCell g 1 lower=1 := by
    by_cases first : i.val=0
    · have x : lower=0 := by simp [lower,first,rowBase]
      rw [x]
      exact (marks 1 (by decide) (by decide)).1
    · have natural : i.val-1+1=i.val := by omega
      have x : lower=rowBase h (i.val-1)+h := by
        have eq := rowBase_adjacent h (i.val-1)
        rw [natural] at eq
        dsimp [lower]
        omega
      rw [x]
      exact ((marks 1 (by decide) (by decide)).2.2 _ (by omega : i.val-1<m)).2
  have lNe := (((rule 1 (by decide) lower (by omega)).2 (side_live (by decide))).1 (by decide) liveL).symm
  have uNe := (((rule 1 (by decide) upper yUp).2 (side_live (by decide))).1 (by decide) liveU).symm
  have vNe := ((rule 2 (by decide) lower (by omega)).2 liveL).2 (by omega)
    (by rw [above]; exact liveU)
  rw [lColor] at lNe
  rw [uColor] at uNe
  rw [above] at vNe
  exact ⟨lNe,uNe,vNe⟩

abbrev ReadyMesh (h m : ℕ) := {g : Mesh h m // meshProper g ∧ meshMarks g}
abbrev MeshParts (h m : ℕ) := (Fin m→Track h×Track h) × (Fin (m+1)→Middle)

def readMesh {h m : ℕ} (g : ReadyMesh h m) : MeshParts h m :=
  (fun i=> (⟨sampleTrack g.val i false,track_reading g.property.1 g.property.2 i false⟩,
     ⟨sampleTrack g.val i true,track_reading g.property.1 g.property.2 i true⟩),
   fun i=>⟨sampleMid g.val i,center_reading g.property.1 g.property.2 i⟩)

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2691_aux.Geom

def centerPaint {m : ℕ} (d : Fin (m+1)→Middle) (j : ℕ) : Fin 3 :=
  if fit : j/2 < m+1 then
    if j%2=0 then (d ⟨j/2,fit⟩).val.1 else (d ⟨j/2,fit⟩).val.2
  else 0

lemma center_even {m : ℕ} (d : Fin (m+1)→Middle) (i : Fin (m+1)) :
    centerPaint d (2*i.val)=(d i).val.1 := by
  unfold centerPaint
  have e : (2*i.val)/2=i.val := by omega
  simp [e,i.isLt,show (2*i.val)%2=0 by omega]

lemma center_odd {m : ℕ} (d : Fin (m+1)→Middle) (i : Fin (m+1)) :
    centerPaint d (2*i.val+1)=(d i).val.2 := by
  unfold centerPaint
  have e : (2*i.val+1)/2=i.val := by omega
  simp [e,i.isLt,show (2*i.val+1)%2≠0 by omega]

lemma center_rows {m : ℕ} (d : Fin (m+1)→Middle) :
    RowsGood m prescribed (centerPaint d) := by
  constructor
  · intro j fit x hx
    let i : Fin (m+1) := ⟨j/2,by omega⟩
    obtain ⟨one,zero,pair⟩ := (d i).property
    by_cases parity : j%2=0
    · have e : j=2*i.val := by dsimp [i]; omega
      rw [e]
      interval_cases x <;>
        simp [markRow,prescribed,X,upperMark,center_even,show (2*i.val)%2=0 by omega] <;>
        first | exact one | exact one.symm
    · have e : j=2*i.val+1 := by dsimp [i]; omega
      rw [e]
      interval_cases x <;>
        simp [markRow,prescribed,X,lowerMark,center_odd,show (2*i.val+1)%2≠0 by omega] <;>
        first | exact zero | exact zero.symm
  · intro i hi x hx
    let t : Fin (m+1) := ⟨i,by omega⟩
    change markRow prescribed (centerPaint d) x (2*t.val) ≠
      markRow prescribed (centerPaint d) x (2*t.val+1)
    obtain ⟨one,zero,unequal⟩ := (d t).property
    interval_cases x <;>
      simp [markRow,prescribed,X,upperMark,lowerMark,center_even,center_odd,
        show (2*t.val)%2=0 by omega,show (2*t.val+1)%2≠0 by omega] <;>
      exact unequal

lemma y_even {m h : ℕ} (i : Fin (m+1)) :
    Y m (flat h) (2*i.val)=rowBase h i.val-1 := by
  have fit := i.isLt
  by_cases base : i.val=0
  · simp [base,Y_zero,rowBase]
  · have index : 2*i.val=2*(i.val-1)+2 := by omega
    rw [index,Y_even m (flat h) (show i.val-1+1≤m by omega),flat_roof]
    have adjacent := rowBase_adjacent h (i.val-1)
    rw [show i.val-1+1=i.val by omega] at adjacent
    omega

lemma y_odd {m h : ℕ} (i : Fin (m+1)) :
    Y m (flat h) (2*i.val+1)=rowBase h i.val := by
  rw [Y_odd m (flat h) (show i.val≤m by have := i.isLt; omega),flat_base]

def trackAt {h : ℕ} (l : Track h) (j : ℕ) : Rung := l.val (Fin.ofNat (h+1) j)

lemma track_last {h : ℕ} (l : Track h) : trackAt l h=(0,1) := by
  unfold trackAt
  rw [show Fin.ofNat (h+1) h = Fin.last h by apply Fin.ext; exact finite_offset (Nat.le_refl h)]
  exact l.property.2.2

def chooseTrack {h m : ℕ} (d : Fin m→Track h×Track h) (right : Bool)
    (i j : ℕ) : Rung :=
  if hi : i < m then trackAt (if right then (d ⟨i,hi⟩).2 else (d ⟨i,hi⟩).1) j else (0,1)

lemma choose_track {h m : ℕ} (d : Fin m→Track h×Track h) (i : Fin m) (j : ℕ) :
    chooseTrack d false i.val j=trackAt (d i).1 j ∧ chooseTrack d true i.val j=trackAt (d i).2 j := by
  simp [chooseTrack,i.isLt]

def pieces {h m : ℕ} (d : Fin m→Track h×Track h) : Pieces m (flat h) prescribed where
  left := chooseTrack d false
  right := chooseTrack d true
  leftProper := by
    intro i hi
    change pathProper h (chooseTrack d false i)
    have chosen : chooseTrack d false i = trackAt (d ⟨i,hi⟩).1 := by
      funext j
      simp [chooseTrack,hi]
    rw [chosen]
    exact (d ⟨i,hi⟩).1.property.1
  rightProper := by
    intro i hi
    change pathProper h (chooseTrack d true i)
    have chosen : chooseTrack d true i = trackAt (d ⟨i,hi⟩).2 := by
      funext j
      simp [chooseTrack,hi]
    rw [chosen]
    exact (d ⟨i,hi⟩).2.property.1
  leftBottom := by
    intro i hi
    rw [(marked_bottom i).1]
    simpa [chooseTrack,hi,trackAt] using (d ⟨i,hi⟩).1.property.2.1
  leftTop := by
    intro i hi
    rw [(marked_top i).1]
    simp [chooseTrack,hi,flat,track_last]
  rightBottom := by
    intro i hi
    rw [(marked_bottom i).2]
    simpa [chooseTrack,hi,trackAt] using (d ⟨i,hi⟩).2.property.2.1
  rightTop := by
    intro i hi
    rw [(marked_top i).2]
    simp [chooseTrack,hi,flat,track_last]

noncomputable def paintMesh {h m : ℕ} (d : MeshParts h m) : Mesh h m :=
  fun x y=>filled (pieces d.1) (centerPaint d.2) x.val y.val

lemma paint_at {h m : ℕ} (d : MeshParts h m) {x y : ℕ} (hx : x≤4) (hy : y≤rowBase h m) :
    atCell (paintMesh d) x y=filled (pieces d.1) (centerPaint d.2) x y := by
  change filled (pieces d.1) (centerPaint d.2) (x%5) (y%(rowBase h m+1)) = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

lemma legal_paint {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : meshProper (paintMesh d) := by
  classical
  intro x hx y hy
  constructor
  · intro blocked
    have hole : ∃ i < m, x=2 ∧ rowBase h i<y ∧ y<rowBase h i+h := by
      by_contra! G
      exact blocked (fun i small ⟨eq,start,finish⟩=>Nat.not_lt_of_ge (G i small eq start) finish)
    obtain ⟨i,inside,rfl,above,below⟩ := hole
    have b : band (flat h) i y := by
      unfold band
      rw [flat_base,flat_roof]
      exact ⟨by omega,by omega⟩
    rw [paint_at d hx hy,filled_band (pieces d.1) (centerPaint d.2) inside b]
    simp only [paintRow,piecesMid]
    rw [flat_base,flat,if_neg (by omega),if_neg (by omega)]
  · intro alive
    have good := filled_proper (P:=pieces d.1) (center_rows d.2) (fun _ _=>large)
    have val := good x hx y (by simpa [flat_base] using hy) ((flat_live ..).mpr alive)
    refine ⟨?_,?_⟩
    · intro e near
      rw [paint_at d hx hy,paint_at d (by omega) hy]
      exact val.1 e ((flat_live ..).mpr near)
    · intro e near
      rw [paint_at d hx hy,paint_at d hx (by omega)]
      exact val.2 (by rwa [flat_base]) ((flat_live ..).mpr near)

lemma painted_marks {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : meshMarks (paintMesh d) := by
  intro x hx no
  have existsLane : ∃ i : Fin 4, X i=x := by
    interval_cases x
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact (no rfl).elim
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨lane,rfl⟩ := existsLane
  have whereMark (j : ℕ) (jBound : j≤2*m+1) :
      atCell (paintMesh d) (X lane) (Y m (flat h) j)=prescribed lane j := by
    have fit := (marked_in_grid m (flat h) jBound).1
    rw [flat_base] at fit
    rw [paint_at d hx fit]
    have this := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) jBound (X lane)
    rwa [markRow_X] at this
  refine ⟨?_,?_,?_⟩
  · have base := whereMark 0 (by omega)
    simpa [Y_zero,prescribed,upperMark] using base
  · have roof := whereMark (2*m+1) (by omega)
    rw [Y_odd m (flat h) (Nat.le_refl m),flat_base] at roof
    simpa [prescribed,lowerMark,show (2*m+1)%2≠0 by omega] using roof
  · intro i hi
    have low := whereMark (2*i+1) (by omega)
    have high := whereMark (2*i+2) (by omega)
    rw [Y_odd m (flat h) (show i≤m by omega),flat_base] at low
    rw [Y_even m (flat h) (show i+1≤m by omega),flat_roof] at high
    exact ⟨by simpa [prescribed,lowerMark,show (2*i+1)%2≠0 by omega] using low,
      by simpa [prescribed,upperMark,show (2*i+2)%2=0 by omega] using high⟩

noncomputable def makeMesh {h m : ℕ} (large : 2≤h) (d : MeshParts h m) : ReadyMesh h m :=
  ⟨paintMesh d,legal_paint large d,painted_marks large d⟩

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2691_aux.Geom

lemma read_made {h m : ℕ} (large : 2≤h) (d : MeshParts h m) :
    readMesh (makeMesh large d)=d := by
  have trackPair (i : Fin m) (j : Fin (h+1)) :
      sampleTrack (paintMesh d) i false j=(d.1 i).1.val j ∧
        sampleTrack (paintMesh d) i true j=(d.1 i).2.val j := by
    have jh := j.isLt
    have under := roof_below (h:=h) i.isLt
    have fit : rowBase h i.val+j.val≤rowBase h m := by omega
    have e := read_piece (pieces d.1) (centerPaint d.2) i.isLt (by omega : j.val≤h)
    rw [flat_base] at e
    have chosen := choose_track d.1 i j.val
    change (filled _ _ 0 _ , filled _ _ 1 _) = chooseTrack d.1 false i.val j.val ∧
      (filled _ _ 4 _ , filled _ _ 3 _) = chooseTrack d.1 true i.val j.val at e
    simp only [sampleTrack,outerLane,innerLane,paint_at d (by decide : (0:ℕ)≤4) fit,
      paint_at d (by decide : (1:ℕ)≤4) fit,paint_at d (by decide : (4:ℕ)≤4) fit,
      paint_at d (by decide : (3:ℕ)≤4) fit]
    simpa only [chosen.1,chosen.2,trackAt,Fin.ofNat_val_eq_self] using e
  have centerPair (i : Fin (m+1)) : sampleMid (paintMesh d) i=(d.2 i).val := by
    unfold sampleMid
    apply Prod.ext
    · have fit : 2*i.val≤2*m+1 := by have := i.isLt; omega
      have located := (marked_in_grid m (flat h) fit).1
      rw [y_even i,flat_base] at located
      have mark := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) fit 2
      rw [y_even i] at mark
      change _ = centerPaint d.2 (2*i.val) at mark
      dsimp only
      rw [paint_at d (by decide) located,mark,center_even]
    · have fit : 2*i.val+1≤2*m+1 := by have := i.isLt; omega
      have located := (marked_in_grid m (flat h) fit).1
      rw [y_odd i,flat_base] at located
      have mark := filled_marks (pieces d.1) (centerPaint d.2) (fun _ _=>large) fit 2
      rw [y_odd i] at mark
      change _ = centerPaint d.2 (2*i.val+1) at mark
      dsimp only
      rw [paint_at d (by decide) located,mark,center_odd]
  apply Prod.ext
  · funext i
    apply Prod.ext
    · apply Subtype.ext
      funext j
      exact (trackPair i j).1
    · apply Subtype.ext
      funext j
      exact (trackPair i j).2
  · funext i
    apply Subtype.ext
    exact centerPair i

lemma read_mesh_injective {h m : ℕ} : Function.Injective (@readMesh h m) := by
  intro g f eq
  have middle (i : Fin (m+1)) : sampleMid g.val i=sampleMid f.val i :=
    congrArg (fun d : MeshParts h m=>(d.2 i).val) eq
  have col (i : Fin m) (j : Fin (h+1)) (b : Bool) :
      sampleTrack g.val i b j=sampleTrack f.val i b j := by
    cases b
    · exact congrArg (fun d : MeshParts h m=>(d.1 i).1.val j) eq
    · exact congrArg (fun d : MeshParts h m=>(d.1 i).2.val j) eq
  apply Subtype.ext
  funext x y
  rw [←actual_cell g.val x y,←actual_cell f.val x y]
  let r := x.val
  let s := y.val
  have rCap : r≤4 := by have := x.isLt; omega
  have sCap : s≤rowBase h m := by have := y.isLt; omega
  change atCell g.val r s=atCell f.val r s
  by_cases bottomGrid : s=0
  · rw [bottomGrid]
    by_cases center : r=2
    · rw [center]
      have ms := congrArg Prod.fst (middle (0:Fin (m+1)))
      simpa [sampleMid,rowBase] using ms
    · exact ((g.property.2 r rCap center).1).trans ((f.property.2 r rCap center).1).symm
  by_cases topGrid : s=rowBase h m
  · rw [topGrid]
    by_cases center : r=2
    · rw [center]
      exact congrArg Prod.snd (middle (Fin.last m))
    · exact ((g.property.2 r rCap center).2.1).trans ((f.property.2 r rCap center).2.1).symm
  obtain ⟨i,hi,bandInfo⟩ := band_exists (flat h) (show 0<s by omega)
    (show s<bottom (flat h) m by rw [flat_base]; omega)
  unfold band at bandInfo
  rw [flat_base,flat_roof] at bandInfo
  let i' : Fin m := ⟨i,hi⟩
  let j : Fin (h+1) := ⟨s-rowBase h i,by have := bandInfo.2; omega⟩
  have position : rowBase h i'.val+j.val=s := by dsimp [i',j]; have := bandInfo.1; omega
  interval_cases r
  · have e := congrArg Prod.fst (col i' j false)
    simpa only [sampleTrack,outerLane,position] using e
  · have e := congrArg Prod.snd (col i' j false)
    simpa only [sampleTrack,innerLane,position] using e
  · by_cases base : s=rowBase h i
    · rw [base]
      exact congrArg Prod.snd (middle i'.castSucc)
    · by_cases roof : s=rowBase h i+h
      · rw [roof]
        have e := congrArg Prod.fst (middle i'.succ)
        change atCell g.val 2 (rowBase h (i+1)-1)=atCell f.val 2 (rowBase h (i+1)-1) at e
        rwa [rowBase_adjacent,show rowBase h i+h+1-1=rowBase h i+h by omega] at e
      · have dead : ¬liveSlot h m 2 s := by
          exact fun live=>live i hi ⟨rfl,by have := bandInfo.1; omega,by have := bandInfo.2; omega⟩
        exact ((g.property.1 2 (by decide) s sCap).1 dead).trans
          ((f.property.1 2 (by decide) s sCap).1 dead).symm
  · have e := congrArg Prod.snd (col i' j true)
    simpa only [sampleTrack,innerLane,position] using e
  · have e := congrArg Prod.fst (col i' j true)
    simpa only [sampleTrack,outerLane,position] using e

noncomputable def meshIso (h m : ℕ) (large : 2≤h) : ReadyMesh h m ≃ MeshParts h m :=
  Equiv.ofBijective readMesh ⟨read_mesh_injective,fun d=>⟨makeMesh large d,read_made large d⟩⟩

end Stack

namespace Stack

open PEqualNP.Outside.L_lib_2691_aux.Geom
open scoped BigOperators

def tracksRise {h : ℕ} (d : Track h×Track h) : ℤ :=
  innerSum h (trackAt d.2)-innerSum h (trackAt d.1)

lemma paint_rise {h m : ℕ} (large : 2≤h) (d : MeshParts h m) (i : Fin m) :
    meshRise (paintMesh d) i.val=tracksRise (d.1 i) := by
  let f := filled (pieces d.1) (centerPaint d.2)
  have below := roof_below (h:=h) i.isLt
  have congruent : meshRise (paintMesh d) i.val=winding (flat h) f i.val := by
    unfold meshRise winding
    rw [flat_base,flat_roof]
    dsimp only [flat]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro x hx
      have cap := Finset.mem_range.mp hx
      rw [paint_at d (by omega : 1+x≤4) (by omega : rowBase h i.val≤rowBase h m),
        paint_at d (by omega : 2+x≤4) (by omega : rowBase h i.val≤rowBase h m),
        paint_at d (by omega : 1+x≤4) below.le,
        paint_at d (by omega : 2+x≤4) below.le]
      rfl
    · apply Finset.sum_congr rfl
      intro j hj
      have cap := Finset.mem_range.mp hj
      have left : rowBase h i.val+j≤rowBase h m := by omega
      have right : rowBase h i.val+j+1≤rowBase h m := by omega
      rw [paint_at d (by decide : (3:ℕ)≤4) left,paint_at d (by decide : (3:ℕ)≤4) right,
        paint_at d (by decide : (1:ℕ)≤4) left,paint_at d (by decide : (1:ℕ)≤4) right]
      rfl
  rw [congruent]
  dsimp only [f]
  rw [filled_winding (P:=pieces d.1) (center_rows d.2) (fun _ _=>large) i.isLt]
  have acrossZero : (holeEnds prescribed i.val).across=0 := by
    unfold Ends.across
    rw [(marked_bottom i.val).1,(marked_bottom i.val).2,(marked_top i.val).1,(marked_top i.val).2]
    decide
  rw [acrossZero,zero_add]
  unfold tracksRise
  apply congrArg₂ (·-·)
  · apply innerSum_congr
    intro j _
    exact (choose_track d.1 i j).2
  · apply innerSum_congr
    intro j _
    exact (choose_track d.1 i j).1

lemma rise_read {h m : ℕ} (large : 2≤h) (g : ReadyMesh h m) (i : Fin m) :
    meshRise g.val i.val=tracksRise ((readMesh g).1 i) := by
  have eq := read_mesh_injective (read_made large (readMesh g))
  simpa [makeMesh] using (congrArg (fun f : ReadyMesh h m=>meshRise f.val i.val) eq).symm.trans
    (paint_rise large (readMesh g) i)

def compatibleTrack (n : ℕ) (a : ℤ) (d : Track (3*n)×Track (3*n)) : Prop :=
  tracksRise d % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))

abbrev LocalPairs (n : ℕ) (a : ℤ) := {d : Track (3*n)×Track (3*n) // compatibleTrack n a d}

noncomputable instance (n : ℕ) (a : ℤ) : Fintype (LocalPairs n a) := Fintype.ofFinite _

noncomputable def localMass (n : ℕ) (a : ℤ) : ℕ := Fintype.card (LocalPairs n a)

def request {n m : ℕ} (w : Fin m→Fin (2*n)) (t : Fin (2*n)) (i : Fin m) : ℤ :=
  (n:ℤ)-(w i).val+t.val

lemma stack_factors {n m : ℕ} [NeZero m] (positive : 0<n) (w : Fin m→Fin (2*n)) (t : Fin (2*n)) :
    meshMass n m w t=3^(m+1)*(∏ i : Fin m, localMass n (request w t i)) := by
  classical
  have large : 2≤3*n := by omega
  let G := (Finset.univ : Finset (Mesh (3*n) m)).filter (fun f =>
    meshProper f ∧ meshMarks f ∧
      ∀ i<m, meshRise f i % (6*((2*n:ℕ):ℤ)) =
        (6*((n:ℤ)-(w (Fin.ofNat m i)).val+t.val)) % (6*((2*n:ℕ):ℤ)))
  let Good (f : ReadyMesh (3*n) m) : Prop := ∀ i : Fin m,
    meshRise f.val i.val % (6*((2*n:ℕ):ℤ)) =
      (6*request w t i) % (6*((2*n:ℕ):ℤ))
  let Start : G ≃ {f : ReadyMesh (3*n) m // Good f} := {
    toFun := fun f=>⟨⟨f.val,(Finset.mem_filter.mp f.property).2.1,
      (Finset.mem_filter.mp f.property).2.2.1⟩,fun i=>by
        simpa only [request,Fin.ofNat_val_eq_self] using
          (Finset.mem_filter.mp f.property).2.2.2 i.val i.isLt⟩
    invFun := fun f=>⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.val.property.1,
      f.val.property.2,fun i hi=>by
        have e : Fin.ofNat m i = (⟨i,hi⟩ : Fin m) := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hi
        rw [e]
        exact f.property ⟨i,hi⟩⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  let Fit (d : MeshParts (3*n) m) : Prop :=
    ∀ i, compatibleTrack n (request w t i) (d.1 i)
  let mid := (meshIso (3*n) m large).subtypeEquiv (p:=Good) (q:=Fit)
    (fun g=>by
      unfold Good Fit compatibleTrack
      apply forall_congr'
      intro i
      change _ ↔ tracksRise ((readMesh g).1 i) % _ = _
      rw [rise_read large])
  let independent : {d : MeshParts (3*n) m // Fit d} ≃
      (∀ i : Fin m, LocalPairs n (request w t i)) × (Fin (m+1)→Middle) := {
    toFun := fun d=>(fun i=>⟨d.val.1 i,d.property i⟩,d.val.2)
    invFun := fun d=>⟨(fun i=>(d.1 i).val,d.2),fun i=>(d.1 i).property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  change G.card = _
  rw [←Fintype.card_coe G,Fintype.card_congr (Start.trans (mid.trans independent)),
    Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,center_card,Fintype.card_fin]
  exact Nat.mul_comm _ _

end Stack

section Ratios

open Polynomial

structure PositiveBand (a : ℤ→ℝ) (d : ℕ) : Prop where
  nonnegative : ∀ i, 0 ≤ a i
  inside : ∀ i, 0 < a i ↔ 0 ≤ i ∧ i ≤ d
  strict : ∀ i, 0 < a i → a (i-1)*a (i+1) < a i^2

lemma band_zero {a : ℤ→ℝ} {d : ℕ} (H : PositiveBand a d) (i : ℤ)
    (outside : ¬(0 ≤ i ∧ i ≤ d)) : a i=0 := by
  exact le_antisymm ((not_lt.mp (fun h=>outside ((H.inside i).mp h)))) (H.nonnegative i)

lemma band_weak {a : ℤ→ℝ} {d : ℕ} (H : PositiveBand a d) (i : ℤ) :
    a (i-1)*a (i+1) ≤ a i^2 := by
  by_cases hp : 0 < a i
  · exact (H.strict i hp).le
  · have no : ¬(0 ≤ i ∧ i ≤ d) := fun h=>hp ((H.inside i).mpr h)
    by_cases lo : i < 0
    · rw [band_zero H (i-1) (by omega),zero_mul]
      positivity
    · rw [band_zero H (i+1) (by omega),mul_zero]
      positivity

lemma band_exchange {a : ℤ→ℝ} {d : ℕ} (H : PositiveBand a d) (i j : ℤ)
    (order : i ≤ j) : a (i-1)*a (j+1) ≤ a i*a j := by
  by_cases h₁ : 0 < a (i-1)
  · by_cases h₂ : 0 < a (j+1)
    · have il := ((H.inside (i-1)).mp h₁).1
      have jr := ((H.inside (j+1)).mp h₂).2
      have step (k : ℕ) (fit : i+(k:ℤ)+1 ≤ d) :
          a (i-1)*a (i+(k:ℤ)+1) ≤ a i*a (i+(k:ℤ)) := by
        induction k with
        | zero => simpa [pow_two] using band_weak H i
        | succ k ih =>
          have prev := ih (by push_cast at fit; omega)
          let t := i+(k:ℤ)+1
          have loc := band_weak H t
          have live : 0 < a t := (H.inside t).mpr ⟨by dsimp [t]; omega,by dsimp [t]; push_cast at fit; omega⟩
          push_cast
          have hi : i+((k:ℤ)+1)+1=t+1 := by dsimp [t]; ring
          have bot : i+((k:ℤ)+1)=t := by dsimp [t]; ring
          rw [hi,bot]
          apply le_of_mul_le_mul_right _ live
          calc
            (a (i-1)*a (t+1))*a t = (a (i-1)*a t)*a (t+1) := by ring
            _ ≤ (a i*a (i+(k:ℤ)))*a (t+1) :=
              mul_le_mul_of_nonneg_right prev (H.nonnegative _)
            _ = a i*(a (t-1)*a (t+1)) := by
              have same : i+(k:ℤ)=t-1 := by dsimp [t]; omega
              rw [same,mul_assoc]
            _ ≤ a i*a t^2 := mul_le_mul_of_nonneg_left loc (H.nonnegative _)
            _ = _ := by ring
      have id : i+((j-i).toNat:ℤ)=j := by omega
      simpa only [id] using step (j-i).toNat (by rw [id]; exact jr)
    · rw [le_antisymm (not_lt.mp h₂) (H.nonnegative _),mul_zero]
      exact mul_nonneg (H.nonnegative _) (H.nonnegative _)
  · rw [le_antisymm (not_lt.mp h₁) (H.nonnegative _),zero_mul]
    exact mul_nonneg (H.nonnegative _) (H.nonnegative _)

lemma band_ratios {a : ℤ→ℝ} {d : ℕ} (H : PositiveBand a d) {i j : ℤ}
    (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j ≤ d) :
    a j/a (j-1) < a i/a (i-1) := by
  have ip : 0 < a i := (H.inside i).mpr (by omega)
  have im : 0 < a (i-1) := (H.inside _).mpr (by omega)
  have jm : 0 < a (j-1) := (H.inside _).mpr (by omega)
  have lt : a (i+1)/a i < a i/a (i-1) := by
    apply (div_lt_div_iff₀ ip im).mpr
    have h := H.strict i ip
    nlinarith
  apply lt_of_le_of_lt _ lt
  apply (div_le_div_iff₀ jm ip).mpr
  by_cases h : j=i+1
  · rw [h,show i+1-1=i by omega]
  · have ex := band_exchange H (i+1) (j-1) (by omega)
    rw [show i+1-1=i by omega,show j-1+1=j by omega] at ex
    exact (mul_comm (a j) (a i)).le.trans ex

lemma grow_band {a : ℤ→ℝ} {d : ℕ} (H : PositiveBand a d) {c : ℝ} (pos : 0 < c) :
    PositiveBand (fun i=>c*a i+a (i-1)) (d+1) := by
  refine ⟨fun i=>add_nonneg (mul_nonneg pos.le (H.nonnegative i)) (H.nonnegative _),?_,?_⟩
  · intro i
    constructor
    · intro h
      by_contra no
      have a0 := band_zero H i (by push_cast at no; omega)
      have b0 := band_zero H (i-1) (by push_cast at no; omega)
      rw [a0,b0,mul_zero,add_zero] at h
      exact (lt_irrefl _ h)
    · intro h
      by_cases there : i ≤ d
      · have first := (H.inside i).mpr ⟨h.1,there⟩
        exact add_pos_of_pos_of_nonneg (mul_pos pos first) (H.nonnegative _)
      · have second := (H.inside (i-1)).mpr (by push_cast at h; omega)
        exact add_pos_of_nonneg_of_pos (mul_nonneg pos.le (H.nonnegative _)) second
  · intro i hp
    have A := band_weak H i
    have B := band_weak H (i-1)
    have E := band_exchange H (i-1) i (by omega)
    rw [show i-1+1=i by omega] at B
    rw [show i-1-1=i-2 by omega] at B E
    have same :
        (c*a i+a (i-1))^2 - (c*a (i-1)+a (i-1-1))*(c*a (i+1)+a (i+1-1)) =
          c^2*(a i^2-a (i-1)*a (i+1)) +
            c*(a (i-1)*a i-a (i-2)*a (i+1)) +
            (a (i-1)^2-a (i-2)*a i) := by
      rw [show i-1-1=i-2 by omega,show i+1-1=i by omega]
      ring
    have C : 0 ≤ c*(a (i-1)*a i-a (i-2)*a (i+1)) :=
      mul_nonneg pos.le (sub_nonneg.mpr E)
    have first : 0 ≤ c^2*(a i^2-a (i-1)*a (i+1)) := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr A)
    have last : 0 ≤ a (i-1)^2-a (i-2)*a i := sub_nonneg.mpr B
    by_cases live : 0 < a i
    · have one := mul_pos (sq_pos_of_pos pos) (sub_pos.mpr (H.strict i live))
      linarith [same]
    · have no : a i=0 := le_antisymm (not_lt.mp live) (H.nonnegative _)
      have old : 0 < a (i-1) := by simpa [no] using hp
      have one := H.strict (i-1) old
      rw [show i-1+1=i by omega,show i-1-1=i-2 by omega] at one
      linarith [same]

noncomputable def seqCoeff (p : ℂ[X]) (i : ℤ) : ℝ :=
  if 0 ≤ i then (p.coeff i.toNat).re else 0

lemma constant_band (c : ℂ) (pos : 0 < c.re) : PositiveBand (seqCoeff (C c)) 0 := by
  have entries (i : ℤ) : seqCoeff (C c) i=if i=0 then c.re else 0 := by
    by_cases h : i=0
    · subst i
      simp [seqCoeff]
    · by_cases fit : 0 ≤ i
      · simp [seqCoeff,h,fit,coeff_C,show i.toNat≠0 by omega]
      · simp [seqCoeff,h,fit]
  refine ⟨fun i=>by rw [entries]; split_ifs <;> positivity,?_,?_⟩
  · intro i
    rw [entries]
    split_ifs with z
    · subst i
      exact ⟨fun _=>by simp,fun _=>pos⟩
    · constructor
      · intro h
        exact (lt_irrefl _ h).elim
      · intro inside
        exact (z (by omega)).elim
  · intro i hi
    have e : i=0 := by rw [entries] at hi; split_ifs at hi <;> linarith
    subst i
    simp [entries]
    positivity

lemma linear_coeff (p : ℂ[X]) (c : ℝ) (i : ℤ) :
    seqCoeff ((X+C (c:ℂ))*p) i=c*seqCoeff p i+seqCoeff p (i-1) := by
  classical
  rcases lt_trichotomy i 0 with low | z | high
  · rw [seqCoeff,seqCoeff,seqCoeff,if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero,add_zero]
  · subst i
    simp [seqCoeff,add_mul,coeff_add,coeff_X_mul_zero,coeff_C_mul,Complex.mul_re]
  · have cast : i.toNat = (i-1).toNat+1 := by omega
    rw [seqCoeff,seqCoeff,seqCoeff,if_pos (by omega),if_pos (by omega),if_pos (by omega),add_mul,
      coeff_add,cast,coeff_X_mul,coeff_C_mul]
    change ((p.coeff (i-1).toNat)+(c:ℂ)*p.coeff ((i-1).toNat+1)).re =
      c*(p.coeff ((i-1).toNat+1)).re+(p.coeff (i-1).toNat).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring

lemma root_product_band (roots : Multiset ℂ) (lead : ℂ) (positive : 0 < lead.re)
    (rootSign : ∀ z∈roots, z.im=0 ∧ z.re < 0) :
    PositiveBand (seqCoeff (C lead * (roots.map (fun z : ℂ=>X-C z)).prod)) roots.card := by
  induction roots using Multiset.induction_on with
  | empty => simpa using constant_band lead positive
  | cons a s ih =>
    have sign := rootSign a (Multiset.mem_cons_self _ _)
    have rest := ih (fun z hz=>rootSign z (Multiset.mem_cons_of_mem hz))
    have rewrite : (X-C a : ℂ[X])=X+C ((-a.re:ℝ):ℂ) := by
      rw [sub_eq_add_neg,←map_neg]
      congr 2
      apply Complex.ext <;> simp [sign.1]
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,rewrite]
    rw [mul_left_comm]
    simp only [show seqCoeff ((X+C ↑(-a.re))*(C lead*(s.map fun z=>X-C z).prod)) =
      (fun i=>(-a.re)*seqCoeff (C lead*(s.map fun z=>X-C z).prod) i+
        seqCoeff (C lead*(s.map fun z=>X-C z).prod) (i-1)) from funext (linear_coeff _ _)]
    exact grow_band rest (by linarith [sign.2])

end Ratios

section CountBridge

open Polynomial
open PEqualNP.Outside.L_lib_2691_aux.Poly

noncomputable def countBand (n : ℕ) (i : ℤ) : ℝ :=
  if 0 ≤ i then exactEntries n i.toNat else 0

lemma count_band_positive (n : ℕ) (positive : 0 < n) :
    PositiveBand (countBand n) (2*n-2) := by
  classical
  let P := autocorrelation n
  have split : P.Splits := IsAlgClosed.splits P
  have nonzero : P ≠ 0 := autocorrelation_nonzero n positive
  have degree : P.natDegree=2*n-2 := autocorrelation_degree n positive
  have leading : 0 < P.leadingCoeff.re := by
    rw [Polynomial.leadingCoeff,degree]
    change 0 < ((autocorrelation n).coeff (2*n-2)).re
    rw [autocorrelation_entries n positive]
    exact_mod_cast exact_entries_leading n positive
  have neg (z : ℂ) (hz : z∈P.roots) : z.im=0 ∧ z.re<0 :=
    autocorrelation_negative n positive z ((Polynomial.mem_roots nonzero).mp hz)
  have band := root_product_band P.roots P.leadingCoeff leading neg
  rw [←split.eq_prod_roots,←split.natDegree_eq_card_roots,degree] at band
  have eq : seqCoeff P=countBand n := by
    funext i
    unfold seqCoeff countBand
    split_ifs
    · change ((autocorrelation n).coeff i.toNat).re=_
      rw [autocorrelation_entries n positive]
      norm_cast
    · rfl
  exact eq ▸ band

lemma centered_mod_inj {t a b : ℤ} (positive : 0 < t)
    (a₀ : -t < a) (a₁ : a < t) (b₀ : -t < b) (b₁ : b < t)
    (same : a%(2*t)=b%(2*t)) : a=b := by
  have centered (x : ℤ) (lo : -t < x) (hi : x < t) :
      x%(2*t)=if 0 ≤ x then x else x+2*t := by
    split_ifs with h
    · exact Int.emod_eq_of_lt h (by omega)
    · calc
        _ = (x+2*t)%(2*t) := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
  rw [centered a a₀ a₁, centered b b₀ b₁] at same
  split_ifs at same <;> omega

lemma scale_congr {p a b : ℤ} (same : a%p=b%p) :
    (6*a)%(6*p)=(6*b)%(6*p) := by
  apply Int.modEq_iff_dvd.mpr
  have h := Int.modEq_iff_dvd.mp (show a ≡ b [ZMOD p] from same)
  rw [←mul_sub]
  exact Int.mul_dvd_mul_left 6 h

lemma local_mass_congr {n : ℕ} {a b : ℤ} (same : a%((2*n:ℕ):ℤ)=b%((2*n:ℕ):ℤ)) :
    Stack.localMass n a=Stack.localMass n b := by
  unfold Stack.localMass
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun s=>?_
  unfold Stack.compatibleTrack
  rw [scale_congr same]

noncomputable def exactMeshOne (n : ℕ) (q : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Mesh (3*n) 1 =>
    meshProper f ∧ meshMarks f ∧ meshRise f 0=6*q)).card

lemma count_mem_filter {A : Type} {P : A→Prop} {d : DecidablePred P} {S : Finset A} {x : A} :
    x∈@Finset.filter A P d S ↔ x∈S ∧ P x := Finset.mem_filter

lemma count_mem_univ {A : Type} {F : Fintype A} (x : A) :
    x∈@Finset.univ A F := @Finset.mem_univ A F x

lemma count_filter_equiv {A : Type} {P Q : A→Prop} {D E : Fintype A}
    {d : DecidablePred P} {e : DecidablePred Q} (relation : ∀ x, P x↔Q x) :
    (@Finset.filter A P d (@Finset.univ A D)).card =
      (@Finset.filter A Q e (@Finset.univ A E)).card := by
  apply congrArg Finset.card
  apply Finset.ext
  intro x
  rw [count_mem_filter,count_mem_filter]
  simp only [count_mem_univ,true_and,relation]

lemma exactMeshOne_poly (n : ℕ) (q : ℤ) :
    exactMeshOne n q=windingExactCount (3*n) (rowBase (3*n) 1) q := by
  classical
  unfold exactMeshOne windingExactCount
  dsimp only [Mesh,rowBase]
  apply count_filter_equiv
  intro f
  dsimp only [meshProper,meshMarks,meshRise,atCell,liveSlot,compass,rowBase]
  simp only [winding_only_zero]
  simp (config := { singlePass := true }) only [winding_normalize_ite]

lemma exactMeshOne_local (n : ℕ) (positive : 0 < n) (q : ℤ)
    (lower : -(n:ℤ) < q) (upper : q < n) :
    exactMeshOne n q=9*Stack.localMass n q := by
  classical
  let name : Fin (2*n) := ⟨((n:ℤ)-q).toNat,by omega⟩
  let out : Fin (2*n) := ⟨0,by omega⟩
  let word : Fin 1→Fin (2*n) := fun _=>name
  have req (i : Fin 1) : Stack.request word out i=q := by
    unfold Stack.request
    change (n:ℤ)-(((n:ℤ)-q).toNat:ℤ)+0=q
    omega
  have rawEq : meshMass n 1 word out=exactMeshOne n q := by
    unfold meshMass exactMeshOne
    congr 1
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,winding_only_zero]
    refine and_congr_right (fun law=>and_congr_right (fun marks=>?_))
    have target : (n:ℤ)-(word (Fin.ofNat 1 0)).val+out.val=q := req (Fin.ofNat 1 0)
    rw [target]
    constructor
    · intro modular
      obtain ⟨lo,hi⟩ := mesh_winding_bound law marks (show 0<1 by decide)
      apply centered_mod_inj (t:=6*(n:ℤ)) (by positivity) lo hi (by omega) (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat,show (6:ℤ)*(2*n)=2*(6*n) by ring] using modular
    · intro exactRise
      rw [exactRise]
  rw [←rawEq,Stack.stack_factors positive]
  simp only [req,Fin.prod_univ_one]
  rfl

lemma local_exact_entry (n : ℕ) (positive : 0 < n) (q : ℤ)
    (lower : -(n:ℤ) < q) (upper : q < n) :
    (Stack.localMass n q:ℝ)=countBand n (q+(n:ℤ)-1)/9 := by
  let i := q+(n:ℤ)-1
  have iPos : 0 ≤ i := by dsimp [i]; omega
  have dist : (i.toNat:ℤ)-((n-1:ℕ):ℤ)=q := by dsimp [i]; omega
  have exactVal : exactEntries n i.toNat=exactMeshOne n q := by
    unfold exactEntries
    rw [dist,exactMeshOne_poly]
    change windingExactCount (3*n) (1+1*(3*n+1)) (q.natAbs:ℤ) =
      windingExactCount (3*n) (1+1*(3*n+1)) q
    rw [Int.natCast_natAbs]
    by_cases sign : 0 ≤ q
    · rw [abs_of_nonneg sign]
    · rw [abs_of_neg (lt_of_not_ge sign),posted_count_symmetric n positive]
  unfold countBand
  rw [if_pos iPos]
  change ((Stack.localMass n q:ℕ):ℝ)=(exactEntries n i.toNat:ℝ)/9
  rw [exactVal,exactMeshOne_local n positive q lower upper,Nat.cast_mul]
  norm_num

end CountBridge

section Pulse
open scoped BigOperators

noncomputable def pulse (n : ℕ) (a t : Fin (2*n)) : ℝ :=
  Stack.localMass n ((n:ℤ)-a.val+t.val)

lemma pulse_zero (n : ℕ) (positive : 0 < n) (a : Fin (2*n)) :
    pulse n a a=0 := by
  have zero := zero_phase positive (fun _ : Fin 1=>a) a
    (Finset.mem_image.mpr ⟨(0:Fin 1),Finset.mem_univ _,rfl⟩)
  rw [Stack.stack_factors positive] at zero
  simp only [Fin.prod_univ_one,Stack.request] at zero
  have no : Stack.localMass n ((n:ℤ)-a.val+a.val)=0 := by
    have n0 : (3:ℕ)^(1+1)≠0 := by decide
    exact (Nat.mul_eq_zero.mp zero).resolve_left n0
  unfold pulse
  rw [no,Nat.cast_zero]

lemma difference_request {n : ℕ} {a t : Fin (2*n)} :
    ((n:ℤ)-a.val+t.val)%((2*n:ℕ):ℤ) =
      (((t-a).val:ℤ)-n)%((2*n:ℕ):ℤ) := by
  let K := ((2*n:ℕ):ℤ)
  let unfoldedDistance := K-a.val+t.val
  have eq : ((t-a).val:ℤ) = unfoldedDistance % K := by
    rw [Fin.val_sub,Int.natCast_mod,Nat.cast_add,Nat.cast_sub (by have := a.isLt; omega)]
  have id : ((n:ℤ)-a.val+t.val) = unfoldedDistance-(n:ℤ) := by dsimp [unfoldedDistance,K]; push_cast; ring
  rw [id,eq]
  exact ((Int.mod_modEq unfoldedDistance K).sub (Int.ModEq.refl (n:ℤ))).symm

lemma positive_distance {n : ℕ} [NeZero (2*n)] {a t : Fin (2*n)} (notName : t≠a) :
    0 < (t-a).val := by
  by_contra! small
  have zero : t-a=0 := Fin.ext (by change (t-a).val=0; omega)
  exact notName (sub_eq_zero.mp zero)

lemma pulse_formula {n : ℕ} [NeZero (2*n)] (positive : 0 < n) {a t : Fin (2*n)} (notName : t≠a) :
    pulse n a t=countBand n (((t-a).val:ℤ)-1)/9 := by
  let q : ℤ := ((t-a).val:ℤ)-n
  have lo : -(n:ℤ) < q := by have := positive_distance notName; dsimp [q]; omega
  have hi : q < n := by have := (t-a).isLt; dsimp [q]; omega
  unfold pulse
  rw [local_mass_congr difference_request]
  have v := local_exact_entry n positive q lo hi
  convert v using 2 <;> dsimp [q] <;> ring

lemma pulse_positive {n : ℕ} [NeZero (2*n)] (positive : 0 < n) {a t : Fin (2*n)} (notName : t≠a) :
    0 < pulse n a t := by
  rw [pulse_formula positive notName]
  apply div_pos _ (by norm_num)
  apply ((count_band_positive n positive).inside _).mpr
  have p := positive_distance notName
  have q := (t-a).isLt
  omega

lemma before_adjacent_distance {n : ℕ} [NeZero (2*n)] (positive : 0 < n) {a t : Fin (2*n)}
    (first : t≠a) (second : t≠a+1) : 2≤(t-a).val ∧ (t-(a+1)).val=(t-a).val-1 := by
  have one : ((1:Fin (2*n)).val)=1 := by
    change 1%(2*n)=1
    exact Nat.mod_eq_of_lt (by omega)
  have d1 := positive_distance first
  have d2 : 2≤(t-a).val := by
    by_contra! k
    have e : t-a=(1:Fin (2*n)) := Fin.ext (by rw [one]; omega)
    apply second
    rw [←sub_add_cancel t a,e,add_comm]
  refine ⟨d2,?_⟩
  rw [show t-(a+1)=(t-a)-1 by abel,Fin.val_sub,one]
  rw [show 2*n-1+(t-a).val=2*n+((t-a).val-1) by omega,Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by have := (t-a).isLt; omega)

lemma pulse_adjacent_injective {n : ℕ} [NeZero (2*n)] (positive : 0 < n) (a : Fin (2*n)) :
    Set.InjOn (fun t=>pulse n a t/pulse n (a+1) t) {t | t≠a ∧ t≠a+1} := by
  intro t ht u hu same
  obtain ⟨tMin,tEq⟩ := before_adjacent_distance positive ht.1 ht.2
  obtain ⟨uMin,uEq⟩ := before_adjacent_distance positive hu.1 hu.2
  have tt := (t-a).isLt
  have uu := (u-a).isLt
  have content (v : Fin (2*n)) (ne₀ : v≠a) (ne₁ : v≠a+1)
      (cap : 2≤(v-a).val) (step : (v-(a+1)).val=(v-a).val-1) :
      pulse n a v/pulse n (a+1) v =
      countBand n (((v-a).val:ℤ)-1)/countBand n (((v-a).val:ℤ)-2) := by
    rw [pulse_formula positive ne₀,pulse_formula positive ne₁,step,Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
    rw [show ((v-a).val:ℤ)-1-1=((v-a).val:ℤ)-2 by omega]
    have E : 0<countBand n (((v-a).val:ℤ)-2) :=
      ((count_band_positive n positive).inside _).mpr
        (by have := (v-a).isLt; omega)
    field_simp [E.ne']
  change pulse n a t/pulse n (a+1) t = pulse n a u/pulse n (a+1) u at same
  rw [content t ht.1 ht.2 tMin tEq,content u hu.1 hu.2 uMin uEq] at same
  have equal : (t-a).val=(u-a).val := by
    rcases lt_trichotomy (t-a).val (u-a).val with lt | e | gt
    · have unequal := band_ratios (count_band_positive n positive)
          (i:=((t-a).val:ℤ)-1) (j:=((u-a).val:ℤ)-1) (by omega) (by omega) (by omega)
      rw [show ((t-a).val:ℤ)-1-1=((t-a).val:ℤ)-2 by omega,
        show ((u-a).val:ℤ)-1-1=((u-a).val:ℤ)-2 by omega] at unequal
      exact False.elim ((ne_of_lt unequal) same.symm)
    · exact e
    · have unequal := band_ratios (count_band_positive n positive)
          (i:=((u-a).val:ℤ)-1) (j:=((t-a).val:ℤ)-1) (by omega) (by omega) (by omega)
      rw [show ((t-a).val:ℤ)-1-1=((t-a).val:ℤ)-2 by omega,
        show ((u-a).val:ℤ)-1-1=((u-a).val:ℤ)-2 by omega] at unequal
      exact False.elim ((ne_of_lt unequal) same)
  simpa using congrArg (·+a) (Fin.ext equal : t-a=u-a)

end Pulse

section Balance
open scoped BigOperators

def quotas (p w : ℕ) : ℕ := p*(p-w-1)/(w-1)

def running (p q a : ℕ) : ℕ := a*q/p

def heavier (p q a : ℕ) : ℕ := running p q (a+1)-running p q a

def cyclicWeight (p w : ℕ) (a : Fin p) : ℕ := 1+heavier p (quotas p w) a.val

lemma running_mono (p q : ℕ) : Monotone (running p q) :=
  fun _ _ h=>Nat.div_le_div_right (Nat.mul_le_mul_right q h)

lemma running_period {p q a : ℕ} (positive : 0<p) :
    running p q (a+p)=running p q a+q := by
  unfold running
  rw [Nat.add_mul,Nat.add_mul_div_left _ _ positive]

lemma heavier_mod {p q a : ℕ} (positive : 0<p) :
    heavier p q (a%p)=heavier p q a := by
  have periodic (x : ℕ) : heavier p q (x+p)=heavier p q x := by
    unfold heavier
    rw [show x+p+1=x+1+p by omega,running_period positive,running_period positive]
    omega
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      by_cases small : a < p
      · rw [Nat.mod_eq_of_lt small]
      · have split : a-p+p=a := by omega
        rw [Nat.mod_eq_sub_mod (by omega),ih (a-p) (by omega),←periodic,split]

lemma heavier_sum (p q a d : ℕ) :
    (∑ i∈Finset.range d, heavier p q (a+i))=running p q (a+d)-running p q a := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ,ih]
      have first := running_mono p q (Nat.le_add_right a d)
      have overlaps := running_mono p q (show a+d≤a+d+1 by omega)
      unfold heavier
      have same : a+(d+1)=a+d+1 := by omega
      rw [same]
      omega

lemma quotas_total {p w : ℕ} (pos : 2≤w) (cap : w<p) :
    p+quotas p w=p*(p-2)/(w-1) := by
  have num : p*(p-2)=p*(p-w-1)+p*(w-1) := by
    rw [←Nat.mul_add]
    congr 1
    omega
  rw [num,Nat.add_mul_div_right _ _ (by omega)]
  unfold quotas
  omega

lemma weight_sum {p w : ℕ} (pos : 2≤w) (cap : w<p) :
    (∑ a : Fin p, cyclicWeight p w a)=p*(p-2)/(w-1) := by
  have pp : 0<p := by omega
  change (∑ a : Fin p, (1+heavier p (quotas p w) a.val))=_
  rw [Fin.sum_univ_eq_sum_range (fun i=>1+heavier p (quotas p w) i) p]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  have extra : (∑ i∈Finset.range p,heavier p (quotas p w) i)=quotas p w := by
    simpa [running,Nat.mul_div_cancel_left _ pp] using heavier_sum p (quotas p w) 0 p
  exact (congrArg (p+·) extra).trans (quotas_total pos cap)

lemma cyclic_value_inj [NeZero p] (a : Fin p) {d : ℕ} (cap : d≤p) :
    Set.InjOn (fun x=>Fin.ofNat p (a.val+x)) (Finset.range d : Set ℕ) := by
  intro i hi j hj same
  have iLt := Finset.mem_range.mp hi
  have jLt := Finset.mem_range.mp hj
  have lim := a.isLt
  have eq := congrArg Fin.val same
  change (a.val+i)%p=(a.val+j)%p at eq
  rw [mod_one_wrap (by omega : a.val+i<2*p), mod_one_wrap (by omega : a.val+j<2*p)] at eq
  split_ifs at eq <;> omega

lemma window_weight [NeZero p] {w d : ℕ} (wPos : 2≤w) (wCap : w<p) (dCap : d≤w-1) (a : Fin p) :
    (∑ i∈cycleInterval p d a, cyclicWeight p w i) ≤ p-w-1+d := by
  let q := quotas p w
  have hq : q*(w-1)≤p*(p-w-1) := Nat.div_mul_le_self _ _
  have xq := (Nat.mul_le_mul_left q dCap).trans hq
  have dq : d*q ≤ p*(p-w-1) := by simpa [Nat.mul_comm d q] using xq
  unfold cycleInterval
  rw [Finset.sum_image (fun _ ha _ hb=>cyclic_value_inj a (by omega) ha hb)]
  have f (i : ℕ) (_ : i∈Finset.range d) :
      cyclicWeight p w (Fin.ofNat p (a.val+i))=1+heavier p q (a.val+i) := by
    change 1+heavier p q ((a.val+i)%p)=1+heavier p q (a.val+i)
    rw [heavier_mod (by omega : 0<p)]
  rw [Finset.sum_congr rfl f,Finset.sum_add_distrib,heavier_sum]
  have dp : running p q (a.val+d)≤running p q a.val+(p-w-1) := by
    unfold running
    rw [Nat.add_mul,←Nat.add_mul_div_left _ _ (by omega : 0<p)]
    exact Nat.div_le_div_right (Nat.add_le_add_left dq _)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  omega

end Balance

section Intervals
open scoped BigOperators

variable {R : Type*} [DecidableEq R]

def linearSupport (L start : ℕ) : Finset ℕ := Finset.Ico start (start+L)

lemma linear_interval_cover (start : R→ℕ) (S₀ : Finset R) (L : ℕ)
    (positive : 0<L)
    (capacity : ∀ i j : ℕ, i≤j →
      (S₀.filter (fun r=>i≤start r ∧ start r≤j)).card ≤ j+L-i)
    (S : Finset R) (sub : S⊆S₀) :
    S.card≤(S.biUnion (fun r=>linearSupport L (start r))).card := by
  classical
  have rule (n : ℕ) (S : Finset R) (size : S.card=n) (subset : S⊆S₀) :
      S.card≤(S.biUnion (fun r=>linearSupport L (start r))).card := by
    induction n using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      by_cases empty : S=∅
      · simp [empty]
      let I := S.image start
      have ne : I.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image _
      let a := I.min' ne
      let b := I.max' ne
      have aIn : a∈I := Finset.min'_mem I ne
      have bIn : b∈I := Finset.max'_mem I ne
      have ab : a≤b := Finset.min'_le _ _ bIn
      have minmax {r : R} (hr : r∈S) : a≤start r ∧ start r≤b := by
        have hit : start r∈I := Finset.mem_image.mpr ⟨r,hr,rfl⟩
        exact ⟨Finset.min'_le _ _ hit,Finset.le_max' _ _ hit⟩
      let U := S.biUnion (fun r=>linearSupport L (start r))
      let hull := Finset.Ico a (b+L)
      by_cases closed : hull⊆U
      · have chosen : S⊆S₀.filter (fun r=>a≤start r ∧ start r≤b) :=
          fun r hr=>Finset.mem_filter.mpr ⟨subset hr,minmax hr⟩
        calc
          S.card ≤ _ := Finset.card_le_card chosen
          _ ≤ b+L-a := capacity a b ab
          _ = hull.card := (Nat.card_Ico _ _).symm
          _ ≤ U.card := Finset.card_le_card closed
      · have hole : ∃ z∈hull, z∉U := by
          by_contra! no
          exact closed (fun _ h=>no _ h)
        obtain ⟨z,hz,outside⟩ := hole
        obtain ⟨az,zb⟩ := Finset.mem_Ico.mp hz
        have noFit {r : R} (hr : r∈S) (leZ : start r≤z) : start r+L≤z := by
          by_contra! keep
          exact outside (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_Ico.mpr ⟨leZ,keep⟩⟩)
        let small := S.filter (fun r=>start r≤z)
        let large := S.filter (fun r=>¬start r≤z)
        have smallS : small⊆S := Finset.filter_subset _ _
        have largeS : large⊆S := Finset.filter_subset _ _
        have sSize : small.card<n := by
          rw [← size]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨smallS,?_⟩
          intro same
          obtain ⟨r,rS,rb⟩ := Finset.mem_image.mp bIn
          have rSmall : r∈small := same.symm ▸ rS
          have le := (Finset.mem_filter.mp rSmall).2
          exact (Nat.not_le_of_gt zb) (rb ▸ noFit rS le)
        have lSize : large.card<n := by
          rw [← size]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨largeS,?_⟩
          intro same
          obtain ⟨r,rS,ra⟩ := Finset.mem_image.mp aIn
          have rLarge : r∈large := same.symm ▸ rS
          have impossible := (Finset.mem_filter.mp rLarge).2
          exact impossible (ra.symm ▸ az)
        have split : small∪large=S := Finset.filter_union_filter_not_eq _ _
        have counts : small.card+large.card=S.card := by
          have separate : Disjoint small large := Finset.disjoint_left.mpr
            (fun h hl hr=>(Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hl).2)
          rw [← Finset.card_union_of_disjoint separate,split]
        let U₁ := small.biUnion (fun r=>linearSupport L (start r))
        let U₂ := large.biUnion (fun r=>linearSupport L (start r))
        have disj : Disjoint U₁ U₂ := by
          apply Finset.disjoint_left.mpr
          intro t ht₁ ht₂
          obtain ⟨r,hr,toR⟩ := Finset.mem_biUnion.mp ht₁
          obtain ⟨s,hs,toS⟩ := Finset.mem_biUnion.mp ht₂
          have leftEnd := noFit (smallS hr) (Finset.mem_filter.mp hr).2
          have rightBegin := (Finset.mem_filter.mp hs).2
          obtain ⟨_,lt⟩ := Finset.mem_Ico.mp toR
          obtain ⟨le,_⟩ := Finset.mem_Ico.mp toS
          omega
        have subU : U₁∪U₂⊆U := by
          intro t ht
          rcases Finset.mem_union.mp ht with one | two
          · obtain ⟨r,hr,v⟩ := Finset.mem_biUnion.mp one
            exact Finset.mem_biUnion.mpr ⟨r,smallS hr,v⟩
          · obtain ⟨r,hr,v⟩ := Finset.mem_biUnion.mp two
            exact Finset.mem_biUnion.mpr ⟨r,largeS hr,v⟩
        calc
          S.card = small.card+large.card := counts.symm
          _ ≤ U₁.card+U₂.card := Nat.add_le_add
            (ih _ sSize small rfl (smallS.trans subset)) (ih _ lSize large rfl (largeS.trans subset))
          _ = (U₁∪U₂).card := (Finset.card_union_of_disjoint disj).symm
          _ ≤ U.card := Finset.card_le_card subU
  exact rule S.card S rfl sub

end Intervals

section Cyclic
open scoped BigOperators

abbrev Tags (p w : ℕ) := Σ a : Fin p, Fin (cyclicWeight p w a)

lemma tag_count {p w : ℕ} (wp : 2≤w) (wc : w<p) :
    Fintype.card (Tags p w)=p*(p-2)/(w-1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact weight_sum wp wc

lemma tag_window_count {p w : ℕ} (T : Finset (Fin p)) :
    ((Finset.univ : Finset (Tags p w)).filter (fun row=>row.1∈T)).card =
      ∑ a∈T, cyclicWeight p w a := by
  classical
  have eq : ((Finset.univ : Finset (Tags p w)).filter (fun row=>row.1∈T)) =
      T.sigma (fun _ => Finset.univ) := by
    ext ⟨a,b⟩
    simp
  rw [eq,Finset.card_sigma]
  simp

lemma phase_add [NeZero p] (a : Fin p) (k : ℕ) :
    Fin.ofNat p (a.val+k)=a+Fin.ofNat p k := by
  rw [add_comm a _,Fin.ofNat_add,Nat.add_comm]

lemma phase_nat_add [NeZero p] (a b : ℕ) :
    Fin.ofNat p (a+b)=Fin.ofNat p a+Fin.ofNat p b := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod a b p

lemma window_rotate [NeZero p] (c a : Fin p) (d : ℕ) :
    (cycleInterval p d a).image (fun t=>t-c)=cycleInterval p d (a-c) := by
  classical
  unfold cycleInterval
  rw [Finset.image_image]
  apply congrArg (fun f => (Finset.range d).image f)
  funext i
  change Fin.ofNat p (a.val+i)-c=Fin.ofNat p ((a-c).val+i)
  rw [phase_add,phase_add]
  abel

lemma unwrapped_window [NeZero p] {a : Fin p} {d : ℕ} (dPos : 0<d)
    (miss : (0:Fin p)∉cycleInterval p d a) :
    a.val+d≤p := by
  by_contra! hi
  have lt := a.isLt
  have inRange : p-a.val<d := by omega
  apply miss
  apply Finset.mem_image.mpr
  refine ⟨p-a.val,Finset.mem_range.mpr inRange, Fin.ext ?_⟩
  change (a.val+(p-a.val))%p=0
  rw [show a.val+(p-a.val)=p by omega,Nat.mod_self]

lemma window_to_line [NeZero p] {a : Fin p} {d : ℕ} (fit : a.val+d≤p) :
    (cycleInterval p d a).image Fin.val = linearSupport d a.val := by
  classical
  ext i
  rw [cycleInterval,Finset.image_image]
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    have jCap := Finset.mem_range.mp hj
    change (a.val+j)%p=i at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro h
    obtain ⟨fit₁,fit₂⟩ := Finset.mem_Ico.mp h
    refine Finset.mem_image.mpr ⟨i-a.val,Finset.mem_range.mpr (by omega),?_⟩
    change (a.val+(i-a.val))%p=i
    rw [show a.val+(i-a.val)=i by omega,Nat.mod_eq_of_lt (by omega)]

lemma rotated_window_cap [NeZero p] {w : ℕ} (wPos : 2≤w) (wCap : w<p)
    (S : Finset (Tags p w)) (room : S.card≤p-1) (cut : Fin p)
    (a b : ℕ) (ab : a≤b) :
    (S.filter (fun row=>a≤(row.1-cut).val ∧ (row.1-cut).val≤b)).card≤ b+(p-w)-a := by
  classical
  let d := b+1-a
  by_cases crowded : w≤d
  · have ct := Finset.card_filter_le S (fun row=>a≤(row.1-cut).val ∧ (row.1-cut).val≤b)
    omega
  · let cyc := cycleInterval p d (cut+Fin.ofNat p a)
    have sub : (S.filter (fun row=>a≤(row.1-cut).val ∧ (row.1-cut).val≤b)) ⊆
        (Finset.univ : Finset (Tags p w)).filter (fun row=>row.1∈cyc) := by
      intro row hrow
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hrow
      let j := (row.1-cut).val-a
      have jD : j<d := by dsimp [j,d]; omega
      apply Finset.mem_image.mpr
      refine ⟨j,Finset.mem_range.mpr jD,?_⟩
      have aj : a+j=(row.1-cut).val := by dsimp [j]; omega
      rw [phase_add,add_assoc,←phase_nat_add,aj,Fin.ofNat_val_eq_self,add_comm cut,sub_add_cancel]
    have bw := (Finset.card_le_card sub).trans (le_of_eq (tag_window_count cyc))
    have window := window_weight wPos wCap (show d≤w-1 by omega) (cut+Fin.ofNat p a)
    change (∑ t∈cyc,cyclicWeight p w t)≤p-w-1+d at window
    omega

lemma cyclic_interval_cover [NeZero p] {w : ℕ} (wPos : 2≤w) (wCap : w<p)
    (S : Finset (Tags p w)) (room : S.card≤p-1) :
    S.card ≤ (S.biUnion (fun row=>cycleInterval p (p-w) row.1)).card := by
  classical
  let U := S.biUnion (fun row=>cycleInterval p (p-w) row.1)
  by_cases full : U=Finset.univ
  · rw [show (S.biUnion fun row=>cycleInterval p (p-w) row.1)=U from rfl,full]
    simp
    omega
  have missing : ∃ t : Fin p, t∉U := by
    have n : ¬Finset.univ⊆U := fun h=>full (Finset.Subset.antisymm (Finset.subset_univ _) h)
    obtain ⟨t,_,ht⟩ := Finset.not_subset.mp n
    exact ⟨t,ht⟩
  obtain ⟨cut,avoid⟩ := missing
  let T (row : Tags p w) := (row.1-cut).val
  have convert (row : Tags p w) (h : row∈S) :
      (cycleInterval p (p-w) row.1).image (fun t=>(t-cut).val)=linearSupport (p-w) (T row) := by
    have nozero : (0:Fin p)∉cycleInterval p (p-w) (row.1-cut) := by
      rw [←window_rotate]
      intro e
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp e
      have r : u=cut := sub_eq_zero.mp eq
      exact avoid (Finset.mem_biUnion.mpr ⟨row,h,r ▸ hu⟩)
    change Finset.image (Fin.val ∘ (fun t : Fin p=>t-cut)) _ = _
    rw [←Finset.image_image,window_rotate]
    exact window_to_line (unwrapped_window (by omega : 0<p-w) nozero)
  have same : U.image (fun t=>(t-cut).val) =
      S.biUnion (fun r=>linearSupport (p-w) (T r)) := by
    ext j
    constructor
    · intro h
      obtain ⟨t,tU,code⟩ := Finset.mem_image.mp h
      obtain ⟨w,wS,tW⟩ := Finset.mem_biUnion.mp tU
      exact Finset.mem_biUnion.mpr ⟨w,wS,convert w wS ▸ Finset.mem_image.mpr ⟨t,tW,code⟩⟩
    · intro h
      obtain ⟨r,rS,jW⟩ := Finset.mem_biUnion.mp h
      obtain ⟨t,tR,code⟩ := Finset.mem_image.mp ((convert r rS).symm ▸ jW)
      exact Finset.mem_image.mpr ⟨t,Finset.mem_biUnion.mpr ⟨r,rS,tR⟩,code⟩
  have equality : (U.image (fun t=>(t-cut).val)).card=U.card :=
    Finset.card_image_of_injective U (Fin.val_injective.comp (Equiv.subRight cut).injective)
  have size := linear_interval_cover T S (p-w) (by omega)
    (rotated_window_cap wPos wCap S room cut) S Finset.Subset.rfl
  rw [←same,equality] at size
  exact size

end Cyclic

section Hall

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

lemma union_of_neighbors (N : U→Finset V) (S T : Finset U) :
    (S∪T).biUnion N=S.biUnion N∪T.biUnion N := by
  ext v
  simp only [Finset.mem_biUnion,Finset.mem_union]
  constructor
  · rintro ⟨a,(ha|ha),h⟩
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨a,ha,h⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
    · exact ⟨a,Or.inl ha,h⟩
    · exact ⟨a,Or.inr ha,h⟩

lemma union_trimmed (N : U→Finset V) (T : Finset U) (B : Finset V) :
    (T.biUnion (fun t=>N t\B))=T.biUnion N\B := by
  ext v
  simp only [Finset.mem_biUnion,Finset.mem_sdiff]
  tauto

lemma hall_representatives (N : U→Finset V) (S : Finset U)
    (enough : ∀ T⊆S, (T : Finset U).card≤(T.biUnion N).card) :
    ∃ select : S→V, Function.Injective select ∧ ∀ x : S, select x ∈ N x.val := by
  classical
  have run (k : ℕ) (S : Finset U) (N : U→Finset V) (size : S.card=k)
      (enough : ∀ T⊆S, (T : Finset U).card≤(T.biUnion N).card) :
      ∃ select : S→V, Function.Injective select ∧ ∀ x : S, select x∈N x.val := by
    induction k using Nat.strong_induction_on generalizing S N with
    | ind k ih =>
      by_cases empty : S=∅
      · subst S
        let void (a : (∅ : Finset U)) : False := Finset.notMem_empty _ a.property
        exact ⟨fun a=>(void a).elim,fun a _ _=>(void a).elim,fun a=>(void a).elim⟩
      by_cases tight : ∃ T : Finset U, T⊆S ∧ T.Nonempty ∧ T≠S ∧ T.card=(T.biUnion N).card
      · obtain ⟨T,sub,nonempty,proper,exactCount⟩ := tight
        let B := T.biUnion N
        let R := S\T
        have leftSize : T.card<k := size ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,proper⟩)
        have rightSize : R.card<k := by
          have p : 0<T.card := Finset.card_pos.mpr nonempty
          rw [Finset.card_sdiff_of_subset sub,size]
          omega
        obtain ⟨l,lInj,lOk⟩ := ih _ leftSize T N rfl (fun _ h=>enough _ (h.trans sub))
        have rightEnough (A : Finset U) (inR : A⊆R) :
            A.card ≤ (A.biUnion (fun x=>N x\B)).card := by
          have aS := inR.trans Finset.sdiff_subset
          have aT : Disjoint T A := Finset.disjoint_left.mpr (fun x hx ha=>(Finset.mem_sdiff.mp (inR ha)).2 hx)
          have total := enough (T∪A) (Finset.union_subset sub aS)
          rw [Finset.card_union_of_disjoint aT,union_of_neighbors] at total
          change T.card+A.card≤(B∪A.biUnion N).card at total
          rw [union_trimmed]
          have repartition : B∪A.biUnion N = B∪(A.biUnion N\B) := by
            ext v
            simp only [Finset.mem_union,Finset.mem_sdiff]
            tauto
          rw [repartition,Finset.card_union_of_disjoint (by
            apply Finset.disjoint_left.mpr
            exact fun _ x y=>(Finset.mem_sdiff.mp y).2 x)] at total
          change T.card=B.card at exactCount
          omega
        obtain ⟨r,rInj,rOk⟩ := ih _ rightSize R (fun x=>N x\B) rfl rightEnough
        let f (a : S) : V :=
          if h : a.val∈T then l ⟨a.val,h⟩ else r ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,h⟩⟩
        have goodLeft (a : S) (h : a.val∈T) : l ⟨a.val,h⟩∈B :=
          Finset.mem_biUnion.mpr ⟨a.val,h,lOk _⟩
        refine ⟨f,?_,?_⟩
        · intro a b eq
          unfold f at eq
          split_ifs at eq with ah bh bh
          · exact Subtype.ext (congrArg (Subtype.val : T→U) (lInj eq))
          · have bad := (Finset.mem_sdiff.mp (rOk ⟨b.val,Finset.mem_sdiff.mpr ⟨b.property,bh⟩⟩)).2
            exact (bad (eq ▸ goodLeft a ah)).elim
          · have bad := (Finset.mem_sdiff.mp (rOk ⟨a.val,Finset.mem_sdiff.mpr ⟨a.property,ah⟩⟩)).2
            exact (bad (eq.symm ▸ goodLeft b bh)).elim
          · exact Subtype.ext (congrArg (Subtype.val : R→U) (rInj eq))
        · intro a
          unfold f
          split_ifs with h
          · exact lOk _
          · exact (Finset.mem_sdiff.mp (rOk _)).1
      · obtain ⟨a,aS⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have one := enough {a} (Finset.singleton_subset_iff.mpr aS)
        simp only [Finset.card_singleton,Finset.singleton_biUnion] at one
        obtain ⟨b,bN⟩ := Finset.card_pos.mp one
        let R := S.erase a
        have rS : R⊆S := Finset.erase_subset _ _
        have strict : R.card<k := by rw [Finset.card_erase_of_mem aS,size]; have := Finset.card_pos.mpr ⟨a,aS⟩; omega
        have reduced (T : Finset U) (inR : T⊆R) : T.card≤(T.biUnion (fun x=> (N x).erase b)).card := by
          by_cases tempty : T=∅
          · simp [tempty]
          have notTotal : T≠S := fun e=>Finset.notMem_erase a S (inR (e.symm ▸ aS))
          have proper := inR.trans rS
          have strictN : T.card<(T.biUnion N).card := lt_of_le_of_ne (enough T proper)
            (fun eq=>tight ⟨T,proper,Finset.nonempty_iff_ne_empty.mpr tempty,notTotal,eq⟩)
          have e : (T.biUnion (fun x=>(N x).erase b))=(T.biUnion N).erase b := by
            ext v
            simp only [Finset.mem_biUnion,Finset.mem_erase]
            tauto
          rw [e]
          by_cases yes : b∈T.biUnion N
          · rw [Finset.card_erase_of_mem yes]
            omega
          · rw [Finset.erase_eq_of_notMem yes]
            omega
        obtain ⟨r,rInj,rOk⟩ := ih _ strict R (fun x=>(N x).erase b) rfl reduced
        let f (x : S) := if h : x.val=a then b else r ⟨x.val,Finset.mem_erase.mpr ⟨h,x.property⟩⟩
        refine ⟨f,?_,?_⟩
        · intro x y eq
          unfold f at eq
          split_ifs at eq with hx hy hy
          · exact Subtype.ext (hx.trans hy.symm)
          · exact ((Finset.mem_erase.mp (rOk ⟨y.val,Finset.mem_erase.mpr ⟨hy,y.property⟩⟩)).1 eq.symm).elim
          · exact ((Finset.mem_erase.mp (rOk ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩)).1 eq).elim
          · exact Subtype.ext (congrArg (Subtype.val : R→U) (rInj eq))
        · intro x
          unfold f
          split_ifs with yes
          · exact yes.symm ▸ bN
          · exact (Finset.mem_erase.mp (rOk _)).2
  exact run S.card S N rfl enough

end Hall

section Tagged
open scoped BigOperators

variable [NeZero p] {w : ℕ}

def rowSupport (u : Tags p w) : Finset (Fin p) := cycleInterval p (p-w) u.1

lemma tagged_columns (wPos : 2 ≤ w) (wCap : w < p)
    (S : Finset (Tags p w)) (room : S.card ≤ p-1) :
    ∃ col : Option S→Fin p, Function.Injective col ∧
      ∀ t : S, col (some t)∈rowSupport t.val := by
  classical
  let optionSupport : Option S→Finset (Fin p)
    | none => Finset.univ
    | some t => rowSupport t.val
  have hall (T : Finset (Option S)) (_ : T⊆Finset.univ) : T.card≤(T.biUnion optionSupport).card := by
    by_cases distinguished : none∈T
    · have full : T.biUnion optionSupport=Finset.univ := by
        apply Finset.Subset.antisymm (Finset.subset_univ _)
        intro j _
        exact Finset.mem_biUnion.mpr ⟨none,distinguished,Finset.mem_univ _⟩
      have ct := Finset.card_le_univ T
      rw [Fintype.card_option,Fintype.card_coe] at ct
      rw [full,Finset.card_univ,Fintype.card_fin]
      omega
    · let X := S.filter (fun u=>∃ h : u∈S, some (⟨u,h⟩ : S)∈T)
      have tags : X.card=T.card := by
        apply Finset.card_bij (fun u hu=>some (⟨u,(Finset.mem_filter.mp hu).1⟩:S))
        · intro u hu
          obtain ⟨h,mem⟩ := (Finset.mem_filter.mp hu).2
          exact mem
        · intro a _ b _ e
          exact congrArg (Subtype.val : S→Tags p w) (Option.some.inj e)
        · intro t ht
          cases t with
          | none => exact (distinguished ht).elim
          | some a => exact ⟨a.val,Finset.mem_filter.mpr ⟨a.property,⟨a.property,ht⟩⟩,rfl⟩
      have same : X.biUnion rowSupport=T.biUnion optionSupport := by
        ext j
        constructor
        · intro x
          obtain ⟨u,hu,jr⟩ := Finset.mem_biUnion.mp x
          obtain ⟨p,hT⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_biUnion.mpr ⟨some ⟨u,p⟩,hT,jr⟩
        · intro h
          obtain ⟨a,ha,hj⟩ := Finset.mem_biUnion.mp h
          cases a with
          | none => exact (distinguished ha).elim
          | some r =>
            have inX : r.val∈X := Finset.mem_filter.mpr ⟨r.property,r.property,ha⟩
            exact Finset.mem_biUnion.mpr ⟨r.val,inX,hj⟩
      have enough := cyclic_interval_cover wPos wCap X ((Finset.card_filter_le _ _).trans room)
      change X.card ≤ (X.biUnion rowSupport).card at enough
      rw [tags,same] at enough
      exact enough
  obtain ⟨f,inj,props⟩ := hall_representatives optionSupport Finset.univ hall
  let col (x : Option S) := f ⟨x,Finset.mem_univ _⟩
  refine ⟨col,?_,?_⟩
  · intro x y e
    exact congrArg (Subtype.val : ↥(Finset.univ : Finset (Option S))→Option S) (inj e)
  · intro t
    exact props ⟨some t,Finset.mem_univ _⟩

end Tagged

section Words
open scoped BigOperators

variable [NeZero p] {w : ℕ}

def namesStart (u : Tags p w) : Fin p := u.1+Fin.ofNat p (p-w)

lemma distance_sample (start : Fin p) (j : ℕ) (small : j < p) :
    ((start+Fin.ofNat p j)-start).val=j := by
  rw [add_comm start,add_sub_cancel_right]
  exact Nat.mod_eq_of_lt small

lemma as_distance (start x : Fin p) : start+Fin.ofNat p (x-start).val=x := by
  rw [Fin.ofNat_val_eq_self,add_comm,sub_add_cancel]

lemma row_support_complement (wPos : 2≤w) (wCap : w<p) (u : Tags p w) (t : Fin p) :
    t∈rowSupport u ↔ t∉cycleInterval p w (namesStart u) := by
  let z := (t-u.1).val
  have zCap : z<p := (t-u.1).isLt
  have left : t∈rowSupport u ↔ z<p-w := by
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have jCap := Finset.mem_range.mp hj
      change ((Fin.ofNat p (u.1.val+j))-u.1).val<p-w
      rw [phase_add,distance_sample u.1 j (by omega)]
      exact jCap
    · intro h
      apply Finset.mem_image.mpr
      exact ⟨z,Finset.mem_range.mpr h,(phase_add _ _).trans (as_distance u.1 t)⟩
  have right : t∈cycleInterval p w (namesStart u) ↔ p-w≤z := by
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have jCap := Finset.mem_range.mp hj
      change p-w ≤ ((Fin.ofNat p ((namesStart u).val+j))-u.1).val
      rw [phase_add,namesStart,add_assoc,←phase_nat_add,distance_sample _ _ (by omega)]
      omega
    · intro h
      apply Finset.mem_image.mpr
      refine ⟨z-(p-w),Finset.mem_range.mpr (by omega),?_⟩
      rw [phase_add,namesStart,add_assoc,←phase_nat_add,show p-w+(z-(p-w))=z by omega]
      exact as_distance u.1 t
  rw [left,right]
  omega

lemma prime_name_mem (wPos : 2≤w) (a : Fin p) :
    a∈cycleInterval p w a ∧ a+1∈cycleInterval p w a := by
  constructor
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega), by simp [Fin.ofNat_val_eq_self]⟩
  · apply Finset.mem_image.mpr
    refine ⟨1,Finset.mem_range.mpr (by omega), (phase_add _ _).trans ?_⟩
    rfl

def wordAt (a : Fin p) (w bump j : ℕ) : Fin p :=
  if j<w then a+Fin.ofNat p j else if j<w+bump then a else a+1

def programmedWord (a : Fin p) (w bump m : ℕ) (j : Fin m) : Fin p := wordAt a w bump j.val

lemma programmed_range (a : Fin p) {w bump m : ℕ} (wPos : 2≤w) (mRoom : w≤m) :
    (Finset.univ.image (programmedWord a w bump m))=cycleInterval p w a := by
  classical
  have named := prime_name_mem wPos a
  ext t
  constructor
  · intro mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    unfold programmedWord wordAt
    split_ifs with hi extra
    · exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr hi,(phase_add _ _).symm.symm⟩
    · exact named.1
    · exact named.2
  · intro mem
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    have ih := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,?_⟩
    simpa [programmedWord,wordAt,ih] using (phase_add a i).symm

def namesProduct (F : Fin p→Fin p→ℝ) (a : Fin p) (w : ℕ) (t : Fin p) : ℝ :=
  ∏ j∈Finset.range w,F (a+Fin.ofNat p j) t

lemma programmed_product (F : Fin p→Fin p→ℝ) (a t : Fin p) (w bump m extra : ℕ)
    (size : m=w+bump+extra) :
    (∏ j : Fin m,F (programmedWord a w bump m j) t) =
      namesProduct F a w t * F a t^bump * F (a+1) t^extra := by
  change (∏ j : Fin m,F (wordAt a w bump j.val) t)=_
  rw [Fin.prod_univ_eq_prod_range (fun i=>F (wordAt a w bump i) t),size]
  rw [Finset.prod_range_add,Finset.prod_range_add]
  have first :
      (∏ j∈Finset.range w, F (wordAt a w bump j) t)=namesProduct F a w t := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [wordAt,Finset.mem_range.mp hj]
  have second : (∏ j∈Finset.range bump,F (wordAt a w bump (w+j)) t)=F a t^bump := by
    calc
      _ = ∏ _∈Finset.range bump,F a t := by
        apply Finset.prod_congr rfl
        intro j hj
        have under := Finset.mem_range.mp hj
        simp [wordAt,show ¬w+j<w by omega,show w+j<w+bump by omega]
      _ = _ := by simp
  have last : (∏ j∈Finset.range extra,F (wordAt a w bump (w+bump+j)) t)=F (a+1) t^extra := by
    calc
      _ = ∏ _∈Finset.range extra,F (a+1) t := by
        apply Finset.prod_congr rfl
        intro j _
        simp [wordAt,show ¬w+bump+j<w by omega,show ¬w+bump+j<w+bump by omega]
      _ = _ := by simp
  rw [first,second,last]

end Words

section Rates
open scoped BigOperators

variable {C : Type*} [DecidableEq C]

lemma avoid_products (S : Finset C) (D : ℕ) (room : S.card≤D) (l : ℕ)
    (a : C→Fin l→ℝ) (b : C→ℝ)
    (positive : ∀ c∈S, ∀ i, 0<a c i) (nontrivial : ∀ c∈S, ∃ i, a c i≠1) :
    ∃ q : Fin l → Fin (D+1), ∀ c∈S, (∏ i, a c i^(q i).val) ≠ b c := by
  classical
  have step (l : ℕ) (a : C→Fin l→ℝ) (S : Finset C) (room : S.card≤D)
      (positive : ∀ c∈S, ∀ i, 0<a c i) (nontrivial : ∀ c∈S, ∃ i, a c i≠1) :
      ∃ q : Fin l→Fin (D+1), ∀ c∈S, (∏ i, a c i^(q i).val)≠b c := by
    induction l generalizing S with
    | zero =>
      refine ⟨fun i=>Fin.elim0 i,?_⟩
      intro c hc
      obtain ⟨i,_⟩ := nontrivial c hc
      exact Fin.elim0 i
    | succ l ih =>
      let prev := S.filter (fun c=>a c (Fin.last l)=1)
      let last := S.filter (fun c=>a c (Fin.last l)≠1)
      have smaller (c : C) (hc : c∈prev) : ∃ i : Fin l, a c i.castSucc≠1 := by
        obtain ⟨i,diff⟩ := nontrivial c (Finset.mem_filter.mp hc).1
        refine Fin.lastCases ?_ (fun j h=>⟨j,h⟩) i diff
        intro diff'
        exact (diff' ((Finset.mem_filter.mp hc).2)).elim
      obtain ⟨initial,avoidPast⟩ := ih (fun c i=>a c i.castSucc) prev
        ((Finset.card_filter_le _ _).trans room)
        (fun c hc i=>positive c (Finset.mem_filter.mp hc).1 i.castSucc) smaller
      let v (c : C) := ∏ i : Fin l, a c i.castSucc^(initial i).val
      let bad (c : C) : Finset (Fin (D+1)) :=
        Finset.univ.filter (fun q=>v c*a c (Fin.last l)^q.val=b c)
      have badSmall (c : C) (hc : c∈last) : (bad c).card≤1 := by
        obtain ⟨cs,diff⟩ := Finset.mem_filter.mp hc
        have vp : 0<v c := Finset.prod_pos (fun _ _=>pow_pos (positive c cs _) _)
        apply Finset.card_le_one.mpr
        intro q hq r hr
        have eq := ((Finset.mem_filter.mp hq).2).trans ((Finset.mem_filter.mp hr).2).symm
        have realEq := mul_left_cancel₀ vp.ne' eq
        exact Fin.ext (pow_right_injective₀ (positive c cs _) diff realEq)
      let excluded := last.biUnion bad
      have someGood : ∃ q : Fin (D+1), q∉excluded := by
        have size : excluded.card≤D := calc
          _ ≤ ∑ c∈last, (bad c).card := Finset.card_biUnion_le
          _ ≤ ∑ _∈last, 1 := Finset.sum_le_sum badSmall
          _ = last.card := by simp
          _ ≤ D := (Finset.card_filter_le _ _).trans room
        by_contra! impossible
        have greater := Finset.card_le_card (show Finset.univ⊆excluded from fun q _=>impossible q)
        simp at greater
        omega
      obtain ⟨q,notBanned⟩ := someGood
      refine ⟨Fin.snoc initial q,?_⟩
      intro c h e
      rw [Fin.prod_univ_castSucc] at e
      simp only [Fin.snoc_castSucc,Fin.snoc_last] at e
      change v c*a c (Fin.last l)^q.val=b c at e
      by_cases eq : a c (Fin.last l)=1
      · exact avoidPast c (Finset.mem_filter.mpr ⟨h,eq⟩) (by simpa [eq] using e)
      · exact notBanned (Finset.mem_biUnion.mpr ⟨c,Finset.mem_filter.mpr ⟨h,eq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩)
  exact step l a S room positive nontrivial

lemma distinct_rate_sum {I : Type*} [DecidableEq I] (S : Finset I) (nonempty : S.Nonempty)
    (r c : I→ℝ) (positive : ∀ i∈S, 0<r i) (separated : Set.InjOn r (S : Set I))
    (coeff : ∀ i∈S, c i≠0) :
    ∃ N : ℕ, ∀ n≥N, (∑ i∈S,c i*(r i)^n)≠0 := by
  classical
  obtain ⟨maximal,hmax,top⟩ := Finset.exists_max_image S r nonempty
  let rest := S.erase maximal
  let d := |c maximal|
  have hp : 0<r maximal := positive maximal hmax
  have dp : 0<d := abs_pos.mpr (coeff maximal hmax)
  let B := ∑ i∈rest, |c i|
  have B0 : 0≤B := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let epsilon := d / (B+1)
  have ep0 : 0<epsilon := div_pos dp (by linarith)
  have ratio (i : I) (hi : i∈rest) : 0≤r i/r maximal ∧ r i/r maximal<1 := by
    obtain ⟨ne,hit⟩ := Finset.mem_erase.mp hi
    have lower := positive i hit
    have lt : r i<r maximal :=
      lt_of_le_of_ne (top i hit) (fun eq=>ne (separated hit hmax eq))
    exact ⟨div_nonneg lower.le hp.le,(div_lt_one hp).mpr lt⟩
  have find (i : I) (hi : i∈rest) :
      ∃ N : ℕ, (r i/r maximal)^N<epsilon := exists_pow_lt_of_lt_one ep0 (ratio i hi).2
  let cutoff (i : I) := if h : i∈rest then (find i h).choose else 0
  let N := rest.sup cutoff
  refine ⟨N,?_⟩
  intro n large zero
  have decay (i : I) (hi : i∈rest) : (r i/r maximal)^n≤epsilon := by
    have enough : cutoff i≤n := (Finset.le_sup (f:=cutoff) hi).trans large
    calc
      _ ≤ (r i/r maximal)^(cutoff i) :=
        (pow_right_strictAnti₀ (div_pos (positive i (Finset.mem_erase.mp hi).2) hp) (ratio i hi).2).antitone enough
      _ ≤ _ := by
        dsimp [cutoff]
        rw [dif_pos hi]
        exact (find i hi).choose_spec.le
  let error : ℝ := ∑ i∈rest,c i*(r i/r maximal)^n
  have maxNeg : error = -c maximal := by
    have e : c maximal + error = (∑ i∈S,c i*(r i)^n)/(r maximal)^n := by
      rw [← Finset.sum_erase_add S (fun i=>c i*(r i)^n) hmax,add_div]
      have first : (c maximal*(r maximal)^n)/(r maximal)^n=c maximal :=
        mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')
      rw [first,div_eq_mul_inv,Finset.sum_mul]
      change c maximal + error = (∑ j∈rest,(c j*r j^n)*((r maximal)^n)⁻¹)+c maximal
      rw [add_comm (c maximal)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [div_pow]
      ring
    rw [zero,zero_div] at e
    linarith
  have errBound : |error|≤epsilon*B := by
    calc
      _ ≤ ∑ i∈rest, |c i*(r i/r maximal)^n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i∈rest, epsilon*|c i| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (pow_nonneg (ratio i hi).1 _),mul_comm]
        exact mul_le_mul_of_nonneg_right (decay i hi) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have lt : epsilon*B<d := by
    have line : epsilon*(B+1)=d := div_mul_cancel₀ d (by linarith)
    nlinarith
  rw [maxNeg,abs_neg] at errBound
  exact (not_lt_of_ge errBound) lt

end Rates

section RateFamily
open scoped BigOperators

variable {U J : Type*} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]

def eligible (supp : U→Finset J) (f : U→Option J) : Prop :=
  ∀ u j, f u=some j → j∈supp u

def sameDomain (f g : U→Option J) : Prop := ∀ u, f u=none ↔ g u=none

def chooseEntry (X : U→J→ℝ) (f : U→Option J) (u : U) : ℝ :=
  (f u).elim 1 (X u)

def assignRate (A B : U→J→ℝ) (D : ℕ) (q : U→Fin (D+1)) (f : U→Option J) : ℝ :=
  ∏ u : U, chooseEntry A f u ^ (q u).val * chooseEntry B f u ^ (D-(q u).val)

lemma array_rate_params (supp : U→Finset J) (A B : U→J→ℝ)
    (aPos : ∀ u j, j∈supp u→0<A u j) (bPos : ∀ u j, j∈supp u→0<B u j)
    (ratios : ∀ u, Set.InjOn (fun j=>A u j/B u j) (supp u : Set J)) :
    ∃ (D : ℕ) (q : U→Fin (D+1)), 0 < D ∧
      ∀ (f g : U→Option J), eligible supp f→eligible supp g→sameDomain f g→f≠g→
        assignRate A B D q f ≠ assignRate A B D q g := by
  classical
  let C := (Finset.univ : Finset ((U→Option J)×(U→Option J))).filter
    (fun c=>eligible supp c.1 ∧ eligible supp c.2 ∧ sameDomain c.1 c.2 ∧ c.1≠c.2)
  let D := C.card+1
  let e := Fintype.equivFin U
  let R (f : U→Option J) (u : U) := chooseEntry A f u/chooseEntry B f u
  let T (f : U→Option J) := ∏ u, chooseEntry B f u
  have choosePos (X : U→J→ℝ) (xh : ∀ u j, j∈supp u→0<X u j) {f : U→Option J}
      (on : eligible supp f) (u : U) : 0<chooseEntry X f u := by
    unfold chooseEntry
    cases t : f u with
    | none => norm_num
    | some j => exact xh u j (on u j t)
  have bPositive {f : U→Option J} (on : eligible supp f) : 0<T f :=
    Finset.prod_pos (fun i _=>choosePos B bPos on i)
  have rPositive {f : U→Option J} (on : eligible supp f) (i : U) : 0<R f i :=
    div_pos (choosePos A aPos on i) (choosePos B bPos on i)
  have numerator {f g : U→Option J} (fOk : eligible supp f) (gOk : eligible supp g)
      (domain : sameDomain f g) (diff : f≠g) :
      ∃ i : Fin (Fintype.card U), R f (e.symm i)/R g (e.symm i)≠1 := by
    by_contra! no
    apply diff
    funext u
    have eq := no (e u)
    rw [e.symm_apply_apply] at eq
    have RMatch : R f u=R g u := (div_eq_one_iff_eq (rPositive gOk u).ne').mp eq
    cases hf : f u with
    | none => exact ((domain u).mp hf).symm
    | some i =>
      cases hg : g u with
      | none => simpa [hf] using (domain u).mpr hg
      | some j =>
        have rr : A u i/B u i=A u j/B u j := by simpa [R,chooseEntry,hf,hg] using RMatch
        exact congrArg Option.some (ratios u (fOk u i hf) (gOk u j hg) rr)
  obtain ⟨allocated,avoid⟩ := avoid_products C D (by dsimp [D]; omega) (Fintype.card U)
    (fun c i=>R c.1 (e.symm i)/R c.2 (e.symm i)) (fun c=>(T c.2/T c.1)^D)
    (fun c hc i=>by
      obtain ⟨_,fOk,gOk,_,_⟩ := Finset.mem_filter.mp hc
      exact div_pos (rPositive fOk _) (rPositive gOk _))
    (fun c hc=>by
      obtain ⟨_,fOk,gOk,domain,diff⟩ := Finset.mem_filter.mp hc
      exact numerator fOk gOk domain diff)
  let q : U→Fin (D+1) := allocated ∘ e
  refine ⟨D,q,by dsimp [D]; omega,?_⟩
  have factor {f : U→Option J} (fOk : eligible supp f) :
      assignRate A B D q f=(T f)^D*(∏ u,(R f u)^(q u).val) := by
    unfold assignRate T
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    have bz := (choosePos B bPos fOk u).ne'
    unfold R
    rw [div_pow]
    apply mul_right_cancel₀ (pow_ne_zero _ bz)
    rw [mul_assoc,←pow_add,show D-(q u).val+(q u).val=D by have := (q u).isLt; omega]
    field_simp
  intro f g fOk gOk domain diff equals
  have hc : (f,g)∈C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fOk,gOk,domain,diff⟩
  apply avoid (f,g) hc
  have eq : (∏ i : Fin (Fintype.card U), (R f (e.symm i)/R g (e.symm i))^(allocated i).val) =
      ∏ u : U, (R f u/R g u)^(q u).val := by
    symm
    apply Fintype.prod_equiv e
    intro u
    simp [q]
  change (∏ i : Fin (Fintype.card U), (R f (e.symm i)/R g (e.symm i))^(allocated i).val) = (T g/T f)^D
  rw [eq]
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib]
  have lhsNonzero : (∏ u,(R g u)^(q u).val)≠0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun u _=>pow_ne_zero _ (rPositive gOk u).ne')
  rw [div_eq_div_iff lhsNonzero (pow_ne_zero _ (bPositive fOk).ne')]
  rw [factor fOk,factor gOk] at equals
  simpa [mul_comm] using equals

end RateFamily

section Minor
open scoped BigOperators

variable {U J : Type*} [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]

def rowRate (A B : U→J→ℝ) (D : ℕ) (q : U→Fin (D+1)) (u : U) (j : J) : ℝ :=
  A u j^(q u).val * B u j^(D-(q u).val)

def rowCoeff (B C : U→J→ℝ) (r : ℕ) (u : U) (j : J) : ℝ := C u j * B u j^r

def poweredRow (A B C : U→J→ℝ) (D : ℕ) (q : U→Fin (D+1))
    (k r : ℕ) (u : U) (j : J) : ℝ :=
  rowCoeff B C r u j * rowRate A B D q u j^k

def augmented (K : U→J→ℝ) (S : Finset U) (col : Option S→J) : Matrix (Option S) (Option S) ℝ :=
  fun u v=>u.elim 1 (fun i=>K i.val (col v))

noncomputable def permAssignment (S : Finset U) (col : Option S→J)
    (sig : Equiv.Perm (Option S)) (u : U) : Option J :=
  if h : u∈S then some (col (sig (some ⟨u,h⟩))) else none

lemma permAssignment_injective (S : Finset U) (col : Option S→J) (inj : Function.Injective col) :
    Function.Injective (permAssignment S col) := by
  intro s t same
  have on : ∀ z : S, s (some z)=t (some z) := by
    intro z
    apply inj
    have image := congrFun same z.val
    simp only [permAssignment,dif_pos z.property,Option.some.injEq] at image
    exact image
  have origin : s none=t none := by
    obtain ⟨o,origin⟩ := s.surjective (t none)
    cases o with
    | none => exact origin
    | some j =>
      rw [on j] at origin
      exact (Option.some_ne_none _ (t.injective origin)).elim
  apply Equiv.ext
  intro x
  cases x with
  | none => exact origin
  | some z => exact on z

lemma perm_rate (A B : U→J→ℝ) (D : ℕ) (q : U→Fin (D+1))
    (S : Finset U) (col : Option S→J) (sig : Equiv.Perm (Option S)) :
    assignRate A B D q (permAssignment S col sig) =
      ∏ u : S, rowRate A B D q u.val (col (sig (some u))) := by
  classical
  unfold assignRate
  rw [←Finset.prod_subset (Finset.subset_univ S) (fun u _ hu=>by simp [chooseEntry,permAssignment,hu])]
  rw [Finset.univ_eq_attach S]
  conv_lhs => rw [←Finset.prod_attach S]
  apply Finset.prod_congr rfl
  intro x _
  simp [rowRate,chooseEntry,permAssignment,x.property]

lemma eventual_minor (supp : U→Finset J) (A B C : U→J→ℝ)
    (aPos : ∀ u j, j∈supp u→0<A u j)
    (bPos : ∀ u j, j∈supp u→0<B u j)
    (cPos : ∀ u j, j∈supp u→0<C u j)
    (cZero : ∀ u j, j∉supp u→C u j=0)
    (D : ℕ) (q : U→Fin (D+1))
    (distinct : ∀ (f g : U→Option J), eligible supp f→eligible supp g→sameDomain f g→f≠g→
      assignRate A B D q f≠assignRate A B D q g)
    (S : Finset U) (col : Option S→J) (injective : Function.Injective col)
    (benefit : ∀ u : S, col (some u)∈supp u.val) (r : ℕ) :
    ∃ N : ℕ, ∀ k≥N, (augmented (poweredRow A B C D q k r) S col).det≠0 := by
  classical
  let permOk (sig : Equiv.Perm (Option S)) := ∀ u : S, col (sig (some u))∈supp u.val
  let use := (Finset.univ : Finset (Equiv.Perm (Option S))).filter permOk
  have nonempty : use.Nonempty := ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,benefit⟩⟩
  let coefficients (sig : Equiv.Perm (Option S)) : ℝ :=
    (↑↑(Equiv.Perm.sign sig):ℝ) * ∏ u : S, rowCoeff B C r u.val (col (sig (some u)))
  let rates (sig : Equiv.Perm (Option S)) : ℝ := assignRate A B D q (permAssignment S col sig)
  have ok {sig : Equiv.Perm (Option S)} (h : sig∈use) : permOk sig := (Finset.mem_filter.mp h).2
  have eligiblePerm {sig : Equiv.Perm (Option S)} (h : sig∈use) :
      eligible supp (permAssignment S col sig) := by
    intro u j addr
    unfold permAssignment at addr
    split_ifs at addr with hu
    · exact Option.some.inj addr ▸ (ok h ⟨u,hu⟩)
  have hRate (sig : Equiv.Perm (Option S)) (h : sig∈use) : 0<rates sig := by
    unfold rates
    rw [perm_rate]
    apply Finset.prod_pos
    intro u _
    unfold rowRate
    exact mul_pos (pow_pos (aPos u.val _ (ok h u)) _) (pow_pos (bPos u.val _ (ok h u)) _)
  have hCoeff (sig : Equiv.Perm (Option S)) (h : sig∈use) : coefficients sig≠0 := by
    unfold coefficients
    apply mul_ne_zero
    · exact_mod_cast (Units.ne_zero (Equiv.Perm.sign sig))
    · exact (Finset.prod_pos (fun u _=>mul_pos (cPos u.val _ (ok h u)) (pow_pos (bPos u.val _ (ok h u)) _))).ne'
  have hDistinct : Set.InjOn rates (use : Set (Equiv.Perm (Option S))) := by
    intro s hs t ht e
    by_contra different
    have same : sameDomain (permAssignment S col s) (permAssignment S col t) := by
      intro u
      by_cases member : u∈S <;> simp [permAssignment,member]
    exact distinct _ _ (eligiblePerm hs) (eligiblePerm ht) same
      (fun eq=>different (permAssignment_injective S col injective eq)) e
  obtain ⟨N,nonzero⟩ := distinct_rate_sum use nonempty rates coefficients hRate hDistinct hCoeff
  refine ⟨N,?_⟩
  intro k kN
  let M := augmented (poweredRow A B C D q k r) S col
  have determinant : M.det = ∑ sig : Equiv.Perm (Option S),
      (↑↑(Equiv.Perm.sign sig):ℝ)*∏ j : Option S,M j (sig j) := by
    calc
      _ = M.transpose.det := (Matrix.det_transpose _).symm
      _ = _ := Matrix.det_apply' _
  change M.det≠0
  rw [determinant]
  have trimmed : (∑ sig : Equiv.Perm (Option S),
      (↑↑(Equiv.Perm.sign sig):ℝ)*∏ j : Option S,M j (sig j)) =
      ∑ sig∈use,(↑↑(Equiv.Perm.sign sig):ℝ)*∏ j : Option S,M j (sig j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro sig _ bad
    have no : ¬permOk sig := fun yes=>bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩)
    dsimp only [permOk] at no
    push_neg at no
    obtain ⟨u,off⟩ := no
    have zero : M (some u) (sig (some u))=0 := by
      change rowCoeff B C r u.val _ * rowRate A B D q u.val _^k=0
      rw [rowCoeff,cZero _ _ off,zero_mul,zero_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ (some u)) zero,mul_zero]
  rw [trimmed]
  convert nonzero k kN using 1
  apply Finset.sum_congr rfl
  intro sig _
  unfold coefficients rates
  rw [perm_rate,Fintype.prod_option]
  change (↑↑(Equiv.Perm.sign sig):ℝ)*(1*∏ u : S,
    (rowCoeff B C r u.val (col (sig (some u))))*(rowRate A B D q u.val (col (sig (some u))))^k) =
    ((↑↑(Equiv.Perm.sign sig):ℝ)*∏ u : S,rowCoeff B C r u.val (col (sig (some u))))*
      (∏ u : S,rowRate A B D q u.val (col (sig (some u))))^k
  rw [one_mul,Finset.prod_mul_distrib,Finset.prod_pow,mul_assoc]

lemma usable_minor (F : U→J→ℝ) (S : Finset U) (col : Option S→J)
    (inj : Function.Injective col) (independent : (augmented F S col).det≠0) (y : U→ℝ) :
    ∃ x : J→ℝ, (∑ j,x j)=0 ∧ ∀ u∈S, (∑ j,x j*F u j)=y u := by
  classical
  let M := augmented F S col
  let target : Option S→ℝ := fun j=>j.elim 0 (fun s=>y s.val)
  let v : Option S→ℝ := Matrix.mulVec M⁻¹ target
  have solve : Matrix.mulVec M v = target := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr independent),Matrix.one_mulVec]
  let x (j : J) : ℝ := if h : ∃ s, col s=j then v h.choose else 0
  have selected (s : Option S) : x (col s)=v s := by
    unfold x
    have h : ∃ t, col t=col s := ⟨s,rfl⟩
    rw [dif_pos h,inj h.choose_spec]
  have reindex (g : J→ℝ) : (∑ j,x j*g j) = ∑ s : Option S,v s*g (col s) := by
    calc
      _ = ∑ j∈(Finset.univ : Finset (Option S)).image col,x j*g j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ extra
        have no : ¬∃ s, col s=j := fun h=>extra (Finset.mem_image.mpr ⟨h.choose,Finset.mem_univ _,h.choose_spec⟩)
        simp [x,no]
      _ = _ := by
        rw [Finset.sum_image (fun _ _ _ _ eq=>inj eq)]
        exact Finset.sum_congr rfl (fun s _=>by rw [selected])
  refine ⟨x,?_,?_⟩
  · have eq := congrFun solve none
    change (∑ i : Option S,1*v i)=0 at eq
    simpa using (reindex (fun _=>1)).trans (by simpa [mul_comm] using eq)
  · intro u hu
    have eq := congrFun solve (some (⟨u,hu⟩ : S))
    change (∑ i : Option S,F u (col i)*v i)=y u at eq
    exact (reindex (F u)).trans (by simpa [mul_comm] using eq)

end Minor

section Construct
open scoped BigOperators

variable {n w : ℕ} [NeZero (2*n)]

def headGain (u : Tags (2*n) w) (t : Fin (2*n)) : ℝ := namesProduct (pulse n) (namesStart u) w t

def firstGain (u : Tags (2*n) w) (t : Fin (2*n)) : ℝ := pulse n (namesStart u) t

def secondGain (u : Tags (2*n) w) (t : Fin (2*n)) : ℝ := pulse n (namesStart u+1) t

lemma headGain_positive (positive : 0 < n) (wp : 2 ≤ w) (wc : w < 2*n)
    (u : Tags (2*n) w) (t : Fin (2*n)) (inside : t∈rowSupport u) :
    0 < headGain u t := by
  have no := (row_support_complement wp wc u t).mp inside
  unfold headGain namesProduct
  apply Finset.prod_pos
  intro j hj
  apply pulse_positive positive
  intro eq
  exact no (Finset.mem_image.mpr ⟨j,hj,(phase_add _ _).trans eq.symm⟩)

lemma headGain_zero (positive : 0 < n) (wp : 2 ≤ w) (wc : w < 2*n)
    (u : Tags (2*n) w) (t : Fin (2*n)) (outside : t∉rowSupport u) :
    headGain u t=0 := by
  classical
  have yes : t∈cycleInterval (2*n) w (namesStart u) :=
    by_contra fun no=>outside ((row_support_complement wp wc u t).mpr no)
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp yes
  unfold headGain namesProduct
  apply Finset.prod_eq_zero hj
  rw [←phase_add,e,pulse_zero n positive]

lemma names_avoided (wp : 2 ≤ w) (wc : w < 2*n) (u : Tags (2*n) w) (t : Fin (2*n))
    (allowed : t∈rowSupport u) : t≠namesStart u ∧ t≠namesStart u+1 := by
  have no := (row_support_complement wp wc u t).mp allowed
  have main := prime_name_mem wp (namesStart u)
  exact ⟨fun e=>no (e.symm ▸ main.1),fun e=>no (e.symm ▸ main.2)⟩

lemma programmed_mass (positive : 0 < n) {m D : ℕ} [NeZero m] (q : Tags (2*n) w→Fin (D+1))
    (k r : ℕ) (length : m=w+D*k+r) (u : Tags (2*n) w) (t : Fin (2*n)) :
    (meshMass n m (programmedWord (namesStart u) w ((q u).val*k) m) t:ℝ) =
      (3:ℝ)^(m+1)*poweredRow firstGain secondGain headGain D q k r u t := by
  rw [Stack.stack_factors positive]
  push_cast
  apply congrArg ((3:ℝ)^(m+1)*·)
  change (∏ j : Fin m, pulse n (programmedWord (namesStart u) w ((q u).val*k) m j) t)
    =poweredRow firstGain secondGain headGain D q k r u t
  have length' : m=w+(q u).val*k+((D-(q u).val)*k+r) := by
    have fit := (q u).isLt
    have elem : (q u).val*k+(D-(q u).val)*k=D*k := by
      rw [←Nat.add_mul]
      congr 1
      omega
    omega
  rw [programmed_product _ _ _ _ _ _ _ length']
  unfold poweredRow rowCoeff rowRate headGain firstGain secondGain
  rw [pow_add,pow_mul,pow_mul,mul_pow]
  ring

lemma abstract_consecutive_sharp (positive : 0 < n) (wp : 2 ≤ w) (wc : w < 2*n) :
    ∃ M : ℕ, ∀ m : ℕ, ∀ [NeZero m], M ≤ m →
      ∃ S : Finset (Fin m→Fin (2*n)),
        (∀ row∈S, ∃ a : Fin (2*n), Finset.univ.image row=cycleInterval (2*n) w a) ∧
        recovers (fun row t=>(meshMass n m row t:ℝ)) S ∧
        S.card=(2*n)*(2*n-2)/(w-1) := by
  classical
  let U := Tags (2*n) w
  let J := Fin (2*n)
  have firstPos (u : U) (t : J) (h : t∈rowSupport u) : 0<firstGain u t :=
    pulse_positive positive (names_avoided wp wc u t h).1
  have secondPos (u : U) (t : J) (h : t∈rowSupport u) : 0<secondGain u t :=
    pulse_positive positive (names_avoided wp wc u t h).2
  have ordered (u : U) :
      Set.InjOn (fun t=>firstGain u t/secondGain u t) (rowSupport u : Set J) := by
    intro s hs t ht eq
    exact pulse_adjacent_injective positive (namesStart u)
      (names_avoided wp wc u s hs) (names_avoided wp wc u t ht) eq
  obtain ⟨D,q,Dpos,rates⟩ := array_rate_params
    (rowSupport (p:=2*n) (w:=w)) firstGain secondGain firstPos secondPos ordered
  let SmallSet := {S : Finset U // S.card≤2*n-1}
  letI : Fintype SmallSet := Fintype.ofFinite _
  have choices (S : SmallSet) := tagged_columns wp wc S.val S.property
  choose col inj matchSupport using choices
  have each (S : Fin D × SmallSet) :
      ∃ N : ℕ, ∀ k≥N, (augmented
        (poweredRow firstGain secondGain headGain D q k S.1.val) S.2.val (col S.2)).det≠0 :=
    eventual_minor rowSupport firstGain secondGain headGain firstPos secondPos
      (headGain_positive positive wp wc) (headGain_zero positive wp wc)
      D q rates S.2.val (col S.2) (inj S.2) (matchSupport S.2) S.1.val
  choose cutoff ready using each
  let N := (Finset.univ : Finset (Fin D × SmallSet)).sup cutoff
  let limit := w+D*N
  refine ⟨limit,?_⟩
  intro m _ large
  have mRoom : w≤m := by dsimp [limit] at large; omega
  let k := (m-w)/D
  let r := (m-w)%D
  let rf : Fin D := ⟨r,Nat.mod_lt _ Dpos⟩
  have size : m=w+D*k+r := by have h := Nat.mod_add_div (m-w) D; dsimp [k,r]; omega
  have big : N≤k := by
    apply (Nat.le_div_iff_mul_le Dpos).mpr
    rw [Nat.mul_comm]
    dsimp [limit] at large
    omega
  let word (u : U) : Fin m→J := programmedWord (namesStart u) w ((q u).val*k) m
  let M (u : U) (t : J) := (meshMass n m (word u) t:ℝ)
  have realizable (S : Finset U) (room : S.card≤2*n-1) (y : U→ℝ) :
      ∃ x : J→ℝ, (∑ j,x j)=0 ∧ ∀ u∈S, (∑ j,x j*M u j)=y u := by
    let Q : SmallSet := ⟨S,room⟩
    have enough : cutoff (rf,Q)≤k :=
      (Finset.le_sup (f:=cutoff) (Finset.mem_univ (rf,Q))).trans big
    have pass := ready (rf,Q) k enough
    let scale : ℝ := 3^(m+1)
    obtain ⟨x,zero,rest⟩ := usable_minor _ S (col Q) (inj Q) pass (fun u=>y u/scale)
    refine ⟨x,zero,?_⟩
    intro u hu
    have all (t : J) : M u t=scale*poweredRow firstGain secondGain headGain D q k r u t :=
      programmed_mass positive q k r size u t
    calc
      (∑ t,x t*M u t) = scale*(∑ t,x t*poweredRow firstGain secondGain headGain D q k r u t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [all]
        ring
      _ = _ := by
        rw [rest u hu]
        field_simp [show scale≠0 by dsimp [scale]; positivity]
  have wordInj : Function.Injective word := by
    intro u v e
    by_contra ne
    let S : Finset U := {u,v}
    have small : S.card≤2*n-1 := (Finset.card_insert_le _ _).trans (by simp; omega)
    obtain ⟨x,_,eq⟩ := realizable S small (fun z=>if z=u then 0 else 1)
    have one := eq u (by simp [S])
    have two := eq v (by simp [S])
    simp only [ite_true] at one
    rw [if_neg (Ne.symm ne)] at two
    have same : M u=M v := by unfold M; rw [e]
    rw [same,two] at one
    norm_num at one
  let S : Finset (Fin m→J) := Finset.univ.image word
  refine ⟨S,?_,?_,?_⟩
  · intro row h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨namesStart u,programmed_range _ wp mRoom⟩
  · intro A subset sizeA target
    let P := (Finset.univ : Finset U).filter (fun u=>word u∈A)
    have image : P.image word=A := by
      ext row
      constructor
      · intro h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hu).2
      · intro h
        obtain ⟨u,_,e⟩ := Finset.mem_image.mp (subset h)
        exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ h⟩,e⟩
    have sizeP : P.card≤2*n-1 := by rw [←Finset.card_image_of_injective P wordInj,image]; exact sizeA
    obtain ⟨x,zero,yes⟩ := realizable P sizeP (fun u=>target (word u))
    refine ⟨x,zero,?_⟩
    intro row hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (image.symm ▸ hr)
    exact yes u hu
  · change (Finset.univ.image word).card=_
    rw [Finset.card_image_of_injective Finset.univ wordInj,Finset.card_univ]
    exact tag_count wp wc

end Construct

end
end PEqualNP.Outside.L_lib_2691_aux

open PEqualNP.Outside.L_lib_2691_aux in
set_option maxHeartbeats 3500000 in
theorem PEqualNP.Outside.L_lib_2691 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  ∀ width : Nat, 2 ≤ width → width < p →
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
      ∃ a : Fin p, Finset.univ.image w =
        (Finset.range width).image (fun j => Fin.ofNat p (a.val+j))
    let valid := fun (A : Finset (Fin m → Fin p)) =>
      (∀ w ∈ A, allowed w) ∧
      ∀ S : Finset (Fin m → Fin p), S ⊆ A → S.card ≤ p-1 →
        ∀ y : (Fin m → Fin p) → ℝ, ∃ x : Fin p → ℝ,
          (∑ t, x t) = 0 ∧ ∀ w ∈ S, readOut w x = y w
    (∀ A, valid A → A.card ≤ p*(p-2)/(width-1)) ∧
      (M ≤ m → ∃ A, valid A ∧ A.card = p*(p-2)/(width-1))) := by
  classical
  intro k n p width minWidth maxWidth
  have positive : 0 < n := by dsimp [n]; omega
  letI : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨M,construction⟩ := abstract_consecutive_sharp (n:=n) positive minWidth maxWidth
  refine ⟨M,?_⟩
  intro length m h bottom mass readOut allowed valid
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  have rawMass (row : Fin m→Fin p) (t : Fin p) : mass row t=meshMass n m row t := by
    unfold mass meshMass
    dsimp only [Mesh,h,bottom,rowBase]
    apply count_filter_equiv
    intro f
    dsimp only [meshProper,meshMarks,meshRise,atCell,liveSlot,compass,rowBase]
    simp (config := { singlePass := true }) only [PEqualNP.Outside.L_lib_2691_aux.Poly.winding_normalize_ite] <;> rfl
  have allowed_words (row : Fin m→Fin p) :
      allowed row ↔ ∃ a : Fin p, Finset.univ.image row=cycleInterval p width a := by
    unfold allowed cycleInterval
    apply exists_congr
    intro a
    apply Iff.of_eq
    apply congrArg₂ Eq
    · ext t
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
    · ext t
      simp only [Finset.mem_image]
  have read_standard (row : Fin m→Fin p) (x : Fin p→ℝ) :
      readOut row x=reads (fun u t => (meshMass n m u t:ℝ)) row x := by
    unfold readOut reads
    apply Finset.sum_congr rfl
    intro t _
    rw [rawMass]
  have menu_standard (S : Finset (Fin m→Fin p)) :
      valid S ↔ ((∀ row∈S, ∃ a : Fin p, Finset.univ.image row=cycleInterval p width a) ∧
        recovers (fun u t => (meshMass n m u t:ℝ)) S) := by
    unfold valid recovers
    simp only [allowed_words,read_standard] <;> rfl
  constructor
  · intro S good
    obtain ⟨names,recover⟩ := (menu_standard S).mp good
    apply consecutive_zeros_upper minWidth maxWidth recover
    intro row inMenu
    obtain ⟨a,eq⟩ := names row inMenu
    refine ⟨a,?_⟩
    intro t receives
    have took : t∈Finset.univ.image row := eq.symm ▸ receives
    exact_mod_cast zero_phase positive row t took
  · intro wide
    obtain ⟨S,allowedS,recover,count⟩ := construction m wide
    exact ⟨S,(menu_standard S).mpr ⟨allowedS,recover⟩,count⟩
