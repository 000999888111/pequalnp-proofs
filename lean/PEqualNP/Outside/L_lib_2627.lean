import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Algebra.Polynomial.Reverse

namespace PEqualNP.Outside.L_lib_2627_aux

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

lemma powered_exact_negative (n : ℕ) (positive : 0<n) (m : ℕ) (nonzero : 0<m) (z : ℂ) :
    (∑ i ∈ Finset.range (2*n-1), (exactEntries n i:ℂ)^m*z^i)=0 → negativeReal z := by
  have base (w : ℂ) : (poweredPolynomial (2*n-2) 1 (exactEntries n)).eval w=0 → negativeReal w := by
    rw [initial_power n positive]
    exact autocorrelation_negative n positive w
  have all := negative_powered_roots (2*n-2) (exactEntries n)
    (exact_entries_constant n positive) (exact_entries_leading n positive) base m nonzero z
  unfold poweredPolynomial at all
  rw [finitePolynomial_eval,show 2*n-2+1=2*n-1 by omega] at all
  exact all

end PEqualNP.Outside.L_lib_2627_aux

open PEqualNP.Outside.L_lib_2627_aux

theorem PEqualNP.Outside.L_lib_2627 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let J := fun (k q : Nat) =>
  let n := k+1
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) =>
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
      rise = 6*(q : Int))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f)).card
∀ k m : Nat, 0 < m →
  let n := k+1
  ∀ z : ℂ,
    (∑ i ∈ Finset.range (2*n-1),
      ((J k (((i : Int)-(k : Int)).natAbs) : Nat) : ℂ)^m * z^i) = 0 →
    z.im = 0 ∧ z.re < 0) := by
  classical
  dsimp only
  intro k m hm z hz
  let n := k+1
  have positive : 0<n := by omega
  apply powered_exact_negative n positive m hm z
  convert hz using 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
