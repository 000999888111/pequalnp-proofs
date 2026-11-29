import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2538.Ladder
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
  fun i j => if j % 2=0 then topMark (Grid.X i) else bottomMark (Grid.X i)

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

end PEqualNP.Outside.L_lib_2538.Ladder

namespace PEqualNP.Outside.L_lib_2538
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
def off (h i : ℕ) := i*(h+1)
def topY (h m : ℕ) := 1+off h m
lemma off_succ (h i : ℕ) : off h (i+1) = off h i+h+1 := by unfold off; ring
lemma off_mono (h : ℕ) : Monotone (off h) := fun i j hij => Nat.mul_le_mul_right _ hij
lemma off_gap (h : ℕ) {i j : ℕ} (lt : i<j) : off h i+h+1 ≤ off h j := by
  rw [←off_succ]
  exact off_mono h lt
lemma covered {h m : ℕ} (hm : 0 < m) {y : ℕ} (hy : y≤topY h m) :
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
      have mp : 0 < m := by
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
def alive (h m x y : ℕ) := ∀ i < m, ¬(x=2 ∧ 1+off h i<y ∧ y<1+off h i+h)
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
lemma proper_iff {h m : ℕ} (hm : 0 < m) (f : Stack h m) :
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
  ∀ i < m, atS f x (1+off h i)=bottomMark x ∧ atS f x (1+off h i+h)=topMark x
lemma marks_iff {h m : ℕ} (hm : 0 < m) (f : Stack h m) :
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
      by_cases lt : i.val+1 < m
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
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
  have next (s : ℕ) (sl : 2 ≤ s) (sh : s+1<2*n) : rate n s < rate n (s+1) := by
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder
noncomputable section
abbrev Payload (n m : ℕ) := (Fin m → TwoWords n) × (Fin (m+1) → MidPair)
abbrev Legal (h m : ℕ) := {f : Stack h m // proper f ∧ marked f}
def pieces {n m : ℕ} (hn : 0<n) (d : Payload n m) (i : Fin m) : GoodGrid (3*n) :=
  (gridWordEquiv n hn).symm (d.1 i,d.2 i.castSucc,d.2 i.succ)
lemma pieces_read {n m : ℕ} (hn : 0<n) (d : Payload n m) (i : Fin m) :
    gridWordEquiv n hn (pieces hn d i) = (d.1 i,d.2 i.castSucc,d.2 i.succ) :=
  Equiv.apply_symm_apply _ _
def observed {h m : ℕ} (hm : 0 < m) (f : Legal h m) (i : Fin m) : GoodGrid h :=
  ⟨slab f.val i,(proper_iff hm f.val).1 f.property.1 i,(marks_iff hm f.val).1 f.property.2 i⟩
lemma clamped_low {n : ℕ} (hn : 0<n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.1).val = (gridAt f.val 2 0,gridAt f.val 2 1) := rfl
lemma clamped_high {n : ℕ} (hn : 0<n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.2).val = (gridAt f.val 2 (1+3*n),gridAt f.val 2 (3*n+2)) := rfl
lemma shared {n m : ℕ} (hn : 0<n) (hm : 0 < m) (f : Legal (3*n) m)
    (i j : Fin m) (eq : i.val+1=j.val) :
    (gridWordEquiv n hn (observed hm f i)).2.2 = (gridWordEquiv n hn (observed hm f j)).2.1 := by
  apply Subtype.ext
  rw [clamped_high,clamped_low]
  change (gridAt (slab f.val i) 2 _,gridAt (slab f.val i) 2 _) =
    (gridAt (slab f.val j) 2 _,gridAt (slab f.val j) 2 _)
  simp only [slab_at f.val i 2 (1+3*n) (by omega),slab_at f.val i 2 (3*n+2) (by omega),
    slab_at f.val j 2 0 (by omega),slab_at f.val j 2 1 (by omega),←eq,off_succ]
  exact Prod.ext (congrArg (atS f.val 2) (by omega)) (congrArg (atS f.val 2) (by omega))
def extract {n m : ℕ} (hn : 0<n) (hm : 0 < m) (f : Legal (3*n) m) : Payload n m :=
  (fun i => (gridWordEquiv n hn (observed hm f i)).1, fun j =>
    if hj : j.val < m then (gridWordEquiv n hn (observed hm f ⟨j.val,hj⟩)).2.1
    else (gridWordEquiv n hn (observed hm f ⟨m-1,by omega⟩)).2.2)
lemma extract_low {n m : ℕ} (hn : 0<n) (hm : 0 < m) (f : Legal (3*n) m) (i : Fin m) :
    (extract hn hm f).2 i.castSucc = (gridWordEquiv n hn (observed hm f i)).2.1 := by
  simp [extract,i.isLt]
lemma extract_high {n m : ℕ} (hn : 0<n) (hm : 0 < m) (f : Legal (3*n) m) (i : Fin m) :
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
def owner {h m : ℕ} (hm : 0 < m) (y : Fin (topY h m+1)) : Fin m :=
  Classical.choose (covered hm (by have := y.isLt;omega : y.val≤topY h m))
lemma owner_bounds {h m : ℕ} (hm : 0 < m) (y : Fin (topY h m+1)) :
    off h (owner hm y).val≤y.val ∧ y.val≤off h (owner hm y).val+h+2 := by
  have p := Classical.choose_spec (covered hm (by have := y.isLt;omega : y.val≤topY h m))
  exact ⟨p.1,p.2.1⟩
def paste {n m : ℕ} (hn : 0<n) (hm : 0 < m) (d : Payload n m) : Stack (3*n) m :=
  fun x y => gridAt (pieces hn d (owner hm y)).val x.val (y.val-off (3*n) (owner hm y).val)
lemma paste_slab {n m : ℕ} (hn : 0<n) (hm : 0 < m) (d : Payload n m) (i : Fin m) :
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
def build {n m : ℕ} (hn : 0<n) (hm : 0 < m) (d : Payload n m) : Legal (3*n) m :=
  ⟨paste hn hm d,(proper_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.1),
    (marks_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.2)⟩
lemma obs_build {n m : ℕ} (hn : 0<n) (hm : 0 < m) (d : Payload n m) (i : Fin m) :
    observed hm (build hn hm d) i=pieces hn d i := Subtype.ext (paste_slab hn hm d i)
lemma local_extract {n m : ℕ} (hn : 0<n) (hm : 0 < m) (f : Legal (3*n) m) (i : Fin m) :
    pieces hn (extract hn hm f) i = observed hm f i := by
  apply (gridWordEquiv n hn).injective
  rw [pieces_read,extract_low,extract_high]
  rfl
lemma slab_injective {h m : ℕ} (hm : 0 < m) {f g : Stack h m} (eq : ∀ i, slab f i=slab g i) : f=g := by
  funext x y
  obtain ⟨i,a,b,_⟩ := covered hm (by have := y.isLt;omega : y.val≤topY h m)
  let j := y.val-off h i.val
  have hj : j≤h+2 := by dsimp [j];omega
  have p := congrArg (fun l => gridAt l x.val j) (eq i)
  simp only [slab_at _ _ _ _ hj,show off h i.val+j=y.val by dsimp [j];omega,atS,ofNat_fin_val] at p
  exact p
def stackEquiv {n m : ℕ} (hn : 0<n) (hm : 0 < m) : Legal (3*n) m ≃ Payload n m where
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
      by_cases h : j.val < m
      · let i : Fin m := ⟨j.val,h⟩
        have e : i.castSucc=j := Fin.ext rfl
        rw [←e,extract_low,obs_build,pieces_read]
      · let i : Fin m := ⟨m-1,by omega⟩
        have e : i.succ=j := Fin.ext (by dsimp [i];have := j.isLt;omega)
        rw [←e,extract_high,obs_build,pieces_read]
end
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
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
lemma shift_prev {p : ℕ} [NeZero p] (a t : Fin p) (h : 1 ≤ shift a t) :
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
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
lemma requested_iff {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0 < m) (w : Fin m → Fin (2*n))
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
lemma mass_eq {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 0 < m) (w : Fin m → Fin (2*n)) (t : Fin (2*n)) :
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
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open Finset
noncomputable section
def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ := J n ((shift a t:ℤ)-1)
end
end PEqualNP.Outside.L_lib_2538

namespace PEqualNP.Outside.L_lib_2538
open PEqualNP.Outside.L_lib_2538.Ladder Finset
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
end PEqualNP.Outside.L_lib_2538


namespace PEqualNP.Outside.L_lib_2538
section
noncomputable def peakPower (n m : Nat) (d : ZMod (2*n)) : ℝ :=
  (J n (((d+n).val:ℤ)-1) / J n ((n:ℤ)-1))^m

theorem peakEntry_pos {n : Nat} (hn : 0<n) : 0 < J n ((n:ℤ)-1) :=
  jPos n (by omega) (by omega)

theorem peakPower_zero {n : Nat} [NeZero (2*n)] (hn : 0<n) (m : Nat) :
    peakPower n m 0 = 1 := by
  unfold peakPower
  rw [zero_add,ZMod.val_natCast_of_lt (show n<2*n by omega),div_self (peakEntry_pos hn).ne',one_pow]

theorem peakPower_nonneg {n : Nat} (hn : 0<n) (m : Nat) (d : ZMod (2*n)) :
    0 ≤ peakPower n m d :=
  pow_nonneg (div_nonneg (jNonneg ..) (peakEntry_pos hn).le) _

theorem repeat_factor (k l : Nat) (j t : Fin (2*(k+1))) :
    (posted k l (fun _ => j) t : ℝ) =
      ((3:ℝ)^(l+3)*J (k+1) (((k+1:Nat):ℤ)-1)^(l+2)) *
        peakPower (k+1) (l+2) ((t.val:ZMod (2*(k+1)))-j.val-(k+1:Nat)) := by
  let : NeZero (2*(k+1)) := ⟨by omega⟩
  rw [posted_eq,mass_eq (by omega) (by omega)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold peakPower shift
  rw [sub_add_cancel,div_pow]
  have nz := pow_ne_zero (l+2) (peakEntry_pos (show 0<k+1 by omega)).ne'
  field_simp

noncomputable def peakSum (n m : Nat) [NeZero (2*n)] : ℝ := ∑ d : ZMod (2*n), peakPower n m d

theorem peakSum_pos {n : Nat} [NeZero (2*n)] (hn : 0<n) (m : Nat) : 0 < peakSum n m := by
  apply Finset.sum_pos' (fun i _ => peakPower_nonneg hn m i)
  exact ⟨0,Finset.mem_univ _,by rw [peakPower_zero hn]; exact zero_lt_one⟩

theorem peakFin {p : Nat} [NeZero p] (t : Fin p) : ZMod.finEquiv p t = (t.val:ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 t
  | succ p => exact (ZMod.natCast_zmod_val (n:=p+1) t).symm

theorem peakPower_shift_sum {n : Nat} [NeZero (2*n)] (m : Nat) (j : Fin (2*n)) :
    (∑ t : Fin (2*n), peakPower n m ((t.val:ZMod (2*n))-j.val-n))=peakSum n m := by
  let e := ((ZMod.finEquiv (2*n)).toEquiv.trans (Equiv.subRight (j.val:ZMod (2*n)))).trans
    (Equiv.subRight (n:ZMod (2*n)))
  apply Fintype.sum_equiv e
  intro t
  change _ = peakPower n m (ZMod.finEquiv (2*n) t-j.val-n)
  rw [peakFin]

noncomputable def peakReading (n m : Nat) [NeZero (2*n)] (x : Fin (2*n) → ℝ) (j : Fin (2*n)) : ℝ :=
  (∑ t : Fin (2*n), x t * peakPower n m ((t.val:ZMod (2*n))-j.val-n)) / peakSum n m

theorem repeat_reading (k l : Nat) [NeZero (2*(k+1))] (x : Fin (2*(k+1)) → ℝ) (j : Fin (2*(k+1))) :
    (∑ t : Fin (2*(k+1)), x t*(posted k l (fun _ => j) t:ℝ)) /
      (∑ t : Fin (2*(k+1)), (posted k l (fun _ => Fin.ofNat (2*(k+1)) 0) t:ℝ)) =
    peakReading (k+1) (l+2) x j := by
  let F := (3:ℝ)^(l+3)*J (k+1) (((k+1:Nat):ℤ)-1)^(l+2)
  have pF : 0<F := mul_pos (by positivity) (pow_pos (peakEntry_pos (show 0<k+1 by omega)) _)
  have collapse (jj : Fin (2*(k+1))) : (∑ t : Fin (2*(k+1)), (posted k l (fun _ => jj) t:ℝ)) =
      F*peakSum (k+1) (l+2) := by
    simp_rw [repeat_factor]
    rw [←Finset.mul_sum,peakPower_shift_sum]
  unfold peakReading
  rw [collapse]
  simp_rw [repeat_factor]
  change (∑ t : Fin (2*(k+1)), x t*(F*_)) / (F*_) = _
  simp_rw [mul_left_comm (x _)]
  rw [←Finset.mul_sum]
  exact mul_div_mul_left _ _ pF.ne'
end

section
theorem peakReflect (n : Nat) (z : Int) : J n ((n:ℤ)-1+z) = J n ((n:ℤ)-1-z) := by
  classical
  let L := (n:ℤ)-1
  let A := Finset.Icc 0 L
  have cut (k : Int) : J n (L+k) = ∑ i ∈ A.filter (fun i => i-k ∈ A), rail n i*rail n (i-k) := by
    unfold J conv reflectRail
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have eq : (n:ℤ)-1-(L+k-i)=i-k := by dsimp [L]; ring
    rw [eq]
    split
    · rfl
    · next outside =>
        have o : i-k<0 ∨ (n:ℤ)-1 < i-k := by
          simpa only [A,L,Finset.mem_Icc,not_and_or,not_le] using outside
        rw [rail_bounded n _ o,mul_zero]
  change J n (L+z)=J n (L-z)
  rw [show L-z=L+(-z) by ring,cut,cut]
  apply Finset.sum_bij' (fun i _ => i-z) (fun i _ => i+z)
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.2,by simpa using hi.1⟩
  · intro i hi
    simp only [Finset.mem_filter,sub_neg_eq_add] at hi ⊢
    exact ⟨hi.2,by simpa using hi.1⟩
  · intro i _; omega
  · intro i _; omega
  · intro i _
    rw [show i-z- -z=i by ring, mul_comm]

theorem peakRatio_geometric {n : Nat} (hn : 0<n) (z : Int) :
    J n ((n:ℤ)-1+z)/J n ((n:ℤ)-1) ≤ (J n (n:ℤ)/J n ((n:ℤ)-1))^z.natAbs := by
  let L := (n:ℤ)-1
  let R := J n (n:ℤ)/J n L
  have a : 0 < J n L := peakEntry_pos hn
  have nonneg : 0 ≤ R := div_nonneg (jNonneg ..) a.le
  have tp : TP (J n) := tpConv (rail_bounded n) (rail_tp n) (reflTP n)
  have positive (k : Nat) : J n (L+k)/J n L ≤ R^k := by
    induction k with
    | zero => simp [a.ne']
    | succ k ih =>
      have mn := tp 0 1 (L+1) (L+k+1) (by decide) (by omega)
      dsimp only [minor] at mn
      rw [sub_zero,sub_zero,show L+1-1=L by ring,show L+(k:ℤ)+1-1=L+k by ring,
        show L+1=(n:ℤ) by unfold L;ring] at mn
      calc
        J n (L+(k+1:Nat))/J n L ≤ (J n (L+k)/J n L)*R := by
          unfold R
          rw [div_mul_div_comm,div_le_div_iff₀ a (mul_pos a a)]
          push_cast
          have h : J n (L+(k:ℤ)+1)*J n L ≤ J n (L+k)*J n (n:ℤ) := by
            rw [mul_comm (J n (L+k))]
            linarith only [mn]
          rw [←add_assoc,←mul_assoc]
          exact mul_le_mul_of_nonneg_right h a.le
        _ ≤ R^(k+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih nonneg
  cases z with
  | ofNat k => exact positive k
  | negSucc k =>
    have e : (n:ℤ)-1 + Int.negSucc k = L-(k+1:Nat) := by dsimp [L];omega
    rw [e,←peakReflect n (k+1:Nat)]
    exact positive (k+1)
end

section
namespace LocalTri

noncomputable def val (n : ℕ) (j : ℤ) : ℝ := triPow n (n+j)

theorem addLayer (n : ℕ) (j : ℤ) : val (n+1) j = val n (j+1)+val n j+val n (j-1) := by
  unfold val
  rw [tri_step]
  push_cast
  ring_nf

theorem zeroLayer (j : ℤ) : val 0 j = if j=0 then 1 else 0 := by
  simp [val,triPow,box,show (0≤j ∧ j≤0) ↔ j=0 by omega]

theorem centerSymm (n : ℕ) (j : ℤ) : val n (-j) = val n j := by
  induction n generalizing j with
  | zero => simp [zeroLayer]
  | succ n ih =>
    rw [addLayer,addLayer,show -j+1= -(j-1) by omega,show -j-1= -(j+1) by omega, ih,ih,ih]
    ring

theorem descending (n : ℕ) (j : ℤ) (hj : 0≤j) : val n (j+1) ≤ val n j := by
  induction n generalizing j with
  | zero => simp [zeroLayer,show j+1≠0 by omega]; split <;> norm_num
  | succ n ih =>
    rw [addLayer,addLayer,show j+1-1=j by omega]
    have p := ih (j+1) (by omega)
    by_cases z : j=0
    · subst j
      have eq : val n (0-1)=val n (0+1) := by simpa using centerSymm n 1
      linarith only [p,eq]
    · have q := ih j hj
      have t := ih (j-1) (by omega)
      rw [show j-1+1=j by omega] at t
      linarith only [p,q,t]

theorem valueNonneg (n : ℕ) (j : ℤ) : 0 ≤ val n j := tri_nonneg _ _
theorem centerPos (n : ℕ) : 0 < val n 0 := tri_pos n (by omega) (by omega)

theorem recurrence (n : ℕ) (j : ℤ) :
    ((n:ℝ)+j+1)*val n (j+1) + (j:ℝ)*val n j = ((n:ℝ)-j+1)*val n (j-1) := by
  induction n generalizing j with
  | zero =>
    by_cases a : j = -1
    · subst j; norm_num [zeroLayer]
    by_cases b : j = 0
    · subst j; norm_num [zeroLayer]
    by_cases c : j = 1
    · subst j; norm_num [zeroLayer]
    simp [zeroLayer,b,show j+1 ≠ 0 by omega,show j-1 ≠ 0 by omega]
  | succ n ih =>
    simp only [addLayer,Nat.cast_succ]
    have a := ih (j+1)
    have b := ih j
    have c := ih (j-1)
    simp only [Int.cast_add,Int.cast_sub,Int.cast_one] at a c
    simp only [add_sub_cancel_right,sub_add_cancel] at a c ⊢
    linarith only [a,b,c]

end LocalTri
end

section
namespace LocalTri
open Filter Topology

noncomputable def weight (n j : ℕ) : ℝ := val n (j:ℤ)/val n 0

theorem weightZero (n : ℕ) : weight n 0=1 := by simp [weight,(centerPos n).ne']
theorem weightNonneg (n j : ℕ) : 0 ≤ weight n j :=
  div_nonneg (valueNonneg _ _) (centerPos _).le
theorem weightStep (n j : ℕ) : weight n (j+1) ≤ weight n j := by
  exact div_le_div_of_nonneg_right (descending n (j:ℤ) (by positivity)) (centerPos _).le
theorem weightLeOne (n j : ℕ) : weight n j ≤ 1 := by
  induction j with
  | zero => rw [weightZero]
  | succ j ih => exact (weightStep n j).trans ih

theorem dropTwo (n j : ℕ) :
    (n:ℝ)*(weight n j-weight n (j+2)) =
    ((j:ℝ)+2)*weight n (j+2)+((j:ℝ)+1)*weight n (j+1)+(j:ℝ)*weight n j := by
  have core := recurrence n ((j:ℤ)+1)
  rw [show (j:ℤ)+1+1=((j+2:ℕ):ℤ) by omega,show (j:ℤ)+1-1=(j:ℤ) by omega] at core
  push_cast at core
  unfold weight
  field_simp [ne_of_gt (centerPos n)]
  push_cast
  linarith only [core]

theorem dropBound (n j : ℕ) : (n:ℝ)*(weight n j-weight n (j+1)) ≤ 3*((j:ℝ)+1) := by
  have a := dropTwo n j
  have b := mul_le_mul_of_nonneg_left (weightStep n (j+1)) (Nat.cast_nonneg (α:=ℝ) n)
  have c := mul_le_mul_of_nonneg_left (weightLeOne n (j+2)) (by positivity : 0 ≤ (j:ℝ)+2)
  have d := mul_le_mul_of_nonneg_left (weightLeOne n (j+1)) (by positivity : 0 ≤ (j:ℝ)+1)
  have e := mul_le_mul_of_nonneg_left (weightLeOne n j) (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [a,b,c,d,e]

theorem weightLimit (j : ℕ) : Tendsto (fun n => weight n j) atTop (𝓝 1) := by
  induction j with
  | zero => simpa only [weightZero] using (tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ)))
  | succ j ih =>
    have diff : Tendsto (fun n => weight n j-weight n (j+1)) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (weightStep n j))
        _ (tendsto_const_div_atTop_nhds_zero_nat (3*((j:ℝ)+1)))
      filter_upwards [eventually_ge_atTop 1] with n hn
      apply (le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)).mpr
      simpa only [mul_comm] using dropBound n j
    simpa only [sub_sub_cancel,sub_zero] using ih.sub diff

theorem evenLoss (j : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-weight n (2*j))) atTop (𝓝 (3*(j:ℝ)^2)) := by
  induction j with
  | zero => simp [weightZero]
  | succ j ih =>
    let t := 2*j
    have lim := ((tendsto_const_nhds (x:=(t:ℝ)+2)).mul (weightLimit (t+2))).add
      ((tendsto_const_nhds (x:=(t:ℝ)+1)).mul (weightLimit (t+1)))
    have nxt := ih.add (lim.add ((tendsto_const_nhds (x:=(t:ℝ))).mul (weightLimit t)))
    convert nxt using 1
    · funext n
      change (n:ℝ)*(1-weight n (2*(j+1))) = (n:ℝ)*(1-weight n t) +
        (((t:ℝ)+2)*weight n (t+2)+((t:ℝ)+1)*weight n (t+1)+(t:ℝ)*weight n t)
      rw [←dropTwo,show 2*(j+1)=t+2 by dsimp [t]; omega]
      ring
    · congr 1
      dsimp [t]; push_cast; ring

end LocalTri
end

section
theorem triReflect (N : Nat) (k : Int) : triPow N (2*(N:ℤ)-k)=triPow N k := by
  have e := LocalTri.centerSymm N (k-N)
  simpa only [LocalTri.val,show (N:ℤ)+ -(k-N)=2*N-k by ring,
    show (N:ℤ)+(k-N)=k by ring] using e

theorem J_modSix (n : Nat) (z : Int) :
    J n ((n:ℤ)-1+z) =
      ∑ i ∈ (Finset.range (6*n+1)).filter (fun i => i % 6=3),
        triPow (3*n) (i:ℤ) * triPow (3*n) (6*(n:ℤ)+6*z-i) := by
  unfold J conv reflectRail rail
  apply Finset.sum_bij' (fun (j : Int) _ => (3+6*j).toNat) (fun (i : Nat) _ => ((i:ℤ)-3)/6)
  · intro j hj
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  · intro i hi
    obtain ⟨l,u⟩ := Finset.mem_filter.mp hi
    have bound := Finset.mem_range.mp l
    apply Finset.mem_Icc.mpr
    omega
  · intro j hj
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
    omega
  · intro i hi
    obtain ⟨l,u⟩ := Finset.mem_filter.mp hi
    have bound := Finset.mem_range.mp l
    omega
  · intro j hj
    have lo := (Finset.mem_Icc.mp hj).1
    rw [Int.toNat_of_nonneg (show (0:ℤ)≤3+6*j by omega)]
    congr 1
    have e := triReflect (3*n) ((6*(n:ℤ)+6*z)-(3+6*j))
    convert e using 2
    push_cast
    ring

theorem triCenterMax (N : Nat) (t : Int) : triPow N t ≤ LocalTri.val N 0 := by
  have nonneg (k : Nat) : LocalTri.val N k ≤ LocalTri.val N 0 := by
    induction k with
    | zero => simp
    | succ k ih => exact (LocalTri.descending N k (by positivity)).trans ih
  let j := t-(N:ℤ)
  have is : triPow N t=LocalTri.val N j := by simp [LocalTri.val,j]
  rw [is]
  cases j with
  | ofNat k => exact nonneg k
  | negSucc k =>
    rw [show Int.negSucc k= -((k+1:ℕ):ℤ) by omega,LocalTri.centerSymm]
    exact nonneg (k+1)

theorem triStripTotal (N : Nat) :
    (∑ i ∈ Finset.Icc (0:ℤ) (2*(N:ℤ)), triPow N i) = (3:ℝ)^N := by
  classical
  simp_rw [←tally_eq,tally]
  rw [Finset.sum_comm]
  have one (w : Fin N → Fin 3) :
      (∑ i ∈ Finset.Icc (0:ℤ) (2*N), (if total w=i then (1:ℝ) else 0))=1 := by
    simp [Finset.mem_Icc.mpr (total_bounds w)]
  simp [one]

theorem central_lower (N : Nat) :
    (3:ℝ)^N ≤ ((2*N+1:Nat):ℝ) * LocalTri.val N 0 := by
  rw [←triStripTotal]
  calc
    _ ≤ ∑ _i ∈ Finset.Icc (0:ℤ) (2*(N:ℤ)), LocalTri.val N 0 :=
      Finset.sum_le_sum fun i _ => triCenterMax N i
    _ = _ := by
      have len : (Finset.Icc (0:ℤ) (2*(N:ℤ))).card = 2*N+1 := by rw [Int.card_Icc]; omega
      simp [len]
end

section
namespace LimitGauss

open Filter MeasureTheory
open scoped Topology

noncomputable def wgt (v : ℝ) (z : ℤ) := Real.exp (-v*(z:ℝ)^2)
noncomputable def sym (v θ : ℝ) :=
  (∑' z : ℤ, wgt v z*Real.cos ((z:ℝ)*θ)) / (∑' z : ℤ, wgt v z)
noncomputable def avg (v : ℝ) :=
  (∫ θ in 0..2*Real.pi, 1 / sym v θ) / (2*Real.pi)

theorem summableWeight {v : ℝ} (hv : 0<v) : Summable (wgt v) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 (div_pos hv Real.pi_pos) 0
  simp only [pow_zero,one_mul,mul_zero,zero_mul,sub_zero] at this
  apply this.congr
  intro z
  unfold wgt
  congr 1
  field_simp

theorem shiftSum {v : ℝ} (hv : 0<v) (a : ℝ) :
    Summable fun z : ℤ => Real.exp (-v*((z:ℝ)-a)^2) := by
  apply ((summableWeight (show 0<v/2 by linarith)).mul_left (Real.exp (v*a^2))).of_norm_bounded
  intro z
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold wgt
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg hv.le (sq_nonneg ((z:ℝ)-2*a))]

theorem poissonNumerator {M : ℝ} (hM : 0<M) (b : ℝ) :
    (∑' z : ℤ, wgt (Real.pi*M) z * Real.cos ((z:ℝ)*(2*Real.pi*b))) =
    (1 / M^(1/2:ℝ))*(∑' z : ℤ, Real.exp (-(Real.pi/M)*((z:ℝ)-b)^2)) := by
  let lhs (z : ℤ) : ℂ := Complex.exp (-Real.pi*(M:ℂ)*z^2+2*Real.pi*((b:ℂ)*Complex.I)*z)
  have lc (z : ℤ) : lhs z =
      Complex.exp (((( -(Real.pi*M)*(z:ℝ)^2):ℝ):ℂ)+(((z:ℝ)*(2*Real.pi*b):ℝ):ℂ)*Complex.I) := by
    unfold lhs
    push_cast
    congr 1 <;> ring
  have ls : Summable lhs := (summableWeight (mul_pos Real.pi_pos hM)).of_norm_bounded (by
    intro z
    rw [lc,Complex.norm_exp]
    simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,wgt,le_refl])
  let rhs (z : ℤ) : ℂ := Complex.exp (-Real.pi/(M:ℂ)*((z:ℂ)+Complex.I*((b:ℂ)*Complex.I))^2)
  have rc (z : ℤ) : rhs z = (Real.exp (-(Real.pi/M)*((z:ℝ)-b)^2):ℂ) := by
    unfold rhs
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [show Complex.I*((b:ℂ)*Complex.I) = -(b:ℂ) by rw [mul_left_comm,Complex.I_mul_I,mul_neg_one]]
    ring
  have eq : (∑' z : ℤ, lhs z) = ((1/M^(1/2:ℝ):ℝ):ℂ) * ∑' z : ℤ, rhs z := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow hM.le,
      Complex.ofReal_ofNat] using (Complex.tsum_exp_neg_quadratic
        (a:=(M:ℂ)) (by simpa using hM) ((b:ℂ)*Complex.I))
  simp_rw [rc] at eq
  rw [←Complex.ofReal_tsum,←Complex.ofReal_mul] at eq
  have realEq := congrArg Complex.re eq
  rw [Complex.re_tsum ls,Complex.ofReal_re] at realEq
  refine Eq.trans (tsum_congr (fun z => ?_)) realEq
  rw [lc,Complex.exp_re]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_add,add_zero,neg_zero,wgt]

theorem sym_pos {v : ℝ} (hv : 0<v) (θ : ℝ) : 0 < sym v θ := by
  let M := v/Real.pi
  let b := θ/(2*Real.pi)
  have hM : 0<M := div_pos hv Real.pi_pos
  have c : Real.pi*M=v := by dsimp [M]; field_simp
  have a : 2*Real.pi*b=θ := by dsimp [b]; field_simp
  have eq := poissonNumerator hM b
  rw [c,a] at eq
  unfold sym
  rw [eq]
  have su := shiftSum (div_pos Real.pi_pos hM) b
  exact div_pos (mul_pos (by positivity) (su.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)))
    ((summableWeight hv).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _))

theorem sym_cont {v : ℝ} (hv : 0<v) : Continuous (sym v) := by
  refine (continuous_tsum (u:=wgt v) (fun z => ?_) (summableWeight hv) (fun z θ => ?_)).div_const _
  · fun_prop
  · have hz : 0 < wgt v z := Real.exp_pos _
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos hz]
    exact mul_le_of_le_one_right hz.le (Real.abs_cos_le_one _)

theorem avg_pos {v : ℝ} (hv : 0<v) : 0 < avg v := by
  unfold avg
  apply div_pos _ (by positivity)
  apply intervalIntegral.integral_pos (by positivity) ((continuous_const.div (sym_cont hv) (fun θ => (sym_pos hv θ).ne')).continuousOn)
  · intro θ _; exact (one_div_pos.mpr (sym_pos hv θ)).le
  · exact ⟨0,⟨le_rfl,by positivity⟩,one_div_pos.mpr (sym_pos hv 0)⟩

end LimitGauss
end

section
namespace AliasMix
open Finset Function
noncomputable section

def evalTri (n : ℕ) (f : ℤ → ℝ) : ℝ := ∑ᶠ i : ℤ, triPow n i * f i

theorem supportShift (n : ℕ) (a : ℤ) (f : ℤ → ℝ) :
    HasFiniteSupport (fun i => triPow n (i-a) * f i) := by
  apply (Set.finite_Icc a (2*n+a)).subset
  intro i hi
  by_contra no
  simp only [Set.mem_Icc] at no
  exact hi (by change triPow n (i-a)*f i=0; rw [tri_bound n _ (by omega : i-a < 0 ∨ 2*(n:ℤ) < i-a),zero_mul])

theorem evalShift (n : ℕ) (a : ℤ) (f : ℤ → ℝ) :
    (∑ᶠ i : ℤ, triPow n (i-a) * f i) = evalTri n (fun i => f (i+a)) := by
  let g := fun i : ℤ => triPow n (i-a)*f i
  have eq := finsum_comp_equiv (Equiv.addRight a) (f:=g)
  simpa [g,evalTri] using eq.symm

theorem evalStep (n : ℕ) (f : ℤ → ℝ) :
    evalTri (n+1) f = evalTri n f + evalTri n (fun i=>f (i+1)) + evalTri n (fun i=>f (i+2)) := by
  have s0 : HasFiniteSupport (fun i => triPow n i * f i) := by simpa using supportShift n 0 f
  change (∑ᶠ i : ℤ, triPow (n+1) i*f i) = _
  simp_rw [tri_step,add_mul]
  have s01 : HasFiniteSupport (fun i => triPow n i*f i + triPow n (i-1)*f i) := s0.add (supportShift n 1 f)
  rw [finsum_add_distrib s01 (supportShift n 2 f),
    finsum_add_distrib s0 (supportShift n 1 f), evalShift,evalShift]
  rfl

theorem evalRange (n : ℕ) (f : ℤ → ℝ) :
    evalTri n f = ∑ i ∈ range (2*n+1), triPow n i * f i := by
  let e : ℕ ↪ ℤ := ⟨fun i => (i:ℤ),Int.ofNat_injective⟩
  let s := (range (2*n+1)).map e
  have h : support (fun i : ℤ => triPow n i * f i) ⊆ (↑s : Set ℤ) := by
    intro i hi
    have I : 0 ≤ i ∧ i ≤ 2*(n:ℤ) := by
      by_contra hh
      exact hi (by change triPow n i*f i=0; rw [tri_bound n _ (by omega : i < 0 ∨ 2*(n:ℤ) < i),zero_mul])
    exact mem_map.mpr ⟨i.toNat,mem_range.mpr (by omega),by change (i.toNat:ℤ)=i; omega⟩
  simpa [evalTri,s,e] using finsum_eq_sum_of_support_subset _ h

theorem evalZero (f : ℤ → ℝ) : evalTri 0 f = f 0 := by simp [evalRange,triPow,box]

theorem evalAdd (n : ℕ) (f g : ℤ → ℝ) :
    evalTri n (fun i=> f i+g i) = evalTri n f + evalTri n g := by
  simp only [evalRange,mul_add,sum_add_distrib]

def signal (r i : ℤ) : ℝ := if (i-r)%6=0 then 5 else -1

def err (n m : ℕ) (l r : ℤ) : ℝ :=
  evalTri n (fun i=>triPow m (l-i) * signal r i)

theorem first (n m : ℕ) (l r : ℤ) :
    err (n+1) m l r = err n m l r + err n m (l-1) (r-1) + err n m (l-2) (r-2) := by
  unfold err
  rw [evalStep]
  simp only [signal,show ∀ i : ℤ, l-(i+1)=l-1-i by intros; omega,
    show ∀ i : ℤ, l-(i+2)=l-2-i by intros; omega,
    show ∀ i : ℤ, i+1-r=i-(r-1) by intros; omega,
    show ∀ i : ℤ, i+2-r=i-(r-2) by intros; omega]

theorem second (n m : ℕ) (l r : ℤ) :
    err n (m+1) l r = err n m l r + err n m (l-1) r + err n m (l-2) r := by
  unfold err
  simp_rw [tri_step,add_mul,evalAdd]
  simp only [show ∀ i : ℤ, l-i-1=l-1-i by intros; omega,
    show ∀ i : ℤ, l-i-2=l-2-i by intros; omega]

def coeff (i : Fin 7) : ℕ := ![1,3,6,7,6,3,1] i

theorem triple (f : ℕ → ℤ → ℝ) (step : ∀ n i, f (n+1) i=f n i+f n (i+1)+f n (i+2))
    (n : ℕ) : f (n+3) 0 = ∑ a : Fin 7, coeff a * f n a.val := by
  simp only [step,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,
    coeff, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  ring

theorem first3 (n m : ℕ) (l r : ℤ) :
    err (n+3) m l r = ∑ a : Fin 7, coeff a * err n m (l-a.val) (r-a.val) := by
  have H := triple (fun k i=>err k m (l-i) (r-i)) (by
    intro k i
    simpa only [sub_add_eq_sub_sub] using first k m (l-i) (r-i)) n
  simpa using H

theorem second3 (n m : ℕ) (l r : ℤ) :
    err n (m+3) l r = ∑ a : Fin 7, coeff a * err n m (l-a.val) r := by
  have H := triple (fun k i=>err n k (l-i) r) (by
    intro k i
    simpa only [sub_add_eq_sub_sub] using second n k (l-i) r) m
  simpa using H

end
end AliasMix
end

section
namespace AliasMix
open Finset
noncomputable section

theorem signalSum (r i : ℤ) : ∑ a : Fin 6, signal (r-a.val) i = 0 := by
  have fold (a : ℤ) : (i-(r-a)) % 6 = ((i-r)%6+a)%6 := by omega
  have low := Int.emod_nonneg (i-r) (by decide : (6:ℤ) ≠ 0)
  have high := Int.emod_lt_of_pos (i-r) (by decide : (0:ℤ) < 6)
  simp only [signal,fold,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  generalize (i-r)%6 = j at low high ⊢
  interval_cases j <;> norm_num

theorem errSum (n m : ℕ) (l r : ℤ) : ∑ a : Fin 6, err n m l (r-a.val) = 0 := by
  simp only [err,evalRange]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [←mul_assoc]
  rw [←mul_sum,signalSum,mul_zero]

def good (a b : Fin 7) : ℕ := if a.val < 6 ∧ a.val+b.val=6 then 1 else 0

def bad (a b : Fin 7) : ℕ := coeff a*coeff b-good a b

theorem splitWeight (a b : Fin 7) : coeff a * coeff b = bad a b + good a b := by
  revert a b
  decide

theorem badCount : (∑ a : Fin 7, ∑ b : Fin 7, bad a b) = 723 := by decide

theorem goodSum (n m : ℕ) (l r : ℤ) :
    (∑ a : Fin 7, ∑ b : Fin 7, (good a b:ℝ) * err n m (l-a.val-b.val) (r-a.val)) = 0 := by
  have H := errSum n m (l-6) r
  norm_num [good,Fin.sum_univ_succ,Fin.sum_univ_zero] at H ⊢
  convert H using 1; congr 1; ring_nf

theorem block (n m : ℕ) (l r : ℤ) :
    err (n+3) (m+3) l r =
      ∑ a : Fin 7, ∑ b : Fin 7, (bad a b:ℝ) * err n m (l-a.val-b.val) (r-a.val) := by
  rw [first3]
  simp_rw [second3,Finset.mul_sum,←mul_assoc,←Nat.cast_mul,splitWeight,
    Nat.cast_add,add_mul,sum_add_distrib]
  rw [goodSum,add_zero]

theorem boundedErr (n : ℕ) (l r : ℤ) : |err (3*n) (3*n) l r| ≤ 5*(723:ℝ)^n := by
  induction n generalizing l r with
  | zero =>
    simp only [Nat.mul_zero,err,evalZero,sub_zero,triPow,box,signal,pow_zero,mul_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [Nat.mul_succ,block]
    calc
      _ ≤ ∑ a : Fin 7, ∑ b : Fin 7, |(bad a b:ℝ) * err (3*n) (3*n) (l-a.val-b.val) (r-a.val)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : Fin 7, ∑ b : Fin 7, (bad a b:ℝ) * (5*(723:ℝ)^n) := by
        apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ih _ _) (Nat.cast_nonneg _)
      _ = _ := by
        simp_rw [←sum_mul]
        have cnt : (∑ a : Fin 7, ∑ b : Fin 7, (bad a b:ℝ)) = 723 := by exact_mod_cast badCount
        rw [cnt]
        ring

end
end AliasMix
end

section
namespace AliasMix
open Finset
noncomputable section

theorem centralConv (n m : ℕ) (l : ℤ) :
    evalTri n (fun i => triPow m (l-i)) = triPow (n+m) l := by
  induction n generalizing l with
  | zero => simp [evalZero]
  | succ n ih =>
    rw [evalStep,Nat.succ_add,tri_step]
    simp_rw [show ∀ i : ℤ, l-(i+1)=l-1-i by intros; omega,
      show ∀ i : ℤ, l-(i+2)=l-2-i by intros; omega, ih]

theorem aliasError (n : ℕ) (z : ℤ) :
    |6*J n ((n:ℤ)-1+z) - LocalTri.val (6*n) (6*z)| ≤ 5*(723:ℝ)^n := by
  let l := 6*(n:ℤ)+6*z
  have eq : err (3*n) (3*n) l 3 = 6*J n ((n:ℤ)-1+z) - LocalTri.val (6*n) (6*z) := by
    have center : LocalTri.val (6*n) (6*z) = evalTri (3*n) (fun i => triPow (3*n) (l-i)) := by
      rw [centralConv,show 3*n+3*n=6*n by omega]
      simp [LocalTri.val,l]
    rw [center,J_modSix,err,evalRange,evalRange,Finset.sum_filter,Finset.mul_sum,show 2*(3*n)=6*n by omega,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i % 6=3
    · have t : ((i:ℤ)-3)%6=0 := by omega
      simp [signal,h,t,l]
      ring
    · have t : ((i:ℤ)-3)%6≠0 := by omega
      simp [signal,h,t,l]
  rw [←eq]
  exact boundedErr n l 3

end
end AliasMix
end

section
namespace LocalTri
open Filter Topology

theorem poweredLimit {r : ℕ → ℝ} {m : ℕ → ℕ} {a c : ℝ}
    (loss : Tendsto (fun k : ℕ => ((k:ℝ)+1)*(1-r k)) atTop (𝓝 c))
    (load : Tendsto (fun k : ℕ => (m k:ℝ)/((k:ℝ)+1)) atTop (𝓝 a)) :
    Tendsto (fun k => (r k)^(m k)) atTop (𝓝 (Real.exp (-a*c))) := by
  have inv : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have small := loss.mul inv
  have pair (k : ℕ) : ((k:ℝ)+1)*(1-r k)*(1/((k:ℝ)+1))=1-r k := by
    field_simp
  simp only [pair,mul_zero] at small
  have unit : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_sub_cancel,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub small
  have pos := unit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have ht : ContinuousAt (dslope Real.log 1) 1 :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  have slope := ht.tendsto.comp unit
  have slOne : dslope Real.log 1 1=1 := by simp [dslope_same,Real.deriv_log]
  rw [slOne] at slope
  have all := Real.continuous_exp.continuousAt.tendsto.comp ((load.mul loss).mul slope).neg
  simp only [mul_one] at all
  rw [neg_mul]
  apply all.congr'
  filter_upwards [pos] with k hk
  have eq := sub_smul_dslope Real.log 1 (r k)
  simp only [smul_eq_mul,Real.log_one,sub_zero] at eq
  change Real.exp (-((m k:ℝ)/((k:ℝ)+1)*(((k:ℝ)+1)*(1-r k))*dslope Real.log 1 (r k))) = _
  rw [show -((m k:ℝ)/((k:ℝ)+1)*(((k:ℝ)+1)*(1-r k))*dslope Real.log 1 (r k))=
      (m k:ℝ)*((r k-1)*dslope Real.log 1 (r k)) by field_simp; ring,eq,mul_comm (m k:ℝ),
    ←Real.rpow_def_of_pos hk,Real.rpow_natCast]

theorem unfilteredLoss (z : ℤ) : Tendsto (fun n : ℕ => (n:ℝ)*
    (1-val (6*n) (6*z)/val (6*n) 0)) atTop (𝓝 ((9/2:ℝ)*(z:ℝ)^2)) := by
  have up : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n≤6*n by omega)) tendsto_id
  have base := (evenLoss (3*z.natAbs)).comp up
  have sym (n : ℕ) : val (6*n) (6*z) = val (6*n) ((2*(3*z.natAbs):ℕ):ℤ) := by
    cases z with
    | ofNat z => congr 1; simp; omega
    | negSucc z =>
      rw [show (Int.negSucc z).natAbs=z+1 from rfl,←centerSymm (6*n) (6*Int.negSucc z)]
      congr 1
      simp only [Int.natAbs_negSucc,Int.negSucc_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]; ring
  have h := base.const_mul (1/6:ℝ)
  convert h using 1
  · funext n
    change (n:ℝ)*(1-val (6*n) (6*z)/val (6*n) 0)=
      (1/6:ℝ)*(((6*n:ℕ):ℝ)*(1-weight (6*n) (2*(3*z.natAbs))))
    rw [sym]; unfold weight; push_cast; ring
  · congr 1
    cases z with
    | ofNat k =>
      change 9/2*(k:ℝ)^2=1/6*(3*((3*k:ℕ):ℝ)^2)
      push_cast; ring
    | negSucc k =>
      change 9/2*((Int.negSucc k : ℤ):ℝ)^2=1/6*(3*((3*(k+1):ℕ):ℝ)^2)
      rw [Int.cast_negSucc]; push_cast; ring

end LocalTri
end

section
namespace LocalTri
open Filter Topology

noncomputable def errAt (n : ℕ) (z : ℤ) :=
  (6*J n ((n:ℤ)-1+z)-val (6*n) (6*z))/val (6*n) 0

theorem errorBound (n : ℕ) (z : ℤ) :
    |errAt n z| ≤ 5*(12*(n:ℝ)+1)*(723/729:ℝ)^n := by
  let C := val (6*n) 0
  have pos : 0<C := centerPos _
  have cb := central_lower (6*n)
  rw [pow_mul] at cb
  push_cast at cb
  have cb' : (729:ℝ)^n ≤ (12*(n:ℝ)+1)*C := by
    rw [show (3:ℝ)^6=729 by norm_num] at cb
    rw [show 12*(n:ℝ)+1 = 2*(6*(n:ℝ))+1 by ring]
    exact cb
  have rel : 1/C ≤ (12*(n:ℝ)+1)/(729:ℝ)^n := by
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    simpa only [one_mul] using cb'
  unfold errAt
  rw [abs_div,abs_of_pos pos]
  calc
    _ ≤ (5*(723:ℝ)^n)*(1/C) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (AliasMix.aliasError n z) pos.le
    _ ≤ (5*(723:ℝ)^n)*((12*(n:ℝ)+1)/(729:ℝ)^n) :=
      mul_le_mul_of_nonneg_left rel (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem errLimits (z : ℤ) :
    Tendsto (fun n => errAt n z) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*errAt n z) atTop (𝓝 0) := by
  let r : ℝ := 723/729
  have hr : |r|<1 := by norm_num [r]
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤r by norm_num [r]) (by norm_num [r] : r<1)
  have h1 := tendsto_self_mul_const_pow_of_abs_lt_one hr
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  have first := (h1.const_mul 60).add (h0.const_mul 5)
  have second := (h2.const_mul 60).add (h1.const_mul 5)
  simp only [mul_zero,add_zero] at first second
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ first
    intro n
    calc
      _ ≤ _ := errorBound n z
      _ = _ := by dsimp only [r]; ring
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ second
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (errorBound n z) (Nat.cast_nonneg (α:=ℝ) n)
      _ = _ := by dsimp only [r]; ring

theorem localLoss (z : ℤ) : Tendsto
    (fun n : ℕ => (n:ℝ)*(1-J n ((n:ℤ)-1+z)/J n ((n:ℤ)-1)))
    atTop (𝓝 ((9/2:ℝ)*(z:ℝ)^2)) := by
  have top := ((unfilteredLoss z).add (errLimits 0).2).sub (errLimits z).2
  have bot := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).add (errLimits 0).1
  have lim := top.div bot (by norm_num)
  simp only [add_zero,sub_zero,div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change ((n:ℝ)*(1-val (6*n) (6*z)/val (6*n) 0)+n*errAt n 0-n*errAt n z)/
    (1+errAt n 0) = _
  have cp := centerPos (6*n)
  have jp := peakEntry_pos (n:=n) (by omega)
  have den : 1+errAt n 0=6*J n ((n:ℤ)-1)/val (6*n) 0 := by
    unfold errAt
    simp only [add_zero,mul_zero]
    field_simp
    ring
  rw [den]
  unfold errAt
  simp only [add_zero,mul_zero]
  field_simp
  ring

theorem profileLimit (extra : ℕ → ℕ) (a : ℝ)
    (load : Tendsto (fun k : ℕ => ((extra (k+1)+2:ℕ):ℝ) / ((k+1:ℕ):ℝ)) atTop (𝓝 a)) (z : ℤ) :
    Tendsto (fun k : ℕ =>
      (J (k+1) (((k+1:ℕ):ℤ)-1+z)/J (k+1) (((k+1:ℕ):ℤ)-1))^(extra (k+1)+2))
      atTop (𝓝 (LimitGauss.wgt ((9/2)*a) z)) := by
  rw [show LimitGauss.wgt ((9/2)*a) z = Real.exp (-a*((9/2)*(z:ℝ)^2)) by
    unfold LimitGauss.wgt
    congr 1
    ring]
  apply poweredLimit (m:=fun k => extra (k+1)+2)
  · have shifted := (localLoss z).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)*(1-J (k+1) (((k+1:ℕ):ℤ)-1+z)/J (k+1) (((k+1:ℕ):ℤ)-1))) atTop _ at shifted
    simpa only [Nat.cast_add,Nat.cast_one] using shifted
  · simpa only [Nat.cast_add,Nat.cast_one] using load

end LocalTri
end

section
namespace Read

noncomputable def profile (n m : ℕ) (z : ℤ) :=
  (J n ((n:ℤ)-1+z)/J n ((n:ℤ)-1))^m

noncomputable def symbol (n m : ℕ) (θ : ℝ) :=
  (∑' z : ℤ,profile n m z*Real.cos ((z:ℝ)*θ))/(∑' z : ℤ,profile n m z)

def rep (n : ℕ) (j : ZMod (2*n)) : ℤ := ((j+n).val:ℤ)-n

theorem repCast {n : ℕ} [NeZero (2*n)] (j : ZMod (2*n)) : (rep n j : ZMod (2*n))=j := by
  simp [rep]

theorem castRep {n : ℕ} [NeZero (2*n)] {z : ℤ} (low : -(n:ℤ) ≤ z) (high : z < n) :
    rep n (z : ZMod (2*n)) = z := by
  let a := (z+n).toNat
  have ae : (a:ℤ)=z+n := Int.toNat_of_nonneg (by omega)
  have bound : a<2*n := by omega
  have e : (z:ZMod (2*n))+n=(a:ZMod (2*n)) := by
    simpa only [Int.cast_add,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ZMod (2*n))) ae.symm
  rw [rep,e,ZMod.val_natCast_of_lt bound,ae]; omega

theorem powRep (n m : ℕ) (j : ZMod (2*n)) : peakPower n m j=profile n m (rep n j) := by
  unfold peakPower profile rep
  rw [show (n:ℤ)-1+((↑(j+n).val:ℤ)-n) = (↑(j+n).val:ℤ)-1 by omega]

theorem profileZero {n m : ℕ} (hm : 0 < m) (z : ℤ) (out : z < -(n:ℤ) ∨ (n:ℤ) ≤ z) :
    profile n m z=0 := by
  unfold profile
  rw [jVan n (t:=(n:ℤ)-1+z) (by omega),zero_div,zero_pow hm.ne']

private theorem sumRep {n : ℕ} [NeZero (2*n)] (f : ℤ → ℝ)
    (supp : ∀ z, z < -(n:ℤ) ∨ (n:ℤ) ≤ z → f z=0) :
    (∑ j : ZMod (2*n), f (rep n j)) = ∑' z : ℤ,f z := by
  classical
  let s := (Finset.univ : Finset (ZMod (2*n))).image (rep n)
  have inj : Function.Injective (rep n) := fun a b h => by
    simpa only [repCast] using congrArg (fun z : ℤ => (z:ZMod (2*n))) h
  rw [tsum_eq_sum (s:=s)]
  · exact (Finset.sum_image (fun _ _ _ _ e => inj e)).symm
  · intro z h
    apply supp
    by_contra! inside
    exact h (Finset.mem_image.mpr ⟨(z:ZMod (2*n)),Finset.mem_univ _,castRep inside.1 inside.2⟩)

theorem sumProfile {n m : ℕ} (hm : 0 < m) [NeZero (2*n)] : peakSum n m = ∑' z : ℤ,profile n m z := by
  unfold peakSum
  simp_rw [powRep]
  exact sumRep _ (profileZero hm)

end Read
end

section
namespace Read

open Filter
open scoped Topology

theorem cosSeriesBound {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) (θ : ℝ) :
    |(∑' z : ℤ, f z*Real.cos ((z:ℝ)*θ)) - (∑' z : ℤ, g z*Real.cos ((z:ℝ)*θ))| ≤
    ∑' z : ℤ, |f z-g z| := by
  let C := fun z : ℤ => Real.cos ((z:ℝ)*θ)
  have bd (v : ℝ) (z : ℤ) : ‖v*C z‖ ≤ ‖v‖ := by
    rw [norm_mul,Real.norm_eq_abs (C z)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have sc (w : ℤ → ℝ) (hw : Summable w) : Summable fun z => w z * C z :=
    hw.norm.of_norm_bounded fun z => bd _ z
  have sa : Summable fun z : ℤ => |f z-g z| := (hf.sub hg).norm
  change |(∑' z, f z*C z) - (∑' z, g z*C z)| ≤ _
  rw [←(sc f hf).tsum_sub (sc g hg)]
  simp_rw [←sub_mul]
  exact (norm_tsum_le_tsum_norm (sc _ (hf.sub hg)).norm).trans
    (Summable.tsum_le_tsum (fun z => bd _ z) (sc _ (hf.sub hg)).norm sa)

theorem profile_geom {n : ℕ} (hn : 0<n) (m : ℕ) (z : ℤ) :
    profile n m z ≤ (profile n m 1)^z.natAbs := by
  unfold profile
  rw [sub_add_cancel,←pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (div_nonneg (jNonneg ..) (jNonneg ..)) (peakRatio_geometric hn z) m

end Read
end

section
namespace LocalTri
open Filter Topology

theorem poweredAlong (φ : ℕ → ℕ) (up : Tendsto φ atTop atTop) {r : ℕ → ℝ} {m : ℕ → ℕ} {a c : ℝ}
    (loss : Tendsto (fun k : ℕ => (((φ k):ℝ)+1)*(1-r k)) atTop (𝓝 c))
    (load : Tendsto (fun k : ℕ => (m k:ℝ)/(((φ k):ℝ)+1)) atTop (𝓝 a)) :
    Tendsto (fun k => (r k)^(m k)) atTop (𝓝 (Real.exp (-a*c))) := by
  have inv : Tendsto (fun k : ℕ => 1/(((φ k):ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp up
  have small := loss.mul inv
  have pair (k : ℕ) : (((φ k):ℝ)+1)*(1-r k)*(1/(((φ k):ℝ)+1))=1-r k := by
    field_simp
  simp only [pair,mul_zero] at small
  have unit : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_sub_cancel,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub small
  have pos := unit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have ht : ContinuousAt (dslope Real.log 1) 1 :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  have slope := ht.tendsto.comp unit
  have slOne : dslope Real.log 1 1=1 := by simp [dslope_same,Real.deriv_log]
  rw [slOne] at slope
  have all := Real.continuous_exp.continuousAt.tendsto.comp ((load.mul loss).mul slope).neg
  simp only [mul_one] at all
  rw [neg_mul]
  apply all.congr'
  filter_upwards [pos] with k hk
  have eq := sub_smul_dslope Real.log 1 (r k)
  simp only [smul_eq_mul,Real.log_one,sub_zero] at eq
  change Real.exp (-((m k:ℝ)/(((φ k):ℝ)+1)*((((φ k):ℝ)+1)*(1-r k))*dslope Real.log 1 (r k))) = _
  rw [show -((m k:ℝ)/(((φ k):ℝ)+1)*((((φ k):ℝ)+1)*(1-r k))*dslope Real.log 1 (r k))=
      (m k:ℝ)*((r k-1)*dslope Real.log 1 (r k)) by field_simp; ring,eq,mul_comm (m k:ℝ),
    ←Real.rpow_def_of_pos hk,Real.rpow_natCast]

end LocalTri

namespace Read
open Filter Topology

theorem uniformAlong (φ : ℕ → ℕ) {v : ℝ} (hv : 0<v) (m : ℕ → ℕ)
    (point : ∀ z : ℤ, Tendsto (fun k => profile (φ k+1) (m k) z) atTop
      (𝓝 (LimitGauss.wgt v z))) :
    ∀ ε>0, ∀ᶠ k in atTop, ∀ θ : ℝ,
    |symbol (φ k+1) (m k) θ - LimitGauss.sym v θ| ≤ ε := by
  let H := fun k z => profile (φ k+1) (m k) z
  let W := LimitGauss.wgt v
  let T := fun k => ∑' z : ℤ, H k z
  let B := ∑' z : ℤ, W z
  have Wpos (z : ℤ) : 0 < W z := Real.exp_pos _
  have W0 : W 0=1 := by simp [W,LimitGauss.wgt]
  have W1 : W 1<1 := by simpa [W,LimitGauss.wgt] using hv
  have WS : Summable W := LimitGauss.summableWeight hv
  have b1 : 1 ≤ B := W0 ▸ WS.le_tsum 0 fun z _ => (Wpos z).le
  have Hnon (k : ℕ) (z : ℤ) : 0 ≤ H k z :=
    pow_nonneg (div_nonneg (jNonneg ..) (jNonneg ..)) _
  have H0 (k : ℕ) : H k 0=1 := by
    change (J (φ k+1) (_+0)/J (φ k+1) _)^(m k)=1
    rw [add_zero,div_self (peakEntry_pos (Nat.zero_lt_succ (φ k))).ne', one_pow]
  let ρ := (W 1+1)/2
  have rL : W 1 < ρ := by dsimp [ρ]; linarith
  have r1 : ρ<1 := by dsimp [ρ]; linarith
  have rn : 0≤ρ := (Wpos 1).le.trans rL.le
  let G := fun z : ℤ => ρ^z.natAbs
  have GS : Summable G := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [G] using summable_geometric_of_lt_one rn r1
  have bound : ∀ᶠ k in atTop, ∀ z, H k z ≤ G z := by
    filter_upwards [(point 1).eventually_lt_const rL] with k hk z
    exact (profile_geom (Nat.zero_lt_succ (φ k)) (m k) z).trans
      (pow_le_pow_left₀ (Hnon k 1) hk.le z.natAbs)
  have tsumLim : Tendsto T atTop (𝓝 B) := by
    apply tendsto_tsum_of_dominated_convergence GS point
    filter_upwards [bound] with k hk z
    change ‖H k z‖ ≤ G z
    rw [Real.norm_eq_abs,abs_of_nonneg (Hnon k z)]
    exact hk z
  have Hsum : ∀ᶠ k in atTop, Summable (H k) := by
    filter_upwards [bound] with k hk
    apply GS.of_norm_bounded
    intro z
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Hnon k z)] using hk z
  have mass : ∀ᶠ k in atTop, 1≤T k := by
    filter_upwards [Hsum] with k hS
    exact H0 k ▸ hS.le_tsum 0 (fun z _ => Hnon k z)
  let d := fun k z => |H k z/T k-W z/B|
  have dl : Tendsto (fun k => ∑' z : ℤ, d k z) atTop (𝓝 0) := by
    have iz (z : ℤ) : Tendsto (fun k => d k z) atTop (𝓝 (0:ℝ)) := by
      have lim : Tendsto (fun k => H k z/T k - W z/B) atTop (𝓝 (W z/B-W z/B)) :=
        ((point z).div tsumLim (by linarith : B≠0)).sub tendsto_const_nhds
      simpa only [sub_self,abs_zero] using lim.abs
    have db : ∀ᶠ k in atTop, ∀ z, ‖d k z‖ ≤ G z+W z := by
      filter_upwards [bound,mass] with k hk mt z
      have t0 : 0 ≤ T k := zero_le_one.trans mt
      have b0 : 0 ≤ B := zero_le_one.trans b1
      change ‖|H k z/T k-W z/B|‖ ≤ _
      rw [Real.norm_eq_abs,abs_abs]
      calc
        _ ≤ |H k z/T k|+|W z/B| := abs_sub _ _
        _ ≤ G z+W z := by
          rw [abs_of_nonneg (div_nonneg (Hnon k z) t0),abs_of_nonneg (div_nonneg (Wpos z).le b0)]
          exact add_le_add ((div_le_self (Hnon k z) mt).trans (hk z)) (div_le_self (Wpos z).le b1)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (GS.add WS) iz db
  intro ε hε
  filter_upwards [dl.eventually_lt_const hε,Hsum] with k dk hs θ
  apply le_trans _ dk.le
  have cosbd := cosSeriesBound (hs.div_const (T k)) (WS.div_const B) θ
  simpa only [div_mul_eq_mul_div,tsum_div_const,symbol,LimitGauss.sym,H,W,T,B,d] using cosbd

end Read
end

section
namespace Regime
open Filter Topology

noncomputable def load (extra : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((extra (k+1)+2:ℕ):ℝ)/((k+1:ℕ):ℝ)

noncomputable def rate (extra : ℕ → ℕ) (k : ℕ) : ℝ :=
  |Read.symbol (k+1) (extra (k+1)+2) Real.pi|

theorem shapeAlong (extra φ : ℕ → ℕ) (up : Tendsto φ atTop atTop) (a : ℝ)
    (ha : Tendsto (load extra ∘ φ) atTop (𝓝 a)) (z : ℤ) :
    Tendsto (fun k => Read.profile (φ k+1) (extra (φ k+1)+2) z)
      atTop (𝓝 (LimitGauss.wgt ((9/2)*a) z)) := by
  rw [show LimitGauss.wgt ((9/2)*a) z=Real.exp (-a*((9/2)*(z:ℝ)^2)) by
    unfold LimitGauss.wgt
    congr 1
    ring]
  apply LocalTri.poweredAlong φ up (m:=fun k => extra (φ k+1)+2)
  · have h := (LocalTri.localLoss z).comp ((tendsto_add_atTop_nat 1).comp up)
    change Tendsto (fun k : ℕ => ((φ k+1:ℕ):ℝ)*(1-J (φ k+1) (((φ k+1:ℕ):ℤ)-1+z)/J (φ k+1) (((φ k+1:ℕ):ℤ)-1))) atTop _ at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  · simpa only [Function.comp_def,load,Nat.cast_add,Nat.cast_one] using ha

theorem midAlong (extra φ : ℕ → ℕ) (up : Tendsto φ atTop atTop) {a : ℝ} (ap : 0<a)
    (ha : Tendsto (load extra ∘ φ) atTop (𝓝 a)) :
    Tendsto (rate extra ∘ φ) atTop (𝓝 |LimitGauss.sym ((9/2)*a) Real.pi|) := by
  have hv : 0 < (9/2:ℝ)*a := by positivity
  have h := Read.uniformAlong φ hv (fun k => extra (φ k+1)+2) (shapeAlong extra φ up a ha)
  have spot : Tendsto (fun k => Read.symbol (φ k+1) (extra (φ k+1)+2) Real.pi) atTop
      (𝓝 (LimitGauss.sym ((9/2)*a) Real.pi)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [h (ε/2) (by positivity)] with k hk
    exact (hk Real.pi).trans_lt (by linarith)
  exact spot.abs

end Regime
end

section
namespace EndRegime

theorem parityCos (z : ℤ) : Real.cos ((z:ℝ)*Real.pi) = (-1:ℝ)^z.natAbs := by
  cases z with
  | ofNat n => simpa using Real.cos_nat_mul_pi n
  | negSucc n =>
    have e : ((Int.negSucc n : ℤ):ℝ) = -((n+1:ℕ):ℝ) := by push_cast; ring
    rw [e,neg_mul,Real.cos_neg,Real.cos_nat_mul_pi]
    rfl

noncomputable def theta (a : ℝ) : ℝ :=
  let g := fun z : ℤ => Real.exp (-(9/2:ℝ)*a*(z:ℝ)^2)
  |∑' z : ℤ, (-1:ℝ)^z.natAbs*g z| / ∑' z : ℤ, g z

theorem symPi_lt_one {v : ℝ} (hv : 0<v) : LimitGauss.sym v Real.pi < 1 := by
  let f (z : ℤ) := LimitGauss.wgt v z * Real.cos ((z:ℝ)*Real.pi)
  have nonnegative (z : ℤ) : 0 < LimitGauss.wgt v z := Real.exp_pos _
  have fs : Summable f := (LimitGauss.summableWeight hv).of_norm_bounded (by
    intro z
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_pos (nonnegative z)]
    exact mul_le_of_le_one_right (nonnegative z).le (Real.abs_cos_le_one _))
  have lower (z : ℤ) : f z ≤ LimitGauss.wgt v z :=
    mul_le_of_le_one_right (nonnegative z).le (Real.cos_le_one _)
  have strict : f 1 < LimitGauss.wgt v 1 := by
    simp only [f,Int.cast_one,one_mul,Real.cos_pi,mul_neg_one]
    linarith [nonnegative 1]
  have total := Summable.tsum_lt_tsum lower strict fs (LimitGauss.summableWeight hv)
  have W := (LimitGauss.summableWeight hv).tsum_pos (fun z => (nonnegative z).le) 0 (nonnegative 0)
  exact (div_lt_one W).mpr total

theorem theta_eq {a : ℝ} (ha : 0<a) : theta a = LimitGauss.sym ((9/2:ℝ)*a) Real.pi := by
  let v : ℝ := (9/2)*a
  have hv : 0<v := by dsimp [v]; positivity
  have eq : (fun z : ℤ => (-1:ℝ)^z.natAbs * Real.exp (-(9/2:ℝ)*a*(z:ℝ)^2)) =
      fun z : ℤ => LimitGauss.wgt v z * Real.cos ((z:ℝ)*Real.pi) := by
    funext z
    simp only [parityCos,LimitGauss.wgt,v,neg_mul]
    ring
  have W : 0 < ∑' z : ℤ, LimitGauss.wgt v z :=
    (LimitGauss.summableWeight hv).tsum_pos (fun z => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have pos := LimitGauss.sym_pos hv Real.pi
  unfold LimitGauss.sym at pos
  have N := (div_pos_iff_of_pos_right W).mp pos
  dsimp only [theta]
  rw [eq,abs_of_pos N]
  simp only [LimitGauss.sym,LimitGauss.wgt,v,neg_mul]

theorem theta_abs {a : ℝ} (ha : 0<a) : theta a = |LimitGauss.sym ((9/2:ℝ)*a) Real.pi| := by
  rw [theta_eq ha,abs_of_pos (LimitGauss.sym_pos (by positivity) _)]

theorem theta_between {a : ℝ} (ha : 0<a) : 0<theta a ∧ theta a<1 := by
  rw [theta_eq ha]
  exact ⟨LimitGauss.sym_pos (by positivity) _,symPi_lt_one (by positivity)⟩

end EndRegime
end

section
namespace EndRegime
open Filter
open scoped Topology

theorem topOrFinite {u : ℕ → ℝ} {c : ℝ} (hc : ∀ n, c ≤ u n) :
    Tendsto u atTop atTop ∨
      ∃ a : ℝ, c ≤ a ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  by_cases ht : Tendsto u atTop atTop
  · exact Or.inl ht
  right
  rw [tendsto_atTop] at ht
  obtain ⟨b,hb⟩ := not_forall.mp ht
  have bounded : ∃ᶠ n in atTop, u n ∈ Set.Icc c b :=
    (not_eventually.mp hb).mono fun n hn => ⟨hc n,(lt_of_not_ge hn).le⟩
  obtain ⟨a,ha,φ,mono,lim⟩ := isCompact_Icc.tendsto_subseq' bounded
  exact ⟨a,ha.1,φ,mono,lim⟩

theorem endpoints {load response : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ load k)
    (zero : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (load ∘ φ) atTop (𝓝 0) →
      Tendsto (response ∘ φ) atTop (𝓝 0))
    (top : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (load ∘ φ) atTop atTop →
      Tendsto (response ∘ φ) atTop (𝓝 1))
    (mid : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a : ℝ, 0 < a →
      Tendsto (load ∘ φ) atTop (𝓝 a) →
        ∃ b : ℝ, 0 < b ∧ b < 1 ∧ Tendsto (response ∘ φ) atTop (𝓝 b)) :
    (Tendsto response atTop (𝓝 0) ↔ Tendsto load atTop (𝓝 0)) ∧
      (Tendsto response atTop (𝓝 1) ↔ Tendsto load atTop atTop) := by
  refine ⟨⟨?_,zero id strictMono_id⟩,⟨?_,top id strictMono_id⟩⟩
  · intro hr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [Real.dist_eq,sub_zero,abs_of_nonneg (nonneg _)]
    by_contra h
    have occurs : ∃ᶠ n in atTop, ε ≤ load n :=
      (not_eventually.mp h).mono fun _ hn => le_of_not_gt hn
    obtain ⟨φ,hφ,above⟩ := extraction_of_frequently_atTop occurs
    rcases topOrFinite (u:=load ∘ φ) above with ht | ⟨a,ha,ψ,hψ,hl⟩
    · have eq := tendsto_nhds_unique (hr.comp hφ.tendsto_atTop) (top φ hφ ht)
      norm_num at eq
    · obtain ⟨b,bp,_,br⟩ := mid (φ ∘ ψ) (hφ.comp hψ) a (hε.trans_le ha) hl
      exact bp.ne' (tendsto_nhds_unique br (hr.comp (hφ.comp hψ).tendsto_atTop))
  · intro hr
    rcases topOrFinite nonneg with ht | ⟨a,ha,φ,hφ,hl⟩
    · exact ht
    rcases ha.eq_or_lt with rfl | ap
    · have eq := tendsto_nhds_unique (zero φ hφ hl) (hr.comp hφ.tendsto_atTop)
      norm_num at eq
    · obtain ⟨b,_,bl,br⟩ := mid φ hφ a ap hl
      exact (bl.ne (tendsto_nhds_unique br (hr.comp hφ.tendsto_atTop))).elim

end EndRegime
end

section
namespace Old

section

abbrev bot (h i : ℕ) : ℕ := 1 + i * (h+1)

lemma bot_succ (h i : ℕ) : bot h (i+1) = bot h i + h + 1 := by unfold bot; ring

lemma bot_mono {h i j : ℕ} (hij : i < j) : bot h i + h + 1 ≤ bot h j := by
  unfold bot
  have : (i+1) * (h+1) ≤ j * (h+1) := Nat.mul_le_mul_right _ hij
  nlinarith

lemma row_split {h m y : ℕ} (h0 : 0 < y) (hY : y < bot h m) :
    (y-1)/(h+1) < m ∧ (y-1)%(h+1) ≤ h ∧ y = bot h ((y-1)/(h+1)) + (y-1)%(h+1) := by
  have hpos : 0 < h+1 := by omega
  refine ⟨?_, by have := Nat.mod_lt (y-1) hpos; omega, ?_⟩
  · unfold bot at hY
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  · unfold bot; have := Nat.div_add_mod (y-1) (h+1); rw [mul_comm] at this; omega

lemma row_unique {h i j i' j' : ℕ} (hj : j ≤ h) (hj' : j' ≤ h) (e : bot h i + j = bot h i' + j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma row_of_block {h m i j : ℕ} (hi : i < m) (hj : j ≤ h) :
    0 < bot h i + j ∧ bot h i + j < bot h m ∧
    (bot h i + j - 1)/(h+1) = i ∧ (bot h i + j - 1)%(h+1) = j := by
  have hm := bot_mono (h := h) hi
  have hpos : 0 < h+1 := by omega
  have e : bot h i + j - 1 = j + (h+1) * i := by unfold bot; ring_nf; omega
  refine ⟨by unfold bot; omega, by omega, ?_, ?_⟩
  · rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]; simp
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma interior_iff {h m y : ℕ} (hy : y ≤ bot h m) :
    (∃ i < m, bot h i < y ∧ y < bot h i + h) ↔
      (0 < y ∧ y < bot h m ∧ 0 < (y-1)%(h+1) ∧ (y-1)%(h+1) < h) := by
  constructor
  · rintro ⟨i, hi, a, b⟩
    obtain ⟨_, _, e1, e2⟩ := row_of_block (h := h) (m := m) (j := y - bot h i) hi (by omega)
    have hy' : bot h i + (y - bot h i) = y := by omega
    rw [hy'] at e1 e2
    have := bot_mono (h := h) hi
    refine ⟨by unfold bot at a; omega, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d⟩
    obtain ⟨hi, _, e⟩ := row_split (h := h) a b
    exact ⟨_, hi, by omega, by omega⟩

end

section

def step (a b : Fin 3) : ℤ := if (a.val+1) % 3 = b.val then 1 else -1

def live (h m x y : ℕ) : Prop := ∀ i < m, ¬ (x=2 ∧ bot h i < y ∧ y < bot h i+h)

def OKG (n m : ℕ) (nm : ℕ → ℕ) (t : ℕ) (c : ℕ → ℕ → Fin 3) : Prop :=
  let h := 3*n
  let Y := bot h m
  (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live h m x y → c x y = 0) ∧
      (live h m x y → (x < 4 → live h m (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live h m x (y+1) → c x y ≠ c x (y+1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bot h i) = b ∧ c x (bot h i+h) = u) ∧
  (∀ i < m,
      let y := bot h i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*((2*n : ℕ) : Int)) = (6*((n : Int) - (nm i : Int) + (t : Int))) % (6*((2*n : ℕ) : Int)))

def IsLad (h : ℕ) (g : Fin (h+1) → Fin 3 × Fin 3) : Prop :=
  (∀ y, (g y).1 ≠ (g y).2) ∧
  (∀ y : Fin h, (g y.castSucc).1 ≠ (g y.succ).1 ∧ (g y.castSucc).2 ≠ (g y.succ).2) ∧
  g 0 = (0, 1) ∧ g (Fin.last h) = (1, 0)

def hgt (h : ℕ) (g : Fin (h+1) → Fin 3 × Fin 3) : ℤ :=
  ∑ y : Fin h, step (g y.castSucc).1 (g y.succ).1

def pairSet : Finset (Fin 3 × Fin 3) := {(0,1), (0,2), (2,1)}

abbrev Lad (h : ℕ) := Fin (h+1) → Fin 3 × Fin 3

def LadOK (n : ℕ) (r : ℤ) (LR : Lad (3*n) × Lad (3*n)) : Prop :=
  IsLad (3*n) LR.1 ∧ IsLad (3*n) LR.2 ∧
    (hgt (3*n) LR.2 - hgt (3*n) LR.1) % (12*(n : ℤ)) = (6*r) % (12*(n : ℤ))

abbrev Data (n m : ℕ) := (Fin (m+1) → Fin 3 × Fin 3) × (Fin m → Lad (3*n) × Lad (3*n))

def Valid (n m : ℕ) (r : ℕ → ℤ) (D : Data n m) : Prop :=
  (∀ k, D.1 k ∈ pairSet) ∧ ∀ i : Fin m, LadOK n (r i.val) (D.2 i)

def urow (h k : ℕ) : ℕ := if k = 0 then 0 else bot h (k-1) + h

def enc (n m : ℕ) (c : ℕ → ℕ → Fin 3) : Data n m :=
  (fun k => (c 2 (urow (3*n) k.val), c 2 (bot (3*n) k.val)),
   fun i => (fun j => (c 1 (bot (3*n) i.val + j.val), c 0 (bot (3*n) i.val + j.val)),
             fun j => (c 3 (bot (3*n) i.val + j.val), c 4 (bot (3*n) i.val + j.val))))

lemma live_ne2 {h m x y : ℕ} (hx : x ≠ 2) : live h m x y := fun i _ ⟨e, _⟩ => hx e

lemma live_edge {h m i : ℕ} (hi : i ≤ m) : live h m 2 (bot h i) := by
  rintro i' hi' ⟨-, a, b⟩
  rcases lt_trichotomy i' i with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma live_top {h m i : ℕ} : live h m 2 (bot h i + h) := by
  rintro i' hi' ⟨-, a, b⟩
  rcases lt_trichotomy i' i with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma live_zero {h m : ℕ} : live h m 2 0 := by
  rintro i' _ ⟨-, a, -⟩; omega

lemma step_cancel (a : Fin 3) (ha : a ≠ 0) : step 0 a + step a 0 = 0 := by
  revert ha; fin_cases a <;> decide

lemma step_cancel1 (a : Fin 3) (ha : a ≠ 1) : step 1 a + step a 1 = 0 := by
  revert ha; fin_cases a <;> decide

end

section

lemma pair_mem : ∀ a b : Fin 3, a ≠ 1 → b ≠ 0 → a ≠ b → (a, b) ∈ pairSet := by decide

lemma urow_succ (h k : ℕ) : urow h k + 1 = bot h k := by
  unfold urow; split_ifs with hk
  · subst hk; simp [bot]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    simp [bot_succ]

lemma bot_le_Y {h i m : ℕ} (hi : i ≤ m) : bot h i ≤ bot h m := by
  rcases Nat.lt_or_ge i m with c | c
  · have := bot_mono (h := h) c; omega
  · rw [show i = m by omega]

lemma sum_fin_range (h : ℕ) (f : ℕ → ℤ) : ∑ y : Fin h, f y.val = ∑ j ∈ Finset.range h, f j :=
  Fin.sum_univ_eq_sum_range f h

section enc
variable {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c : ℕ → ℕ → Fin 3}

lemma bnd (H : OKG n m nm t c) {x : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) :
    c x 0 = (if x=0 ∨ x=4 then 0 else 1) ∧ c x (bot (3*n) m) = (if x=0 ∨ x=4 then 1 else 0) ∧
    ∀ i < m, c x (bot (3*n) i) = (if x=0 ∨ x=4 then 1 else 0) ∧
      c x (bot (3*n) i + 3*n) = (if x=0 ∨ x=4 then 0 else 1) := H.2.1 x hx h2

lemma brow (H : OKG n m nm t c) {x i : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) (hi : i ≤ m) :
    c x (bot (3*n) i) = (if x=0 ∨ x=4 then 1 else 0) := by
  rcases Nat.lt_or_ge i m with c' | c'
  · exact ((bnd H hx h2).2.2 i c').1
  · rw [show i = m by omega]; exact (bnd H hx h2).2.1

lemma urow_val (H : OKG n m nm t c) {x k : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) (hk : k ≤ m) :
    c x (urow (3*n) k) = (if x=0 ∨ x=4 then 0 else 1) := by
  by_cases h0 : k = 0
  · simp only [urow, h0, if_true]; exact (bnd H hx h2).1
  · simp only [urow, h0, if_false]; exact ((bnd H hx h2).2.2 (k-1) (by omega)).2

lemma hor (H : OKG n m nm t c) {x y : ℕ} (hx : x < 4) (hy : y ≤ bot (3*n) m)
    (l1 : live (3*n) m x y) (l2 : live (3*n) m (x+1) y) : c x y ≠ c (x+1) y :=
  ((H.1 x (by omega) y hy).2 l1).1 hx l2

lemma ver (H : OKG n m nm t c) {x y : ℕ} (hx : x ≤ 4) (hy : y < bot (3*n) m)
    (l1 : live (3*n) m x y) (l2 : live (3*n) m x (y+1)) : c x y ≠ c x (y+1) :=
  ((H.1 x hx y (by omega)).2 l1).2 hy l2

lemma enc_pair (H : OKG n m nm t c) (k : Fin (m+1)) : (enc n m c).1 k ∈ pairSet := by
  have hk := k.isLt
  have hu1 := urow_val H (x := 1) (by omega) (by omega) (k := k.val) (by omega)
  have hu3 := urow_val H (x := 3) (by omega) (by omega) (k := k.val) (by omega)
  have hb1 := brow H (x := 1) (by omega) (by omega) (i := k.val) (by omega)
  have hb3 := brow H (x := 3) (by omega) (by omega) (i := k.val) (by omega)
  simp at hu1 hu3 hb1 hb3
  have es := urow_succ (3*n) k.val
  have hbY := bot_le_Y (h := 3*n) (i := k.val) (m := m) (by omega)
  have lu : live (3*n) m 2 (urow (3*n) k.val) := by
    unfold urow; split_ifs; exacts [live_zero, live_top]
  have lb : live (3*n) m 2 (bot (3*n) k.val) := live_edge (by omega)
  have a1 := hor H (x := 1) (y := urow (3*n) k.val) (by omega) (by omega) (live_ne2 (by omega)) lu
  have b1 := hor H (x := 1) (y := bot (3*n) k.val) (by omega) hbY (live_ne2 (by omega)) lb
  have v := ver H (x := 2) (y := urow (3*n) k.val) (by omega) (by omega) lu (by rw [es]; exact lb)
  rw [es] at v
  simp only [enc]
  apply pair_mem
  · rw [hu1] at a1; exact Ne.symm a1
  · rw [hb1] at b1; exact Ne.symm b1
  · exact v

lemma enc_lad (H : OKG n m nm t c) (i : Fin m) :
    LadOK n ((n : ℤ) - nm i.val + t) ((enc n m c).2 i) := by
  have hi := i.isLt
  have hm := bot_mono (h := 3*n) hi
  set y0 := bot (3*n) i.val with hy0
  have inblk : ∀ j ≤ 3*n, y0 + j ≤ bot (3*n) m := fun j hj => by omega
  have lad : ∀ (a b : ℕ), (a = 1 ∧ b = 0 ∨ a = 3 ∧ b = 4) →
      IsLad (3*n) (fun j : Fin (3*n+1) => (c a (y0 + j.val), c b (y0 + j.val))) := by
    intro a b hab
    have ha : a ≤ 4 ∧ a ≠ 2 := by omega
    have hb : b ≤ 4 ∧ b ≠ 2 := by omega
    refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Ne.symm (hor H (x := 0) (by omega) (inblk _ (by omega)) (live_ne2 (by omega)) (live_ne2 (by omega)))
      · exact hor H (x := 3) (by omega) (inblk _ (by omega)) (live_ne2 (by omega)) (live_ne2 (by omega))
    · have hj := j.isLt
      simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [← add_assoc]
      exact ⟨ver H ha.1 (by omega) (live_ne2 ha.2) (live_ne2 ha.2),
             ver H hb.1 (by omega) (live_ne2 hb.2) (live_ne2 hb.2)⟩
    · simp only [Fin.val_zero, add_zero]
      rw [((bnd H ha.1 ha.2).2.2 _ hi).1, ((bnd H hb.1 hb.2).2.2 _ hi).1]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [Fin.val_last]
      rw [((bnd H ha.1 ha.2).2.2 _ hi).2, ((bnd H hb.1 hb.2).2.2 _ hi).2]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨lad 1 0 (Or.inl ⟨rfl, rfl⟩), lad 3 4 (Or.inr ⟨rfl, rfl⟩), ?_⟩
  have R := H.2.2 i.val hi
  simp only at R

  have b1 := ((bnd H (x := 1) (by omega) (by omega)).2.2 _ hi)
  have b3 := ((bnd H (x := 3) (by omega) (by omega)).2.2 _ hi)
  simp at b1 b3
  have l0 : live (3*n) m 2 y0 := live_edge (by omega)
  have lt : live (3*n) m 2 (y0 + 3*n) := live_top
  have c2b : c 2 y0 ≠ 0 := by
    have := hor H (x := 1) (y := y0) (by omega) (by omega) (live_ne2 (by omega)) l0
    rw [b1.1] at this; exact Ne.symm this
  have c2t : c 2 (y0 + 3*n) ≠ 1 := by
    have := hor H (x := 1) (y := y0 + 3*n) (by omega) (by omega) (live_ne2 (by omega)) lt
    rw [b1.2] at this; exact Ne.symm this
  have hz : (∑ x ∈ Finset.range 2, (step (c (1+x) y0) (c (2+x) y0) -
      step (c (1+x) (y0+3*n)) (c (2+x) (y0+3*n)))) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    rw [b1.1, b3.1, b1.2, b3.2]
    have e1 := step_cancel _ c2b
    have e2 := step_cancel1 _ c2t
    linarith
  rw [hz, zero_add] at R
  simp only [enc, hgt, Fin.coe_castSucc, Fin.val_succ]
  rw [sum_fin_range (3*n) (fun j => step (c 3 (y0 + j)) (c 3 (y0 + (j+1)))),
      sum_fin_range (3*n) (fun j => step (c 1 (y0 + j)) (c 1 (y0 + (j+1)))),
      ← Finset.sum_sub_distrib]
  simp only [← add_assoc]
  have e : (6 * ((2*n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
  rw [e] at R
  rw [R]

end enc
end

section

section dec
variable {n m : ℕ}

def PP (D : Data n m) (k : ℕ) : Fin 3 × Fin 3 := if hk : k < m+1 then D.1 ⟨k, hk⟩ else (0, 0)
def LL (D : Data n m) (i j : ℕ) : Fin 3 × Fin 3 :=
  if hi : i < m then (if hj : j < 3*n+1 then (D.2 ⟨i, hi⟩).1 ⟨j, hj⟩ else (0, 0)) else (0, 0)
def RR (D : Data n m) (i j : ℕ) : Fin 3 × Fin 3 :=
  if hi : i < m then (if hj : j < 3*n+1 then (D.2 ⟨i, hi⟩).2 ⟨j, hj⟩ else (0, 0)) else (0, 0)

def rowU (a : Fin 3) (x : ℕ) : Fin 3 := if x = 0 ∨ x = 4 then 0 else if x = 2 then a else 1
def rowB (b : Fin 3) (x : ℕ) : Fin 3 := if x = 0 ∨ x = 4 then 1 else if x = 2 then b else 0

def cellB (D : Data n m) (i j x : ℕ) : Fin 3 :=
  if x = 0 then (LL D i j).2 else if x = 1 then (LL D i j).1 else
  if x = 2 then (if j = 0 then (PP D i).2 else if j = 3*n then (PP D (i+1)).1 else 0) else
  if x = 3 then (RR D i j).1 else (RR D i j).2

def dec (D : Data n m) (x y : ℕ) : Fin 3 :=
  if y = 0 then rowU (PP D 0).1 x else if y = bot (3*n) m then rowB (PP D m).2 x else
  cellB D ((y-1)/(3*n+1)) ((y-1)%(3*n+1)) x

lemma dec_zero (D : Data n m) (x : ℕ) : dec D x 0 = rowU (PP D 0).1 x := by simp [dec]

lemma dec_Y (D : Data n m) (x : ℕ) : dec D x (bot (3*n) m) = rowB (PP D m).2 x := by
  simp [dec, bot]

lemma dec_blk (D : Data n m) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) (x : ℕ) :
    dec D x (bot (3*n) i + j) = cellB D i j x := by
  obtain ⟨a, b, e1, e2⟩ := row_of_block (h := 3*n) hi hj
  simp only [dec, show bot (3*n) i + j ≠ 0 by omega, show bot (3*n) i + j ≠ bot (3*n) m by omega,
    if_false, e1, e2]

lemma LL_eq (D : Data n m) (i : Fin m) (j : Fin (3*n+1)) : LL D i.val j.val = (D.2 i).1 j := by
  simp [LL, i.isLt, j.isLt]
lemma RR_eq (D : Data n m) (i : Fin m) (j : Fin (3*n+1)) : RR D i.val j.val = (D.2 i).2 j := by
  simp [RR, i.isLt, j.isLt]
lemma PP_eq (D : Data n m) (k : Fin (m+1)) : PP D k.val = D.1 k := by simp [PP, k.isLt]

lemma enc_dec (hn : 1 ≤ n) (D : Data n m) : enc n m (dec D) = D := by
  obtain ⟨P, L⟩ := D
  ext k
  ·
    simp only [enc]
    by_cases h0 : k.val = 0
    · simp only [urow, h0, if_true, dec_zero, rowU]; simp
      rw [show (0:ℕ) = (k : Fin (m+1)).val from h0.symm, PP_eq]
    · have hk := k.isLt
      simp only [urow, h0, if_false]
      rw [dec_blk _ (by omega) le_rfl]
      simp only [cellB]; simp [show 3*n ≠ 0 by omega]
      rw [show k.val - 1 + 1 = k.val by omega, PP_eq]
  · simp only [enc]
    have hk := k.isLt
    rcases Nat.lt_or_ge k.val m with c | c
    · have := dec_blk (P, L) c (j := 0) (by omega) 2
      rw [add_zero] at this; rw [this]; simp [cellB, PP_eq]
    · have e := PP_eq (P, L) k
      simp only [show (k : ℕ) = m by omega] at e
      rw [show k.val = m by omega, dec_Y]; simp [rowB, e]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, LL_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, LL_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, RR_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, RR_eq]

end dec
end

section

lemma PP_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {k : ℕ} (hk : k ≤ m) :
    PP (enc n m c) k = (c 2 (urow (3*n) k), c 2 (bot (3*n) k)) := by
  simp [PP, show k < m+1 by omega, enc]

lemma LL_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) :
    LL (enc n m c) i j = (c 1 (bot (3*n) i + j), c 0 (bot (3*n) i + j)) := by
  simp [LL, hi, show j < 3*n+1 by omega, enc]

lemma RR_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) :
    RR (enc n m c) i j = (c 3 (bot (3*n) i + j), c 4 (bot (3*n) i + j)) := by
  simp [RR, hi, show j < 3*n+1 by omega, enc]

lemma rowU_ne2 {a : Fin 3} {x : ℕ} (h2 : x ≠ 2) : rowU a x = if x = 0 ∨ x = 4 then 0 else 1 := by
  simp [rowU, h2]
lemma rowB_ne2 {b : Fin 3} {x : ℕ} (h2 : x ≠ 2) : rowB b x = if x = 0 ∨ x = 4 then 1 else 0 := by
  simp [rowB, h2]

lemma dec_enc {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c : ℕ → ℕ → Fin 3} (hn : 1 ≤ n)
    (H : OKG n m nm t c) {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ bot (3*n) m) :
    dec (enc n m c) x y = c x y := by
  by_cases y0 : y = 0
  · subst y0; rw [dec_zero, PP_enc c (Nat.zero_le _)]
    by_cases h2 : x = 2
    · subst h2; simp [rowU, urow]
    · rw [rowU_ne2 h2, (bnd H hx h2).1]
  by_cases yY : y = bot (3*n) m
  · subst yY; rw [dec_Y, PP_enc c le_rfl]
    by_cases h2 : x = 2
    · subst h2; simp [rowB]
    · rw [rowB_ne2 h2, (bnd H hx h2).2.1]
  obtain ⟨hi, hj, e⟩ := row_split (h := 3*n) (m := m) (Nat.pos_of_ne_zero y0) (by omega)
  set i := (y-1)/(3*n+1)
  set j := (y-1)%(3*n+1)
  rw [e, dec_blk _ hi hj]
  interval_cases x
  · simp [cellB, LL_enc c hi hj]
  · simp [cellB, LL_enc c hi hj]
  · simp only [cellB]; simp
    by_cases j0 : j = 0
    · simp [j0, PP_enc c (show i ≤ m by omega)]
    by_cases jh : j = 3*n
    · simp only [j0, jh, show ¬ 3*n = 0 by omega, if_false, if_true]
      rw [PP_enc c (show i+1 ≤ m by omega)]
      simp [urow]
    · simp only [j0, jh, if_false]
      have dead : ¬ live (3*n) m 2 (bot (3*n) i + j) := by
        intro hl; exact hl i hi ⟨rfl, by omega, by omega⟩
      exact ((H.1 2 (by omega) _ (by rw [← e]; exact hy)).1 dead).symm
  · simp [cellB, RR_enc c hi hj]
  · simp [cellB, RR_enc c hi hj]

end

section

def ext0 {h : ℕ} (g : Lad h) (j : ℕ) : Fin 3 × Fin 3 := if hj : j < h+1 then g ⟨j, hj⟩ else (0, 0)

lemma LL_ext {n m : ℕ} (D : Data n m) {i : ℕ} (hi : i < m) : LL D i = ext0 (D.2 ⟨i, hi⟩).1 := by
  funext j; simp [LL, ext0, hi]
lemma RR_ext {n m : ℕ} (D : Data n m) {i : ℕ} (hi : i < m) : RR D i = ext0 (D.2 ⟨i, hi⟩).2 := by
  funext j; simp [RR, ext0, hi]

structure LadF {h : ℕ} (g : Lad h) : Prop where
  bot0 : ext0 g 0 = (0, 1)
  topH : ext0 g h = (1, 0)
  hor : ∀ j ≤ h, (ext0 g j).1 ≠ (ext0 g j).2
  ver1 : ∀ j < h, (ext0 g j).1 ≠ (ext0 g (j+1)).1
  ver2 : ∀ j < h, (ext0 g j).2 ≠ (ext0 g (j+1)).2

lemma ladF {h : ℕ} {g : Lad h} (hg : IsLad h g) : LadF g := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨by simpa [ext0] using h3, by simpa [ext0, Fin.last] using h4, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · simp only [ext0, show j < h+1 by omega, dif_pos]; exact h1 _
  · simp only [ext0, show j < h+1 by omega, show j+1 < h+1 by omega, dif_pos]
    exact (h2 ⟨j, hj⟩).1
  · simp only [ext0, show j < h+1 by omega, show j+1 < h+1 by omega, dif_pos]
    exact (h2 ⟨j, hj⟩).2

lemma pairSet_facts : ∀ p ∈ pairSet, p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by decide

lemma pp_facts {n m : ℕ} {D : Data n m} (hV : ∀ k, D.1 k ∈ pairSet) {k : ℕ} (hk : k ≤ m) :
    (PP D k).1 ≠ 1 ∧ (PP D k).2 ≠ 0 ∧ (PP D k).1 ≠ (PP D k).2 := by
  have := PP_eq D ⟨k, by omega⟩; simp only at this; rw [this]; exact pairSet_facts _ (hV _)

lemma live2_blk {h m i j : ℕ} (hi : i < m) (hj : j ≤ h) :
    live h m 2 (bot h i + j) ↔ (j = 0 ∨ j = h) := by
  obtain ⟨a, b, _, e2⟩ := row_of_block (h := h) hi hj
  have := interior_iff (h := h) (m := m) (y := bot h i + j) (by omega)
  rw [e2] at this
  constructor
  · intro hl; by_contra hc
    exact hl i hi ⟨rfl, by omega, by omega⟩
  · intro hc i' hi' ⟨_, a', b'⟩
    have : 0 < j ∧ j < h := (this.1 ⟨i', hi', a', b'⟩).2.2
    omega

end

section

lemma ycases {h m y : ℕ} (hy : y ≤ bot h m) :
    y = 0 ∨ y = bot h m ∨ ∃ i < m, ∃ j ≤ h, y = bot h i + j := by
  by_cases y0 : y = 0
  · exact Or.inl y0
  by_cases yY : y = bot h m
  · exact Or.inr (Or.inl yY)
  obtain ⟨hi, hj, e⟩ := row_split (h := h) (m := m) (Nat.pos_of_ne_zero y0) (by omega)
  exact Or.inr (Or.inr ⟨_, hi, _, hj, e⟩)

lemma hgt_ext {h : ℕ} (g : Lad h) :
    hgt h g = ∑ j ∈ Finset.range h, step (ext0 g j).1 (ext0 g (j+1)).1 := by
  unfold hgt
  rw [← sum_fin_range h (fun j => step (ext0 g j).1 (ext0 g (j+1)).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : y.val < h+1 := by omega
  have h2 : y.val + 1 < h+1 := by omega
  simp only [ext0, h1, h2, dif_pos]
  rfl

section valid
variable {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {D : Data n m}

lemma cell0 {i j : ℕ} (hi : i < m) : cellB D i j 0 = (ext0 (D.2 ⟨i, hi⟩).1 j).2 := by
  simp [cellB, LL_ext D hi]
lemma cell1 {i j : ℕ} (hi : i < m) : cellB D i j 1 = (ext0 (D.2 ⟨i, hi⟩).1 j).1 := by
  simp [cellB, LL_ext D hi]
lemma cell3 {i j : ℕ} (hi : i < m) : cellB D i j 3 = (ext0 (D.2 ⟨i, hi⟩).2 j).1 := by
  simp [cellB, RR_ext D hi]
lemma cell4 {i j : ℕ} (hi : i < m) : cellB D i j 4 = (ext0 (D.2 ⟨i, hi⟩).2 j).2 := by
  simp [cellB, RR_ext D hi]
lemma cell2 (i j : ℕ) : cellB D i j 2 =
    (if j = 0 then (PP D i).2 else if j = 3*n then (PP D (i+1)).1 else 0) := by
  simp [cellB]

theorem dec_ok (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hV : Valid n m (fun i => (n : ℤ) - nm i + t) D) : OKG n m nm t (dec D) := by
  obtain ⟨hP, hL⟩ := hV
  have LF : ∀ i (hi : i < m), LadF (D.2 ⟨i, hi⟩).1 := fun i hi => ladF (hL ⟨i, hi⟩).1
  have RF : ∀ i (hi : i < m), LadF (D.2 ⟨i, hi⟩).2 := fun i hi => ladF (hL ⟨i, hi⟩).2.1
  have p0 := pp_facts hP (k := 0) (by omega)
  have pm := pp_facts hP (k := m) le_rfl
  refine ⟨fun x hx y hy => ⟨?_, fun hl => ⟨?_, ?_⟩⟩, fun x hx h2 => ?_, fun i hi => ?_⟩
  ·
    intro hnl
    have hx2 : x = 2 := by by_contra c; exact hnl (live_ne2 c)
    subst hx2
    have : ∃ i < m, bot (3*n) i < y ∧ y < bot (3*n) i + 3*n := by
      by_contra c; push_neg at c; exact hnl fun i hi ⟨_, a, b⟩ => absurd b (not_lt.2 (c i hi a))
    obtain ⟨i, hi, a, b⟩ := this
    rw [show y = bot (3*n) i + (y - bot (3*n) i) by omega, dec_blk D hi (by omega), cell2]
    simp [show y - bot (3*n) i ≠ 0 by omega, show y - bot (3*n) i ≠ 3*n by omega]
  ·
    intro hx4 hl'
    rcases ycases hy with rfl | rfl | ⟨i, hi, j, hj, rfl⟩
    · rw [dec_zero, dec_zero]; interval_cases x <;> simp [rowU] <;> first | exact Ne.symm p0.1 | exact p0.1
    · rw [dec_Y, dec_Y]; interval_cases x <;> simp [rowB] <;> first | exact Ne.symm pm.2.1 | exact pm.2.1
    · rw [dec_blk D hi hj, dec_blk D hi hj]
      have F := LF i hi; have G := RF i hi
      interval_cases x
      · rw [cell0 hi, cell1 hi]; exact Ne.symm (F.hor j hj)
      · rw [cell1 hi, cell2]
        rcases (live2_blk hi hj).1 hl' with rfl | rfl
        · simp [F.bot0]; exact Ne.symm (pp_facts hP (k := i) (by omega)).2.1
        · simp [show 3*n ≠ 0 by omega, F.topH]; exact Ne.symm (pp_facts hP (k := i+1) (by omega)).1
      · rw [cell2, cell3 hi]
        rcases (live2_blk hi hj).1 hl with rfl | rfl
        · simp [G.bot0]; exact (pp_facts hP (k := i) (by omega)).2.1
        · simp [show 3*n ≠ 0 by omega, G.topH]; exact (pp_facts hP (k := i+1) (by omega)).1
      · rw [cell3 hi, cell4 hi]; exact G.hor j hj
  ·
    intro hyY hl'
    rcases ycases hy with rfl | rfl | ⟨i, hi, j, hj, rfl⟩
    · rw [dec_zero, show 0 + 1 = bot (3*n) 0 + 0 by simp [bot], dec_blk D (by omega) (by omega)]
      have h0m : 0 < m := by omega
      have F := LF 0 h0m; have G := RF 0 h0m
      interval_cases x <;> simp [rowU, cell0 h0m, cell1 h0m, cell3 h0m, cell4 h0m, cell2, F.bot0, G.bot0]
      exact p0.2.2
    · omega
    · have F := LF i hi; have G := RF i hi
      rcases Nat.lt_or_ge j (3*n) with jh | jh
      · rw [dec_blk D hi hj, show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring,
          dec_blk D hi (by omega)]
        interval_cases x
        · rw [cell0 hi, cell0 hi]; exact F.ver2 j jh
        · rw [cell1 hi, cell1 hi]; exact F.ver1 j jh
        · exfalso
          rw [show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring] at hl'
          rcases (live2_blk hi hj).1 hl with a | a <;>
            rcases (live2_blk hi (by omega)).1 hl' with b | b <;> omega
        · rw [cell3 hi, cell3 hi]; exact G.ver1 j jh
        · rw [cell4 hi, cell4 hi]; exact G.ver2 j jh
      · have jh' : j = 3*n := by omega
        subst jh'
        rw [dec_blk D hi hj, show bot (3*n) i + 3*n + 1 = bot (3*n) (i+1) by rw [bot_succ]]
        have pi1 := pp_facts hP (k := i+1) (by omega)
        rcases Nat.lt_or_ge (i+1) m with c | c
        · have F' := LF (i+1) c; have G' := RF (i+1) c
          rw [show bot (3*n) (i+1) = bot (3*n) (i+1) + 0 by simp, dec_blk D c (by omega)]
          interval_cases x <;>
            simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, cell0 c, cell1 c, cell3 c, cell4 c, cell2,
              F.topH, G.topH, F'.bot0, G'.bot0, show 3*n ≠ 0 by omega]
          exact pi1.2.2
        · rw [show i+1 = m by omega, dec_Y]
          rw [show i+1 = m by omega] at pi1
          interval_cases x <;>
            simp [rowB, cell0 hi, cell1 hi, cell3 hi, cell4 hi, cell2, F.topH, G.topH,
              show 3*n ≠ 0 by omega, show i+1 = m by omega]
          exact pi1.2.2
  ·
    refine ⟨?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
    · rw [dec_zero, rowU_ne2 h2]
    · rw [dec_Y, rowB_ne2 h2]
    · have F := LF i hi; have G := RF i hi
      rw [show bot (3*n) i = bot (3*n) i + 0 by simp, dec_blk D hi (by omega)]
      interval_cases x <;> simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, F.bot0, G.bot0] at h2 ⊢
    · have F := LF i hi; have G := RF i hi
      rw [dec_blk D hi le_rfl]
      interval_cases x <;> simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, F.topH, G.topH] at h2 ⊢
  ·
    have F := LF i hi; have G := RF i hi
    have pi0 := pp_facts hP (k := i) (by omega)
    have pi1 := pp_facts hP (k := i+1) (by omega)
    have R := (hL ⟨i, hi⟩).2.2
    simp only
    have e0 := dec_blk D hi (j := 0) (by omega)
    simp only [add_zero] at e0
    have eh := dec_blk D hi (j := 3*n) le_rfl
    have hz : (∑ x ∈ Finset.range 2, (step (dec D (1+x) (bot (3*n) i)) (dec D (2+x) (bot (3*n) i)) -
        step (dec D (1+x) (bot (3*n) i + 3*n)) (dec D (2+x) (bot (3*n) i + 3*n)))) = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
      rw [e0, e0, e0, eh, eh, eh, cell1 hi, cell3 hi, cell1 hi, cell3 hi, cell2, cell2]
      simp only [F.bot0, G.bot0, F.topH, G.topH, if_true, show 3*n ≠ 0 by omega, if_false]
      have a := step_cancel _ pi0.2.1
      have b := step_cancel1 _ pi1.1
      linarith
    rw [hz, zero_add]
    have hs : (∑ j ∈ Finset.range (3*n), (step (dec D 3 (bot (3*n) i + j)) (dec D 3 (bot (3*n) i + j + 1)) -
        step (dec D 1 (bot (3*n) i + j)) (dec D 1 (bot (3*n) i + j + 1)))) =
        hgt (3*n) (D.2 ⟨i, hi⟩).2 - hgt (3*n) (D.2 ⟨i, hi⟩).1 := by
      rw [hgt_ext, hgt_ext, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring, dec_blk D hi (by omega),
        dec_blk D hi (by omega), dec_blk D hi (by omega), dec_blk D hi (by omega),
        cell3 hi, cell3 hi, cell1 hi, cell1 hi]
    rw [hs]
    have e : (6 * ((2*n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
    rw [e]; exact R

end valid
end

section

lemma urow_le {h k m : ℕ} (hk : k ≤ m) : urow h k < bot h m := by
  have := urow_succ h k; have := bot_le_Y (h := h) hk; omega

lemma OKG_congr {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c c' : ℕ → ℕ → Fin 3}
    (hc : ∀ x ≤ 4, ∀ y ≤ bot (3*n) m, c x y = c' x y) (H : OKG n m nm t c) : OKG n m nm t c' := by
  obtain ⟨H1, H2, H3⟩ := H
  refine ⟨fun x hx y hy => ?_, fun x hx h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨d, l⟩ := H1 x hx y hy
    refine ⟨fun hnl => (hc x hx y hy) ▸ d hnl, fun hl => ⟨fun hx4 hl' => ?_, fun hyY hl' => ?_⟩⟩
    · rw [← hc x hx y hy, ← hc (x+1) (by omega) y hy]; exact (l hl).1 hx4 hl'
    · rw [← hc x hx y hy, ← hc x hx (y+1) (by omega)]; exact (l hl).2 hyY hl'
  · obtain ⟨a, b, e⟩ := H2 x hx h2
    refine ⟨by rw [← hc x hx 0 (by omega)]; exact a, by rw [← hc x hx _ le_rfl]; exact b,
      fun i hi => ?_⟩
    have hm' := bot_mono (h := 3*n) hi
    rw [← hc x hx _ (by omega), ← hc x hx _ (by omega)]; exact e i hi
  · have hm := bot_mono (h := 3*n) hi
    have R := H3 i hi
    simp only at R ⊢
    convert R using 3
    · refine Finset.sum_congr rfl fun x hx' => ?_
      have := Finset.mem_range.1 hx'
      rw [hc (1+x) (by omega) _ (by omega), hc (2+x) (by omega) _ (by omega),
        hc (1+x) (by omega) _ (by omega), hc (2+x) (by omega) _ (by omega)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [hc 3 (by omega) _ (by omega), hc 3 (by omega) _ (by omega),
        hc 1 (by omega) _ (by omega), hc 1 (by omega) _ (by omega)]

lemma enc_congr {n m : ℕ} {c c' : ℕ → ℕ → Fin 3}
    (hc : ∀ x ≤ 4, ∀ y ≤ bot (3*n) m, c x y = c' x y) : enc n m c = enc n m c' := by
  simp only [enc]
  congr 1
  · funext k
    have hk := k.isLt
    rw [hc 2 (by omega) _ (urow_le (by omega)).le, hc 2 (by omega) _ (bot_le_Y (by omega))]
  · funext i
    have hm := bot_mono (h := 3*n) i.isLt
    congr 1 <;> funext j <;> (have := j.isLt) <;>
      rw [hc _ (by omega) _ (by omega), hc _ (by omega) _ (by omega)]

end

section

noncomputable def mass (l n : Nat) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let m := l+2
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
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

open Classical in
noncomputable def Q (n : Nat) (r : Int) : Nat :=
  ((Finset.univ.filter (IsLad (3*n))) ×ˢ (Finset.univ.filter (IsLad (3*n))) |>.filter
    (fun LR => (hgt (3*n) LR.2 - hgt (3*n) LR.1) % (12*(n : Int)) = (6*r) % (12*(n : Int)))).card

open Classical in
lemma mass_as (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) :
    mass l n word t = (Finset.univ.filter (fun f : Fin 5 → Fin (bot (3*n) (l+2) + 1) → Fin 3 =>
      OKG n (l+2) (fun i => (word (Fin.ofNat (l+2) i)).val) t.val
        (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card := by
  unfold mass
  dsimp only
  refine Finset.card_nbij' (fun f => f) (fun f => f) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    simp only [OKG, live, step, bot] at hf ⊢
    convert hf
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    simp only [OKG, live, step, bot] at hf ⊢
    convert hf

lemma ofNat_val5 (x : Fin 5) : Fin.ofNat 5 x.val = x := by ext; simp [Nat.mod_eq_of_lt x.isLt]
lemma ofNat_valY {Y : ℕ} (y : Fin (Y+1)) : Fin.ofNat (Y+1) y.val = y := by
  ext; simp [Nat.mod_eq_of_lt y.isLt]

open Classical in
lemma Q_eq (n : ℕ) (r : ℤ) : Q n r = (Finset.univ.filter (LadOK n r)).card := by
  unfold Q
  congr 1
  ext LR
  simp [LadOK, and_assoc]

open Classical in
theorem card_ok {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (nm : ℕ → ℕ) (t : ℕ) :
    (Finset.univ.filter (fun f : Fin 5 → Fin (bot (3*n) m + 1) → Fin 3 =>
      OKG n m nm t (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card =
      3^(m+1) * ∏ i : Fin m, Q n ((n : ℤ) - nm i.val + t) := by
  set r : ℕ → ℤ := fun i => (n : ℤ) - nm i + t with hr
  set Y := bot (3*n) m
  have step1 : (Finset.univ.filter (fun f : Fin 5 → Fin (Y + 1) → Fin 3 =>
      OKG n m nm t (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card =
      (Finset.univ.filter (Valid n m r)).card := by
    refine Finset.card_nbij' (fun f => enc n m (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))
      (fun D => fun x y => dec D x.val y.val) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      exact ⟨enc_pair hf, fun i => enc_lad hf i⟩
    · intro D hD
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hD ⊢
      refine OKG_congr (c := dec D) (fun x hx y hy => ?_) (dec_ok hn hm hD)
      simp [Nat.mod_eq_of_lt (show x < 5 by omega), Nat.mod_eq_of_lt (show y < Y+1 by omega)]
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      funext x y
      dsimp only
      rw [dec_enc hn hf (by have := x.isLt; omega) (by have := y.isLt; omega), ofNat_val5, ofNat_valY]
    · intro D hD
      simp only
      rw [enc_congr (c' := dec D), enc_dec hn]
      intro x hx y hy
      simp [Nat.mod_eq_of_lt (show x < 5 by omega), Nat.mod_eq_of_lt (show y < Y+1 by omega)]
  rw [step1]
  have hsplit : Finset.univ.filter (Valid n m r) =
      (Fintype.piFinset fun _ : Fin (m+1) => pairSet) ×ˢ
        (Fintype.piFinset fun i : Fin m => Finset.univ.filter (LadOK n (r i.val))) := by
    ext ⟨P, L⟩
    simp [Valid, Fintype.mem_piFinset]
  rw [hsplit, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Q_eq]

theorem mass_eq (l n : ℕ) (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) :
    mass l n word t = 3^(l+3) * ∏ i : Fin (l+2), Q n ((n : ℤ) - (word i).val + t.val) := by
  rw [mass_as, card_ok hn (by omega)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Fin.ofNat (l+2) i.val = i := by ext; simp [Nat.mod_eq_of_lt i.isLt]
  rw [this]

end

section
open Complex

abbrev X3 := Fin 3 × Fin 3

open Classical in

noncomputable def Slad (φ : ℝ) (h : ℕ) : ℂ :=
  ∑ g : Fin (h+1) → X3, if IsLad h g then exp (((φ * hgt h g : ℝ) : ℂ) * I) else 0
end

section

lemma step_mod3 (a b : Fin 3) (h : a ≠ b) : (3 : ℤ) ∣ step a b - ((b.val : ℤ) - a.val) := by
  fin_cases a <;> fin_cases b <;> simp_all [step] <;> decide

lemma step_odd (a b : Fin 3) : (2 : ℤ) ∣ step a b - 1 := by
  unfold step; split_ifs <;> decide

lemma hgt_mod {h : ℕ} {g : Fin (h+1) → X3}
    (hv : ∀ y : Fin h, (g y.castSucc).1 ≠ (g y.succ).1) :
    (3 : ℤ) ∣ hgt h g - (((g (Fin.last h)).1.val : ℤ) - (g 0).1.val) ∧ (2 : ℤ) ∣ hgt h g - h := by
  constructor
  · have e : ∀ y : Fin h, (((g y.succ).1.val : ℤ) - (g y.castSucc).1.val) =
        ((ext0 g (y.val+1)).1.val : ℤ) - (ext0 g y.val).1.val := by
      intro y
      have h1 : y.val < h+1 := by omega
      have h2 : y.val + 1 < h+1 := by omega
      simp only [ext0, h1, h2, dite_true]; rfl
    have tel : (∑ y : Fin h, (((g y.succ).1.val : ℤ) - (g y.castSucc).1.val)) =
        ((g (Fin.last h)).1.val : ℤ) - (g 0).1.val := by
      rw [Finset.sum_congr rfl (fun y _ => e y),
        Fin.sum_univ_eq_sum_range (fun i => ((ext0 g (i+1)).1.val : ℤ) - (ext0 g i).1.val) h,
        Finset.sum_range_sub (fun i => ((ext0 g i).1.val : ℤ))]
      simp [ext0, Fin.last]
    rw [← tel, hgt, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun y _ => step_mod3 _ _ (hv y)
  · have : hgt h g - h = ∑ y : Fin h, (step (g y.castSucc).1 (g y.succ).1 - 1) := by
      rw [hgt, Finset.sum_sub_distrib]; simp
    rw [this]
    exact Finset.dvd_sum fun y _ => step_odd _ _

lemma lad_hgt_mod {h : ℕ} {g : Fin (h+1) → X3} (hg : IsLad h g) :
    (6 : ℤ) ∣ hgt h g - (4 - 3 * h) := by
  obtain ⟨-, hv, h0, hl⟩ := hg
  obtain ⟨m3, m2⟩ := hgt_mod (g := g) fun y => (hv y).1
  rw [h0, hl] at m3
  simp at m3
  omega

lemma lad_diff_mod {h : ℕ} {g g' : Fin (h+1) → X3} (hg : IsLad h g) (hg' : IsLad h g') :
    (6 : ℤ) ∣ hgt h g' - hgt h g := by
  have := lad_hgt_mod hg; have := lad_hgt_mod hg'; omega

end

section
open Complex

noncomputable def Qhat (n : ℕ) (j : ℤ) : ℂ :=
  ∑ r : Fin (2*n), (Q n r.val : ℂ) * exp (((Real.pi * j * r.val / n : ℝ) : ℂ) * I)

lemma exp_period (x : ℝ) (t : ℤ) : exp (((x + 2 * Real.pi * t : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := by
  push_cast
  rw [show ((x : ℂ) + 2 * Real.pi * t) * I = (x : ℂ) * I + t * (2 * Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cond_iff {n : ℕ} (hn : 1 ≤ n) (e : ℤ) (r : Fin (2*n)) :
    (6*e) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) ↔ (r.val : ℤ) = e % (2*n) := by
  have hr := r.isLt
  have hr' : (r.val : ℤ) % (2*n) = r.val := Int.emod_eq_of_lt (by omega) (by omega)
  have a : (6*e) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) ↔ (12*(n:ℤ)) ∣ 6*(r.val:ℤ) - 6*e :=
    (Int.modEq_iff_dvd (n := 12*(n:ℤ)) (a := 6*e) (b := 6*r.val))
  have b : (12*(n:ℤ)) ∣ 6*(r.val:ℤ) - 6*e ↔ (2*(n:ℤ)) ∣ (r.val:ℤ) - e := by
    rw [show (12*(n:ℤ)) = 6*(2*n) by ring, show 6*(r.val:ℤ) - 6*e = 6*((r.val:ℤ) - e) by ring]
    exact mul_dvd_mul_iff_left (by norm_num)
  have c : (2*(n:ℤ)) ∣ (r.val:ℤ) - e ↔ e % (2*n) = (r.val : ℤ) % (2*n) :=
    (Int.modEq_iff_dvd (n := 2*(n:ℤ)) (a := e) (b := r.val)).symm
  rw [a, b, c, hr']
  exact eq_comm

open Classical in
lemma Q_cast (n : ℕ) (r : ℤ) : (Q n r : ℂ) =
    ∑ x ∈ (Finset.univ.filter (IsLad (3*n))) ×ˢ (Finset.univ.filter (IsLad (3*n))),
      if (hgt (3*n) x.2 - hgt (3*n) x.1) % (12*(n:ℤ)) = (6*r) % (12*(n:ℤ)) then (1:ℂ) else 0 := by
  unfold Q
  rw [Finset.natCast_card_filter]

open Classical in
lemma Slad_filter (φ : ℝ) (h : ℕ) :
    Slad φ h = ∑ g ∈ Finset.univ.filter (IsLad h), exp (((φ * hgt h g : ℝ) : ℂ) * I) := by
  unfold Slad; rw [Finset.sum_filter]

lemma conj_expI (x : ℝ) : (starRingEnd ℂ) (exp ((x : ℂ) * I)) = exp (((-x : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

open Classical in
theorem Qhat_eq {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    Qhat n j = Slad (Real.pi * j / (6*n)) (3*n) * (starRingEnd ℂ) (Slad (Real.pi * j / (6*n)) (3*n)) := by
  set φ : ℝ := Real.pi * j / (6*n)
  set LS := Finset.univ.filter (IsLad (3*n))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold Qhat
  simp only [Q_cast, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]

  have pair : ∀ x ∈ LS ×ˢ LS, (∑ r : Fin (2*n),
      if (hgt (3*n) x.2 - hgt (3*n) x.1) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) then
        exp (((Real.pi * j * r.val / n : ℝ) : ℂ) * I) else 0) =
      exp (((φ * hgt (3*n) x.2 : ℝ) : ℂ) * I) * exp (((-(φ * hgt (3*n) x.1) : ℝ) : ℂ) * I) := by
    intro x hx
    simp only [Finset.mem_product, LS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨e, he⟩ := lad_diff_mod hx.1 hx.2
    have h2n : (0:ℤ) < 2*n := by omega
    set r0 : Fin (2*n) := ⟨(e % (2*n)).toNat, by
      have := Int.emod_lt_of_pos e h2n; have := Int.emod_nonneg e (ne_of_gt h2n); omega⟩
    have hr0 : (r0.val : ℤ) = e % (2*n) := by
      simp only [r0]; have := Int.emod_nonneg e (ne_of_gt h2n); omega
    rw [Finset.sum_eq_single r0]
    · rw [if_pos (by rw [he, cond_iff hn]; exact hr0), ← Complex.exp_add]
      have key : (Real.pi * j * r0.val / n : ℝ) + 2 * Real.pi * ((j * (e / (2*n)) : ℤ) : ℝ) =
          φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) := by
        have ediv := Int.mul_ediv_add_emod e (2*n)
        have : (hgt (3*n) x.2 : ℝ) - hgt (3*n) x.1 = 6 * e := by exact_mod_cast he
        have hr0' : (r0.val : ℝ) = (e : ℝ) - 2*n*(e / (2*n) : ℤ) := by
          have : (r0.val : ℤ) = e - 2*n*(e / (2*n)) := by linear_combination hr0 + ediv
          exact_mod_cast this
        calc (Real.pi * j * r0.val / n : ℝ) + 2 * Real.pi * ((j * (e / (2*n)) : ℤ) : ℝ)
            = Real.pi * j * e / n := by rw [hr0']; push_cast; field_simp; ring
          _ = φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) := by
            rw [show φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) =
              φ * ((hgt (3*n) x.2 : ℝ) - hgt (3*n) x.1) by ring, this]
            simp only [φ]; field_simp
      rw [← exp_period _ (j * (e / (2*n))), key]; congr 1; push_cast; ring
    · intro r _ hr
      rw [if_neg]; rw [he, cond_iff hn]; intro hc; exact hr (Fin.ext (by omega))
    · simp
  rw [Finset.sum_congr rfl pair, Finset.sum_product, Slad_filter, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun R _ => ?_
  rw [conj_expI]

end

section
open Complex

noncomputable def ch (n : ℕ) (x : ℤ) : ℂ := exp (((Real.pi * x / n : ℝ) : ℂ) * I)

lemma ch_add (n : ℕ) (x y : ℤ) : ch n (x + y) = ch n x * ch n y := by
  unfold ch; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ch_period {n : ℕ} (hn : 1 ≤ n) (x t : ℤ) : ch n (x + 2*n*t) = ch n x := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold ch
  have e : (Real.pi * ((x + 2*n*t : ℤ) : ℝ) / n) = Real.pi * x / n + 2 * Real.pi * t := by
    push_cast; field_simp
  rw [e, exp_period]

lemma ch_zero (n : ℕ) : ch n 0 = 1 := by simp [ch]

lemma ch_n {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : ch n (n * t) = (-1) ^ t := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold ch
  have : (Real.pi * ((n * t : ℤ) : ℝ) / n : ℝ) = t * Real.pi := by
    push_cast; field_simp
  rw [this]; push_cast
  rw [show (t : ℂ) * Real.pi * I = t * (Real.pi * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

lemma ch_orth {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    ∑ j : Fin (2*n), ch n (j.val * d) = if (2*n : ℤ) ∣ d then (2*n : ℂ) else 0 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ω := ch n d
  have hpow : ∀ j : ℕ, ch n (j * d) = ω ^ j := by
    intro j; induction j with
    | zero => simp [ch_zero]
    | succ j ih => push_cast; rw [add_mul, one_mul, ch_add, ih, pow_succ]
  simp only [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j)]
  have hω : ω ^ (2*n) = 1 := by
    rw [← hpow]; push_cast
    rw [show (2*(n:ℤ)) * d = 0 + 2*n*d by ring, ch_period hn, ch_zero]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have : ω = 1 := by simp only [ω]; rw [show (2*(n:ℤ)) * t = 0 + 2*n*t by ring, ch_period hn, ch_zero]
    rw [this]; simp
  · have hne : ω ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
      apply hd
      have him := congrArg Complex.im hk
      simp at him
      field_simp at him
      have h3 : (d : ℝ) = 2 * n * k := by linarith
      exact ⟨k, by exact_mod_cast h3⟩
    rw [geom_sum_eq hne, hω]; simp

end

section
open Complex

noncomputable def fhat (n : ℕ) (f : ℤ → ℂ) (j : ℤ) : ℂ := ∑ s : Fin (2*n), f s.val * ch n (j * s.val)

lemma ch_neg_mul_add (n : ℕ) (j a b : ℤ) : ch n (-(j * (a + b))) = ch n (-(j*a)) * ch n (-(j*b)) := by
  rw [← ch_add]; ring_nf

lemma inversion {n : ℕ} (hn : 1 ≤ n) {f : ℤ → ℂ} (hf : ∀ x t : ℤ, f (x + 2*n*t) = f x) (r : ℤ) :
    f r = (1 / (2*n : ℂ)) * ∑ j : Fin (2*n), fhat n f j.val * ch n (-(j.val * r)) := by
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold fhat
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ s : Fin (2*n), (∑ j : Fin (2*n), f s.val * ch n (j.val * s.val) * ch n (-(j.val * r))) =
      f s.val * (if (2*n : ℤ) ∣ (s.val - r) then (2*n : ℂ) else 0) := by
    intro s
    rw [← ch_orth hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← ch_add]; ring_nf
  simp only [inner]
  set s0 : Fin (2*n) := ⟨(r % (2*n)).toNat, by
    have := Int.emod_lt_of_pos r (show (0:ℤ) < 2*n by omega)
    have := Int.emod_nonneg r (show (2*n:ℤ) ≠ 0 by omega); omega⟩
  have hs0 : (s0.val : ℤ) = r % (2*n) := by
    simp only [s0]; have := Int.emod_nonneg r (show (2*n:ℤ) ≠ 0 by omega); omega
  rw [Finset.sum_eq_single s0]
  · rw [if_pos (by rw [hs0]; exact ⟨-(r / (2*n)), by linear_combination Int.mul_ediv_add_emod r (2*n)⟩)]
    have : f s0.val = f r := by
      rw [hs0, show r % (2*n) = r + 2*n*(-(r/(2*n))) by linear_combination Int.mul_ediv_add_emod r (2*n), hf]
    rw [this]; field_simp [hnC]
  · intro s _ hs
    rw [if_neg, mul_zero]
    rintro ⟨q, hq⟩
    apply hs; ext
    have hlt := s.isLt
    have : (s.val : ℤ) % (2*n) = r % (2*n) := by
      rw [show (s.val : ℤ) = r + 2*n*q by linarith, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  · simp

end

section
open Complex

lemma ch_prod {n m : ℕ} (x : Fin m → ℤ) : ∏ i, ch n (x i) = ch n (∑ i, x i) := by
  induction m with
  | zero => simp [ch_zero]
  | succ m ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, ch_add]

theorem dsum_formula {n : ℕ} (hn : 1 ≤ n) {f : ℤ → ℂ} (hf : ∀ x t : ℤ, f (x + 2*n*t) = f x)
    (m : ℕ) (a : Fin m → ℤ) :
    ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, f (a i + t.val) =
      (1 / (2*n : ℂ))^m * (2*n) * ∑ J : Fin m → Fin (2*n),
        (if (2*n : ℤ) ∣ (n - ∑ i, (J i).val) then ∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))
          else 0) := by
  have expand : ∀ t : Fin (2*n), ∏ i, f (a i + t.val) =
      (1 / (2*n : ℂ))^m * ∑ J : Fin m → Fin (2*n),
        (∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) := by
    intro t
    simp only [inversion hn hf (a _ + t.val)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hc : ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) = ∏ i, ch n (-(((J i).val : ℤ) * t.val)) := by
      rw [ch_prod]; congr 1; rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ch_neg_mul_add]; ring
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have key : ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) =
      if (2*n : ℤ) ∣ (n - ∑ i, (J i).val) then (2*n : ℂ) else 0 := by
    rw [← ch_orth hn]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ch_n hn t.val, ← ch_add]; congr 1; push_cast; ring
  have : ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ((1 / (2*n : ℂ))^m *
      ((∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) *
        ch n (-((∑ i, ((J i).val : ℤ)) * t.val)))) =
      (1 / (2*n : ℂ))^m * (∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) *
        ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [this, key]
  split_ifs <;> ring

end

section
open Complex

lemma Q_period (n : ℕ) (x t : ℤ) : Q n (x + 2*n*t) = Q n x := by
  unfold Q
  congr 2; ext LR
  rw [show 6*(x + 2*n*t) = 6*x + 12*n*t by ring, Int.add_mul_emod_self_left]

lemma fhat_Q {n : ℕ} (j : ℤ) : fhat n (fun r => (Q n r : ℂ)) j = Qhat n j := by
  unfold fhat Qhat ch
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 3; push_cast; ring

noncomputable def qh (n : ℕ) (j : ℤ) : ℝ := Complex.normSq (Slad (Real.pi * j / (6*n)) (3*n))

lemma qh_nonneg (n : ℕ) (j : ℤ) : 0 ≤ qh n j := Complex.normSq_nonneg _

lemma Qhat_qh {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : Qhat n j = (qh n j : ℂ) := by
  rw [Qhat_eq hn, Complex.mul_conj]; rfl

lemma norm_ch (n : ℕ) (x : ℤ) : ‖ch n x‖ = 1 := by
  unfold ch; rw [Complex.norm_exp_ofReal_mul_I]

def good (n m : ℕ) (J : Fin m → Fin (2*n)) : Prop := (2*n : ℤ) ∣ (n - ∑ i, (J i).val)

open Classical in
noncomputable def Gsum (n m : ℕ) : ℝ :=
  ∑ J : Fin m → Fin (2*n), if good n m J then ∏ i, qh n (J i).val else 0

lemma Gsum_nonneg (n m : ℕ) : 0 ≤ Gsum n m := by
  unfold Gsum
  exact Finset.sum_nonneg fun J _ => by
    split_ifs
    · exact Finset.prod_nonneg fun i _ => qh_nonneg _ _
    · exact le_refl _

open Classical in
lemma dsum_Q {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : Fin m → ℤ) :
    ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n (a i + t.val) : ℂ) =
      (1 / (2*n : ℂ))^m * (2*n) * ∑ J : Fin m → Fin (2*n),
        (if good n m J then ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * a i))) else 0) := by
  have hf : ∀ x t : ℤ, (fun r => (Q n r : ℂ)) (x + 2*n*t) = (fun r => (Q n r : ℂ)) x :=
    fun x t => by simp only [Q_period]
  have h := dsum_formula hn (f := fun r => (Q n r : ℂ)) hf m a
  beta_reduce at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold good
  split_ifs
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [fhat_Q, Qhat_qh hn]
  · rfl

lemma two_n_pos {n : ℕ} (hn : 1 ≤ n) : (0:ℝ) < 2*n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma dsum_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : Fin m → ℤ) :
    ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n (a i + t.val) : ℂ)‖ ≤
      (1 / (2*n : ℝ))^m * (2*n) * Gsum n m := by
  classical
  rw [dsum_Q hn m a, norm_mul, norm_mul, norm_pow]
  have h2 : ‖(1 / (2*n : ℂ))‖ = 1 / (2*n : ℝ) := by
    rw [norm_div, norm_one]; congr 1
    rw [show (2*n : ℂ) = ((2*n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (two_n_pos hn)]
  have h3 : ‖(2*n : ℂ)‖ = 2*n := by
    rw [show (2*n : ℂ) = ((2*n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (two_n_pos hn)]
  rw [h2, h3]
  gcongr
  unfold Gsum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  split_ifs
  · rw [norm_prod]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qh_nonneg _ _)]
  · simp

lemma dsum_const {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : ℤ) :
    ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ _i : Fin m, (Q n (c + t.val) : ℂ)‖ =
      (1 / (2*n : ℝ))^m * (2*n) * Gsum n m := by
  classical
  rw [dsum_Q hn m (fun _ => c)]
  have hph : ∀ J : Fin m → Fin (2*n), good n m J →
      ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * c))) = (∏ i, (qh n (J i).val : ℂ)) * ch n (-(n*c)) := by
    intro J hJ
    rw [Finset.prod_mul_distrib, ch_prod]
    congr 1
    obtain ⟨u, hu⟩ := hJ
    have hs : (∑ i, ((J i).val : ℤ)) = n - 2*n*u := by push_cast at hu ⊢; linarith
    have hs' : (∑ i, -(((J i).val : ℤ) * c)) = -(n*c) + 2*n*(u*c) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hs]; ring
    rw [hs', ch_period hn]
  rw [show (∑ J : Fin m → Fin (2*n), if good n m J then ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * c))) else 0)
      = (Gsum n m : ℂ) * ch n (-(n*c)) by
    unfold Gsum; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · rw [hph J hJ]; push_cast; rfl
    · simp]
  have e : (1 / (2*n : ℂ))^m * (2*n) * ((Gsum n m : ℂ) * ch n (-(n*c))) =
      (((1 / (2*n : ℝ))^m * (2*n) * Gsum n m : ℝ) : ℂ) * ch n (-(n*c)) := by push_cast; ring
  rw [e, norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (mul_nonneg (pow_nonneg (by have := two_n_pos hn; positivity) _)
    (two_n_pos hn).le) (Gsum_nonneg _ _)

end

section

lemma shift_sum {n : ℕ} (hn : 1 ≤ n) {g : ℤ → ℝ} (hg : ∀ x t : ℤ, g (x + 2*n*t) = g x) (a : ℤ) :
    ∑ t : Fin (2*n), g (a + t.val) = ∑ t : Fin (2*n), g t.val := by
  have h2n : (0:ℤ) < 2*n := by omega
  have mk : ∀ x : ℤ, (x % (2*n)).toNat < 2*n := fun x => by
    have := Int.emod_lt_of_pos x h2n; have := Int.emod_nonneg x (ne_of_gt h2n); omega
  have val : ∀ x : ℤ, (((x % (2*n)).toNat : ℕ) : ℤ) = x % (2*n) := fun x => by
    have := Int.emod_nonneg x (ne_of_gt h2n); omega
  have gm : ∀ x : ℤ, g (x % (2*n)) = g x := fun x => by
    rw [show x % (2*n) = x + 2*n*(-(x / (2*n))) by linear_combination Int.mul_ediv_add_emod x (2*n), hg]
  refine Finset.sum_nbij' (fun t => ⟨((a + t.val) % (2*n)).toNat, mk _⟩)
    (fun s => ⟨((s.val - a) % (2*n)).toNat, mk _⟩) (by simp) (by simp) ?_ ?_ ?_
  · intro t _; ext; simp only
    rw [val]
    have := t.isLt
    have e : ((a + t.val) % (2*n) - a) % (2*n) = (t.val : ℤ) := by
      rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, add_sub_cancel_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]; simp
  · intro s _; ext; simp only
    rw [val]
    have := s.isLt
    have e : (a + ((s.val : ℤ) - a) % (2*n)) % (2*n) = (s.val : ℤ) := by
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]; simp
  · intro t _; simp only; rw [val, gm]

end

section
open Complex

noncomputable def Dw (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) : ℕ :=
  (∑ t : Fin (2*n), ((-1 : Int)^t.val) * (mass l n word t : Int)).natAbs
noncomputable def Tw (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) : ℕ := ∑ t : Fin (2*n), mass l n word t

lemma Dw_val {l n : ℕ} (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) :
    (Dw l n word : ℝ) = 3^(l+3) *
      ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n ((n : ℤ) - (word i).val + t.val) : ℂ)‖ := by
  unfold Dw
  simp only [mass_eq l n hn]
  have e : (∑ t : Fin (2*n), ((-1 : Int)^t.val) *
      ((3^(l+3) * ∏ i : Fin (l+2), Q n ((n : ℤ) - (word i).val + t.val) : ℕ) : ℤ)) =
      3^(l+3) * ∑ t : Fin (2*n), ((-1 : Int)^t.val) * ∏ i : Fin (l+2), (Q n ((n : ℤ) - (word i).val + t.val) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; push_cast; ring
  rw [e, Int.natAbs_mul, Nat.cast_mul]
  congr 1
  · simp
  · rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast]; push_cast; rfl

lemma Tw_val {l n : ℕ} (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) :
    (Tw l n word : ℝ) = 3^(l+3) * ∑ t : Fin (2*n), ∏ i, (Q n ((n : ℤ) - (word i).val + t.val) : ℝ) := by
  unfold Tw; simp only [mass_eq l n hn]; push_cast; rw [Finset.mul_sum]

lemma bestDelta_val {l n : ℕ} (hn : 1 ≤ n) :
    ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) = 3^(l+3) * ((1 / (2*n : ℝ))^(l+2) * (2*n) * Gsum n (l+2)) := by
  have : Nonempty (Fin (2*n)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (l+2) → Fin (2*n)))
      Finset.univ_nonempty (Dw l n)
    rw [hw, Dw_val hn]
    gcongr
    exact dsum_le hn (l+2) (fun i => (n : ℤ) - (w i).val)
  · have h0 := Finset.le_sup (f := Dw l n) (Finset.mem_univ (fun _ => (⟨0, by omega⟩ : Fin (2*n))))
    have : ((Dw l n (fun _ => ⟨0, by omega⟩) : ℕ) : ℝ) =
        3^(l+3) * ((1 / (2*n : ℝ))^(l+2) * (2*n) * Gsum n (l+2)) := by
      rw [Dw_val hn]; congr 1
      have := dsum_const hn (l+2) (n : ℤ)
      simpa using this
    rw [← this]; exact_mod_cast h0

end
end Old
end

section
namespace Old

private theorem amPowers {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i,0≤x i) :
    (∏ i,x i) ≤ (m:ℝ)⁻¹ * ∑ i,(x i)^m := by
  have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have a := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
    (fun _ => (m:ℝ)⁻¹) (fun i => (x i)^m)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [nz]) (fun i _ => pow_nonneg (hx i) m)
  simpa only [Real.pow_rpow_inv_natCast (hx _) hm.ne',←Finset.mul_sum] using a

private theorem poweredShift {n : ℕ} (hn : 1≤n) (m : ℕ) (a : ℤ) :
    (∑ t : Fin (2*n), (Q n (a+t.val):ℝ)^m) = ∑ t : Fin (2*n),(Q n t.val:ℝ)^m :=
  shift_sum hn (g:=fun x => (Q n x:ℝ)^m) (fun x b => by rw [Q_period]) a

theorem total_max {l n : ℕ} (hn : 1≤n) (j : Fin (2*n)) :
    Finset.univ.sup (Tw l n) = Tw l n (fun _ => j) := by
  classical
  apply le_antisymm _ (Finset.le_sup (Finset.mem_univ _))
  apply Finset.sup_le
  intro w _
  suffices (Tw l n w:ℝ) ≤ (Tw l n (fun _ => j):ℝ) by exact_mod_cast this
  rw [Tw_val hn, Tw_val hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let m := l+2
  have nz : (m:ℝ)≠0 := by dsimp [m]; positivity
  let b := fun (i : Fin m) (t : Fin (2*n)) => (Q n ((n:ℤ)-(w i).val+t.val):ℝ)
  have eq (i : Fin m) : (∑ t : Fin (2*n),(b i t)^m) =
      (∑ t : Fin (2*n),(Q n ((n:ℤ)-j.val+t.val):ℝ)^m) :=
    (poweredShift hn m ((n:ℤ)-(w i).val)).trans (poweredShift hn m ((n:ℤ)-j.val)).symm
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  calc
    (∑ t, ∏ i, b i t) ≤ ∑ t, (m:ℝ)⁻¹ * ∑ i,(b i t)^m :=
      Finset.sum_le_sum fun t _ => amPowers (by dsimp [m]; omega) _ (fun _ => Nat.cast_nonneg _)
    _ = _ := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [eq]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
      rfl

theorem delta_max {l n : ℕ} (hn : 1≤n) (j : Fin (2*n)) :
    Finset.univ.sup (Dw l n) = Dw l n (fun _ => j) := by
  have e := dsum_const hn (l+2) ((n:ℤ)-j.val)
  have eq : ((Finset.univ.sup (Dw l n):ℕ):ℝ) = (Dw l n (fun _ => j):ℝ) := by
    rw [bestDelta_val hn,Dw_val hn,e]
  exact_mod_cast eq

end Old
end

section
namespace Read
open Filter
open scoped Topology

theorem endNonneg (n m : ℕ) (z : ℤ) : 0 ≤ profile n m z :=
  pow_nonneg (div_nonneg (jNonneg ..) (jNonneg ..)) _

theorem endAtZero {n : ℕ} (hn : 0<n) (m : ℕ) : profile n m 0=1 := by
  simp [profile,(peakEntry_pos hn).ne']

theorem endReflect (n m : ℕ) (z : ℤ) : profile n m (-z)=profile n m z := by
  unfold profile
  rw [←sub_eq_add_neg,←peakReflect n z]

theorem endMono {n : ℕ} (hn : 0<n) (m : ℕ) : Antitone (fun k : ℕ => profile n m k) := by
  let L : ℤ := (n:ℤ)-1
  have pos : 0 < J n L := peakEntry_pos hn
  have base : J n (L+1) ≤ J n L := by
    have s := jStrict n hn (t:=L) (by dsimp [L];omega) (by dsimp [L];omega)
    unfold center at s
    rw [show J n (L-1)=J n (L+1) from (peakReflect n 1).symm] at s
    nlinarith only [s,jNonneg n L,jNonneg n (L+1)]
  have tp : TP (J n) := tpConv (rail_bounded n) (rail_tp n) (reflTP n)
  apply antitone_nat_of_succ_le
  intro k
  have h := tp 0 1 (L+1) (L+k+1) (by decide) (by omega)
  dsimp only [minor] at h
  rw [sub_zero,sub_zero,show L+1-1=L by ring,show L+(k:ℤ)+1-1=L+k by ring] at h
  have prod : J n (L+k+1)*J n L ≤ J n (L+k)*J n L :=
    (by nlinarith only [h] : _ ≤ J n (L+k)*J n (L+1)).trans
      (mul_le_mul_of_nonneg_left base (jNonneg ..))
  have smaller := (le_of_mul_le_mul_right prod pos)
  apply pow_le_pow_left₀ (div_nonneg (jNonneg ..) pos.le)
  apply div_le_div_of_nonneg_right _ pos.le
  simpa only [Nat.cast_add,Nat.cast_one,←add_assoc,L] using smaller

theorem endSum {n m : ℕ} (hm : 0 < m) : Summable (profile n m) := by
  apply summable_of_ne_finset_zero (s:=Finset.Icc (-(n:ℤ)) ((n:ℤ)-1))
  intro z hz
  apply profileZero hm
  simp only [Finset.mem_Icc,not_and_or,not_le] at hz
  omega

theorem endAlternating {n m : ℕ} (hn : 0<n) (hm : 0 < m) :
    |∑' z : ℤ, profile n m z*Real.cos ((z:ℝ)*Real.pi)| ≤ 1 := by
  let f (z : ℤ) := profile n m z*Real.cos ((z:ℝ)*Real.pi)
  have fs : Summable f := by
    apply summable_of_ne_finset_zero (s:=Finset.Icc (-(n:ℤ)) ((n:ℤ)-1))
    intro z hz
    simp only [Finset.mem_Icc,not_and_or,not_le] at hz
    unfold f
    rw [profileZero (n:=n) hm z (by omega),zero_mul]
  have sym (z : ℤ) : f (-z)=f z := by
    simp only [f,endReflect,Int.cast_neg,neg_mul,Real.cos_neg]
  have orig : f 0=1 := by simp [f,endAtZero hn]
  have pos (k : ℕ) : f (k:ℤ)=(-1:ℝ)^k*profile n m k := by
    simp only [f,Int.cast_natCast,Real.cos_nat_mul_pi]
    ring
  have ta := tsum_nat_add_neg fs
  simp_rw [sym,pos,←two_mul] at ta
  rw [tsum_mul_left,orig] at ta
  have hs : Summable (fun k : ℕ => profile n m k) := (endSum hm).comp_injective (Nat.cast_injective (R:=ℤ))
  have lim := hs.tendsto_alternating_series_tsum
  have upper := Antitone.tendsto_le_alternating_series lim (endMono hn m) 0
  have lower := Antitone.alternating_series_le_tendsto lim (endMono hn m) 0
  simp [endAtZero hn] at lower upper
  change |∑' z : ℤ,f z| ≤ 1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem endLoss {φ : ℕ → ℕ} (big : Tendsto φ atTop atTop) (z : ℤ) :
    Tendsto (fun k => ((φ k:ℝ)+1)*(1-J (φ k+1) (((φ k+1:ℕ):ℤ)-1+z)/J (φ k+1) (((φ k+1:ℕ):ℤ)-1)))
      atTop (𝓝 ((9/2:ℝ)*(z:ℝ)^2)) := by
  have h := (LocalTri.localLoss z).comp ((tendsto_add_atTop_nat 1).comp big)
  change Tendsto (fun k : ℕ => ((φ k+1:ℕ):ℝ)*(1-J (φ k+1) (((φ k+1:ℕ):ℤ)-1+z)/J (φ k+1) (((φ k+1:ℕ):ℤ)-1))) atTop _ at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

end Read
end
section
namespace Read
open Filter
open scoped Topology

private theorem profileLeOne {n : ℕ} (hn : 0<n) (m : ℕ) (z : ℤ) : profile n m z ≤ 1 := by
  have h (k : ℕ) := (endMono hn m (Nat.zero_le k))
  cases z with
  | ofNat k => simpa only [Int.ofNat_eq_natCast,Nat.cast_zero,endAtZero hn] using h k
  | negSucc k =>
    rw [show Int.negSucc k= -((k+1:ℕ):ℤ) by omega,endReflect]
    simpa only [Nat.cast_zero,endAtZero hn] using h (k+1)

noncomputable def endBase (k : ℕ) (z : ℤ) := J (k+1) (((k+1:ℕ):ℤ)-1+z)/J (k+1) (((k+1:ℕ):ℤ)-1)

theorem endPointZero (extra φ : ℕ → ℕ) (big : Tendsto φ atTop atTop)
    (load : Tendsto (fun k => ((extra (φ k+1)+2:ℕ):ℝ)/((φ k+1:ℕ):ℝ)) atTop (𝓝 0)) (z : ℤ) :
    Tendsto (fun k => profile (φ k+1) (extra (φ k+1)+2) z) atTop (𝓝 1) := by
  let m := fun k => extra (φ k+1)+2
  let r := fun k => endBase (φ k) z
  have loss := endLoss big z
  change Tendsto (fun k => ((φ k:ℝ)+1)*(1-r k)) atTop _ at loss
  have prod : Tendsto (fun k => (m k:ℝ)*(1-r k)) atTop (𝓝 0) := by
    have e (k : ℕ) : ((m k:ℝ)/((φ k+1:ℕ):ℝ))*(((φ k:ℝ)+1)*(1-r k))=(m k:ℝ)*(1-r k) := by
      push_cast; field_simp
    have lim := load.mul loss
    change Tendsto (fun k => ((m k:ℝ)/((φ k+1:ℕ):ℝ))*(((φ k:ℝ)+1)*(1-r k))) atTop _ at lim
    simpa only [e,zero_mul] using lim
  have low : Tendsto (fun k => 1-(m k:ℝ)*(1-r k)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub prod
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds _ (fun k => profileLeOne (by omega) _ _)
  intro k
  have rN : 0 ≤ r k := div_nonneg (jNonneg ..) (jNonneg ..)
  have hu := one_add_mul_le_pow (show -2 ≤ r k-1 by linarith) (m k)
  rw [show 1+(r k-1)=r k by ring] at hu
  change 1-(m k:ℝ)*(1-r k) ≤ (r k)^(m k)
  linarith only [hu]

theorem endpointZero (extra φ : ℕ → ℕ) (big : Tendsto φ atTop atTop)
    (load : Tendsto (fun k => ((extra (φ k+1)+2:ℕ):ℝ)/((φ k+1:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => |symbol (φ k+1) (extra (φ k+1)+2) Real.pi|) atTop (𝓝 0) := by
  let H (k : ℕ) := profile (φ k+1) (extra (φ k+1)+2)
  have denom : Tendsto (fun k => ∑' z : ℤ,H k z) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨q,hq⟩ := exists_nat_gt b
    let s := Finset.Icc (0:ℤ) (q:ℤ)
    have h := tendsto_finsetSum s (fun z _ => endPointZero extra φ big load z)
    change Tendsto (fun k => ∑ z ∈ s,H k z) atTop (𝓝 (∑ _z ∈ s,(1:ℝ))) at h
    have sz : (∑ _z ∈ s,(1:ℝ)) = q+1 := by simp [s,Int.card_Icc]
    rw [sz] at h
    filter_upwards [h.eventually (lt_mem_nhds (by linarith : b < (q:ℝ)+1))] with k hlow
    exact hlow.le.trans (Summable.sum_le_tsum s (fun z _ => endNonneg _ _ z) (endSum (by omega)))
  have toplim := tendsto_inv_atTop_zero.comp denom
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds toplim (fun _ => abs_nonneg _) _
  intro k
  have h₁ := endAlternating (n:=φ k+1) (m:=extra (φ k+1)+2) (by omega) (by omega)
  have nonneg : 0 ≤ ∑' z : ℤ,H k z := tsum_nonneg (fun z => endNonneg _ _ z)
  change |(∑' z : ℤ, H k z*Real.cos ((z:ℝ)*Real.pi))/(∑' z : ℤ,H k z)| ≤ (∑' z : ℤ,H k z)⁻¹
  rw [abs_div,abs_of_nonneg nonneg,←one_div]
  exact div_le_div_of_nonneg_right h₁ nonneg

theorem endPeakTop (extra φ : ℕ → ℕ) (big : Tendsto φ atTop atTop)
    (load : Tendsto (fun k => ((extra (φ k+1)+2:ℕ):ℝ)/((φ k+1:ℕ):ℝ)) atTop atTop) :
    Tendsto (fun k => profile (φ k+1) (extra (φ k+1)+2) 1) atTop (𝓝 0) := by
  let m := fun k => extra (φ k+1)+2
  let r := fun k => endBase (φ k) 1
  have loss : Tendsto (fun k => ((φ k:ℝ)+1)*(1-r k)) atTop (𝓝 (9/2)) := by simpa [r,endBase] using endLoss big 1
  have prod : Tendsto (fun k => (m k:ℝ)*(1-r k)) atTop atTop := by
    have e (k : ℕ) : ((m k:ℝ)/((φ k+1:ℕ):ℝ))*(((φ k:ℝ)+1)*(1-r k))=(m k:ℝ)*(1-r k) := by
      push_cast; field_simp
    have lim := Tendsto.atTop_mul_pos (by norm_num : (0:ℝ)<9/2) load loss
    change Tendsto (fun k => ((m k:ℝ)/((φ k+1:ℕ):ℝ))*(((φ k:ℝ)+1)*(1-r k))) atTop atTop at lim
    simpa only [e] using lim
  have lim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp prod)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun k => endNonneg _ _ _) _
  intro k
  change (r k)^(m k) ≤ Real.exp (-((m k:ℝ)*(1-r k)))
  rw [show -((m k:ℝ)*(1-r k))=(m k:ℝ)*(r k-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (div_nonneg (jNonneg ..) (jNonneg ..))
    ((by linarith only [Real.add_one_le_exp (r k-1)]) : r k ≤ Real.exp (r k-1)) _

theorem endpointTop (extra φ : ℕ → ℕ) (big : Tendsto φ atTop atTop)
    (load : Tendsto (fun k => ((extra (φ k+1)+2:ℕ):ℝ)/((φ k+1:ℕ):ℝ)) atTop atTop) :
    Tendsto (fun k => |symbol (φ k+1) (extra (φ k+1)+2) Real.pi|) atTop (𝓝 1) := by
  let H (k : ℕ) := profile (φ k+1) (extra (φ k+1)+2)
  let g (z : ℤ) := if z=0 then (1:ℝ) else 0
  have peak := endPeakTop extra φ big load
  have loc (z : ℤ) : Tendsto (fun k => H k z) atTop (𝓝 (g z)) := by
    by_cases e : z=0
    · subst z
      simpa [H,g,endAtZero] using tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
    · have zabs : z.natAbs≠0 := by omega
      have upper := peak.pow z.natAbs
      rw [zero_pow zabs] at upper
      rw [show g z=0 by simp [g,e]]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun k => endNonneg _ _ _)
        (fun k => profile_geom (by omega) _ _)
  let G (z : ℤ) := (1/2:ℝ)^z.natAbs
  have gs : Summable G := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [G] using summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have bound : ∀ᶠ k in atTop, ∀ z, H k z ≤ G z := by
    filter_upwards [peak.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with k e z
    exact (profile_geom (n:=φ k+1) (by omega) _ _).trans (pow_le_pow_left₀ (endNonneg _ _ _) e.le _)
  have L (C : ℤ → ℝ) (one : C 0=1) (unit : ∀ z,|C z| ≤ 1) :
      Tendsto (fun k => ∑' z : ℤ, H k z*C z) atTop (𝓝 1) := by
    have l := tendsto_tsum_of_dominated_convergence (f:=fun k z => H k z*C z)
      (g:=fun z => g z*C z) gs (fun z => (loc z).mul_const (C z)) (by
        filter_upwards [bound] with k hb z
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (endNonneg _ _ _)]
        exact (mul_le_of_le_one_right (endNonneg _ _ _) (unit z)).trans (hb z))
    have value : (∑' z : ℤ,g z*C z)=1 := by
      rw [tsum_eq_single 0]
      · simp [g,one]
      · intro z hz; simp [g,hz]
    rwa [value] at l
  have D : Tendsto (fun k => ∑' z : ℤ,H k z) atTop (𝓝 1) := by
    simpa only [mul_one] using L (fun _ => 1) rfl (by norm_num)
  have N := L (fun z => Real.cos ((z:ℝ)*Real.pi)) (by simp) (fun _ => Real.abs_cos_le_one _)
  simpa only [Pi.div_apply,one_div,inv_one,abs_one,H,symbol] using (N.div D one_ne_zero).abs

end Read
end

section
namespace Read

private theorem signedSumRep {n : ℕ} [NeZero (2*n)] (f : ℤ → ℝ)
    (supp : ∀ z, z < -(n:ℤ) ∨ (n:ℤ) ≤ z → f z=0) :
    (∑ j : ZMod (2*n), f (rep n j)) = ∑' z : ℤ,f z := by
  classical
  let s := (Finset.univ : Finset (ZMod (2*n))).image (rep n)
  have inj : Function.Injective (rep n) := fun a b h => by
    simpa only [repCast] using congrArg (fun z : ℤ => (z:ZMod (2*n))) h
  rw [tsum_eq_sum (s:=s)]
  · exact (Finset.sum_image (fun _ _ _ _ e => inj e)).symm
  · intro z h
    apply supp
    by_contra! inside
    exact h (Finset.mem_image.mpr ⟨(z:ZMod (2*n)),Finset.mem_univ _,castRep inside.1 inside.2⟩)

theorem alternatingReading {n m : ℕ} [NeZero (2*n)] (hm : 0 < m) :
    |peakReading n m (fun t => (-1:ℝ)^t.val) (Fin.ofNat (2*n) 0)| =
    |symbol n m Real.pi| := by
  classical
  let e := (ZMod.finEquiv (2*n)).toEquiv.trans (Equiv.subRight (n:ZMod (2*n)))
  have repr (t : Fin (2*n)) : rep n (e t) = (t.val:ℤ)-n := by
    change (((ZMod.finEquiv (2*n) t-n+n).val:Nat):ℤ)-n=_
    rw [sub_add_cancel,peakFin,ZMod.val_natCast_of_lt t.isLt]
  let f := fun z : ℤ => profile n m z * Real.cos ((z:ℝ)*Real.pi)
  have eq : (∑ t : Fin (2*n), ((-1:ℝ)^n) * ((-1:ℝ)^t.val * peakPower n m ((t.val:ZMod (2*n))-n))) =
      (∑ j : ZMod (2*n), f (rep n j)) := by
    apply Fintype.sum_equiv e
    intro t
    have power : peakPower n m ((t.val:ZMod (2*n))-n) = profile n m (rep n (e t)) := by
      simpa only [e,Equiv.trans_apply,Equiv.subRight_apply,RingEquiv.toEquiv_eq_coe,
        RingEquiv.coe_toEquiv,peakFin] using powRep n m (e t)
    rw [power]
    simp only [f,repr,Int.cast_sub,Int.cast_natCast,sub_mul,Real.cos_sub_nat_mul_pi,
      Real.cos_nat_mul_pi]
    ring
  rw [←Finset.mul_sum, signedSumRep f (fun z out => by simp [f,profileZero hm z out])] at eq
  unfold peakReading symbol
  simp only [Fin.val_ofNat, Nat.zero_mod, Nat.cast_zero, sub_zero]
  rw [← sumProfile hm]
  have ea := congrArg abs eq
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at ea
  simp only [abs_div,ea,f]

end Read
end

section
namespace Read

theorem exactResponse (k l : ℕ) :
    ((Finset.univ.sup (Old.Dw l (k+1)):ℕ):ℝ) /
    ((Finset.univ.sup (Old.Tw l (k+1)):ℕ):ℝ) = |symbol (k+1) (l+2) Real.pi| := by
  let j := Fin.ofNat (2*(k+1)) 0
  rw [Old.delta_max (by omega) j,Old.total_max (by omega) j]
  have link (w : Fin (l+2)→Fin (2*(k+1))) (t : Fin (2*(k+1))) :
      Old.mass l (k+1) w t = posted k l w t := rfl
  change (↑(Int.natAbs _) / (↑(∑ t,Old.mass l (k+1) (fun _ => j) t):ℝ)) = _
  rw [Nat.cast_natAbs,Int.cast_abs]
  push_cast
  simp_rw [link]
  rw [←abs_of_nonneg (show 0≤∑ t,(posted k l (fun _ => j) t:ℝ) from
    Finset.sum_nonneg fun t _ => Nat.cast_nonneg _),←abs_div,repeat_reading]
  exact alternatingReading (by omega)

end Read
end

section
namespace Read

noncomputable def rawRatio (k l : ℕ) : ℝ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let mass := Old.mass l (k+1)
  let delta := fun (word : Fin (l+2) → Fin (2*(k+1))) =>
    (∑ t : Fin (2*(k+1)), ((-1 : Int)^t.val) * (mass word t : Int)).natAbs
  let total := fun (word : Fin (l+2) → Fin (2*(k+1))) => ∑ t : Fin (2*(k+1)), mass word t
  let words : Finset (Fin (l+2) → Fin (2*(k+1))) := Finset.univ
  let bestDelta : Nat := words.sup delta
  let bestTotal : Nat := words.sup total
  (bestDelta : ℝ)/(bestTotal : ℝ)

theorem rawRatio_eq (k l : ℕ) : rawRatio k l = |symbol (k+1) (l+2) Real.pi| := by
  rw [←exactResponse]
  unfold rawRatio Old.Dw Old.Tw
  dsimp only
  congr <;> exact Subsingleton.elim _ _

end Read
end

section
namespace Regime
open Filter Topology
noncomputable def measured (extra : ℕ → ℕ) (k : ℕ) :=
  Read.rawRatio k (extra (k+1))

theorem responseLaw (extra : ℕ → ℕ) :
    (Tendsto (measured extra) atTop (𝓝 0) ↔ Tendsto (load extra) atTop (𝓝 0)) ∧
    (Tendsto (measured extra) atTop (𝓝 1) ↔ Tendsto (load extra) atTop atTop) ∧
    ∀ a : ℝ, 0<a → Tendsto (load extra) atTop (𝓝 a) →
      0<EndRegime.theta a ∧ EndRegime.theta a<1 ∧
        Tendsto (measured extra) atTop (𝓝 (EndRegime.theta a)) := by
  have eq : measured extra = rate extra := funext fun k => Read.rawRatio_eq k (extra (k+1))
  rw [eq]
  have mid (φ : ℕ → ℕ) (up : Tendsto φ atTop atTop) {a : ℝ} (ap : 0<a)
      (h : Tendsto (load extra ∘ φ) atTop (𝓝 a)) :
      Tendsto (rate extra ∘ φ) atTop (𝓝 (EndRegime.theta a)) := by
    rw [EndRegime.theta_abs ap]
    exact midAlong extra φ up ap h
  have ends := EndRegime.endpoints (load:=load extra) (response:=rate extra)
    (fun k => by unfold load; positivity)
    (fun φ mono h => Read.endpointZero extra φ mono.tendsto_atTop h)
    (fun φ mono h => Read.endpointTop extra φ mono.tendsto_atTop h)
    (fun φ mono a ap h => ⟨EndRegime.theta a,(EndRegime.theta_between ap).1,
      (EndRegime.theta_between ap).2,mid φ mono.tendsto_atTop ap h⟩)
  refine ⟨ends.1,ends.2,?_⟩
  intro a ap h
  exact ⟨(EndRegime.theta_between ap).1,(EndRegime.theta_between ap).2,mid id tendsto_id ap h⟩

end Regime
end

end PEqualNP.Outside.L_lib_2538

open PEqualNP.Outside.L_lib_2538

theorem PEqualNP.Outside.L_lib_2538 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ extra : Nat → Nat,
  let load := fun (k : Nat) => ((extra (k+1) + 2 : Nat) : ℝ) / ((k+1 : Nat) : ℝ)
  let response := fun (k : Nat) =>
    let n := k+1
    let m := extra n + 2
    let p := 2*n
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
    let delta := fun (word : Fin m → Fin p) =>
      (∑ t : Fin p, ((-1 : Int)^t.val) * (mass word t : Int)).natAbs
    let total := fun (word : Fin m → Fin p) => ∑ t : Fin p, mass word t
    let words : Finset (Fin m → Fin p) := Finset.univ
    let bestDelta : Nat := words.sup delta
    let bestTotal : Nat := words.sup total
    (bestDelta : ℝ) / (bestTotal : ℝ)
  let theta := fun (a : ℝ) =>
    let g := fun (z : Int) => Real.exp (-(9/2 : ℝ)*a*(z : ℝ)^2)
    abs (tsum (fun z : Int => ((-1 : ℝ)^z.natAbs) * g z)) / tsum g
  ((Filter.Tendsto response Filter.atTop (nhds 0)) ↔
     Filter.Tendsto load Filter.atTop (nhds 0)) ∧
  ((Filter.Tendsto response Filter.atTop (nhds 1)) ↔
     Filter.Tendsto load Filter.atTop Filter.atTop) ∧
  ∀ a : ℝ, 0 < a → Filter.Tendsto load Filter.atTop (nhds a) →
    0 < theta a ∧ theta a < 1 ∧ Filter.Tendsto response Filter.atTop (nhds (theta a))) := by
  intro extra
  exact Regime.responseLaw extra
