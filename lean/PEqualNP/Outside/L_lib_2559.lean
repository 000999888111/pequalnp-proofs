import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2559.Ladder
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

end PEqualNP.Outside.L_lib_2559.Ladder

namespace PEqualNP.Outside.L_lib_2559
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open Finset
noncomputable section
def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ := J n ((shift a t:ℤ)-1)
end
end PEqualNP.Outside.L_lib_2559

namespace PEqualNP.Outside.L_lib_2559
open PEqualNP.Outside.L_lib_2559.Ladder Finset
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
end PEqualNP.Outside.L_lib_2559


namespace PEqualNP.Outside.L_lib_2559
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
namespace LimitGauss
open Filter Finset MeasureTheory
open scoped Topology

noncomputable def sampleAvg (T : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  (∑ j : Fin n, f (j.val*(T/n)))/(n:ℝ)

theorem meshError {T d ε : ℝ} (hT : 0<T) (n : ℕ) (hn : 0<n) (step : T/n<d)
    (f : ℝ → ℝ) (fc : Continuous f)
    (unif : ∀ x∈Set.Icc 0 T, ∀ y∈Set.Icc 0 T, dist x y < d → dist (f x) (f y) < ε) :
    |sampleAvg T f n - (∫ x in 0..T, f x)/T| ≤ ε := by
  let s := T/(n:ℝ)
  let a (j : Nat) := (j:ℝ)*s
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have sp : 0<s := div_pos hT nr
  have last : a n=T := by dsimp [a,s]; field_simp
  have first : a 0=0 := by simp [a]
  have inc (j : Nat) : a (j+1)-a j=s := by simp [a,add_mul]
  have mon : Monotone a := fun i j ij => mul_le_mul_of_nonneg_right (by exact_mod_cast ij) sp.le
  let I (j : Nat) := ∫ x in a j..a (j+1), f x
  have eqI : ∑ j∈range n, I j = ∫ x in 0..T, f x := by
    rw [←first,←last]
    exact intervalIntegral.sum_integral_adjacent_intervals fun _ _ => fc.intervalIntegrable _ _
  have approx (j : Nat) (hj : j < n) : |s*f (a j)-I j| ≤ ε*s := by
    have ag : a j ≤ a (j+1) := mon (by omega)
    have hsub : (∫ x in a j..a (j+1), (f (a j)-f x)) = s*f (a j)-I j := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (fc.intervalIntegrable _ _),
        intervalIntegral.integral_const,inc,smul_eq_mul]
    rw [←hsub,←Real.norm_eq_abs,←inc j,←abs_of_nonneg (sub_nonneg.mpr ag)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le ag] at hx
    have l : 0 ≤ a j := first ▸ mon (Nat.zero_le _)
    have r : a (j+1) ≤ T := last ▸ mon (Nat.succ_le_of_lt hj)
    have cl : a j ∈ Set.Icc 0 T := ⟨l,ag.trans r⟩
    have xx : x ∈ Set.Icc 0 T := ⟨l.trans hx.1.le,hx.2.trans r⟩
    have dx : dist (a j) x < d := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith [hx.1] : a j-x≤0)]
      have gap := inc j
      change s<d at step
      linarith [hx.2]
    exact (unif _ cl _ xx dx).le
  have packed : |∑ j∈range n, (s*f (a j)-I j)| ≤ T*ε := calc
    _ ≤ ∑ j∈range n, |s*f (a j)-I j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈range n, ε*s := sum_le_sum fun j m => approx j (mem_range.mp m)
    _ = T*ε := by simp only [sum_const,card_range,nsmul_eq_mul]; dsimp [s]; field_simp
  rw [sum_sub_distrib,←Finset.mul_sum,eqI] at packed
  rw [sampleAvg,Fin.sum_univ_eq_sum_range (fun j => f (a j))]
  rw [show (∑ j∈range n, f (a j))/(n:ℝ) - (∫ x in 0..T, f x)/T =
      (s*(∑ j∈range n, f (a j))-(∫ x in 0..T, f x))/T by dsimp [s]; field_simp,
    abs_div,abs_of_pos hT]
  exact (div_le_iff₀ hT).mpr (by linarith)

theorem sampleAvg_tendsto {T : ℝ} (hT : 0<T) (f : ℝ → ℝ) (fc : Continuous f) :
    Tendsto (sampleAvg T f) atTop (𝓝 ((∫ x in 0..T,f x)/T)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hd,unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous fc.continuousOn) (ε/2) (by linarith)
  have divSmall := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop T).eventually_lt_const hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp divSmall
  refine ⟨N+1,fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (meshError hT n (by omega) (hN n (by omega)) f fc unif).trans_lt (by linarith)

end LimitGauss
end

section
namespace LimitGauss
open Filter Finset MeasureTheory
open scoped Topology

noncomputable def angle {p : Nat} (j : Fin p) : ℝ := (j.val:ℝ)*(2*Real.pi / p)

theorem angle_mem {p : Nat} (j : Fin p) : angle j ∈ Set.Icc 0 (2*Real.pi) := by
  have hp : 0<(p:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val:ℝ)≤p := by exact_mod_cast j.isLt.le
  unfold angle
  refine ⟨by positivity,?_⟩
  have := mul_le_mul_of_nonneg_right hj (le_of_lt (div_pos (by positivity : 0<2*Real.pi) hp))
  exact this.trans_eq (by field_simp)

noncomputable def discAvg {p : Nat} (v : Fin p → ℝ) := (∑ j,v j)/(p:ℝ)

theorem avgClose {p : Nat} (hp : 0<p) {f g : Fin p → ℝ} {e : ℝ}
    (bd : ∀ j, |f j-g j|≤e) : |discAvg f - discAvg g| ≤ e := by
  have h := (Finset.abs_sum_le_sum_abs (fun j => f j-g j) univ).trans
    (Finset.sum_le_sum (s:=univ) (fun j _ => bd j))
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have positive : 0<(p:ℝ) := by exact_mod_cast hp
  unfold discAvg
  rw [←sub_div,abs_div,abs_of_pos positive,div_le_iff₀ positive]
  simpa only [mul_comm e] using h

theorem inverseReadout {v : ℝ} (hv : 0<v) {p : Nat → Nat} (hp : Tendsto p atTop atTop)
    (F : (n : Nat) → Fin (p n) → ℝ)
    (close : ∀ ε>0, ∀ᶠ n in atTop, ∀ j, |F n j-sym v (angle j)| ≤ ε) :
    (∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, ∀ j, c≤F n j) ∧
    Tendsto (fun n => discAvg (fun j => 1/F n j)) atTop (𝓝 (avg v)) := by
  obtain ⟨x,hx,mini⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show 0≤2*Real.pi by positivity)) (sym_cont hv).continuousOn
  let c := sym v x
  have cp : 0<c := sym_pos hv x
  have lo {m : Nat} (j : Fin m) : c ≤ sym v (angle j) := mini (angle_mem j)
  have lb : ∀ᶠ n in atTop, ∀ j, c/2 ≤ F n j := by
    filter_upwards [close (c/2) (by linarith)] with n hn j
    have h := (abs_le.mp (hn j)).1
    linarith [lo j]
  refine ⟨⟨c/2,by linarith,lb⟩,?_⟩
  have exactSamples : Tendsto (fun n => discAvg (fun j : Fin (p n) => 1/sym v (angle j)))
      atTop (𝓝 (avg v)) :=
    (sampleAvg_tendsto (T:=2*Real.pi) (by positivity) _ (continuous_const.div (sym_cont hv)
      (fun θ => (sym_pos hv θ).ne'))).comp hp
  have diff : Tendsto (fun n => discAvg (fun j => 1/F n j) -
      discAvg (fun j : Fin (p n) => 1/sym v (angle j))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have finalP : ∀ᶠ n in atTop, 0<p n := hp.eventually (eventually_gt_atTop 0)
    filter_upwards [close (ε*c^2/4) (by positivity),lb,finalP] with n hclose hl hp'
    rw [Real.dist_eq,sub_zero]
    apply lt_of_le_of_lt (avgClose hp' (e:=ε/2) (fun j => ?_)) (by linarith)
    have fp : 0<F n j := by linarith [hl j]
    have gp := sym_pos hv (angle j)
    rw [show 1/F n j-1/sym v (angle j) = (sym v (angle j)-F n j)/(F n j*sym v (angle j)) by field_simp,
      abs_div,abs_of_pos (mul_pos fp gp),abs_sub_comm,div_le_iff₀ (mul_pos fp gp)]
    have b := mul_le_mul (hl j) (lo j) cp.le fp.le
    have m := mul_le_mul_of_nonneg_left b hε.le
    linarith [hclose j]
  simpa only [sub_add_cancel,zero_add] using diff.add exactSamples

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

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mat (B : ι → ι → ℝ) (y : ι → ℝ) (i : ι) : ℝ := ∑ j,B i j*y j
noncomputable def mask (o : ι) (y : ι → ℝ) (j : ι) : ℝ := if j=o then 0 else y j
noncomputable def score (o : ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) : ℝ := ‖mask o (T x)‖
noncomputable def floor (o : ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ x : ι → ℝ, ((∑ j,x j)=0 ∧ ‖x‖=1) ∧ v=score o T x}

private theorem centered {B : ι → ι → ℝ} {y : ι → ℝ} (o i : ι) (zero : ∑ j,y j=0) :
    mat B y i = ∑ j, (B i j-B i o)*mask o y j := by
  have same (j : ι) : (B i j-B i o)*mask o y j = (B i j-B i o)*y j := by
    by_cases h : j=o <;> simp [mask,h]
  simp_rw [same,sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,zero,mul_zero,sub_zero]
  rfl

private theorem normBound (o : ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ)
    (C d : ℝ) (left : ∀ x,mat B (T x)=x)
    (preserve : ∀ x, (∑ j,(T x) j)=∑ j,x j)
    (column : ∀ i, |B i o| ≤ d) (rows : ∀ i, (∑ j,|B i j|) ≤ C)
    (x : ι → ℝ) (zero : ∑ j,x j=0) :
    ‖x‖ ≤ ((Fintype.card ι:ℝ)*d+C)*score o T x := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (column o)
  have hc : 0 ≤ C := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (rows o)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) hc) (norm_nonneg _))).mpr
  intro i
  have z : ∑ j,(T x) j=0 := (preserve x).trans zero
  have e := congrFun (left x) i
  rw [← e,Real.norm_eq_abs,centered o i z]
  calc
    |∑ j,(B i j-B i o)*mask o (T x) j| ≤ ∑ j, |(B i j-B i o)*mask o (T x) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|B i j|+d)*score o T x := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have nm := norm_le_pi_norm (mask o (T x)) j
      rw [Real.norm_eq_abs] at nm
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (column i))) nm
        (abs_nonneg _) (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (column i)))
    _ = ((∑ j,|B i j|)+(Fintype.card ι:ℝ)*d)*score o T x := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [rows i]) (norm_nonneg _)

private theorem trial (o u : ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ)
    (d : ℝ) (right : ∀ y,T (mat B y)=y)
    (preserve : ∀ x, (∑ j,(T x) j)=∑ j,x j)
    (row : ∑ j,B u j=1) (diag : B u o=d) (pos : 1 < (Fintype.card ι:ℝ)*d) :
    ∃ x : ι → ℝ, ((∑ j,x j)=0 ∧ ‖x‖=1) ∧ score o T x ≤ 1/((Fintype.card ι:ℝ)*d-1) := by
  let p : ℝ := Fintype.card ι
  let y : ι → ℝ := fun j => 1-(if j=o then p else 0)
  let w := mat B y
  have zy : ∑ j,y j=0 := by simp [y,p,Finset.sum_sub_distrib]
  have zw : ∑ j,w j=0 := by rw [← preserve w,right]; exact zy
  have wo : w u = 1-p*d := by
    simp only [w,mat,y,mul_sub,mul_one,Finset.sum_sub_distrib,row]
    simp [Finset.sum_ite_eq',mul_ite,diag,mul_comm]
  have wn : p*d-1 ≤ ‖w‖ := by
    have h := norm_le_pi_norm w u
    rw [Real.norm_eq_abs,wo,abs_of_nonpos (by linarith)] at h
    linarith
  have wp : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) wn
  let x := ‖w‖⁻¹ • w
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · change ∑ j,‖w‖⁻¹*w j=0
    rw [← Finset.mul_sum,zw,mul_zero]
  · simp [x,norm_smul,wp.ne']
  · have hmask : mask o (T x) = ‖w‖⁻¹ • mask o y := by
      change mask o (T (‖w‖⁻¹ • mat B y)) = _
      rw [map_smul,right]
      ext j
      by_cases h : j=o <;> simp [mask,h]
    have ym : ‖mask o y‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro j
      by_cases h : j=o <;> simp [mask,y,h]
    rw [score,hmask,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr wp)]
    calc
      ‖w‖⁻¹ * ‖mask o y‖ ≤ ‖w‖⁻¹ * 1 := mul_le_mul_of_nonneg_left ym (inv_pos.mpr wp).le
      _ ≤ 1/(p*d-1) := by
        rw [mul_one,← one_div]
        exact one_div_le_one_div_of_le (by linarith) wn

theorem sandwich (o u : ι) (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (B : ι → ι → ℝ) (C d : ℝ)
    (left : ∀ x, mat B (T x)=x) (right : ∀ y,T (mat B y)=y)
    (preserve : ∀ x, (∑ j,(T x) j)=∑ j,x j)
    (row : ∑ j,B u j=1) (diag : B u o=d)
    (column : ∀ i, |B i o| ≤ d) (rows : ∀ i, (∑ j,|B i j|) ≤ C)
    (pos : 1 < (Fintype.card ι:ℝ)*d) :
    let p : ℝ := Fintype.card ι
    p/(p*d+C) ≤ p*floor o T ∧ p*floor o T ≤ p/(p*d-1) := by
  let p : ℝ := Fintype.card ι
  change p/(p*d+C) ≤ p*floor o T ∧ p*floor o T ≤ p/(p*d-1)
  have p0 : 0 ≤ p := Nat.cast_nonneg _
  obtain ⟨x,adm,hx⟩ := trial o u T B d right preserve row diag pos
  let S := {v:ℝ | ∃ x : ι → ℝ, ((∑ j,x j)=0 ∧ ‖x‖=1) ∧ v=score o T x}
  have mem : score o T x ∈ S := ⟨x,adm,rfl⟩
  have bdd : BddBelow S := ⟨0,by rintro v ⟨u,_,rfl⟩; exact norm_nonneg _⟩
  have c0 : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans (rows o)
  have dpos : 0 < p*d+C := by dsimp [p]; linarith
  constructor
  · rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ p0
    apply le_csInf ⟨_,mem⟩
    rintro v ⟨u,⟨zero,unit⟩,rfl⟩
    have h := normBound o T B C d left preserve column rows u zero
    rw [unit] at h
    exact (div_le_iff₀ dpos).mpr (by simpa only [mul_comm] using h)
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((csInf_le bdd mem).trans hx) p0

end
end Read
end

section
namespace Read

open Finset
open scoped ZMod

noncomputable def cyclicConv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (j : ZMod p) : ℂ :=
  ∑ t : ZMod p, a (j-t)*b t

lemma transform_conv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (cyclicConv a b) k = ZMod.dft a k * ZMod.dft b k := by
  classical
  calc
    ZMod.dft (cyclicConv a b) k =
        ∑ t : ZMod p, ∑ j : ZMod p, ZMod.stdAddChar (-(j*k)) * (a (j-t)*b t) := by
      simp only [ZMod.dft_apply,smul_eq_mul,cyclicConv,mul_sum]
      rw [sum_comm]
    _ = ∑ t : ZMod p, ∑ i : ZMod p, ZMod.stdAddChar (-((i+t)*k)) * (a i*b t) := by
      apply sum_congr rfl
      intro t _
      symm
      apply Fintype.sum_equiv (Equiv.addRight t)
      intro i
      simp
    _ = ZMod.dft a k * ZMod.dft b k := by
      simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [add_mul,neg_add,AddChar.map_add_eq_mul]
      ring

lemma character_conjugate {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,←Circle.coe_inv,Circle.coe_inv_eq_conj]

section
variable {p : ℕ} [NeZero p]

def lift (x : ZMod p → ℝ) (j : ZMod p) : ℂ := x j
noncomputable def op (a : ZMod p → ℝ) : (ZMod p → ℝ) →ₗ[ℝ] (ZMod p → ℝ) :=
  Matrix.mulVecLin (fun i j => a (i-j))

theorem op_apply (a x : ZMod p → ℝ) (i : ZMod p) :
    op a x i = ∑ j, a (i-j)*x j := rfl

private theorem opCast (a x : ZMod p → ℝ) : lift (op a x) = cyclicConv (lift a) (lift x) := by
  funext i
  simp [lift,op_apply,cyclicConv]

private theorem opRe (a : ZMod p → ℝ) (v : ZMod p → ℂ) (i : ZMod p) :
    op a (fun j => (v j).re) i = (cyclicConv (lift a) v i).re := by
  simp [op_apply,cyclicConv,lift,Complex.mul_re]

private theorem reOp (v : ZMod p → ℂ) (a : ZMod p → ℝ) (i : ZMod p) :
    op (fun j => (v j).re) a i = (cyclicConv v (lift a) i).re := by
  simp [op_apply,cyclicConv,lift,Complex.mul_re]

noncomputable def invKernel (σ : ZMod p → ℝ) : ZMod p → ℂ :=
  (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] _).symm (lift (fun k => (σ k)⁻¹))

theorem invKernelDft (σ : ZMod p → ℝ) (k : ZMod p) :
    ZMod.dft (invKernel σ) k = ((σ k)⁻¹ : ℝ) := by
  unfold invKernel
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem invComplex (a σ : ZMod p → ℝ) (spectrum : ∀ k,ZMod.dft (lift a) k=(σ k:ℂ))
    (positive : ∀ k,0 < σ k) (x : ZMod p → ℂ) :
    cyclicConv (invKernel σ) (cyclicConv (lift a) x)=x ∧
    cyclicConv (lift a) (cyclicConv (invKernel σ) x)=x := by
  constructor <;> apply (ZMod.dft : (_ → ℂ) ≃ₗ[ℂ] _).injective <;> funext k
  all_goals
    rw [transform_conv,transform_conv,invKernelDft,spectrum,Complex.ofReal_inv]
    have ne : (σ k:ℂ) ≠ 0 := by exact_mod_cast (positive k).ne'
    field_simp

theorem invReal (a σ : ZMod p → ℝ) (spectrum : ∀ k,ZMod.dft (lift a) k=(σ k:ℂ))
    (positive : ∀ k,0 < σ k) (x : ZMod p → ℝ) :
    op (fun j => (invKernel σ j).re) (op a x)=x ∧
    op a (op (fun j => (invKernel σ j).re) x)=x := by
  obtain ⟨left,right⟩ := invComplex a σ spectrum positive (lift x)
  constructor <;> funext i
  · rw [reOp,opCast,left]; rfl
  · have e : op (fun j => (invKernel σ j).re) x = fun j => (cyclicConv (invKernel σ) (lift x) j).re :=
      funext (reOp (invKernel σ) x)
    rw [e,opRe,right]; rfl

private theorem sumShift (v : ZMod p → ℝ) (i : ZMod p) : (∑ j,v (i-j))=∑ j,v j := by
  exact (Equiv.subLeft i).sum_comp v

private theorem sumShiftR (v : ZMod p → ℝ) (i : ZMod p) : (∑ j,v (j-i))=∑ j,v j := by
  exact (Equiv.subRight i).sum_comp v

theorem opMass (a : ZMod p → ℝ) (mass : ∑ j,a j=1) (x : ZMod p → ℝ) :
    (∑ i,op a x i)=∑ i,x i := by
  simp only [op_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,sumShiftR,mass,one_mul]

theorem invMass (a σ : ZMod p → ℝ) (spectrum : ∀ k,ZMod.dft (lift a) k=(σ k:ℂ))
    (positive : ∀ k,0<σ k) (mass : ∑ j,a j=1) :
    (∑ j,(invKernel σ j).re)=1 := by
  have A : (∑ j,lift a j) = (1:ℂ) := by unfold lift; exact_mod_cast mass
  have s₀ := spectrum 0
  rw [ZMod.dft_apply_zero,A] at s₀
  have sone : (1:ℝ)=σ 0 := by exact_mod_cast s₀
  have h := invKernelDft σ 0
  rw [ZMod.dft_apply_zero,← sone,inv_one,Complex.ofReal_one] at h
  simpa using congrArg Complex.re h

noncomputable def meanInv (σ : ZMod p → ℝ) := (p:ℝ)⁻¹*(∑ k,(σ k)⁻¹)

theorem invAtZero (σ : ZMod p → ℝ) : (invKernel σ 0).re=meanInv σ := by
  simp [invKernel,ZMod.invDFT_apply,meanInv,lift,Complex.mul_re]

theorem invBound (σ : ZMod p → ℝ) (pos : ∀ k,0<σ k) (i : ZMod p) :
    |(invKernel σ i).re| ≤ meanInv σ := by
  apply (Complex.abs_re_le_norm _).trans
  simp only [invKernel,ZMod.invDFT_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast]
  unfold meanInv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have one : ‖ZMod.stdAddChar (k*i)‖=1 := Circle.norm_coe _
  simp [one,lift,norm_mul,Real.norm_eq_abs,abs_of_pos (pos k)]
end

end Read
end

section
namespace Read
open Finset
section
variable {p : ℕ} [NeZero p]

set_option maxHeartbeats 1000000 in
theorem invParseval (σ : ZMod p → ℝ) :
    (∑ j,Complex.normSq (invKernel σ j)) = (p:ℝ)⁻¹ * ∑ k, ((σ k)⁻¹)^2 := by
  let g := invKernel σ
  let c := starRingEnd ℂ
  have cross (k : ZMod p) : (∑ j : ZMod p, ZMod.stdAddChar (k*j)*c (g j)) = c (ZMod.dft g k) := by
    simp only [ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,c]
    apply Finset.sum_congr rfl
    intro j _
    rw [← character_conjugate,neg_neg,mul_comm k j]
  have h : (∑ j, g j*c (g j)) = (p:ℂ)⁻¹ * ∑ k, ((σ k:ℂ)⁻¹)^2 := by
    calc
      (∑ j, g j*c (g j)) = ∑ j : ZMod p, (p:ℂ)⁻¹*(∑ k : ZMod p,
          ZMod.stdAddChar (k*j)*((σ k:ℂ)⁻¹))*c (g j) := by
        apply Finset.sum_congr rfl
        intro j _
        apply congrArg (fun s : ℂ => s*c (g j))
        simp only [g,invKernel,ZMod.invDFT_apply,smul_eq_mul,lift,Complex.ofReal_inv]
      _ = (p:ℂ)⁻¹ * ∑ k : ZMod p, ((σ k:ℂ)⁻¹)*(∑ j : ZMod p, ZMod.stdAddChar (k*j)*c (g j)) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        apply congrArg (fun s : ℂ => (p:ℂ)⁻¹*s)
        apply Finset.sum_congr rfl
        intro k _
        rw [cross,show ZMod.dft g k= ((σ k)⁻¹ : ℝ) from invKernelDft σ k]
        simp [c,pow_two]
  simp only [c,Complex.mul_conj] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

theorem invL1 (σ : ZMod p → ℝ) (M : ℝ) (positive : ∀ k,0<σ k) (cap : ∀ k,(σ k)⁻¹ ≤ M) :
    (∑ j, |(invKernel σ j).re|) ≤ Real.sqrt (p:ℝ)*M := by
  have p0 : (0:ℝ)<p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have M₀ : 0 ≤ M := ((inv_pos.mpr (positive 0)).le).trans (cap 0)
  have phys : (∑ j,((invKernel σ j).re)^2) ≤ ∑ j,Complex.normSq (invKernel σ j) :=
    Finset.sum_le_sum fun j _ => by rw [Complex.normSq_apply]; nlinarith [sq_nonneg (invKernel σ j).im]
  have upper : (∑ k,((σ k)⁻¹)^2) ≤ (p:ℝ)*M^2 := by
    calc
      (∑ k,((σ k)⁻¹)^2) ≤ ∑ _k : ZMod p, M^2 := by
        apply Finset.sum_le_sum
        intro k _
        exact pow_le_pow_left₀ (inv_pos.mpr (positive k)).le (cap k) _
      _ = _ := by simp
  rw [invParseval] at phys
  have one : (∑ j,((invKernel σ j).re)^2) ≤ M^2 := by
    apply phys.trans
    calc
      _ ≤ (p:ℝ)⁻¹*((p:ℝ)*M^2) := mul_le_mul_of_nonneg_left upper (inv_pos.mpr p0).le
      _ = _ := by field_simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
    (fun _ => (1:ℝ)) (fun j => |(invKernel σ j).re|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,sq_abs] at cs
  have cap₂ := cs.trans (mul_le_mul_of_nonneg_left one p0.le)
  have nonneg : 0 ≤ Real.sqrt (p:ℝ)*M := mul_nonneg (Real.sqrt_nonneg _) M₀
  have sq : (Real.sqrt (p:ℝ)*M)^2 = (p:ℝ)*M^2 := by rw [mul_pow,Real.sq_sqrt p0.le]
  rw [←sq] at cap₂
  exact le_of_sq_le_sq cap₂ nonneg

theorem spectralSandwich (a σ : ZMod p → ℝ) (M : ℝ)
    (spectrum : ∀ k,ZMod.dft (lift a) k=(σ k:ℂ)) (positive : ∀ k,0 < σ k)
    (cap : ∀ k,(σ k)⁻¹ ≤ M) (mass : ∑ j,a j=1) (large : 1 < (p:ℝ)*meanInv σ) :
    (p:ℝ)/((p:ℝ)*meanInv σ+Real.sqrt (p:ℝ)*M) ≤ (p:ℝ)*floor 0 (op a) ∧
       (p:ℝ)*floor 0 (op a) ≤ (p:ℝ)/((p:ℝ)*meanInv σ-1) := by
  let B (i j : ZMod p) := (invKernel σ (i-j)).re
  have e (u : ZMod p → ℝ) : mat B u = op (fun j => (invKernel σ j).re) u := rfl
  have left (u : ZMod p → ℝ) : mat B (op a u)=u := (e _).trans (invReal a σ spectrum positive u).1
  have right (u : ZMod p → ℝ) : op a (mat B u)=u := by rw [e]; exact (invReal a σ spectrum positive u).2
  have row : ∑ j,B 0 j=1 := by
    dsimp [B]
    rw [show (∑ j : ZMod p,(invKernel σ (0-j)).re) = ∑ j,(invKernel σ j).re from
      (Equiv.subLeft (0:ZMod p)).sum_comp (fun j => (invKernel σ j).re)]
    exact invMass a σ spectrum positive mass
  have diag : B 0 0 = meanInv σ := by simpa [B] using invAtZero σ
  have col (i : ZMod p) : |B i 0| ≤ meanInv σ := by simpa [B] using invBound σ positive i
  have rows (i : ZMod p) : (∑ j,|B i j|) ≤ Real.sqrt (p:ℝ)*M := by
    apply le_trans _ (invL1 σ M positive cap)
    exact ((Equiv.subLeft i).sum_comp (fun j => |(invKernel σ j).re|)).le
  simpa only [ZMod.card] using sandwich (0:ZMod p) 0 (op a) B _ _ left right (opMass a mass) row diag col rows (by simpa using large)

end
end Read
end

section
namespace Read
noncomputable def peakKernel (n m : Nat) [NeZero (2*n)] (z : ZMod (2*n)) :=
  peakPower n m z / peakSum n m

private def inIndex (n : Nat) [NeZero (2*n)] : Fin (2*n) ≃ ZMod (2*n) :=
  (ZMod.finEquiv (2*n)).toEquiv.trans (Equiv.subLeft (n:ZMod (2*n)))

private def outIndex (n : Nat) [NeZero (2*n)] : Fin (2*n) ≃ ZMod (2*n) :=
  (ZMod.finEquiv (2*n)).toEquiv.trans (Equiv.subLeft (0:ZMod (2*n)))

private theorem inVal {n : Nat} [NeZero (2*n)] (i : Fin (2*n)) : inIndex n i = (n:ZMod (2*n))-i.val := by
  change (n:ZMod (2*n))-ZMod.finEquiv (2*n) i = _
  rw [peakFin]

private theorem outVal {n : Nat} [NeZero (2*n)] (i : Fin (2*n)) : outIndex n i = -(i.val:ZMod (2*n)) := by
  change (0:ZMod (2*n))-ZMod.finEquiv (2*n) i = _
  rw [peakFin,zero_sub]

private theorem readAsOp (n m : Nat) [NeZero (2*n)] (x : ZMod (2*n) → ℝ) (j : Fin (2*n)) :
    peakReading n m (x ∘ inIndex n) j = op (peakKernel n m) x (outIndex n j) := by
  unfold peakReading
  rw [Finset.sum_div,op_apply]
  apply Fintype.sum_equiv (inIndex n)
  intro t
  change x (inIndex n t) * _ / _ = _ * x (inIndex n t)
  rw [outVal,inVal]
  unfold peakKernel
  rw [show -(j.val:ZMod (2*n))-((n:ZMod (2*n))-t.val) = (t.val:ZMod (2*n))-j.val-n by abel]
  ring

private theorem maskAsOp (n m : Nat) [NeZero (2*n)] (x : ZMod (2*n) → ℝ) :
    (fun j : Fin (2*n) => if j.val=0 then (0:ℝ) else peakReading n m (x ∘ inIndex n) j) =
      mask 0 (op (peakKernel n m) x) ∘ outIndex n := by
  funext j
  have iz : outIndex n j=0 ↔ j.val=0 := by
    rw [outVal,neg_eq_zero]
    constructor
    · intro h
      have eq := congrArg ZMod.val h
      simpa [ZMod.val_natCast_of_lt j.isLt] using eq
    · intro h
      simp [h]
  simp only [Function.comp_apply,mask,iz,readAsOp]

theorem peakFloor (n m : Nat) [NeZero (2*n)] :
    sInf {v : ℝ | ∃ x : Fin (2*n) → ℝ, ((∑ i,x i)=0 ∧ ‖x‖=1) ∧
        v=‖fun j : Fin (2*n) => if j.val=0 then (0:ℝ) else peakReading n m x j‖} =
          floor 0 (op (peakKernel n m)) := by
  unfold floor
  apply congrArg sInf
  ext v
  have same (x : ZMod (2*n) → ℝ) :
      (((∑ i : Fin (2*n),(x ∘ inIndex n) i)=0 ∧ ‖x ∘ inIndex n‖=1) ∧
        v=‖fun j : Fin (2*n) => if j.val=0 then (0:ℝ) else peakReading n m (x ∘ inIndex n) j‖) ↔
        (((∑ i,x i)=0 ∧ ‖x‖=1) ∧ v=score 0 (op (peakKernel n m)) x) := by
    rw [(inIndex n).surjective.pi_norm_comp,maskAsOp,(outIndex n).surjective.pi_norm_comp]
    have sum : (∑ i : Fin (2*n), (x ∘ inIndex n) i) = ∑ i,x i := (inIndex n).sum_comp x
    rw [sum]; rfl
  constructor
  · rintro ⟨u,h⟩
    let x := u ∘ (inIndex n).symm
    have e : x ∘ inIndex n = u := by funext i; simp [x]
    exact ⟨x,(same x).mp (e.symm ▸ h)⟩
  · rintro ⟨x,h⟩
    exact ⟨x ∘ inIndex n,(same x).mpr h⟩

theorem peakKernelSum {n : Nat} (hn : 0<n) [NeZero (2*n)] (m : Nat) :
    (∑ i, peakKernel n m i)=1 := by
  unfold peakKernel
  rw [← Finset.sum_div]
  exact div_self (peakSum_pos hn m).ne'

end Read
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

theorem evenKernel {n : ℕ} [NeZero (2*n)] (m : ℕ) (j : ZMod (2*n)) :
    peakKernel n m (-j)=peakKernel n m j := by
  have twice : (n:ZMod (2*n))+(n:ZMod (2*n))=0 := by
    rw [←Nat.cast_add,←two_mul,ZMod.natCast_self]
  have negn : -(n:ZMod (2*n))=n := neg_eq_of_add_eq_zero_left twice
  have eq : -j+n= -(j+n) := by rw [neg_add,negn]
  by_cases h : j+n=0
  · have je : j = -(n:ZMod (2*n)) := eq_neg_of_add_eq_zero_left h
    rw [je,negn,negn]
  have er : rep n (-j) = -rep n j := by
    simp only [rep,eq,ZMod.neg_val,ite_eq_right h]
    have := ZMod.val_lt (j+(n:ZMod (2*n)))
    omega
  unfold peakKernel
  rw [powRep,powRep,er]
  unfold profile
  rw [show (n:ℤ)-1+ -rep n j=(n:ℤ)-1-rep n j by ring,←peakReflect]

private theorem realDft {p : Nat} [NeZero p] (a : ZMod p → ℝ) (ev : ∀ j,a (-j)=a j) (k : ZMod p) :
    ZMod.dft (lift a) k = ((ZMod.dft (lift a) k).re:ℝ) := by
  have re : ZMod.dft (lift a) (-k) = starRingEnd ℂ (ZMod.dft (lift a) k) := by
    simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg,map_sum,map_mul,lift,Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro j _
    rw [←character_conjugate,neg_neg]
  have even := (ZMod.dft_even_iff (Φ:=lift a)).mpr (fun j => congrArg Complex.ofReal (ev j))
  have fixed := re.symm.trans (even k)
  exact (Complex.conj_eq_iff_re.mp fixed).symm

private theorem phaseRe {n : ℕ} [NeZero (2*n)] (j : ZMod (2*n)) (k : Fin (2*n)) :
    (ZMod.stdAddChar (-(j*ZMod.finEquiv _ k))).re =
      Real.cos ((rep n j:ℝ)*LimitGauss.angle k) := by
  let r := rep n j
  have ht : -(j*ZMod.finEquiv _ k) = ((-(r*(k.val:ℤ)) : ℤ):ZMod (2*n)) := by
    push_cast
    rw [peakFin,show (r:ZMod (2*n))= j from repCast j]
  rw [ht,ZMod.stdAddChar_coe]
  have eq : 2*(Real.pi:ℂ)*Complex.I*((-(r*(k.val:ℤ)):ℤ):ℂ)/(2*n:Nat) =
      (((-((r:ℝ)*LimitGauss.angle k):ℝ):ℂ)*Complex.I) := by
    unfold LimitGauss.angle
    push_cast
    ring
  rw [eq,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem peakSpectrum {n m : ℕ} [NeZero (2*n)] (hm : 0 < m) (k : Fin (2*n)) :
    ZMod.dft (lift (peakKernel n m)) (ZMod.finEquiv _ k) = (symbol n m (LimitGauss.angle k):ℂ) := by
  rw [realDft _ (evenKernel m)]
  apply congrArg Complex.ofReal
  simp only [ZMod.dft_apply,smul_eq_mul,Complex.re_sum,Complex.mul_re,lift,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,phaseRe,peakKernel,powRep]
  simp_rw [←mul_div_assoc,mul_comm (Real.cos _) (profile _ _ _)]
  rw [← Finset.sum_div,sumProfile hm]
  unfold symbol
  congr 1
  apply sumRep (n:=n) (fun z => profile n m z*Real.cos ((z:ℝ)*LimitGauss.angle k))
  intro z out
  rw [profileZero hm z out,zero_mul]

end Read
end

section
namespace Read
open Filter Finset
open scoped Topology

noncomputable def postedScore (k l : Nat) : ℝ :=
  ((2*(k+1):Nat):ℝ) * sInf {v : ℝ | ∃ x : Fin (2*(k+1)) → ℝ, ((∑ t,x t)=0 ∧ ‖x‖=1) ∧
    v=‖fun j : Fin (2*(k+1)) => if j.val=0 then (0:ℝ) else
      (∑ t : Fin (2*(k+1)), x t*(posted k l (fun _ => j) t:ℝ)) /
        (∑ t : Fin (2*(k+1)), (posted k l (fun _ => Fin.ofNat (2*(k+1)) 0) t:ℝ))‖}

theorem postedAsFloor (k l : Nat) : postedScore k l =
    ((2*(k+1):Nat):ℝ)*floor 0 (op (peakKernel (k+1) (l+2))) := by
  unfold postedScore
  simp_rw [repeat_reading]
  rw [peakFloor]

private theorem meanFin {p : ℕ} [NeZero p] (σ : ZMod p → ℝ) :
    LimitGauss.discAvg (fun j : Fin p => 1/σ (ZMod.finEquiv p j)) = meanInv σ := by
  unfold LimitGauss.discAvg meanInv
  simp only [div_eq_mul_inv,one_mul]
  rw [mul_comm]
  exact congrArg _ ((ZMod.finEquiv p).toEquiv.sum_comp (fun k => (σ k)⁻¹))

theorem postedLimit (extra : ℕ → ℕ) (v : ℝ) (hv : 0<v)
    (σ : (k : ℕ) → ZMod (2*(k+1)) → ℝ)
    (eig : ∀ k j, ZMod.dft (lift (peakKernel (k+1) (extra (k+1)+2))) j=(σ k j:ℂ))
    (close : ∀ ε>0, ∀ᶠ k in atTop, ∀ j : Fin (2*(k+1)),
      |σ k (ZMod.finEquiv _ j)-LimitGauss.sym v (LimitGauss.angle j)| ≤ ε) :
    0 < LimitGauss.avg v ∧ Tendsto (fun k => postedScore k (extra (k+1))) atTop (𝓝 (1/LimitGauss.avg v)) := by
  let q (k : Nat) : ℝ := ((2*(k+1):Nat):ℝ)
  let d (k : Nat) := meanInv (σ k)
  have P (k : Nat) : 0 < q k := by dsimp [q]; positivity
  have big : Tendsto (fun k : Nat => 2*(k+1)) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun _ h => by omega
  obtain ⟨⟨c,cp,hl⟩,ha⟩ := LimitGauss.inverseReadout hv big
    (fun k j => σ k (ZMod.finEquiv _ j)) close
  have ha' : Tendsto d atTop (𝓝 (LimitGauss.avg v)) := by
    simpa only [meanFin,d] using ha
  have ap := LimitGauss.avg_pos hv
  refine ⟨ap,?_⟩
  have qb : Tendsto q atTop atTop := tendsto_natCast_atTop_atTop.comp big
  have small : Tendsto (fun k => (q k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp qb
  have smallS : Tendsto (fun k => (Real.sqrt (q k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp qb)
  have lower : Tendsto (fun k => d k+(Real.sqrt (q k))⁻¹*c⁻¹) atTop (𝓝 (LimitGauss.avg v)) := by
    simpa only [zero_mul,add_zero] using ha'.add (smallS.mul_const c⁻¹)
  have upper : Tendsto (fun k => d k-(q k)⁻¹) atTop (𝓝 (LimitGauss.avg v)) := by
    simpa only [sub_zero] using ha'.sub small
  have eventual : ∀ᶠ k in atTop, 1 < q k*d k := by
    filter_upwards [upper.eventually (lt_mem_nhds ap)] with k pos
    have h := mul_pos (P k) pos
    rw [mul_sub,mul_inv_cancel₀ (P k).ne'] at h
    linarith
  have bounds : ∀ᶠ k in atTop,
      1/(d k+(Real.sqrt (q k))⁻¹*c⁻¹) ≤ postedScore k (extra (k+1)) ∧
      postedScore k (extra (k+1)) ≤ 1/(d k-(q k)⁻¹) := by
    filter_upwards [hl,eventual] with k gap large
    have gap' (j : ZMod (2*(k+1))) : c ≤ σ k j := by
      obtain ⟨j,rfl⟩ := (ZMod.finEquiv _).surjective j
      exact gap j
    have cap (j : ZMod (2*(k+1))) : (σ k j)⁻¹ ≤ c⁻¹ := inv_anti₀ cp (gap' j)
    have h := spectralSandwich (peakKernel (k+1) (extra (k+1)+2)) (σ k) c⁻¹ (eig k)
      (fun j => cp.trans_le (gap' j)) cap (peakKernelSum (by omega) _) large
    change q k/(q k*d k+Real.sqrt (q k)*c⁻¹) ≤ _ ∧ _ ≤ q k/(q k*d k-1) at h
    rw [postedAsFloor]
    have sr := Real.sqrt_pos.mpr (P k)
    have sqr := Real.sq_sqrt (P k).le
    have lden : q k*d k+Real.sqrt (q k)*c⁻¹ = q k*(d k+(Real.sqrt (q k))⁻¹*c⁻¹) := by
      have qr : q k*(Real.sqrt (q k))⁻¹=Real.sqrt (q k) := by
        field_simp [sr.ne']; nlinarith [sqr]
      rw [mul_add,←mul_assoc,qr]
    have uden : q k*d k-1 = q k*(d k-(q k)⁻¹) := by
      rw [mul_sub,mul_inv_cancel₀ (P k).ne']
    rw [lden,uden,div_mul_eq_div_div,div_mul_eq_div_div,div_self (P k).ne'] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds.div lower ap.ne')
    (tendsto_const_nhds.div upper ap.ne') (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
end Read
end

section
namespace Read
open Filter
open scoped Topology

theorem profileLimit (extra : ℕ → ℕ) (v : ℝ) (hv : 0<v)
    (close : ∀ ε>0, ∀ᶠ k in atTop, ∀ θ : ℝ,
      |symbol (k+1) (extra (k+1)+2) θ-LimitGauss.sym v θ| ≤ ε) :
    0 < LimitGauss.avg v ∧ Tendsto (fun k => postedScore k (extra (k+1))) atTop (𝓝 (1/LimitGauss.avg v)) := by
  let σ (k : Nat) (j : ZMod (2*(k+1))) :=
    symbol (k+1) (extra (k+1)+2) (LimitGauss.angle ((ZMod.finEquiv _).symm j))
  apply postedLimit extra v hv σ
  · intro k j
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv _).surjective j
    simpa only [σ,RingEquiv.symm_apply_apply] using peakSpectrum (n:=k+1) (m:=extra (k+1)+2) (by omega) i
  · intro ε pos
    filter_upwards [close ε pos] with k h j
    simpa only [σ,RingEquiv.symm_apply_apply] using h (LimitGauss.angle j)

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

theorem uniformSymbol {v : ℝ} (hv : 0<v) (m : ℕ → ℕ)
    (point : ∀ z : ℤ, Tendsto (fun k => profile (k+1) (m k) z) atTop
      (𝓝 (LimitGauss.wgt v z))) :
    ∀ ε>0, ∀ᶠ k in atTop, ∀ θ : ℝ,
    |symbol (k+1) (m k) θ - LimitGauss.sym v θ| ≤ ε := by
  let H := fun k z => profile (k+1) (m k) z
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
    change (J (k+1) (_+0)/J (k+1) _)^(m k)=1
    rw [add_zero,div_self (peakEntry_pos (Nat.zero_lt_succ k)).ne', one_pow]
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
    exact (profile_geom (Nat.zero_lt_succ k) (m k) z).trans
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

end PEqualNP.Outside.L_lib_2559

open PEqualNP.Outside.L_lib_2559

theorem PEqualNP.Outside.L_lib_2559 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ extra : Nat → Nat,
  let load := fun (k : Nat) => ((extra (k+1) + 2 : Nat) : ℝ) / ((k+1 : Nat) : ℝ)
  let scores := fun (k : Nat) =>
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
    let scale : ℝ := ∑ t : Fin p, (mass (fun _ => Fin.ofNat p 0) t : ℝ)
    let reading := fun (x : Fin p → ℝ) (w : Fin m → Fin p) =>
      (∑ t : Fin p, x t * (mass w t : ℝ)) / scale
    let admissible := fun (x : Fin p → ℝ) => (∑ t : Fin p, x t) = 0 ∧ ‖x‖ = 1
    let score := fun (x : Fin p → ℝ) =>
      ‖fun j : Fin p => if j.val = 0 then (0 : ℝ) else reading x (fun _ => j)‖
    (p : ℝ) * sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
  ∀ a : ℝ, 0 < a → Filter.Tendsto load Filter.atTop (nhds a) →
    let weight := fun (z : Int) => Real.exp (-(9/2 : ℝ)*a*(z : ℝ)^2)
    let symbol := fun θ : ℝ => tsum (fun z : Int => weight z * Real.cos ((z : ℝ)*θ)) / tsum weight
    let diagonal := intervalIntegral (fun θ : ℝ => 1 / symbol θ) 0 (2*Real.pi) MeasureTheory.volume / (2*Real.pi)
    0 < diagonal ∧ Filter.Tendsto scores Filter.atTop (nhds (1 / diagonal))) := by
  intro extra
  change ∀ a : ℝ, _
  intro a ha load
  have hv : 0 < (9/2:ℝ)*a := by positivity
  have H := Read.profileLimit extra _ hv
    (Read.uniformSymbol hv (fun k => extra (k+1)+2) (LocalTri.profileLimit extra a load))
  simpa only [LimitGauss.avg,LimitGauss.sym,LimitGauss.wgt,Read.postedScore,posted,neg_mul] using H
