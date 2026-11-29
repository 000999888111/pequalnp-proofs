import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2558_aux.Ladder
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

end PEqualNP.Outside.L_lib_2558_aux.Ladder

namespace PEqualNP.Outside.L_lib_2558_aux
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open Finset
noncomputable section
def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ := J n ((shift a t:ℤ)-1)
end
end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux
open PEqualNP.Outside.L_lib_2558_aux.Ladder Finset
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
end PEqualNP.Outside.L_lib_2558_aux


namespace PEqualNP.Outside.L_lib_2558_aux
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
namespace Poly
open Ladder Finset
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
    acceptedWord n w ↔ digitTotal w % 6=3 := by
  unfold acceptedWord boundaryResidue
  have scores := score_from_digits w
  have residue : ((digitTotal w:ℕ):ℤ) % 6 = (digitTotal w % 6 : ℕ) := by simp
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
    ∀ m, 0 < m → ∀ z, (poweredPolynomial d m entries).eval z=0 → negativeReal z := by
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
      if digitTotal w % 3=0 then x^(digitTotal w/3) else 0 := by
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
      · by_cases d : digitTotal w % 3=0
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
    1+cubePhase^d+(cubePhase^2)^d = (if d % 3=0 then 3 else 0 : ℂ) := by
  have decompose : d=d/3*3+d % 3 := by omega
  have w₂ : (cubePhase^2)^3=1 := by
    rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,cubePhase_cubed,one_pow]
  conv_lhs => rw [decompose,pow_add,pow_add,mul_comm (d/3) 3,pow_mul,pow_mul,
    cubePhase_cubed,w₂,one_pow,one_mul,one_mul]
  have bounds : d % 3<3 := Nat.mod_lt _ (by decide)
  generalize d % 3=t at *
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
  change 3*(if d % 3=0 then (a^3)^(d/3) else 0) = a^d+(a*cubePhase)^d+(a*cubePhase^2)^d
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
    0 ≤ sampleLevel n i := by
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
    0 ≤ samplePhase n i ∧ samplePhase n i<turnAngle := by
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


noncomputable def exactEntries (n i : ℕ) : ℕ :=
  9 * Nat.card (ExactDifference n ((i:ℤ)-((n-1:ℕ):ℤ)))

lemma autocorrelation_entries (n : ℕ) (hn : 0 < n) (i : ℕ) :
    (autocorrelation n).coeff i = (exactEntries n i:ℂ) := by
  classical
  rw [autocorrelation_coeff n hn i,exactEntries,Nat.card_eq_fintype_card]
  push_cast
  rfl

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

lemma powered_exact_negative (n : ℕ) (positive : 0<n) (m : ℕ) (nonzero : 0 < m) (z : ℂ) :
    (∑ i ∈ Finset.range (2*n-1), (exactEntries n i:ℂ)^m*z^i)=0 → negativeReal z := by
  have base (w : ℂ) : (poweredPolynomial (2*n-2) 1 (exactEntries n)).eval w=0 → negativeReal w := by
    rw [initial_power n positive]
    exact autocorrelation_negative n positive w
  have all := negative_powered_roots (2*n-2) (exactEntries n)
    (exact_entries_constant n positive) (exact_entries_leading n positive) base m nonzero z
  unfold poweredPolynomial at all
  rw [finitePolynomial_eval,show 2*n-2+1=2*n-1 by omega] at all
  exact all
end Poly
end
section
namespace Poly
open Finset Ladder

theorem idx_level {n : ℕ} (w : SideWord n) : idx w = ((wordLevel w).val:ℤ) := by
  have a := score_idx w
  have b := score_on_level w
  unfold total at a
  push_cast at a
  omega

noncomputable def splitExact (n : ℕ) (d : ℤ) : ExactDifference n d ≃ splitPair n d where
  toFun w := by
    let l := w.val.1
    let r := w.val.2
    have hd : idx r-idx l=d := by simpa only [idx_level] using w.property
    exact ⟨⟨idx r,mem_Icc.mpr (idx_bounds r)⟩,⟨r,rfl⟩,⟨l,by dsimp;omega⟩⟩
  invFun v := ⟨(v.2.2.val,v.2.1.val), by
    change ((wordLevel v.2.1.val).val:ℤ) - (wordLevel v.2.2.val).val=d
    rw [←idx_level,←idx_level,v.2.1.property,v.2.2.property]
    ring⟩
  left_inv w := rfl
  right_inv v := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨l,hl⟩⟩ := v
    cases hr
    rfl

theorem exactEntries_eq (n : ℕ) (hn : 0 < n) (i : ℕ) :
    (exactEntries n i:ℝ)=9*J n (i:ℤ) := by
  classical
  let d : ℤ := (i:ℤ)-((n-1:ℕ):ℤ)
  change (↑(9*Nat.card (ExactDifference n d)):ℝ)=_
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.card_eq_fintype_card]
  congr 1
  rw [Fintype.card_congr (splitExact n d),Fintype.card_sigma]
  push_cast [Fintype.card_prod]
  change (∑ k : sector n, (Fintype.card (SideAt n k.val):ℝ) *
    (Fintype.card (SideAt n (k.val-d)):ℝ))=_
  simp only [rail_card]
  unfold J conv reflectRail
  rw [sum_subtype (Icc (0:ℤ) (n-1)) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro k _
  dsimp [d]
  rw [show k-((i:ℤ)-((n-1:ℕ):ℤ))=(n:ℤ)-1-((i:ℤ)-k) by omega]

end Poly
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

noncomputable def parity (n : ℕ) (t : Fin (2*n)) : ℝ := (-1:ℝ)^t.val

noncomputable def scale (k l : ℕ) : ℝ :=
  ∑ t : Fin (2*(k+1)), (posted k l (fun _ => Fin.ofNat (2*(k+1)) 0) t:ℝ)

noncomputable def reading (k l : ℕ) (x : Fin (2*(k+1))→ℝ)
    (w : Fin (l+2)→Fin (2*(k+1))) : ℝ :=
  (∑ t, x t * (posted k l w t:ℝ)) / scale k l

noncomputable def allWords (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : ℝ :=
  ‖fun w => reading k l x w‖

noncomputable def repeated (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : ℝ :=
  ‖fun j => reading k l x (fun _ => j)‖

theorem repeatPeak (k l : ℕ) (x : Fin (2*(k+1))→ℝ) (j : Fin (2*(k+1))) :
    reading k l x (fun _ => j) = peakReading (k+1) (l+2) x j :=
  repeat_reading k l x j

theorem scalePositive (k l : ℕ) : 0 < scale k l := by
  unfold scale
  simp_rw [repeat_factor]
  rw [←Finset.mul_sum,peakPower_shift_sum]
  exact mul_pos (mul_pos (by positivity) (pow_pos (peakEntry_pos (by omega)) _))
    (peakSum_pos (by omega) _)

theorem absParity (k l : ℕ) (w : Fin (l+2)→Fin (2*(k+1))) :
    |reading k l (parity (k+1)) w| = (Old.Dw l (k+1) w:ℝ)/scale k l := by
  rw [reading,abs_div,abs_of_pos (scalePositive k l)]
  unfold Old.Dw
  rw [Nat.cast_natAbs,Int.cast_abs]
  push_cast
  rfl

theorem parityWord (k l : ℕ) (w : Fin (l+2)→Fin (2*(k+1))) (j : Fin (2*(k+1))) :
    |reading k l (parity (k+1)) w| ≤ |reading k l (parity (k+1)) (fun _ => j)| := by
  rw [absParity,absParity,←Old.delta_max (by omega) j]
  apply div_le_div_of_nonneg_right _ (scalePositive k l).le
  exact_mod_cast (Finset.le_sup (f:=Old.Dw l (k+1)) (Finset.mem_univ w))

theorem parityConst (k l : ℕ) (i j : Fin (2*(k+1))) :
    |reading k l (parity (k+1)) (fun _ => i)| =
    |reading k l (parity (k+1)) (fun _ => j)| :=
  le_antisymm (parityWord ..) (parityWord ..)

theorem repeated_le_all (k l : ℕ) (x : Fin (2*(k+1))→ℝ) :
    repeated k l x ≤ allWords k l x := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  exact norm_le_pi_norm (reading k l x) (fun _ => j)

theorem parityAttains (k l : ℕ) :
    allWords k l (parity (k+1)) = repeated k l (parity (k+1)) := by
  apply le_antisymm _ (repeated_le_all ..)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro w
  exact (parityWord k l w 0).trans (norm_le_pi_norm
    (fun j => reading k l (parity (k+1)) (fun _ => j)) 0)

theorem parityValue (k l : ℕ) (j : Fin (2*(k+1))) :
    allWords k l (parity (k+1)) = |reading k l (parity (k+1)) (fun _ => j)| := by
  apply le_antisymm _ (norm_le_pi_norm (reading k l (parity (k+1))) (fun _ => j))
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  exact fun w => parityWord k l w j

theorem wordsNeg (k l : ℕ) (x : Fin (2*(k+1))→ℝ) :
    allWords k l (-x) = allWords k l x := by
  unfold allWords
  rw [show (fun w => reading k l (-x) w) = -(fun w => reading k l x w) by
    funext w
    simp [reading,Finset.sum_neg_distrib,neg_div]]
  exact norm_neg _

end Read
end
section
namespace Read

theorem allWords_iff (k l : ℕ) (x : Fin (2*(k+1)) → ℝ)
    (lower : allWords k l (parity (k+1)) ≤ repeated k l x)
    (classify : repeated k l x = allWords k l (parity (k+1)) ↔
      x=parity (k+1) ∨ x= -parity (k+1)) :
    allWords k l x = allWords k l (parity (k+1)) ↔ x=parity (k+1) ∨ x= -parity (k+1) := by
  constructor
  · intro h
    exact classify.mp (le_antisymm ((repeated_le_all ..).trans h.le) lower)
  · rintro (rfl|rfl)
    · rfl
    · exact wordsNeg ..

end Read
end
section
namespace RegimeExt
open Finset

theorem unitCoordinate {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ‖x‖=1) : ∃ i, |x i|=1 := by
  by_contra! no
  have h : ‖x‖ < 1 := (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact ((Real.norm_eq_abs (x i)).symm.le.trans ((norm_le_pi_norm x i).trans hx.le)).lt_of_ne (no i)
  linarith

theorem upperSaturation {ι : Type*} [Fintype ι] {w y : ι → ℝ} {c : ℝ}
    (positive : ∀ j, 0<w j) (total : ∑ j,w j=1) (cap : ∀ j, y j≤c)
    (attains : ∑ j,w j*y j=c) : ∀ j, y j=c := by
  have each := (sum_eq_sum_iff_of_le (s:=univ)
    (fun j _ => mul_le_mul_of_nonneg_left (cap j) (positive j).le)).mp
      (by rw [←sum_mul,total,one_mul,attains])
  intro j
  exact mul_left_cancel₀ (positive j).ne' (each j (mem_univ _))

theorem absSaturation {ι : Type*} [Fintype ι] {w y : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (positive : ∀ j, 0<w j) (total : ∑ j,w j=1)
    (cap : ∀ j, |y j|≤c) (attains : |∑ j,w j*y j|=c) :
    ∀ j, y j=∑ i,w i*y i := by
  rcases (abs_eq hc).mp attains with h|h
  · simpa only [h] using upperSaturation positive total (fun j => (abs_le.mp (cap j)).2) h
  · have low := upperSaturation (y:=fun j => -y j) positive total
      (fun j => neg_le.mp (abs_le.mp (cap j)).1) (by simp [mul_neg,sum_neg_distrib,h])
    intro j
    rw [h]; linarith [low j]

theorem signedUnit {ι : Type*} [Fintype ι] {par x : ι → ℝ}
    (sign : ∀ i, |par i|=1) (hx : ‖x‖=1)
    (flat : ∀ i j, par i*x i=par j*x j) : x=par ∨ x= -par := by
  obtain ⟨i,hi⟩ := unitCoordinate x hx
  have unit : |par i*x i|=1 := by rw [abs_mul,sign,hi,one_mul]
  have sq (j : ι) : par j*par j=1 := by
    rcases (abs_eq zero_le_one).mp (sign j) with hj|hj <;> rw [hj] <;> norm_num
  have reconstruct (j : ι) : x j=par j*(par i*x i) := by rw [←flat j i,←mul_assoc,sq,one_mul]
  rcases (abs_eq zero_le_one).mp unit with h|h
  · left; funext j; rw [reconstruct,h,mul_one]
  · right; funext j; rw [reconstruct,h]; simp

theorem strictExtrema {ι : Type*} [Fintype ι] (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (par : ι → ℝ) (lam : ℝ) (nz : lam≠0) (sign : ∀ i, |par i|=1)
    (eigen : ‖T par‖=|lam|) (B : ι → ι → ℝ) (positive : ∀ i j, 0<B i j)
    (rows : ∀ i, ∑ j,B i j=1)
    (inv : ∀ x i, ∑ j,B i j*(par j*T x j)=lam*par i*x i)
    (x : ι → ℝ) (hx : ‖x‖=1) :
    |lam| ≤ ‖T x‖ ∧ (‖T x‖=|lam| ↔ x=par ∨ x= -par) := by
  have normOf (h : x=par ∨ x= -par) : ‖T x‖=|lam| := by
    rcases h with rfl|rfl
    · exact eigen
    · simpa using eigen
  have iffCap (cap : ‖T x‖≤|lam|) : x=par ∨ x= -par := by
    obtain ⟨i,pi⟩ := unitCoordinate x hx
    have eq : |∑ j,B i j*(par j*T x j)|=|lam| := by
      rw [inv,abs_mul,abs_mul,sign,pi,mul_one,mul_one]
    have each (j : ι) : |par j*T x j|≤|lam| := by
      rw [abs_mul,sign,one_mul,←Real.norm_eq_abs]
      exact (norm_le_pi_norm (T x) j).trans cap
    have flat := absSaturation (abs_nonneg lam) (positive i) (rows i) each eq
    have all (k : ι) : lam*par k*x k=lam*par i*x i := by
      calc
        _ = ∑ j,B k j*(par j*T x j) := (inv x k).symm
        _ = ∑ j,B k j*(lam*par i*x i) := sum_congr rfl fun j _ => by rw [flat j,inv]
        _ = _ := by rw [←sum_mul,rows,one_mul]
    apply signedUnit sign hx
    intro s t
    exact mul_left_cancel₀ nz (by simpa only [←mul_assoc] using (all s).trans (all t).symm)
  refine ⟨?_,⟨fun h => iffCap h.le,normOf⟩⟩
  by_contra! small
  exact small.ne (normOf (iffCap small.le))

end RegimeExt
end
section
namespace RegimeExt

theorem twoUnit (x : Fin 2 → ℝ) (zero : ∑ j,x j=0) (unit : ‖x‖=1) :
    x=(fun i : Fin 2 => (-1:ℝ)^i.val) ∨ x= -(fun i : Fin 2 => (-1:ℝ)^i.val) := by
  apply signedUnit (fun i => by simp) unit
  intro i j
  rw [Fin.sum_univ_two] at zero
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

theorem allEquality {ι : Type*} {par x : ι → ℝ} {repeated allWords : (ι → ℝ) → ℝ}
    (incl : repeated x≤allWords x) (low : allWords par≤repeated x)
    (character : repeated x=allWords par ↔ x=par ∨ x= -par)
    (neg : allWords (-par)=allWords par) :
    allWords x=allWords par ↔ x=par ∨ x= -par := by
  constructor
  · intro h
    exact character.mp (le_antisymm (incl.trans_eq h) low)
  · rintro (rfl|rfl)
    · rfl
    · exact neg

end RegimeExt
end


section
namespace HalfWitness
open Finset
noncomputable section
variable {A : Type*} [Fintype A] {m : ℕ}

def key (lev : A → ℕ) (o : Fin m) (u : Fin m → A) : Fin m → ℤ :=
  fun i => (lev (u i):ℤ)-lev (u o)

def count (lev : A → ℕ) (d : ℤ) : ℕ := Nat.card {p : A×A // (lev p.2:ℤ)-lev p.1=d}

theorem countPower (lev : A → ℕ) (d : ℤ) :
    (count lev d:ℝ)^m = ∑ u : Fin m → A, ∑ v : Fin m → A,
      if (∀ j, (lev (v j):ℤ)-lev (u j)=d) then 1 else 0 := by
  classical
  let e : (Fin m → {p : A×A // (lev p.2:ℤ)-lev p.1=d}) ≃
      {p : (Fin m → A)×(Fin m → A) // ∀ j, (lev (p.2 j):ℤ)-lev (p.1 j)=d} := {
    toFun := fun f => ⟨(fun j=>(f j).val.1,fun j=>(f j).val.2),fun j=>(f j).property⟩
    invFun := fun p j => ⟨(p.val.1 j,p.val.2 j),p.property j⟩
    left_inv := fun f => rfl
    right_inv := fun p => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_fun,Fintype.card_fin] at h
  rw [← Fintype.sum_prod_type']
  simpa [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole] using
    congrArg (fun z : ℕ => (z:ℝ)) h

theorem signIndex (N u v : ℕ) (hu : u≤N) :
    (-1:ℝ)^(N+v-u)*(-1)^N=(-1)^u*(-1)^v := by
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  split_ifs <;> norm_num <;> omega

omit [Fintype A] in
theorem singleIndex (lev : A → ℕ) (N : ℕ) (bound : ∀ u, lev u≤N) (o : Fin m) (u v : Fin m → A) :
    (∑ i ∈ range (2*N+1), ((-1:ℝ)^i*(-1)^N) *
      (if ∀ j, (lev (v j):ℤ)-lev (u j)=(i:ℤ)-N then 1 else 0)) =
    if key lev o u=key lev o v then (-1:ℝ)^lev (u o)*(-1)^lev (v o) else 0 := by
  classical
  let k := N+lev (v o)-lev (u o)
  have ku : lev (u o)≤N := bound _
  have kv : lev (v o)≤N := bound _
  have km : k∈range (2*N+1) := mem_range.mpr (by dsimp [k]; omega)
  have kk : (k:ℤ)=(N:ℤ)+lev (v o)-lev (u o) := by dsimp [k]; omega
  have cond (i : ℕ) : (∀ j, (lev (v j):ℤ)-lev (u j)=(i:ℤ)-N) ↔ i=k ∧ key lev o u=key lev o v := by
    constructor
    · intro h
      have ho := h o
      refine ⟨by omega,?_⟩
      funext j
      have := h j
      unfold key
      omega
    · rintro ⟨rfl,h⟩ j
      have t := congrFun h j
      change (lev (u j):ℤ)-lev (u o)=(lev (v j):ℤ)-lev (v o) at t
      omega
  by_cases same : key lev o u=key lev o v
  · simp only [cond,same,and_true,ite_true,mul_ite,mul_one,mul_zero,sum_ite_eq',km]
    exact signIndex _ _ _ ku
  · simp [cond,same]

theorem gram (lev : A → ℕ) (N : ℕ) (bound : ∀ u, lev u≤N) (o : Fin m) :
    (∑ i ∈ range (2*N+1), (-1:ℝ)^i*(count lev ((i:ℤ)-N):ℝ)^m)*(-1)^N =
    ∑ b ∈ univ.image (key lev o), (∑ u : Fin m → A, if key lev o u=b then (-1:ℝ)^lev (u o) else 0)^2 := by
  classical
  let s := fun u : Fin m → A => (-1:ℝ)^lev (u o)
  let k := key lev o
  calc
    _ = ∑ u : Fin m → A, ∑ v : Fin m → A, if k u=k v then s u*s v else 0 := by
      rw [sum_mul]
      simp_rw [countPower,show ∀ i : ℕ, ∀ a : ℝ, (-1:ℝ)^i*a*(-1)^N=((-1:ℝ)^i*(-1)^N)*a by intros; ring,
        mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      exact sum_congr rfl fun v _ => singleIndex lev N bound o u v
    _ = _ := by
      change _ = ∑ b ∈ univ.image k, (∑ u, if k u=b then s u else 0)^2
      simp_rw [sq,sum_mul_sum]
      symm
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      by_cases h : k u=k v
      · simp [h,mul_ite,ite_mul,mem_image_of_mem k (mem_univ v)]
      · simp [mul_ite,ite_mul,mem_image_of_mem k (mem_univ v),h]

theorem parityNonzero (lev : A → ℕ) (N : ℕ) (bound : ∀ u, lev u≤N) (a b : A) (az : lev a=0)
    (bn : lev b=N) (l : ℕ) :
    (∑ i ∈ range (2*N+1), (-1:ℝ)^i*(count lev ((i:ℤ)-N):ℝ)^(l+2))≠0 := by
  classical
  let o : Fin (l+2) := ⟨0,by omega⟩
  let i₁ : Fin (l+2) := ⟨1,by omega⟩
  have diff : o≠i₁ := by intro h; have := congrArg Fin.val h; contradiction
  let u : Fin (l+2) → A := fun i => if i=o then a else b
  have only (v : Fin (l+2)→A) (hmatches : key lev o v=key lev o u) : lev (v o)=0 := by
    have h := congrFun hmatches i₁
    simp only [key,u,ite_eq_right (Ne.symm diff),ite_eq_left rfl,az,bn,Nat.cast_zero,sub_zero] at h
    have t := bound (v i₁)
    omega
  have nz : 0 < (∑ v : Fin (l+2)→A, if key lev o v=key lev o u then (-1:ℝ)^lev (v o) else 0) := by
    apply sum_pos'
    · intro v _
      split <;> rename_i h
      · rw [only v h,pow_zero]; norm_num
      · exact le_rfl
    · exact ⟨u,mem_univ _,by simp [u,az]⟩
  have positive := sum_pos' (s:=univ.image (key lev o))
    (fun k _ => sq_nonneg (∑ v : Fin (l+2)→A, if key lev o v=k then (-1:ℝ)^lev (v o) else 0))
    ⟨key lev o u,mem_image_of_mem _ (mem_univ u),sq_pos_of_pos nz⟩
  rw [←gram lev N bound o] at positive
  intro z
  rw [z,zero_mul] at positive
  exact (lt_irrefl _ positive)

end
end HalfWitness
end

section
namespace Poly
open Finset Ladder

theorem minusOneNonzero (n : ℕ) (hn : 0<n) (l : ℕ) :
    (poweredPolynomial (2*n-2) (l+2) (exactEntries n)).eval (-1) ≠ 0 := by
  classical
  let N := n-1
  let lev (w : SideWord n) := (wordLevel w).val
  have bound (w : SideWord n) : lev w≤N := by
    have hi := (wordLevel w).isLt
    dsimp [lev,N]; omega
  have pos := exact_entries_constant n hn
  have countPos : 0 < Nat.card (ExactDifference n ((0:ℤ)-((n-1:ℕ):ℤ))) := by
    change 0<9*Nat.card (ExactDifference n ((0:ℤ)-((n-1:ℕ):ℤ))) at pos
    omega
  rw [Nat.card_eq_fintype_card] at countPos
  obtain ⟨⟨⟨b,a⟩,h⟩⟩ := Fintype.card_pos_iff.mp countPos
  change (lev a:ℤ)-lev b=0-(N:ℤ) at h
  have ba := bound a
  have bb := bound b
  have ne := HalfWitness.parityNonzero lev N bound a b (by omega) (by omega) l
  have degrees : 2*n-2+1=2*N+1 := by dsimp [N];omega
  have coeff (i : ℕ) : exactEntries n i=9*HalfWitness.count lev ((i:ℤ)-N) := rfl
  rw [poweredPolynomial,finitePolynomial_eval,degrees]
  intro zero
  have scaled : (∑ i ∈ range (2*N+1), (9:ℝ)^(l+2) *
      ((-1:ℝ)^i*(HalfWitness.count lev ((i:ℤ)-N):ℝ)^(l+2)))=0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [←zero]
    apply sum_congr rfl
    intro i _
    rw [coeff,Nat.cast_mul,mul_pow]
    push_cast
    ring
  rw [←mul_sum] at scaled
  exact ne ((mul_eq_zero.mp scaled).resolve_left (by positivity))
end Poly
end

section
namespace CycleInv
open Finset
variable {p : ℕ} [NeZero p]

def step (x : ZMod p → ℝ) (i : ZMod p) : ℝ := x (i+1)
def factor (a : ℝ) (x : ZMod p → ℝ) (i : ZMod p) : ℝ := a*x i+step x i
def product : List ℝ → (ZMod p → ℝ) → ZMod p → ℝ
  | [], x => x
  | a::L, x => factor a (product L x)
def eigenvalue (L : List ℝ) : ℝ := (L.map (fun a => a-1)).prod

theorem telescope (a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range n, a^(n-1-j)*(a*f j-f (j+1)) = a^n*f 0-f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have tail := ih (fun j => f (j+1))
    have eqExp (j : ℕ) : n+1-1-(j+1) = n-1-j := by omega
    simp only [Nat.add_sub_cancel, Nat.sub_zero] at *
    have rewriteTail : (∑ j ∈ range n,a^(n-(j+1))*(a*f (j+1)-f (j+1+1))) = _ :=
      sum_congr rfl (fun j _ => congrArg (fun r : ℕ => a^r*(a*f (j+1)-f (j+1+1))) (eqExp j))
    rw [rewriteTail,tail,pow_succ]
    ring

theorem cycleSum (i : ZMod p) (F : ℕ → ℝ) (v : ZMod p → ℝ) :
    ∑ j : ZMod p,F (j-i).val*v j = ∑ k ∈ range p,F k*v (i+(k:ZMod p)) := by
  classical
  calc
    _ = ∑ r : ZMod p,F r.val*v (i+r) := by
      have h := Equiv.sum_comp (Equiv.addLeft i) (fun j : ZMod p => F (j-i).val*v j)
      change (∑ r,F (i+r-i).val*v (i+r)) = _ at h
      simpa using h.symm
    _ = ∑ k : Fin p,F k.val*v (i+(k.val:ZMod p)) := by
      have h := (ZMod.finEquiv p).toEquiv.sum_comp (fun r => F r.val*v (i+r))
      convert h.symm using 1
      apply sum_congr rfl
      intro k _
      have hk : (ZMod.finEquiv p).toEquiv k = (k.val:ZMod p) := by
        cases p with
        | zero => exact Fin.elim0 k
        | succ p => exact (ZMod.natCast_zmod_val (n:=p+1) k).symm
      rw [hk,ZMod.val_natCast_of_lt k.isLt]
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => F k*v (i+(k:ZMod p))) p

def denom (p : ℕ) (a : ℝ) : ℝ := ∑ j ∈ range p,a^(p-1-j)
noncomputable def weights (a : ℝ) (i j : ZMod p) : ℝ := a^(p-1-(j-i).val)/denom p a

theorem denomPos (a : ℝ) (ha : 0<a) : 0<denom p a := by
  exact sum_pos (fun _ _ => pow_pos ha _) ⟨0,mem_range.mpr (NeZero.pos p)⟩

theorem weightsPos (a : ℝ) (ha : 0<a) (i j : ZMod p) : 0<weights a i j :=
  div_pos (pow_pos ha _) (denomPos a ha)

theorem weightedSum (a : ℝ) (i : ZMod p) (v : ZMod p → ℝ) :
    ∑ j : ZMod p,weights a i j*v j = (∑ k ∈ range p,a^(p-1-k)*v (i+(k:ZMod p)))/denom p a := by
  unfold weights
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div,cycleSum i (fun k => a^(p-1-k)) v]

theorem weightsRows (a : ℝ) (ha : 0<a) (i : ZMod p) : ∑ j : ZMod p,weights a i j=1 := by
  have h := weightedSum a i (fun _ => 1)
  simp only [mul_one] at h
  exact h.trans (div_self (denomPos a ha).ne')

theorem oneTwisted (a : ℝ) (ha : 0<a) (x : ZMod p → ℝ) (i : ZMod p) :
    ∑ j : ZMod p, weights a i j*(a*x j-x (j+1)) = (a-1)*x i := by
  rw [weightedSum]
  have h := telescope a p (fun k => x (i+(k:ZMod p)))
  simp only [Nat.cast_zero,add_zero,Nat.cast_add_one,←add_assoc,ZMod.natCast_self] at h
  have c := telescope a p (fun _ => 1)
  simp only [mul_one,←sum_mul] at c
  change denom p a*(a-1)=a^p-1 at c
  apply (div_eq_iff (denomPos a ha).ne').mpr
  rw [h]
  linarith only [congrArg (fun y => y*x i) c]

end CycleInv
end

section
namespace CycleInv
open Finset
variable {p : ℕ} [NeZero p]

def cert (χ : ZMod p → ℝ) (T : (ZMod p → ℝ) → ZMod p → ℝ) (lam : ℝ) : Prop :=
  ∃ B : ZMod p → ZMod p → ℝ, (∀ i j, 0<B i j) ∧ (∀ i,∑ j,B i j=1) ∧
    ∀ x i,∑ j,B i j*(χ j*T x j)=lam*χ i*x i

theorem oneCert (χ : ZMod p → ℝ) (flip : ∀ i,χ (i+1) = -χ i) (a : ℝ) (ha : 0<a) :
    cert χ (factor a) (a-1) := by
  refine ⟨weights a,weightsPos a ha,weightsRows a ha,?_⟩
  intro x i
  calc
    _ = ∑ j,weights a i j*(a*(χ j*x j)-(χ (j+1)*x (j+1))) := by
      apply sum_congr rfl
      intro j _
      rw [flip]
      unfold factor step
      ring
    _ = _ := by rw [oneTwisted a ha]; ring

theorem composeCert {χ : ZMod p → ℝ} {T U : (ZMod p → ℝ) → ZMod p → ℝ} {l m : ℝ}
    (hT : cert χ T l) (hU : cert χ U m) : cert χ (fun x => T (U x)) (l*m) := by
  classical
  obtain ⟨A,ap,ar,ai⟩ := hT
  obtain ⟨B,bp,br,bi⟩ := hU
  refine ⟨fun i j => ∑ k,B i k*A k j,fun i j => sum_pos (fun k _ => mul_pos (bp i k) (ap k j)) univ_nonempty,?_,?_⟩
  · intro i
    rw [sum_comm]
    simp only [←mul_sum,ar,mul_one,br]
  · intro x i
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,←mul_sum,ai]
    calc
      _ = l*(∑ k,B i k*(χ k*U x k)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [bi]; ring

theorem productCert (χ : ZMod p → ℝ) (flip : ∀ i,χ (i+1) = -χ i)
    (L : List ℝ) (hne : L ≠ []) (hp : ∀ a ∈ L, 0<a) :
    cert χ (product L) (eigenvalue L) := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a L ih =>
    have ha := hp a List.mem_cons_self
    cases L with
    | nil => simpa [product,eigenvalue] using oneCert χ flip a ha
    | cons b L =>
      have tail := ih (by simp) (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      simpa [product,eigenvalue] using composeCert (oneCert χ flip a ha) tail

theorem shiftScaleCert {χ : ZMod p → ℝ} (flip : ∀ i,χ (i+1) = -χ i)
    {T : (ZMod p → ℝ) → ZMod p → ℝ} {l : ℝ} (hT : cert χ T l) (c : ℝ) :
    cert χ (fun x i => c*T x (i+1)) (-c*l) := by
  classical
  obtain ⟨B,bp,br,bi⟩ := hT
  refine ⟨fun i j => B i (j+1),fun i j => bp _ _,?_,?_⟩
  · intro i
    exact (Equiv.sum_comp (Equiv.addRight 1) (B i)).trans (br i)
  · intro x i
    have h := Equiv.sum_comp (Equiv.addRight 1) (fun j => B i j*(χ j*T x j))
    change (∑ j,B i (j+1)*(χ (j+1)*T x (j+1))) = _ at h
    calc
      _ = -c*(∑ j,B i (j+1)*(χ (j+1)*T x (j+1))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [flip]; ring
      _ = _ := by rw [h,bi]; ring

end CycleInv
end

section
namespace CycleInv
open Finset
variable {p : ℕ} [NeZero p]

def parity (i : ZMod p) : ℝ := (-1:ℝ)^i.val

theorem parityFlip (hp : 2 ∣ p) (i : ZMod p) : parity (i+1) = -parity i := by
  have valEq : (i+1).val = (i.val+1)%p := by
    have h : i+1 = ((i.val+1 : ℕ) : ZMod p) := by simp
    rw [h,ZMod.val_natCast]
  unfold parity
  rw [valEq,neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ hp]
  rw [←neg_one_pow_eq_pow_mod_two,pow_succ,mul_neg_one]

omit [NeZero p] in
theorem absParity (i : ZMod p) : |parity i|=1 := by simp [parity,abs_pow]

omit [NeZero p] in
theorem productEigen (χ : ZMod p → ℝ) (flip : ∀ i,χ (i+1) = -χ i)
    (L : List ℝ) (i : ZMod p) : product L χ i = eigenvalue L*χ i := by
  induction L generalizing i with
  | nil => simp [product,eigenvalue]
  | cons a L ih =>
    change a*product L χ i + product L χ (i+1) = eigenvalue (a::L)*χ i
    rw [ih,ih,flip]
    simp [eigenvalue]
    ring

theorem eigenvalueNe (L : List ℝ) (h : ∀ a ∈ L,a≠1) : eigenvalue L≠0 := by
  induction L with
  | nil => simp [eigenvalue]
  | cons a L ih =>
    have ha := sub_ne_zero.mpr (h a List.mem_cons_self)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact mul_ne_zero ha hl

theorem shiftedProductCert (hp : 2 ∣ p) (L : List ℝ) (hne : L ≠ []) (ha : ∀ a ∈ L, 0<a)
    (c : ℝ) : cert (parity (p:=p)) (fun x i => c*product L x (i+1)) (-c*eigenvalue L) :=
  shiftScaleCert (parityFlip hp) (productCert parity (parityFlip hp) L hne ha) c

theorem shiftedProductEigen (hp : 2 ∣ p) (L : List ℝ) (c : ℝ) (i : ZMod p) :
    c*product L parity (i+1) = (-c*eigenvalue L)*parity i := by
  rw [productEigen parity (parityFlip hp),parityFlip hp]; ring

end CycleInv
end

section
namespace CycleInv
open Finset
variable {p : ℕ} [NeZero p]

theorem strictShifted (hp : 2∣p) (L : List ℝ) (ne : L≠[]) (hL : ∀ a∈L,0<a ∧ a≠1)
    (c : ℝ) (hc : c≠0) (T : Module.End ℝ (ZMod p → ℝ))
    (eqT : ∀ (x : ZMod p → ℝ) i, T x i = c*product L x (i+1)) :
    0<‖T parity‖ ∧ ∀ (x : ZMod p → ℝ), ‖x‖=1 →
      ‖T parity‖≤‖T x‖ ∧ (‖T x‖=‖T parity‖ ↔ x=parity ∨ x= -parity) := by
  obtain ⟨B,bp,br,bi⟩ := shiftedProductCert hp L ne (fun a h => (hL a h).1) c
  let v := -c*eigenvalue L
  have nz : v≠0 := mul_ne_zero (neg_ne_zero.mpr hc) (eigenvalueNe L (fun a h => (hL a h).2))
  have mag (i : ZMod p) : ‖T parity i‖=|v| := by
    rw [eqT,shiftedProductEigen hp,Real.norm_eq_abs,abs_mul,absParity,mul_one]
  have normEq : ‖T parity‖=|v| := by
    apply le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg v)).mpr (fun i => (mag i).le))
    exact (mag 0).symm.le.trans (norm_le_pi_norm (T parity) 0)
  refine ⟨normEq.symm ▸ abs_pos.mpr nz,?_⟩
  intro x hx
  rw [normEq]
  exact RegimeExt.strictExtrema T parity v nz absParity normEq B bp br
    (fun u i => by simpa only [eqT] using bi u i) x hx

end CycleInv
end

section
namespace Read
open Finset

noncomputable def T (k l : ℕ) :
    (ZMod (2*(k+1))→ℝ) →ₗ[ℝ] (ZMod (2*(k+1))→ℝ) where
  toFun x j := reading k l (x ∘ ZMod.finEquiv _) (fun _ => (ZMod.finEquiv _).symm j)
  map_add' x y := by
    funext j
    simp [reading,Function.comp_apply,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' r x := by
    funext j
    simp [reading,Function.comp_apply,mul_assoc,←Finset.mul_sum,mul_div_assoc]

noncomputable def A (k l : ℕ) : ℝ := (3:ℝ)^((l+2)+1)/((9:ℝ)^(l+2)*scale k l)

theorem Apos (k l : ℕ) : 0 < A k l :=
  div_pos (by positivity) (mul_pos (by positivity) (scalePositive k l))

theorem T_norm (k l : ℕ) (x : ZMod (2*(k+1))→ℝ) :
    ‖T k l x‖ = repeated k l (x ∘ ZMod.finEquiv _) := by
  exact (ZMod.finEquiv (2*(k+1))).symm.surjective.pi_norm_comp _

theorem parity_comp (n : ℕ) [NeZero (2*n)] :
    ((fun i : ZMod (2*n) => (-1:ℝ)^i.val) ∘ ZMod.finEquiv _) = parity n := by
  funext t
  simp only [Function.comp_apply,peakFin,ZMod.val_natCast_of_lt t.isLt,parity]

private theorem fin_shift_sum {n : ℕ} [NeZero (2*n)] (m : ℕ)
    (j : ZMod (2*n)) (x : ZMod (2*n)→ℝ) :
    (∑ t : Fin (2*n), x (ZMod.finEquiv _ t) *
      J n ((shift ((ZMod.finEquiv _).symm j) t:ℤ)-1)^m) =
    ∑ i ∈ range (2*n), J n ((i:ℤ)-1)^m * x (j+i) := by
  let E := ZMod.finEquiv (2*n)
  have valE (v : ZMod (2*n)) : (E.symm v).val=v.val := by
    rw [←ZMod.val_natCast_of_lt (E.symm v).isLt,←peakFin]
    simp [E]
  let e := (E.toEquiv.trans (Equiv.subRight j)).trans E.symm.toEquiv
  let f := fun i : ℕ => J n ((i:ℤ)-1)^m*x (j+i)
  rw [←Fin.sum_univ_eq_sum_range f (2*n)]
  apply Fintype.sum_equiv e
  intro t
  change x (E t) * J n ((shift (E.symm j) t:ℤ)-1)^m =
    J n (((E.symm (E t-j)).val:ℤ)-1)^m * x (j+((E.symm (E t-j)).val:ZMod (2*n)))
  have c (u : Fin (2*n)) : (u.val:ZMod (2*n))=E u := (peakFin u).symm
  rw [c,E.apply_symm_apply,add_sub_cancel, valE, mul_comm]
  unfold shift
  rw [c,c,E.apply_symm_apply]

private theorem skipZero {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : 0 < m) (x : ZMod (2*n)→ℝ)
    (j : ZMod (2*n)) :
    (∑ i ∈ range (2*n), J n ((i:ℤ)-1)^m*x (j+i)) =
    ∑ i ∈ range (2*n-1), J n (i:ℤ)^m*x (j+1+i) := by
  let f := fun i : ℕ => J n ((i:ℤ)-1)^m*x (j+i)
  have first : f 0=0 := by
    dsimp [f]
    rw [jVan n (Or.inl (by omega)),zero_pow hm.ne',zero_mul]
  have split := sum_range_succ' f (2*n-1)
  rw [show 2*n-1+1=2*n by omega,first,add_zero] at split
  exact split.trans (sum_congr rfl (fun i _ => by simp [f,add_comm,add_left_comm]))

theorem T_expansion (k l : ℕ) (x : ZMod (2*(k+1))→ℝ) (j : ZMod (2*(k+1))) :
    T k l x j = A k l *
    ∑ i ∈ range (2*(k+1)-1), (Poly.exactEntries (k+1) i:ℝ)^(l+2)*x (j+1+i) := by
  change (∑ t, x (ZMod.finEquiv _ t)*(posted k l (fun _ => (ZMod.finEquiv _).symm j) t:ℝ)) /
    scale k l = _
  simp only [posted_eq,mass_eq (n:=k+1) (m:=l+2) (by omega) (by omega),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [mul_left_comm (x _)]
  rw [←Finset.mul_sum,fin_shift_sum,skipZero (by omega) _ (by omega)]
  simp_rw [Poly.exactEntries_eq (k+1) (Nat.zero_lt_succ k),mul_pow, mul_assoc ((9:ℝ)^(l+2))]
  rw [←Finset.mul_sum]
  unfold A
  field_simp

end Read
end

section
namespace Read

noncomputable def rawAll (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : ℝ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ‖fun w : Fin (l+2)→Fin (2*(k+1)) =>
    (∑ t, x t * (posted k l w t:ℝ)) /
    ∑ t, (posted k l (fun _ => Fin.ofNat (2*(k+1)) 0) t:ℝ)‖

noncomputable def rawRepeat (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : ℝ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ‖fun j : Fin (2*(k+1)) =>
    (∑ t, x t * (posted k l (fun _ => j) t:ℝ)) /
    ∑ t, (posted k l (fun _ => Fin.ofNat (2*(k+1)) 0) t:ℝ)‖

theorem rawAll_eq (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : rawAll k l x = allWords k l x := by
  unfold rawAll allWords reading scale
  congr
  exact Subsingleton.elim _ _

theorem rawRepeat_eq (k l : ℕ) (x : Fin (2*(k+1))→ℝ) : rawRepeat k l x = repeated k l x := by
  unfold rawRepeat repeated reading scale
  rfl

end Read
end

section
namespace Factors
open Polynomial

theorem realFactors (f : ℝ[X]) (nz : f ≠ 0) (avoid : f.eval (-1) ≠ 0)
    (roots : ∀ z : ℂ, (f.map Complex.ofRealHom).eval z = 0 → z.im = 0 ∧ z.re < 0) :
    ∃ as : List ℝ, as.length = f.natDegree ∧ (∀ a ∈ as, 0 < a ∧ a ≠ 1) ∧
      f = C f.leadingCoeff * (as.map (fun a => X+C a)).prod := by
  classical
  have lift : f.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero nz
  have split : f.Splits := by
    apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
    intro z hz
    obtain ⟨hi,_⟩ := roots z ((Polynomial.mem_roots lift).mp hz)
    exact ⟨z.re,Complex.ext (by simp) (by simp [hi])⟩
  let L := f.roots.toList
  refine ⟨L.map (fun x => -x),?_,?_,?_⟩
  · simp [L,split.natDegree_eq_card_roots]
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hit : r ∈ f.roots := by simpa [L] using hr
    have zero := (Polynomial.mem_roots nz).mp hit
    have zc : (f.map Complex.ofRealHom).eval (r:ℂ) = 0 := by
      change (f.map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0
      rw [Polynomial.eval_map_apply,zero,map_zero]
    obtain ⟨_,neg⟩ := roots (r:ℂ) zc
    refine ⟨by simpa using neg,?_⟩
    intro one
    exact avoid ((by simpa [show r = -1 by linarith only [one]] using zero) : f.eval (-1)=0)
  · calc
      f = C f.leadingCoeff * (f.roots.map (fun r => X-C r)).prod := split.eq_prod_roots
      _ = _ := by
        congr 1
        rw [List.map_map]
        change (f.roots.map (fun r => X-C r)).prod = ((L.map (fun r => X+C (-r)) : List ℝ[X]) : Multiset ℝ[X]).prod
        rw [←Multiset.map_coe,show (L:Multiset ℝ) = f.roots from f.roots.coe_toList]
        simp [sub_eq_add_neg]

end Factors
end

section
namespace Factors
open Polynomial
variable {p : ℕ} [NeZero p]

noncomputable def shiftEnd (p : ℕ) [NeZero p] : Module.End ℝ (ZMod p → ℝ) where
  toFun x i := x (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftPow (k : ℕ) (x : ZMod p → ℝ) (i : ZMod p) :
    ((shiftEnd p)^k) x i = x (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [pow_succ',Module.End.mul_apply]; change ((shiftEnd p)^k) x (i+1) = _; rw [ih]; push_cast; congr 1; ring

noncomputable def coeffPoly (s : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range s, C (c i) * X^i

theorem coeffPoly_eval (s : ℕ) (c : ℕ → ℝ) (x : ZMod p → ℝ) (j : ZMod p) :
    (aeval (shiftEnd p) (coeffPoly s c)) x j = ∑ i ∈ Finset.range s, c i * x (j+i) := by
  simp [coeffPoly,map_sum,Module.End.mul_apply,shiftPow,LinearMap.sum_apply,Finset.sum_apply]

theorem factorsOp (L : List ℝ) (x : ZMod p → ℝ) :
    (aeval (shiftEnd p) ((L.map (fun a => X+C a)).prod)) x = CycleInv.product L x := by
  induction L with
  | nil => simp [CycleInv.product]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,map_add,aeval_X,aeval_C,Module.End.mul_apply,ih]
    funext j
    change (CycleInv.product L x) (j+1)+a*(CycleInv.product L x j) = _
    rw [CycleInv.product,CycleInv.factor,CycleInv.step,add_comm]

theorem factoredAction (s : ℕ) (c : ℕ → ℝ) (A : ℝ) (L : List ℝ)
    (factorized : coeffPoly s c = C A * (L.map (fun a => X+C a)).prod)
    (x : ZMod p → ℝ) (j : ZMod p) :
    (∑ i ∈ Finset.range s,c i*x (j+i)) = A*CycleInv.product L x j := by
  rw [←coeffPoly_eval,factorized,map_mul,aeval_C,Module.End.mul_apply,factorsOp]
  rfl

end Factors
end

section
namespace Factors
open Polynomial

noncomputable def curve (n m : ℕ) : ℝ[X] :=
  coeffPoly (2*n-1) (fun i => (Poly.exactEntries n i:ℝ)^m)

theorem mapCurve (n m : ℕ) (hn : 0<n) :
    (curve n m).map Complex.ofRealHom = Poly.poweredPolynomial (2*n-2) m (Poly.exactEntries n) := by
  unfold curve coeffPoly Poly.poweredPolynomial Poly.finitePolynomial
  rw [show 2*n-2+1=2*n-1 by omega,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
  simp

theorem curveFactors {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (notRoot : (Poly.poweredPolynomial (2*n-2) m (Poly.exactEntries n)).eval (-1) ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ L : List ℝ, L ≠ [] ∧ (∀ a ∈ L, 0<a ∧ a ≠ 1) ∧
      curve n m = C c * (L.map (fun a => X+C a)).prod := by
  have pos : 0<n := by omega
  have deg : (curve n m).natDegree = 2*n-2 := by
    rw [←Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofRealHom.injective (curve n m), mapCurve n m pos]
    exact Poly.powered_degree _ _ _ (Poly.exact_entries_leading n pos)
  have nz : curve n m ≠ 0 := by
    intro eq
    rw [eq,natDegree_zero] at deg
    omega
  have avoid : (curve n m).eval (-1) ≠ 0 := by
    intro root
    apply notRoot
    rw [←mapCurve n m pos,show (-1:ℂ)=Complex.ofRealHom (-1:ℝ) by simp,Polynomial.eval_map_apply,root,map_zero]
  have roots (z : ℂ) (hz : ((curve n m).map Complex.ofRealHom).eval z = 0) :
      z.im=0 ∧ z.re<0 := by
    rw [mapCurve n m pos,Poly.poweredPolynomial,Poly.finitePolynomial_eval, show 2*n-2+1=2*n-1 by omega] at hz
    exact Poly.powered_exact_negative n pos m hm z hz
  obtain ⟨L,len,mem,e⟩ := realFactors (curve n m) nz avoid roots
  refine ⟨_,Polynomial.leadingCoeff_ne_zero.mpr nz,L,?_,mem,e⟩
  intro empty
  rw [empty,List.length_nil,deg] at len
  omega

end Factors
end

section
namespace Read
open Finset

theorem parity_T_norm (k l : ℕ) :
    ‖T k l CycleInv.parity‖=allWords k l (parity (k+1)) := by
  rw [T_norm,parityAttains]
  exact congrArg (repeated k l) (parity_comp (k+1))

theorem twoPositive (l : ℕ) : 0<allWords 0 l (parity 1) := by
  rw [←parity_T_norm 0 l]
  apply (norm_pos_iff.mpr ?_)
  intro h
  have h0 := congrFun h (0:ZMod (2*(0+1)))
  rw [T_expansion] at h0
  simp only [show 2*(0+1)-1=1 by decide,sum_range_one,Nat.cast_zero,add_zero,zero_add,Pi.zero_apply] at h0
  have e : (0:ℝ)<(Poly.exactEntries 1 0:ℝ) := by
    rw [Poly.exactEntries_eq 1 (by decide) 0]
    exact mul_pos (by norm_num) (jPos 1 (by decide) (by decide))
  have neq : CycleInv.parity (1:ZMod 2) ≠ 0 := pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)
  exact (mul_ne_zero (Apos 0 l).ne' (mul_ne_zero (pow_ne_zero _ e.ne') neq)) h0

theorem fromStrict (k l : ℕ) (big : k ≠ 0 →
    0<‖T k l CycleInv.parity‖ ∧ ∀ (x : ZMod (2*(k+1)) → ℝ), ‖x‖=1 →
      ‖T k l CycleInv.parity‖≤‖T k l x‖ ∧
        (‖T k l x‖=‖T k l CycleInv.parity‖ ↔ x=CycleInv.parity ∨ x= -CycleInv.parity)) :
    0<allWords k l (parity (k+1)) ∧ ∀ (x : Fin (2*(k+1))→ℝ), ((∑ i,x i)=0 ∧ ‖x‖=1) →
      allWords k l (parity (k+1))≤repeated k l x ∧
      (repeated k l x=allWords k l (parity (k+1)) ↔ x=parity (k+1) ∨ x= -parity (k+1)) ∧
      (allWords k l x=allWords k l (parity (k+1)) ↔ x=parity (k+1) ∨ x= -parity (k+1)) := by
  by_cases zero : k=0
  · subst k
    refine ⟨twoPositive l,?_⟩
    intro x hx
    have sign : x=parity 1 ∨ x= -parity 1 := RegimeExt.twoUnit x hx.1 hx.2
    have mag : repeated 0 l x=allWords 0 l (parity 1) := by
      rcases sign with (rfl|rfl)
      · exact (parityAttains 0 l).symm
      · rw [←parity_T_norm 0 l,←norm_neg (T 0 l CycleInv.parity),←map_neg,T_norm]
        apply congrArg (repeated 0 l)
        exact congrArg Neg.neg (parity_comp 1).symm
    exact ⟨mag.symm.le,iff_of_true mag sign,allWords_iff 0 l x mag.symm.le (iff_of_true mag sign)⟩
  · obtain ⟨positive,check⟩ := big zero
    refine ⟨(parity_T_norm k l) ▸ positive,?_⟩
    intro x hx
    let E := (ZMod.finEquiv (2*(k+1))).toEquiv
    let u := x ∘ E.symm
    have ue : u ∘ E = x := by funext j; simp [u]
    have par : CycleInv.parity ∘ E = parity (k+1) := parity_comp (k+1)
    have norm : ‖u‖=1 := (E.symm.surjective.pi_norm_comp x).trans hx.2
    obtain ⟨lower,classify⟩ := check u norm
    have exp : ‖T k l u‖=repeated k l x := (T_norm k l u).trans (congrArg (repeated k l) ue)
    rw [parity_T_norm,exp] at lower classify
    have signs : (u=CycleInv.parity ∨ u= -CycleInv.parity) ↔ x=parity (k+1) ∨ x= -parity (k+1) := by
      constructor
      · rintro (h|h)
        · left; rw [←ue,h,par]
        · right; rw [←ue,h,←par]; rfl
      · rintro (h|h)
        · left; funext z; obtain ⟨j,rfl⟩ := E.surjective z
          exact (congrFun ue j).trans ((congrFun h j).trans (congrFun par j).symm)
        · right; funext z; obtain ⟨j,rfl⟩ := E.surjective z
          exact (congrFun ue j).trans ((congrFun h j).trans (congrArg Neg.neg (congrFun par j).symm))
    exact ⟨lower,classify.trans signs,allWords_iff k l x lower (classify.trans signs)⟩

end Read
end

section
open Finset in
theorem complete (k l : ℕ) :
    0<Read.allWords k l (Read.parity (k+1)) ∧ ∀ (x : Fin (2*(k+1))→ℝ), ((∑ i,x i)=0 ∧ ‖x‖=1) →
      Read.allWords k l (Read.parity (k+1))≤Read.repeated k l x ∧
      (Read.repeated k l x=Read.allWords k l (Read.parity (k+1)) ↔ x=Read.parity (k+1) ∨ x= -Read.parity (k+1)) ∧
      (Read.allWords k l x=Read.allWords k l (Read.parity (k+1)) ↔ x=Read.parity (k+1) ∨ x= -Read.parity (k+1)) := by
  apply Read.fromStrict k l
  intro hk
  obtain ⟨c,hc,L,hn,good,fac⟩ := Factors.curveFactors (n:=k+1) (m:=l+2)
    (by omega) (by omega) (Poly.minusOneNonzero (k+1) (by omega) l)
  apply CycleInv.strictShifted (show 2 ∣ 2*(k+1) from ⟨k+1,rfl⟩) L hn good
    (Read.A k l*c) (mul_ne_zero (Read.Apos k l).ne' hc) (Read.T k l)
  intro x j
  rw [Read.T_expansion]
  have eq := Factors.factoredAction (2*(k+1)-1)
    (fun i => (Poly.exactEntries (k+1) i:ℝ)^(l+2)) c L fac x (j+1)
  rw [eq,mul_assoc]
end

end PEqualNP.Outside.L_lib_2558_aux

namespace PEqualNP.Outside.L_lib_2558_aux

open Filter

noncomputable def gain {n : ℕ} (score : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ x, ((∑ t, x t) = 0 ∧ ‖x‖ = 1) ∧ v = score x}

lemma parityAdmissible (k : ℕ) :
    (∑ t : Fin (2 * (k + 1)), Read.parity (k+1) t) = 0 ∧
      ‖Read.parity (k+1)‖ = 1 := by
  constructor
  · simp only [Read.parity, Fin.sum_neg_one_pow]
    simp [even_two_mul]
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)).mpr
      intro t
      simp [Read.parity, Real.norm_eq_abs, abs_pow]
    · have e : ‖Read.parity (k+1) (0 : Fin (2*(k+1)))‖ = 1 := by
        simp [Read.parity]
      exact e ▸ norm_le_pi_norm (Read.parity (k+1)) 0

lemma gains (k l : ℕ) :
    gain (Read.repeated k l) = Read.allWords k l (Read.parity (k+1)) ∧
      gain (Read.allWords k l) = Read.allWords k l (Read.parity (k+1)) := by
  have h := (complete k l).2
  constructor
  · apply IsLeast.csInf_eq
    constructor
    · exact ⟨Read.parity (k+1), parityAdmissible k, Read.parityAttains k l⟩
    · rintro v ⟨x, hx, rfl⟩
      exact (h x hx).1
  · apply IsLeast.csInf_eq
    constructor
    · exact ⟨Read.parity (k+1), parityAdmissible k, rfl⟩
    · rintro v ⟨x, hx, rfl⟩
      exact (h x hx).1.trans (Read.repeated_le_all k l x)

noncomputable def scores (k l : ℕ) : ℝ × ℝ :=
  let parity := Read.rawAll k l (Read.parity (k+1))
  (parity - gain (Read.rawRepeat k l), parity - gain (Read.rawAll k l))

lemma scores_zero (k l : ℕ) : scores k l = (0,0) := by
  have repeat_eq : Read.rawRepeat k l = Read.repeated k l := funext (Read.rawRepeat_eq k l)
  have all_eq : Read.rawAll k l = Read.allWords k l := funext (Read.rawAll_eq k l)
  rw [scores,repeat_eq,all_eq,(gains k l).1,(gains k l).2,sub_self]

end PEqualNP.Outside.L_lib_2558_aux

open PEqualNP.Outside.L_lib_2558_aux in
theorem PEqualNP.Outside.L_lib_2558 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ extra : Nat → Nat,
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
    let gain := fun (score : (Fin p → ℝ) → ℝ) =>
      sInf {v : ℝ | ∃ x, admissible x ∧ v = score x}
    let repeated := gain (fun x => ‖fun j : Fin p => reading x (fun _ => j)‖)
    let allWords := gain (fun x => ‖fun w : Fin m → Fin p => reading x w‖)
    let parity := ‖fun w : Fin m → Fin p => reading (fun t => (-1 : ℝ)^t.val) w‖
    (parity - repeated, parity - allWords)
  Filter.Tendsto (fun k => (scores k).1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => (scores k).2) Filter.atTop (nhds 0) := by
  intro extra
  change Filter.Tendsto (fun k => (scores k (extra (k+1))).1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => (scores k (extra (k+1))).2) Filter.atTop (nhds 0)
  simp_rw [scores_zero]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
