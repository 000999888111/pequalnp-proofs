import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2735.Ladder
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
  (∀ j  ≤  h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_bounds (a b : Color) : -1  ≤  step a b ∧ step a b  ≤  1 := by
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

lemma rotation_bounds (r s : Rung) : -1  ≤  rotation r s ∧ rotation r s  ≤  1 := by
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
    (bounded : ∀ j < n, -1  ≤  f j ∧ f j  ≤  1) :
    -(n:ℤ)  ≤  ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j  ≤  (n:ℤ) := by
  have lower : ∑ _j ∈ range n, (-1:ℤ)  ≤  ∑ j ∈ range n, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).1)
  have upper : ∑ j ∈ range n, f j  ≤  ∑ _j ∈ range n, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).2)
  exact ⟨by simpa using lower, by simpa using upper⟩

lemma difference_bound_with_zero {n k : ℕ} (f : ℕ → ℤ)
    (inside : k < n) (zero : f k = 0)
    (bounded : ∀ j < n, -1  ≤  f j ∧ f j  ≤  1) :
    -(n:ℤ)+1  ≤  ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j  ≤  (n:ℤ)-1 := by
  have atK : k ∈ range n := mem_range.mpr inside
  have eq := sum_erase_add (range n) f atK
  rw [zero, add_zero] at eq
  have lower : ∑ _j ∈ (range n).erase k, (-1:ℤ)  ≤  ∑ j ∈ (range n).erase k, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).1)
  have upper : ∑ j ∈ (range n).erase k, f j  ≤  ∑ _j ∈ (range n).erase k, (1:ℤ) :=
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
    (-(h:ℤ) + loss  ≤  adjusted ∧ adjusted  ≤  (h:ℤ) - loss) := by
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
    (lower : -(h:ℤ)  ≤  total) (upper : total  ≤  (h:ℤ)) (parity : total % 2 = (h:ℤ) % 2) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = r ∧
      shaft h = shiftRung total r ∧ innerSum h shaft = total := by
  let rises : ℤ := ((h:ℤ) + total) / 2
  have risesBounds : 0  ≤  rises ∧ rises  ≤  (h:ℤ) := by dsimp [rises]; omega
  have endOffset : 2 * rises - (h:ℤ) = total := by dsimp [rises]; omega
  let offset : ℕ → ℤ := fun j => if (j:ℤ)  ≤  rises then (j:ℤ) else 2*rises - (j:ℤ)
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
            (-(h:ℤ) + loss  ≤  adjusted ∧ adjusted  ≤  (h:ℤ) - loss)) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = a ∧
      shaft h = b ∧ innerSum h shaft = score := by
  by_cases same : potential a = potential b
  · have fits' : -(h:ℤ)  ≤  score ∧ score  ≤  (h:ℤ) := by simpa [same] using fits
    obtain ⟨shaft,proper,start,finish,value⟩ := translatedWalk a aGood h score fits'.1 fits'.2 parity
    exact ⟨shaft,proper,start,finish.trans (shiftRung_to aGood bGood same color),value⟩
  · have aSwapGood : rungProper a.swap := fun eq => aGood eq.symm
    have aSwapSteps : consecutive a a.swap := ⟨aGood,Ne.symm aGood⟩
    obtain ⟨newOrient,flipCost⟩ := swapped_orientation a b aGood same
    let d := h-1
    have len : d+1=h := by dsimp [d]; omega
    have lenInt : (d:ℤ)+1 = (h:ℤ) := by exact_mod_cast len
    let rest := score - step a.2 a.1
    have restFits : -(d:ℤ)  ≤  rest ∧ rest  ≤  (d:ℤ) := by
      have inequality : -(h:ℤ)+1  ≤  rest ∧ rest  ≤  (h:ℤ)-1 := by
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
  if hi : i< h then moves ⟨i,hi⟩ else 0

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
  have align (j : ℕ) (inside : j  ≤  h) :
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

def gridLive (h x y : ℕ) : Prop := ¬ (x=2 ∧ 1< y ∧ y<1+h)

def gridRule {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ h+2,
    (¬ gridLive h x y → gridAt f x y = 0) ∧
    (gridLive h x y →
      (x<4 → gridLive h (x+1) y → gridAt f x y ≠ gridAt f (x+1) y) ∧
      (y< h+2 → gridLive h x (y+1) → gridAt f x y ≠ gridAt f x (y+1)))

def bottomMark (x : ℕ) : Color := if x=0 ∨ x=4 then 1 else 0
def topMark (x : ℕ) : Color := if x=0 ∨ x=4 then 0 else 1

def gridMarks {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x ≤ 4, x≠2 →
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
    {x y : ℕ} (xh : x<4) (yh : y ≤ h+2) (alive : gridLive h x y)
    (next : gridLive h (x+1) y) : gridAt f x y ≠ gridAt f (x+1) y :=
  ((good x (by omega) y yh).2 alive).1 xh next

lemma grid_edge_vertical {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x ≤ 4) (yh : y< h+2) (alive : gridLive h x y)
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
  (∀ j  ≤  h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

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
  bottom H i  ≤  y ∧ y  ≤  top H i

lemma bottom_zero (H : ℕ → ℕ) : bottom H 0 = 1 := by simp [bottom]
lemma bottom_succ (H : ℕ → ℕ) (i : ℕ) : bottom H (i+1) = top H i+1 := by
  simp only [bottom,top,sum_range_succ]
  omega

lemma bottom_pos (H : ℕ → ℕ) (i : ℕ) : 0 < bottom H i := by unfold bottom; omega

lemma bottom_mono (H : ℕ → ℕ) : Monotone (bottom H) :=
  monotone_nat_of_le_succ (fun i => by rw [bottom_succ]; unfold top; omega)

lemma band_short {H : ℕ → ℕ} {n i y : ℕ} (hi : i < n) (inBand : band H i y) :
    0 < y ∧ y < bottom H n := by
  have ceil := bottom_mono H (show i+1  ≤  n by omega)
  rw [bottom_succ] at ceil
  have pos := bottom_pos H i
  exact ⟨by have := inBand.1; omega, by have := inBand.2; omega⟩

lemma band_unique_of_order {H : ℕ → ℕ} {i j y : ℕ} (lt : i < j)
    (a : band H i y) (b : band H j y) : False := by
  have m := bottom_mono H (show i+1  ≤  j by omega)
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

lemma Y_odd (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i  ≤  n) :
    Y n H (2*i+1) = bottom H i := by
  unfold Y
  rw [if_neg (by omega)]
  split_ifs with last even
  · congr 1; omega
  · omega
  · rw [show (2*i+1-1)/2 = i by omega,Nat.add_zero]

lemma Y_even (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i+1  ≤  n) :
    Y n H (2*i+2) = top H i := by
  unfold Y top
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (2*i+2-1)/2 = i by omega]

lemma Y_zero (n : ℕ) (H : ℕ → ℕ) : Y n H 0 = 0 := by simp [Y]

lemma marked_in_grid (n : ℕ) (H : ℕ → ℕ) {j : ℕ} (hj : j  ≤  2*n+1) :
    Y n H j  ≤  bottom H n ∧ ∀ x, live n H x (Y n H j) := by
  have options : j=0 ∨ (∃ i  ≤  n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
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

lemma strip_adjacent (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i  ≤  n) :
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
  rows : ∀ j  ≤  2*n+1, ∀ x < 4, markRow C mid x j ≠ markRow C mid (x+1) j
  joins : ∀ i  ≤  n, ∀ x  ≤  4, markRow C mid x (2*i) ≠ markRow C mid x (2*i+1)

def stackProper (n : ℕ) (H : ℕ → ℕ) (f : Coloring) : Prop :=
  ∀ x  ≤  4, ∀ y  ≤  bottom H n, live n H x y →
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
    (height : ∀ i < n, 2  ≤  H i) {j : ℕ} (hj : j  ≤  2*n+1) (x : ℕ) :
    filled P mid x (Y n H j) = markRow C mid x j := by
  have options : j=0 ∨ (∃ i  ≤  n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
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
    (size : ∀ i < n, 2  ≤  H i) {j x : ℕ} (hj : j  ≤  2*n+1) (hx : x < 4) :
    filled P mid x (Y n H j) ≠ filled P mid (x+1) (Y n H j) := by
  rw [filled_marks P mid size hj x, filled_marks P mid size hj (x+1)]
  exact rows.rows j hj x hx

lemma strip_proper_step {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2  ≤  H i) {i x : ℕ} (hi : i  ≤  n) (hx : x  ≤  4) :
    filled P mid x (Y n H (2*i)) ≠ filled P mid x (Y n H (2*i)+1) := by
  rw [strip_adjacent n H hi, filled_marks P mid size (by omega), filled_marks P mid size (by omega)]
  exact rows.joins i hi x hx

lemma filled_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2  ≤  H i) :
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
    · rw [yb,←Y_odd n H (show i  ≤  n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yt : y = top H i
    · rw [yt,←Y_even n H (show i+1  ≤  n by omega)]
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
    have depth : y-bottom H i  ≤  H i := by have high := inBand.2; unfold top at high; omega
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
    · have even := Y_even n H (show i+1  ≤  n by omega)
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
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j  ≤  H i) :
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
    {x y : ℕ} (xh : x ≤ 4) (yh : y ≤ h+2) :
    gridAt (writeGrid l r vL vR before after) x y =
      Grid.filled (piecesOf l r vL vR) (centers before after) x y := by
  unfold gridAt writeGrid
  have xl : x<5 := by omega
  have yl : y< h+3 := by omega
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

lemma write_rules {h : ℕ} (height : 2 ≤ h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridRule (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have proper : Grid.stackProper 1 (constantHeight h) (Grid.filled P mid) :=
    Grid.filled_proper (prescribed_rows_good before after) (fun _ _ => height)
  intro x hx y hy
  constructor
  · intro missing
    have excluded : x=2 ∧ 1< y ∧ y<1+h := by simpa only [gridLive,not_not] using missing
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

lemma write_marks {h : ℕ} (height : 2 ≤ h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridMarks (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have rule (j x : ℕ) (hj : j ≤ 3) (hx : x ≤ 4) :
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

noncomputable def writePayload {h : ℕ} (height : 2 ≤ h) (data : GridPayload h) : GoodGrid h :=
  ⟨writeGrid data.1.1.val data.1.2.val data.1.1.property data.1.2.property data.2.1 data.2.2,
    write_rules height _ _,write_marks height _ _⟩

lemma written_tracks {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) :
    leftTrack (writeGrid l r vL vR before after) = l ∧
    rightTrack (writeGrid l r vL vR before after) = r := by
  have cells (j : Fin (h+1)) :=
    Grid.read_piece (piecesOf l r vL vR) (centers before after) (i:=0) (by decide)
      (j:=j.val) (by have := j.isLt; change j.val  ≤  h; omega)
  rw [one_bottom] at cells
  have went (j : Fin (h+1)) (x : ℕ) (hx : x ≤ 4) := at_write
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

lemma written_mids {h : ℕ} (height : 2 ≤ h) (l r : rungPath h) (vL : fixedEnds h l)
    (vR : fixedEnds h r) (before after : MidPair) :
    let f := writeGrid l r vL vR before after
    (gridAt f 2 0,gridAt f 2 1) = before.val ∧
      (gridAt f 2 (1+h),gridAt f 2 (h+2)) = after.val := by
  dsimp
  have written (y : ℕ) (bound : y ≤ h+2) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=2) (y:=y) (by decide) bound
  rw [written 0 (by omega),written 1 (by omega),written (1+h) (by omega),written (h+2) le_rfl]
  have lo := Grid.filled_bottom (piecesOf l r vL vR) (centers before after) (i:=0) (by decide) 2
  have hi := Grid.filled_top (piecesOf l r vL vR) (centers before after) (i:=0)
    (by decide) (by change 0< h; omega) 2
  rw [one_bottom] at lo
  rw [one_top] at hi
  rw [lo,hi]
  simp [Grid.filled,Grid.markRow,one_ceiling,centers]

lemma read_written {h : ℕ} (height : 2 ≤ h) (data : GridPayload h) :
    readGrid (writePayload height data) = data := by
  obtain ⟨⟨l,r⟩,before,after⟩ := data
  have ladders := written_tracks l.val r.val l.property r.property before after
  have middle := written_mids height l.val r.val l.property r.property before after
  exact Prod.ext (Prod.ext (Subtype.ext ladders.1) (Subtype.ext ladders.2))
    (Prod.ext (Subtype.ext middle.1) (Subtype.ext middle.2))

lemma write_read {h : ℕ} (height : 2 ≤ h) (g : GoodGrid h) :
    writePayload height (readGrid g) = g := by
  apply Subtype.ext
  funext col row
  let f := g.val
  let x := col.val
  let y := row.val
  have xh : x ≤ 4 := by dsimp [x]; have := col.isLt; omega
  have yh : y ≤ h+2 := by dsimp [y]; have := row.isLt; omega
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
  have depth : y-1< h+1 := by omega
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

noncomputable def gridPiecesEquiv (h : ℕ) (height : 2 ≤ h) : GoodGrid h ≃ GridPayload h where
  toFun := readGrid
  invFun := writePayload height
  left_inv := write_read height
  right_inv := read_written height


lemma step_opposite (a b : Color) (different : a≠b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma winding_cross_zero {h : ℕ} (f : GoodGrid h) {y : ℕ} (bound : y ≤ h+2)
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
  have marks (x : ℕ) (bound : x ≤ 4) (side : x≠2) := f.property.2 x bound side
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

noncomputable def gridWordEquiv (n : ℕ) (positive : 0< n) :
    GoodGrid (3*n) ≃ TwoWords n × (MidPair × MidPair) :=
  (gridPiecesEquiv (3*n) (by omega)).trans
    (Equiv.prodCongr (Equiv.prodCongr (ladderWordsEquiv n).symm (ladderWordsEquiv n).symm) (Equiv.refl _))

def wordCharge (n : ℕ) (w : SideWord n) : ZMod (2*n) := sideIndex n w.val

lemma grid_winding_mod (n : ℕ) (positive : 0< n) (f : GoodGrid (3*n)) (a : ℤ) :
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

end PEqualNP.Outside.L_lib_2735.Ladder

namespace PEqualNP.Outside.L_lib_2735.Descartes

open Polynomial

theorem sv_bound : ∀ (k : ℕ) (P : Polynomial ℝ), P ≠ 0 → P.support.card = k + 1 →
    P.signVariations + 1  ≤  P.support.card := by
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

end PEqualNP.Outside.L_lib_2735.Descartes

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Descartes in
theorem positive_roots : ∀ (p : Polynomial ℝ), p ≠ 0 →
  (p.roots.toFinset.filter (fun x => 0 < x)).card + 1  ≤  p.support.card := by
  intro p hp
  have hc : 0 < p.support.card := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)
  have hs := sv_bound (p.support.card - 1) p hp (by omega)
  have hr := Polynomial.roots_countP_pos_le_signVariations p
  have ht : (p.roots.toFinset.filter (fun x => 0 < x)).card  ≤  p.roots.countP (fun x => 0 < x) := by
    rw [← Multiset.toFinset_filter, Multiset.countP_eq_card_filter]
    exact Multiset.toFinset_card_le _
  omega

end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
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
  have deg : P.support.card  ≤  Fintype.card I := by
    have sub : P.support ⊆ Finset.univ.image expn := by
      intro k hk
      by_contra! miss
      have hm : ∀ i, expn i ≠ k := by simpa using miss
      exact (Polynomial.mem_support_iff.mp hk) (by simp [coeffP,hm])
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have many : Fintype.card I  ≤  (P.roots.toFinset.filter (fun x => 0 < x)).card := by
    have sub : Finset.univ.image base ⊆ P.roots.toFinset.filter (fun x => 0 < x) := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_filter.mpr
      refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ?_),hp j⟩
      have h := congrFun hvM j
      simpa [Polynomial.IsRoot,P,Polynomial.eval_finsetSum,Matrix.vecMul,dotProduct,M] using h
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card sub
  have bound := PEqualNP.Outside.L_lib_2735.positive_roots P hP
  omega
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open Finset
noncomputable section
abbrev Seq := ℤ → ℝ
def minor (f : Seq) (x y u v : ℤ) :=
  f (u-x)*f (v-y) - f (v-x)*f (u-y)
def TP (f : Seq) := ∀ x y u v : ℤ, x  ≤  y → u  ≤  v → 0  ≤  minor f x y u v
def center (f : Seq) (j : ℤ) := f j * f j - f (j+1) * f (j-1)
def bounded (L : ℤ) (f : Seq) := ∀ j, j < 0 ∨ L < j → f j = 0
def conv (L : ℤ) (f g : Seq) (t : ℤ) : ℝ := ∑ i ∈ Icc 0 L, f i*g (t-i)
lemma center_eq (f : Seq) (k j : ℤ) : minor f k (k+1) (j+k) (j+k+1) = center f j := by
  simp [minor,center,show j+k+1-(k+1)=j by omega,show j+k+1-k=j+1 by omega,
    show j+k-(k+1)=j-1 by omega]
lemma transConv {L : ℤ} {f : Seq} (bf : bounded L f) (g : Seq)
    {x lo hi : ℤ} (a : lo  ≤  x) (b : x  ≤  hi) (u : ℤ) :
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
    (xy : x  ≤  y) :
    2 * minor (conv L f g) x y u v =
    ∑ i ∈ Icc x (y+L), ∑ j ∈ Icc x (y+L), minor f x y i j * minor g i j u v := by
  let S := Icc x (y+L)
  have h := doubleDet S (fun i => f (i-x)) (fun i => f (i-y)) (fun i => g (u-i)) (fun i => g (v-i))
  dsimp only [S] at h
  rw [transConv bf g le_rfl xy, transConv bf g xy le_rfl,
    transConv bf g le_rfl xy, transConv bf g xy le_rfl] at h
  simpa [minor,mul_comm] using h.symm
lemma minProd {f g : Seq} (hf : TP f) (hg : TP g) {x y u v : ℤ}
    (xy : x  ≤  y) (uv : u  ≤  v) (i j : ℤ) :
    0  ≤  minor f x y i j * minor g i j u v := by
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
    {i t : ℤ} (hi : 0  ≤  i) (hiL : i  ≤  L) (a : 0 < center f i)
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open Finset
noncomputable section
def box (L : ℤ) : Seq := fun j => if 0  ≤  j ∧ j  ≤  L then 1 else 0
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
lemma tri_nonneg (n : ℕ) (j : ℤ) : 0  ≤  triPow n j := by
  induction n generalizing j with
  | zero => simp [triPow,box]; split <;> norm_num
  | succ n ih =>
    rw [tri_step]
    exact add_nonneg (add_nonneg (ih _) (ih _)) (ih _)
lemma tri_pos (n : ℕ) {j : ℤ} (a : 0  ≤  j) (b : j  ≤  2*n) : 0 < triPow n j := by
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
lemma triStrict (n : ℕ) (hn : 2  ≤  n) {j : ℤ} (a : 0  ≤  j) (b : j  ≤  2*n) :
    0 < center (triPow n) j := by
  induction n, hn using Nat.le_induction generalizing j with
  | base =>
    have bound : j ≤ 4 := by omega
    interval_cases j <;> norm_num [center,tri_step,triPow,box,conv,
      show Icc (0:ℤ) 2 = {0,1,2} by decide]
  | succ n hn ih =>
    by_cases low : j  ≤  2*n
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
lemma rail_pos (n : ℕ) {j : ℤ} (a : 0  ≤  j) (b : j  ≤  n-1) : 0 < rail n j := by
  apply tri_pos <;> omega
lemma rail_strict (n : ℕ) (hn : 0< n) {j : ℤ} (a : 0  ≤  j) (b : j  ≤  n-1) :
    0 < center (rail n) j := by
  let f := triPow (3*n)
  let t : ℤ := 3+6*j
  have c : 0 < center f t := triStrict _ (by omega) (by dsimp [t]; omega) (by dsimp [t]; omega)
  have p := triTP (3*n) 0 5 (t-1) (t+6) (by decide) (by omega)
  change 0  ≤  f ((t-1)-0)*f ((t+6)-5) - f ((t+6)-0)*f ((t-1)-5) at p
  simp only [sub_zero,show t+6-5=t+1 by omega,show t-1-5=t-6 by omega] at p
  change 0 < f t*f t-f (3+6*(j+1))*f (3+6*(j-1))
  rw [show 3+6*(j+1)=t+6 by dsimp [t];ring, show 3+6*(j-1)=t-6 by dsimp [t];ring]
  unfold center at c
  linarith
end
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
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
lemma total_bounds {h : ℕ} (w : Fin h → Fin 3) : 0  ≤  total w ∧ total w  ≤  2*h := by
  have step (i : Fin h) : -1  ≤  direction (w i) ∧ direction (w i)  ≤  1 := by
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
lemma idx_bounds {n : ℕ} (w : SideWord n) : 0  ≤  idx w ∧ idx w  ≤  (n:ℤ)-1 := by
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
def off (h i : ℕ) := i*(h+1)
def topY (h m : ℕ) := 1+off h m
lemma off_succ (h i : ℕ) : off h (i+1) = off h i+h+1 := by unfold off; ring
lemma off_mono (h : ℕ) : Monotone (off h) := fun i j hij => Nat.mul_le_mul_right _ hij
lemma off_gap (h : ℕ) {i j : ℕ} (lt : i< j) : off h i+h+1  ≤  off h j := by
  rw [←off_succ]
  exact off_mono h lt
lemma covered {h m : ℕ} (hm : 0< m) {y : ℕ} (hy : y ≤ topY h m) :
    ∃ i : Fin m, off h i.val  ≤  y ∧ y  ≤  off h i.val+h+2 ∧
      (y< topY h m → y+1  ≤  off h i.val+h+2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hlast : off h m  ≤  y
    · refine ⟨Fin.last m,hlast,?_,?_⟩ <;> simp only [Fin.val_last]
      · unfold topY at hy
        rw [off_succ] at hy
        omega
      · unfold topY
        rw [off_succ]
        omega
    · have prev : y < topY h m := by unfold topY; omega
      have mp : 0< m := by
        by_contra! he
        have eq : m=0 := by omega
        simpa [eq,off] using hlast
      obtain ⟨i,a,b,c⟩ := ih mp prev.le
      exact ⟨i.castSucc,a,b,fun _ => c prev⟩
abbrev Stack (h m : ℕ) := Fin 5 → Fin (topY h m+1) → Fin 3
def atS {h m : ℕ} (f : Stack h m) (x y : ℕ) := f (Fin.ofNat 5 x) (Fin.ofNat (topY h m+1) y)
def slab {h m : ℕ} (f : Stack h m) (i : Fin m) : ColorGrid h :=
  fun col row => f col (Fin.ofNat (topY h m+1) (off h i.val+row.val))
lemma slab_at {h m : ℕ} (f : Stack h m) (i : Fin m) (x y : ℕ) (hy : y ≤ h+2) :
    gridAt (slab f i) x y = atS f x (off h i.val+y) := by
  simp [slab,gridAt,atS,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : y< h+3)]
def alive (h m x y : ℕ) := ∀ i< m, ¬(x=2 ∧ 1+off h i< y ∧ y<1+off h i+h)
lemma alive_slab {h m : ℕ} (i : Fin m) (x y : ℕ) (hy : y ≤ h+2) :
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
  ∀ x ≤ 4, ∀ y ≤ topY h m, (¬alive h m x y → atS f x y=0) ∧
    (alive h m x y → (x<4 → alive h m (x+1) y → atS f x y ≠ atS f (x+1) y) ∧
      (y< topY h m → alive h m x (y+1) → atS f x y ≠ atS f x (y+1)))
lemma end_slab {h m : ℕ} (i : Fin m) : off h i.val+h+2  ≤  topY h m := by
  have := off_gap h i.isLt
  unfold topY
  omega
lemma proper_iff {h m : ℕ} (hm : 0< m) (f : Stack h m) :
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
    have bound : j ≤ h+2 := by omega
    have here := ok i x hx j bound
    rw [slab_at f i x j bound,←alive_slab i x j bound,eq] at here
    refine ⟨here.1,fun live => ⟨?_,?_⟩⟩
    · intro hx' live'
      have atx := (here.2 live).1 hx'
      rw [slab_at f i (x+1) j bound,←alive_slab i (x+1) j bound,eq] at atx
      exact atx live'
    · intro hy' live'
      have jh : j< h+2 := by have := nxt hy';omega
      have aty := (here.2 live).2 jh
      rw [slab_at f i x (j+1) (by omega),←alive_slab i x (j+1) (by omega),
        show off h i.val+(j+1)=y+1 by omega] at aty
      exact aty live'
def marked {h m : ℕ} (f : Stack h m) := ∀ x ≤ 4, x≠2 →
  atS f x 0=topMark x ∧ atS f x (topY h m)=bottomMark x ∧
  ∀ i< m, atS f x (1+off h i)=bottomMark x ∧ atS f x (1+off h i+h)=topMark x
lemma marks_iff {h m : ℕ} (hm : 0< m) (f : Stack h m) :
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
      by_cases lt : i.val+1< m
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open Finset
noncomputable section
def reflectRail (n : ℕ) : Seq := fun j => rail n ((n:ℤ)-1-j)
def J (n : ℕ) : Seq := conv ((n:ℤ)-1) (rail n) (reflectRail n)
lemma reflTP (n : ℕ) : TP (reflectRail n) := by
  intro x y u v xy uv
  have b := rail_tp n u v ((n:ℤ)-1+x) ((n:ℤ)-1+y) uv (by omega)
  convert b using 1 <;> unfold minor reflectRail <;> ring_nf
lemma reflStrict (n : ℕ) (hn : 0< n) {j : ℤ} (a : 0 ≤ j) (b : j ≤ n-1) :
    0 < center (reflectRail n) j := by
  have p := rail_strict n hn (j:=(n:ℤ)-1-j) (by omega) (by omega)
  convert p using 1 <;> unfold center reflectRail <;> ring_nf
lemma jNonneg (n : ℕ) (t : ℤ) : 0  ≤  J n t := by
  unfold J conv reflectRail rail
  exact sum_nonneg (fun _ _ => mul_nonneg (tri_nonneg _ _) (tri_nonneg _ _))
lemma jPos (n : ℕ) {t : ℤ} (a : 0 ≤ t) (b : t ≤ 2*n-2) : 0 < J n t := by
  let i := min t ((n:ℤ)-1)
  have hi : 0  ≤  i ∧ i  ≤  n-1 ∧ 0 ≤ t-i ∧ t-i ≤ n-1 := by dsimp [i];omega
  unfold J conv
  apply sum_pos'
  · intro k hk
    exact mul_nonneg (tri_nonneg _ _) (tri_nonneg _ _)
  exact ⟨i,mem_Icc.mpr ⟨hi.1,hi.2.1⟩,mul_pos (rail_pos n hi.1 hi.2.1)
    (rail_pos n (by omega) (by omega))⟩
lemma jStrict (n : ℕ) (hn : 0< n) {t : ℤ} (a : 0 ≤ t) (b : t ≤ 2*n-2) :
    0 < center (J n) t := by
  let i := min t ((n:ℤ)-1)
  have hi : 0  ≤  i ∧ i  ≤  n-1 ∧ 0 ≤ t-i ∧ t-i ≤ n-1 := by dsimp [i];omega
  exact strictConv (rail_bounded n) (rail_tp n) (reflTP n) hi.1 hi.2.1
    (rail_strict n hn hi.1 hi.2.1) (reflStrict n hn hi.2.2.1 hi.2.2.2)
lemma jVan (n : ℕ) {t : ℤ} (a : t<0 ∨ 2*n-2< t) : J n t=0 := by
  unfold J conv
  apply sum_eq_zero
  intro k hk
  obtain ⟨ka,kb⟩ := mem_Icc.mp hk
  change rail n k*rail n (↑n-1-(t-k))=0
  rw [rail_bounded n (↑n-1-(t-k)) (by omega),mul_zero]
def rate (n : ℕ) (u : ℕ) := J n ((u:ℤ)-2) / J n ((u:ℤ)-1)
lemma rate_pos {n u : ℕ} (lo : 2 ≤ u) (hi : u<2*n) : 0< rate n u :=
  div_pos (jPos n (by omega) (by omega)) (jPos n (by omega) (by omega))
lemma rate_lt {n u v : ℕ} (lo : 2 ≤ u) (lt : u< v) (hi : v<2*n) :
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder
noncomputable section
abbrev Payload (n m : ℕ) := (Fin m → TwoWords n) × (Fin (m+1) → MidPair)
abbrev Legal (h m : ℕ) := {f : Stack h m // proper f ∧ marked f}
def pieces {n m : ℕ} (hn : 0< n) (d : Payload n m) (i : Fin m) : GoodGrid (3*n) :=
  (gridWordEquiv n hn).symm (d.1 i,d.2 i.castSucc,d.2 i.succ)
lemma pieces_read {n m : ℕ} (hn : 0< n) (d : Payload n m) (i : Fin m) :
    gridWordEquiv n hn (pieces hn d i) = (d.1 i,d.2 i.castSucc,d.2 i.succ) :=
  Equiv.apply_symm_apply _ _
def observed {h m : ℕ} (hm : 0< m) (f : Legal h m) (i : Fin m) : GoodGrid h :=
  ⟨slab f.val i,(proper_iff hm f.val).1 f.property.1 i,(marks_iff hm f.val).1 f.property.2 i⟩
lemma clamped_low {n : ℕ} (hn : 0< n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.1).val = (gridAt f.val 2 0,gridAt f.val 2 1) := rfl
lemma clamped_high {n : ℕ} (hn : 0< n) (f : GoodGrid (3*n)) :
    ((gridWordEquiv n hn f).2.2).val = (gridAt f.val 2 (1+3*n),gridAt f.val 2 (3*n+2)) := rfl
lemma shared {n m : ℕ} (hn : 0< n) (hm : 0< m) (f : Legal (3*n) m)
    (i j : Fin m) (eq : i.val+1=j.val) :
    (gridWordEquiv n hn (observed hm f i)).2.2 = (gridWordEquiv n hn (observed hm f j)).2.1 := by
  apply Subtype.ext
  rw [clamped_high,clamped_low]
  change (gridAt (slab f.val i) 2 _,gridAt (slab f.val i) 2 _) =
    (gridAt (slab f.val j) 2 _,gridAt (slab f.val j) 2 _)
  simp only [slab_at f.val i 2 (1+3*n) (by omega),slab_at f.val i 2 (3*n+2) (by omega),
    slab_at f.val j 2 0 (by omega),slab_at f.val j 2 1 (by omega),←eq,off_succ]
  exact Prod.ext (congrArg (atS f.val 2) (by omega)) (congrArg (atS f.val 2) (by omega))
def extract {n m : ℕ} (hn : 0< n) (hm : 0< m) (f : Legal (3*n) m) : Payload n m :=
  (fun i => (gridWordEquiv n hn (observed hm f i)).1, fun j =>
    if hj : j.val< m then (gridWordEquiv n hn (observed hm f ⟨j.val,hj⟩)).2.1
    else (gridWordEquiv n hn (observed hm f ⟨m-1,by omega⟩)).2.2)
lemma extract_low {n m : ℕ} (hn : 0< n) (hm : 0< m) (f : Legal (3*n) m) (i : Fin m) :
    (extract hn hm f).2 i.castSucc = (gridWordEquiv n hn (observed hm f i)).2.1 := by
  simp [extract,i.isLt]
lemma extract_high {n m : ℕ} (hn : 0< n) (hm : 0< m) (f : Legal (3*n) m) (i : Fin m) :
    (extract hn hm f).2 i.succ = (gridWordEquiv n hn (observed hm f i)).2.2 := by
  simp only [extract,Fin.val_succ]
  split
  next h => exact (shared hn hm f i _ rfl).symm
  next h =>
    have eq : (⟨m-1,by omega⟩ : Fin m)=i := Fin.ext (by change m-1=i.val;have := i.isLt;omega)
    rw [eq]
lemma adjacent {n m : ℕ} (hn : 0< n) (d : Payload n m) (i j : Fin m) (eq : i.val+1=j.val)
    {x : ℕ} (hx : x ≤ 4) (v : ℕ) (hv : v ≤ 1) :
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
lemma agrees {n m : ℕ} (hn : 0< n) (d : Payload n m) (i j : Fin m) (x u v : ℕ)
    (hx : x ≤ 4) (hu : u ≤ 3*n+2) (hv : v ≤ 3*n+2)
    (eq : off (3*n) i.val+u=off (3*n) j.val+v) :
    gridAt (pieces hn d i).val x u = gridAt (pieces hn d j).val x v := by
  have forward (s t : Fin m) (a b : ℕ) (h : s.val< t.val) (ha : a ≤ 3*n+2)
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
def owner {h m : ℕ} (hm : 0< m) (y : Fin (topY h m+1)) : Fin m :=
  Classical.choose (covered hm (by have := y.isLt;omega : y.val ≤ topY h m))
lemma owner_bounds {h m : ℕ} (hm : 0< m) (y : Fin (topY h m+1)) :
    off h (owner hm y).val ≤ y.val ∧ y.val ≤ off h (owner hm y).val+h+2 := by
  have p := Classical.choose_spec (covered hm (by have := y.isLt;omega : y.val ≤ topY h m))
  exact ⟨p.1,p.2.1⟩
def paste {n m : ℕ} (hn : 0< n) (hm : 0< m) (d : Payload n m) : Stack (3*n) m :=
  fun x y => gridAt (pieces hn d (owner hm y)).val x.val (y.val-off (3*n) (owner hm y).val)
lemma paste_slab {n m : ℕ} (hn : 0< n) (hm : 0< m) (d : Payload n m) (i : Fin m) :
    slab (paste hn hm d) i = (pieces hn d i).val := by
  funext x y
  let z := Fin.ofNat (topY (3*n) m+1) (off (3*n) i.val+y.val)
  have vy : y.val ≤ 3*n+2 := by have := y.isLt;omega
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
def build {n m : ℕ} (hn : 0< n) (hm : 0< m) (d : Payload n m) : Legal (3*n) m :=
  ⟨paste hn hm d,(proper_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.1),
    (marks_iff hm _).2 (fun i => by rw [paste_slab];exact (pieces hn d i).property.2)⟩
lemma obs_build {n m : ℕ} (hn : 0< n) (hm : 0< m) (d : Payload n m) (i : Fin m) :
    observed hm (build hn hm d) i=pieces hn d i := Subtype.ext (paste_slab hn hm d i)
lemma local_extract {n m : ℕ} (hn : 0< n) (hm : 0< m) (f : Legal (3*n) m) (i : Fin m) :
    pieces hn (extract hn hm f) i = observed hm f i := by
  apply (gridWordEquiv n hn).injective
  rw [pieces_read,extract_low,extract_high]
  rfl
lemma slab_injective {h m : ℕ} (hm : 0< m) {f g : Stack h m} (eq : ∀ i, slab f i=slab g i) : f=g := by
  funext x y
  obtain ⟨i,a,b,_⟩ := covered hm (by have := y.isLt;omega : y.val ≤ topY h m)
  let j := y.val-off h i.val
  have hj : j ≤ h+2 := by dsimp [j];omega
  have p := congrArg (fun l => gridAt l x.val j) (eq i)
  simp only [slab_at _ _ _ _ hj,show off h i.val+j=y.val by dsimp [j];omega,atS,ofNat_fin_val] at p
  exact p
def stackEquiv {n m : ℕ} (hn : 0< n) (hm : 0< m) : Legal (3*n) m ≃ Payload n m where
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
      by_cases h : j.val< m
      · let i : Fin m := ⟨j.val,h⟩
        have e : i.castSucc=j := Fin.ext rfl
        rw [←e,extract_low,obs_build,pieces_read]
      · let i : Fin m := ⟨m-1,by omega⟩
        have e : i.succ=j := Fin.ext (by dsimp [i];have := j.isLt;omega)
        rw [←e,extract_high,obs_build,pieces_read]
end
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
def shift {p : ℕ} (a t : Fin p) := ((t.val : ZMod p) - a.val).val
lemma shift_lt {p : ℕ} [NeZero p] (a t : Fin p) : shift a t< p := ZMod.val_lt _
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
lemma shift_adj {p : ℕ} [NeZero p] (hp : 1< p) (a : Fin p) : shift a (adj a)=1 := by
  have eq : ((shift a (adj a):ℕ):ZMod p)=(1:ℕ) := by rw [shift_cast,adj_cast];push_cast;ring
  simpa only [ZMod.val_natCast_of_lt (shift_lt _ _),ZMod.val_natCast_of_lt hp] using congrArg ZMod.val eq
lemma shift_prev {p : ℕ} [NeZero p] (a t : Fin p) (h : 1 ≤ shift a t) :
    shift (adj a) t=shift a t-1 := by
  have eq : ((shift (adj a) t:ℕ):ZMod p)=((shift a t-1:ℕ):ZMod p) := by
    rw [Nat.cast_sub h,shift_cast,shift_cast,adj_cast,Nat.cast_one]
    ring
  have lt : shift a t-1< p := by have := shift_lt a t;omega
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
  have range : 0  ≤  idx r-idx l+n ∧ idx r-idx l+n < (2*n:ℕ) := by omega
  change ((↑(idx r-idx l+n):ZMod (2*n)) = ((shift a t:ℕ):ZMod (2*n))) ↔ _
  rw [←Int.cast_natCast (R:=ZMod (2*n)),ZMod.intCast_eq_intCast_iff]
  change (idx r-idx l+n)%((2*n:ℕ):ℤ)=(shift a t:ℤ)%((2*n:ℕ):ℤ) ↔ _
  rw [Int.emod_eq_of_lt range.1 range.2,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast st)]
  omega
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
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
lemma requested_iff {n m : ℕ} [NeZero (2*n)] (hn : 0< n) (hm : 0< m) (w : Fin m → Fin (2*n))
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
lemma mass_eq {n m : ℕ} [NeZero (2*n)] (hn : 0< n) (hm : 0< m) (w : Fin m → Fin (2*n)) (t : Fin (2*n)) :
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open Finset
noncomputable section
def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ := J n ((shift a t:ℤ)-1)
def splitName {p : ℕ} [NeZero p] (a : Fin p) (m s : ℕ) (i : Fin m) : Fin p :=
  if i.val< s then adj a else a
lemma mass_split {n m : ℕ} [NeZero (2*n)] (hn : 0< n) (hm : 0< m) (a t : Fin (2*n)) {s : ℕ} (le : s ≤ m) :
    (mass (splitName a m s) t:ℝ) = (3:ℝ)^(m+1)* (kernel (adj a) t)^s*(kernel a t)^(m-s) := by
  rw [mass_eq hn hm]
  change _ * (∏ i : Fin m, kernel (if i.val< s then adj a else a) t)=_
  simp_rw [apply_ite (fun v => kernel v t)]
  rw [prod_ite]
  simp only [prod_const]
  have c : (univ.filter (fun i : Fin m => i.val< s)).card=s := by
    rw [Fin.card_filter_val_lt,Nat.min_eq_right le]
  have t' := card_filter_add_card_filter_not (s:=univ) (fun i : Fin m => i.val< s)
  rw [c,card_univ,Fintype.card_fin] at t'
  rw [c,show (univ.filter fun i : Fin m => ¬i.val< s).card=m-s by omega]
  ring
lemma kernel_blind {n : ℕ} [NeZero (2*n)] (a : Fin (2*n)) : kernel a a=0 := by
  unfold kernel
  rw [shift_self]
  apply jVan
  norm_num
lemma shift_other {n : ℕ} [NeZero (2*n)] (hn : 0< n) {a t : Fin (2*n)}
    (ha : t ≠ a) (hb : t ≠ adj a) : 2  ≤  shift a t := by
  have h0 := shift_self a
  have h1 := shift_adj (p:=2*n) (by omega) a
  by_contra! h
  rcases (show shift a t=shift a a ∨ shift a t=shift a (adj a) by omega) with eq|eq
  · exact ha (shift_inj a eq)
  · exact hb (shift_inj a eq)
lemma kernel_pos {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) (lo : 1 ≤ shift a t) : 0< kernel a t := by
  have hi := shift_lt a t
  exact jPos n (by omega) (by omega)
lemma scaled_mass {n m : ℕ} [NeZero (2*n)] (hn : 0< n) (hm : 0< m) (a t : Fin (2*n))
    (lo : 2 ≤ shift a t) {s : ℕ} (le : s ≤ m) :
    (mass (splitName a m s) t:ℝ) = (3:ℝ)^(m+1)*(kernel a t)^m * rate n (shift a t)^s := by
  have nz := (kernel_pos a t (by omega)).ne'
  have div : rate n (shift a t)=kernel (adj a) t / kernel a t := by
    unfold rate kernel
    rw [shift_prev a t (by omega),Nat.cast_sub (by omega : 1 ≤ shift a t),Nat.cast_one]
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
  exact (range m).filter (fun s => 0< s ∧ ∑ t, x t*(mass (splitName a m s) t:ℝ)=0)
lemma histogram {n m : ℕ} [NeZero (2*n)] (hn : 0< n) (hm : 0< m) (a : Fin (2*n)) (x : Fin (2*n) → ℝ)
    (pos : 0<(supp a x).card) : (zeroSplits m a x).card<(supp a x).card := by
  classical
  let S := supp a x
  letI : Nonempty ↥S := Finset.Nonempty.coe_sort (card_pos.mp pos)
  have facts (t : ↥S) : t.val≠a ∧ t.val≠adj a ∧ x t.val≠0 := (mem_filter.mp t.property).2
  have low (t : ↥S) : 2 ≤ shift a t.val := shift_other hn (facts t).1 (facts t).2.1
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
end PEqualNP.Outside.L_lib_2735

namespace PEqualNP.Outside.L_lib_2735
open PEqualNP.Outside.L_lib_2735.Ladder Finset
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
      (∀ x  ≤  4, ∀ y  ≤  Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x  ≤  4, x ≠ 2 →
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
end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

noncomputable section

def Free {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) : Prop :=
  ∀ y : Fin N → ℝ, ∃ x : Fin p → ℝ, (∑ t, x t) = 0 ∧ ∀ i ∈ J, (∑ t, x t * V i t) = y i

def Low {N p : ℕ} (V : Fin N → Fin p → ℝ) (r : ℕ) (I : Finset (Fin N)) : Prop :=
  ∀ J ∈ I.powerset, J.card = r+1 → ¬ Free V J

def Indep {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) : Prop :=
  ∀ (c : Fin N → ℝ) (l : ℝ), (∀ t, ∑ j ∈ J, c j * V j t = l) → ∀ j ∈ J, c j = 0

lemma not_free_of_rel {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) (c : Fin N → ℝ) (l : ℝ)
    (h : ∀ t, ∑ j ∈ J, c j * V j t = l) (j0 : Fin N) (hj0 : j0 ∈ J) (hc : c j0 ≠ 0) :
    ¬ Free V J := by
  intro hf
  obtain ⟨x, hx0, hx⟩ := hf c
  have h1 : ∑ j ∈ J, c j * (∑ t, x t * V j t) = ∑ j ∈ J, c j * c j :=
    Finset.sum_congr rfl (fun j hj => by rw [hx j hj])
  have h2 : ∑ j ∈ J, c j * (∑ t, x t * V j t) = 0 := by
    calc ∑ j ∈ J, c j * (∑ t, x t * V j t) = ∑ j ∈ J, ∑ t, x t * (c j * V j t) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
      _ = ∑ t, ∑ j ∈ J, x t * (c j * V j t) := Finset.sum_comm
      _ = ∑ t, x t * l := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.mul_sum, h t]
      _ = 0 := by rw [← Finset.sum_mul, hx0, zero_mul]
  have h3 : 0 < ∑ j ∈ J, c j * c j :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j0, hj0, mul_self_pos.2 hc⟩
  linarith

def phi {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) :
    (Fin p → ℝ) →ₗ[ℝ] (Option {j // j ∈ J} → ℝ) where
  toFun x o := match o with
    | none => ∑ t, x t
    | some j => ∑ t, x t * V j.1 t
  map_add' x y := by
    funext o
    cases o with
    | none => simp [Finset.sum_add_distrib]
    | some j => simp [Finset.sum_add_distrib, add_mul]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [Finset.mul_sum]
    | some j => simp [Finset.mul_sum, mul_assoc]

lemma phi_none {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) (x : Fin p → ℝ) :
    phi V J x none = ∑ t, x t := rfl

lemma phi_some {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) (x : Fin p → ℝ)
    (j : {j // j ∈ J}) : phi V J x (some j) = ∑ t, x t * V j.1 t := rfl

lemma indep_free {N p : ℕ} (hp : 0 < p) (V : Fin N → Fin p → ℝ) (J : Finset (Fin N))
    (h : Indep V J) : Free V J := by
  classical
  have top : LinearMap.range (phi V J) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hf0
    have hfx : ∀ x, f (phi V J x) = 0 := fun x => hfk (LinearMap.mem_range_self _ x)
    let cc : Option {j // j ∈ J} → ℝ := fun o => f (fun o' => if o = o' then 1 else 0)
    have hfy : ∀ y, f y = ∑ o, y o * cc o := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      rfl
    have key : ∀ t : Fin p, cc none + ∑ j : {j // j ∈ J}, V j.1 t * cc (some j) = 0 := by
      intro t
      have h1 := hfx (fun t' => if t' = t then 1 else 0)
      rw [hfy, Fintype.sum_option, phi_none] at h1
      simp only [phi_some] at h1
      simpa using h1
    let c' : Fin N → ℝ := fun j => if hj : j ∈ J then cc (some ⟨j, hj⟩) else 0
    have rel : ∀ t, ∑ j ∈ J, c' j * V j t = - cc none := by
      intro t
      rw [← Finset.sum_coe_sort J (fun j => c' j * V j t)]
      have e1 : ∑ j : {j // j ∈ J}, c' j.1 * V j.1 t = ∑ j : {j // j ∈ J}, V j.1 t * cc (some j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [c', dif_pos j.2]
        ring
      rw [e1]
      linarith [key t]
    have z := h c' (- cc none) rel
    have zs : ∀ j : {j // j ∈ J}, cc (some j) = 0 := by
      intro j
      have h2 := z j.1 j.2
      simpa [c', dif_pos j.2] using h2
    have zn : cc none = 0 := by
      have h3 := key ⟨0, hp⟩
      simpa [zs] using h3
    apply LinearMap.ext
    intro y
    rw [hfy]
    apply Finset.sum_eq_zero
    intro o _
    cases o with
    | none => rw [zn, mul_zero]
    | some j => rw [zs j, mul_zero]
  intro y
  have hm : (fun o : Option {j // j ∈ J} => match o with
      | none => (0:ℝ)
      | some j => y j.1) ∈ LinearMap.range (phi V J) := by
    rw [top]
    trivial
  obtain ⟨x, hx⟩ := hm
  refine ⟨x, ?_, ?_⟩
  · have h4 := congrFun hx none
    rw [phi_none] at h4
    exact h4
  · intro i hi
    have h5 := congrFun hx (some ⟨i, hi⟩)
    rw [phi_some] at h5
    exact h5

lemma indep_mono {N p : ℕ} (V : Fin N → Fin p → ℝ) {J J' : Finset (Fin N)} (hJ : Indep V J)
    (hs : J' ⊆ J) : Indep V J' := by
  classical
  intro c l hrel j hj
  have h1 := hJ (fun j => if j ∈ J' then c j else 0) l (by
    intro t
    have e1 : ∑ j ∈ J, (if j ∈ J' then c j else 0) * V j t =
        ∑ j ∈ J', (if j ∈ J' then c j else 0) * V j t :=
      (Finset.sum_subset hs (fun j _ hj => by rw [if_neg hj, zero_mul])).symm
    rw [e1, ← hrel t]
    exact Finset.sum_congr rfl (fun j hj => by rw [if_pos hj])) j (hs hj)
  simpa [hj] using h1

def one (p : ℕ) : Fin p → ℝ := fun _ => 1
def eb {p : ℕ} (t : Fin p) : Fin p → ℝ := fun t' => if t = t' then 1 else 0

def Wsp {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ ({one p} ∪ V '' (J : Set (Fin N)))

def Usp {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) (H : Finset (Fin p)) :
    Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ ({one p} ∪ V '' (J : Set (Fin N)) ∪ eb '' (H : Set (Fin p)))

lemma finrank_Wsp_le {N p : ℕ} (V : Fin N → Fin p → ℝ) (J : Finset (Fin N)) :
    Module.finrank ℝ (Wsp V J) ≤ J.card + 1 := by
  classical
  have e : ({one p} ∪ V '' (J : Set (Fin N)) : Set (Fin p → ℝ)) =
      ↑(insert (one p) (J.image V)) := by
    ext y
    simp
  unfold Wsp
  rw [e]
  exact (finrank_span_finset_le_card _).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))

lemma exists_max_indep {N p : ℕ} (V : Fin N → Fin p → ℝ) (I : Finset (Fin N)) :
    ∃ J, J ⊆ I ∧ Indep V J ∧ ∀ i ∈ I, V i ∈ Wsp V J := by
  classical
  have hne : (I.powerset.filter (fun J => Indep V J)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩⟩
    intro c l _ j hj
    exact absurd hj (Finset.notMem_empty j)
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hJI0, hJind⟩ := Finset.mem_filter.1 hJ
  have hJI := Finset.mem_powerset.1 hJI0
  refine ⟨J, hJI, hJind, ?_⟩
  intro i hi
  by_cases hiJ : i ∈ J
  · exact Submodule.subset_span (Or.inr ⟨i, hiJ, rfl⟩)
  · have hnot : ¬ Indep V (insert i J) := by
      intro hind
      have h1 := hmax (insert i J)
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hi hJI), hind⟩)
      rw [Finset.card_insert_of_notMem hiJ] at h1
      omega
    obtain ⟨c, l, hrel, j, hj, hcj⟩ : ∃ (c : Fin N → ℝ) (l : ℝ),
        (∀ t, ∑ j ∈ insert i J, c j * V j t = l) ∧ ∃ j ∈ insert i J, c j ≠ 0 := by
      by_contra hcon
      apply hnot
      intro c l hrel j hj
      by_contra hcj
      exact hcon ⟨c, l, hrel, j, hj, hcj⟩
    have hci : c i ≠ 0 := by
      intro h0
      have h2 := hJind c l (by
        intro t
        have h3 := hrel t
        rw [Finset.sum_insert hiJ, h0, zero_mul, zero_add] at h3
        exact h3)
      rcases Finset.mem_insert.1 hj with h4 | hjJ
      · rw [h4] at hcj
        exact hcj h0
      · exact hcj (h2 j hjJ)
    have hV : V i = (c i)⁻¹ • (l • one p - ∑ j ∈ J, c j • V j) := by
      funext t
      have h3 := hrel t
      rw [Finset.sum_insert hiJ] at h3
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, one, mul_one]
      rw [eq_inv_mul_iff_mul_eq₀ hci]
      linarith
    rw [hV]
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · exact Submodule.sum_mem _ (fun j hj =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩)))

lemma low_indep_card {N p : ℕ} (hp : 0 < p) (V : Fin N → Fin p → ℝ) (r : ℕ)
    (I J : Finset (Fin N)) (hlow : Low V r I) (hJI : J ⊆ I) (hJ : Indep V J) : J.card ≤ r := by
  by_contra hcon
  obtain ⟨J', hJ', hc⟩ := Finset.exists_subset_card_eq (show r + 1 ≤ J.card by omega)
  exact hlow J' (Finset.mem_powerset.2 (hJ'.trans hJI)) hc
    (indep_free hp V J' (indep_mono V hJ hJ'))

lemma chainFin {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (x : Fin n → E) (B : Submodule ℝ E) (A : Finset (Fin n)) :
    (∀ k ∈ A, x k ∉ B ⊔ Submodule.span ℝ (x '' {j | j ∈ A ∧ j < k})) →
      Module.finrank ℝ B + A.card ≤
        Module.finrank ℝ (B ⊔ Submodule.span ℝ (x '' (A : Set (Fin n))) : Submodule ℝ E) := by
  classical
  induction A using Finset.induction_on_max with
  | empty =>
    intro _
    rw [Finset.card_empty, add_zero]
    exact Submodule.finrank_mono le_sup_left
  | insert a A hlt ih =>
    intro h
    have haA : a ∉ A := fun ha => lt_irrefl a (hlt a ha)
    have ih' := ih (by
      intro k hk hmem
      apply h k (Finset.mem_insert_of_mem hk)
      have e : {j | j ∈ insert a A ∧ j < k} = {j | j ∈ A ∧ j < k} := by
        ext j
        simp only [Set.mem_setOf_eq, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | hj, hjk⟩
          · rw [h1] at hjk
            exact absurd (hlt k hk) (not_lt.2 hjk.le)
          · exact ⟨hj, hjk⟩
        · rintro ⟨hj, hjk⟩
          exact ⟨Or.inr hj, hjk⟩
      rw [e]
      exact hmem)
    have ha := h a (Finset.mem_insert_self a A)
    have e : {j | j ∈ insert a A ∧ j < a} = (A : Set (Fin n)) := by
      ext j
      simp only [Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_coe]
      constructor
      · rintro ⟨h1 | hj, hja⟩
        · rw [h1] at hja
          exact absurd hja (lt_irrefl _)
        · exact hj
      · intro hj
        exact ⟨Or.inr hj, hlt j hj⟩
    rw [e] at ha
    have hlt2 : (B ⊔ Submodule.span ℝ (x '' (A : Set (Fin n)))) <
        (B ⊔ Submodule.span ℝ (x '' ((insert a A : Finset (Fin n)) : Set (Fin n)))) := by
      apply lt_of_le_of_ne
      · apply sup_le_sup_left
        apply Submodule.span_mono
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, Finset.mem_insert_of_mem hj, rfl⟩
      · intro heq
        apply ha
        rw [heq]
        exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨a, Finset.mem_insert_self a A, rfl⟩)
    have h5 := Submodule.finrank_lt_finrank_of_lt hlt2
    rw [Finset.card_insert_of_notMem haA]
    omega

theorem upper {N p : ℕ} (V : Fin N → Fin p → ℝ) (T : Fin N → Finset (Fin p)) (r : ℕ)
    (hr : r + 1 < p)
    (gen : ∀ (i : Fin N) (J' : Finset (Fin N)) (H : Finset (Fin p)), (∀ j ∈ J', j < i) →
      V i ∈ Usp V J' H → ∀ t ∈ T i, eb t ∈ Usp V J' H)
    (I : Finset (Fin N)) (hlow : Low V r I) :
    ∃ H : Finset (Fin p), H.card ≤ r ∧
      I.card ≤ (I.filter (fun i => T i ⊆ H)).card + (r - H.card) := by
  classical
  have hp : 0 < p := by omega
  obtain ⟨J, hJI, hJind, hJW⟩ := exists_max_indep V I
  have hJr := low_indep_card hp V r I J hlow hJI hJind
  have hWr : Module.finrank ℝ (Wsp V J) ≤ r + 1 := (finrank_Wsp_le V J).trans (by omega)
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin p), ∀ t, t ∈ H ↔ eb t ∈ Wsp V J :=
    ⟨Finset.univ.filter (fun t => eb t ∈ Wsp V J), fun t => by simp⟩
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 ∉ H := by
    by_contra hall
    have hall' : ∀ t, eb t ∈ Wsp V J := fun t => (hH t).1 (by
      by_contra h
      exact hall ⟨t, h⟩)
    have htop : Wsp V J = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [pi_eq_sum_univ y]
      exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (hall' t))
    have h1 : Module.finrank ℝ (Wsp V J) = p := by
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin N), D = I.filter (fun i => ¬ T i ⊆ H) := ⟨_, rfl⟩
  obtain ⟨B1, hB1def⟩ : ∃ B1 : Submodule ℝ (Fin p → ℝ),
      B1 = ⊥ ⊔ Submodule.span ℝ (eb '' (H : Set (Fin p))) := ⟨_, rfl⟩
  have c1 : H.card ≤ Module.finrank ℝ B1 := by
    have h1 := chainFin eb ⊥ H (by
      intro k hk hmem
      have hle : (⊥ ⊔ Submodule.span ℝ (eb '' {j | j ∈ H ∧ j < k}) :
          Submodule ℝ (Fin p → ℝ)) ≤
          LinearMap.ker (LinearMap.proj k : (Fin p → ℝ) →ₗ[ℝ] ℝ) := by
        rw [bot_sup_eq, Submodule.span_le]
        rintro _ ⟨j, ⟨_, hjk⟩, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, eb]
        rw [if_neg (ne_of_lt hjk)]
      have h2 := hle hmem
      simp [eb] at h2)
    rw [finrank_bot, zero_add, ← hB1def] at h1
    exact h1
  have hB1 : ∀ y ∈ B1, y t0 = 0 := by
    intro y hy
    have hle : B1 ≤ LinearMap.ker (LinearMap.proj t0 : (Fin p → ℝ) →ₗ[ℝ] ℝ) := by
      rw [hB1def, bot_sup_eq, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, eb]
      rw [if_neg]
      intro hjt
      rw [hjt] at hj
      exact ht0 hj
    exact hle hy
  obtain ⟨B2, hB2def⟩ : ∃ B2 : Submodule ℝ (Fin p → ℝ),
      B2 = B1 ⊔ Submodule.span ℝ {one p} := ⟨_, rfl⟩
  have c2 : Module.finrank ℝ B1 + 1 ≤ Module.finrank ℝ B2 := by
    have h1 : B1 < B2 := by
      rw [hB2def]
      apply lt_of_le_of_ne le_sup_left
      intro heq
      have h1 : one p ∈ B1 := by
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      have h2 := hB1 _ h1
      simp [one] at h2
    have h3 := Submodule.finrank_lt_finrank_of_lt h1
    omega
  have hB1W : B1 ≤ Wsp V J := by
    rw [hB1def, bot_sup_eq, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (hH j).1 hj
  have hB2W : B2 ≤ Wsp V J := by
    rw [hB2def]
    apply sup_le hB1W
    rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact Submodule.subset_span (Or.inl rfl)
  have hDW : Submodule.span ℝ (V '' (D : Set (Fin N))) ≤ Wsp V J := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [hD] at hj
    exact hJW j (Finset.mem_filter.1 hj).1
  have c3 : Module.finrank ℝ B2 + D.card ≤ Module.finrank ℝ
      (B2 ⊔ Submodule.span ℝ (V '' (D : Set (Fin N))) : Submodule ℝ (Fin p → ℝ)) := by
    apply chainFin V B2 D
    intro i hi hmem
    have hiD : i ∈ I ∧ ¬ T i ⊆ H := by
      rw [hD] at hi
      exact Finset.mem_filter.1 hi
    apply hiD.2
    have hle : (B2 ⊔ Submodule.span ℝ (V '' {j | j ∈ D ∧ j < i})) ≤
        Usp V (D.filter (fun j => j < i)) H := by
      apply sup_le
      · rw [hB2def]
        apply sup_le
        · rw [hB1def, bot_sup_eq]
          apply Submodule.span_mono
          intro y hy
          exact Or.inr hy
        · apply Submodule.span_mono
          intro y hy
          exact Or.inl (Or.inl hy)
      · apply Submodule.span_mono
        rintro _ ⟨j, ⟨hjD, hji⟩, rfl⟩
        exact Or.inl (Or.inr ⟨j, Finset.mem_filter.2 ⟨hjD, hji⟩, rfl⟩)
    have hU : Usp V (D.filter (fun j => j < i)) H ≤ Wsp V J := by
      unfold Usp
      rw [Submodule.span_le]
      rintro y ((hy | ⟨j, hj, rfl⟩) | ⟨t, ht, rfl⟩)
      · rw [Set.mem_singleton_iff.1 hy]
        exact Submodule.subset_span (Or.inl rfl)
      · have hj2 : j ∈ D := (Finset.mem_filter.1 hj).1
        rw [hD] at hj2
        exact hJW j (Finset.mem_filter.1 hj2).1
      · exact (hH t).1 ht
    have h6 := gen i (D.filter (fun j => j < i)) H (fun j hj => (Finset.mem_filter.1 hj).2)
      (hle hmem)
    intro t ht
    exact (hH t).2 (hU (h6 t ht))
  have c4 : Module.finrank ℝ
      (B2 ⊔ Submodule.span ℝ (V '' (D : Set (Fin N))) : Submodule ℝ (Fin p → ℝ)) ≤
      Module.finrank ℝ (Wsp V J) :=
    Submodule.finrank_mono (sup_le hB2W hDW)
  have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun i => T i ⊆ H)
  rw [← hD] at hsplit
  refine ⟨H, by omega, ?_⟩
  omega

theorem lower1 {N p : ℕ} (V : Fin N → Fin p → ℝ) (r : ℕ) :
    ∃ I, Low V r I ∧ I.card = min N r := by
  obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (n := min N r) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact min_le_left _ _)
  refine ⟨I, ?_, hI⟩
  intro J hJ hc
  have h1 := Finset.card_le_card (Finset.mem_powerset.1 hJ)
  omega

lemma card_supersets {p : ℕ} (T : Finset (Fin p)) (r : ℕ) (hTr : T.card ≤ r) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin p))).filter (fun R => T ⊆ R)).card =
      Nat.choose (p - T.card) (r - T.card) := by
  have h2 : (Finset.powersetCard (r - T.card) (Finset.univ \ T)).card =
      Nat.choose (p - T.card) (r - T.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [← h2]
  have hdis : ∀ Q ∈ Finset.powersetCard (r - T.card) (Finset.univ \ T), Disjoint Q T := by
    intro Q hQ
    rw [Finset.disjoint_left]
    intro a ha haT
    exact (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hQ).1 ha)).2 haT
  apply Finset.card_bij' (fun R _ => R \ T) (fun Q _ => Q ∪ T)
  · intro R hR
    obtain ⟨hR1, hTR⟩ := Finset.mem_filter.1 hR
    obtain ⟨_, hRc⟩ := Finset.mem_powersetCard.1 hR1
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (le_refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hTR, hRc]
  · intro Q hQ
    have hd := hdis Q hQ
    obtain ⟨hQs, hQc⟩ := Finset.mem_powersetCard.1 hQ
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hQc]
    omega
  · intro R hR
    exact Finset.sdiff_union_of_subset (Finset.mem_filter.1 hR).2
  · intro Q hQ
    exact Finset.union_sdiff_cancel_right (hdis Q hQ)

end

end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

noncomputable section

theorem lower2 {N p : ℕ} (V : Fin N → Fin p → ℝ) (T : Fin N → Finset (Fin p)) (v r : ℕ)
    (hT : ∀ i, (T i).card ≤ v) (hV : ∀ i t, t ∉ T i → V i t = 0) (hv : v ≤ p) (hrp : r ≤ p) :
    ∃ I, Low V r I ∧ N * Nat.choose r v ≤ Nat.choose p v * I.card := by
  classical
  by_cases hvr : v ≤ r
  swap
  · refine ⟨∅, ?_, ?_⟩
    · intro J hJ hc
      have h1 := Finset.card_le_card (Finset.mem_powerset.1 hJ)
      rw [Finset.card_empty] at h1
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hT' : ∀ i, ∃ T' : Finset (Fin p), T i ⊆ T' ∧ T'.card = v := fun i =>
    Finset.exists_superset_card_eq (hT i) (by
      rw [Fintype.card_fin]
      exact hv)
  choose T' hTT' hT'c using hT'
  obtain ⟨P, hP⟩ : ∃ P, P = Finset.powersetCard r (Finset.univ : Finset (Fin p)) := ⟨_, rfl⟩
  have hPc : P.card = Nat.choose p r := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ R ∈ P, (Finset.univ.filter (fun i => T' i ⊆ R)).card =
      N * Nat.choose (p - v) (r - v) := by
    have e1 : ∀ R : Finset (Fin p), (Finset.univ.filter (fun i => T' i ⊆ R)).card =
        ∑ i : Fin N, if T' i ⊆ R then 1 else 0 := fun R => Finset.card_filter _ _
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i : Fin N, ∑ R ∈ P, (if T' i ⊆ R then 1 else 0) =
        Nat.choose (p - v) (r - v) := by
      intro i
      rw [← Finset.card_filter, hP]
      have h2 := card_supersets (T' i) r (by
        rw [hT'c]
        exact hvr)
      rw [hT'c i] at h2
      exact h2
    simp_rw [e2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨R, hRP, hR⟩ : ∃ R ∈ P, N * Nat.choose (p - v) (r - v) ≤
      Nat.choose p r * (Finset.univ.filter (fun i => T' i ⊆ R)).card := by
    by_contra hcon
    have hlt : ∀ R ∈ P, Nat.choose p r * (Finset.univ.filter (fun i => T' i ⊆ R)).card <
        N * Nat.choose (p - v) (r - v) := by
      intro R hR
      by_contra h
      exact hcon ⟨R, hR, by omega⟩
    have hne : P.Nonempty := by
      rw [← Finset.card_pos, hPc]
      exact Nat.choose_pos hrp
    have h3 := Finset.sum_lt_sum_of_nonempty hne hlt
    rw [← Finset.mul_sum, hsum, Finset.sum_const, hPc, smul_eq_mul] at h3
    exact lt_irrefl _ h3
  refine ⟨Finset.univ.filter (fun i => T' i ⊆ R), ?_, ?_⟩
  · intro J hJ hc
    have hJI := Finset.mem_powerset.1 hJ
    have hRc : R.card = r := by
      rw [hP] at hRP
      exact (Finset.mem_powersetCard.1 hRP).2
    have hVR : ∀ j ∈ J, ∀ t, t ∉ R → V j t = 0 := fun j hj t ht =>
      hV j t (fun h => ht ((Finset.mem_filter.1 (hJI hj)).2 (hTT' j h)))
    have hnl : ¬ LinearIndependent ℝ
        (fun (j : {j // j ∈ J}) (t : {t // t ∈ R}) => V j.1 t.1) := by
      intro hli
      have h4 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h4
      omega
    obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.1 hnl
    refine not_free_of_rel V J (fun j => if h : j ∈ J then g ⟨j, h⟩ else 0) 0 ?_ j0.1 j0.2 ?_
    · intro t
      by_cases ht : t ∈ R
      · have h5 := congrFun hg ⟨t, ht⟩
        rw [Finset.sum_apply] at h5
        rw [← Finset.sum_coe_sort J (fun j => (if h : j ∈ J then g ⟨j, h⟩ else 0) * V j t)]
        have h5' : ∑ c : {j // j ∈ J},
            (g c • fun (t : {t // t ∈ R}) => V c.1 t.1) ⟨t, ht⟩ = 0 := h5
        refine (Finset.sum_congr rfl ?_).trans h5'
        intro j _
        simp only [dif_pos j.2, Pi.smul_apply, smul_eq_mul]
      · apply Finset.sum_eq_zero
        intro j hj
        rw [hVR j hj t ht, mul_zero]
    · simp only [dif_pos j0.2]
      exact hj0
  · have hK : 0 < Nat.choose (p - v) (r - v) := Nat.choose_pos (by omega)
    have hid := Nat.choose_mul (n := p) (k := r) (s := v) hvr
    apply Nat.le_of_mul_le_mul_right _ hK
    calc N * Nat.choose r v * Nat.choose (p - v) (r - v)
        = (N * Nat.choose (p - v) (r - v)) * Nat.choose r v := by ring
      _ ≤ (Nat.choose p r * (Finset.univ.filter (fun i => T' i ⊆ R)).card) * Nat.choose r v :=
          Nat.mul_le_mul_right _ hR
      _ = (Nat.choose p r * Nat.choose r v) * (Finset.univ.filter (fun i => T' i ⊆ R)).card := by
          ring
      _ = Nat.choose p v * Nat.choose (p - v) (r - v) *
            (Finset.univ.filter (fun i => T' i ⊆ R)).card := by rw [hid]
      _ = Nat.choose p v * (Finset.univ.filter (fun i => T' i ⊆ R)).card *
            Nat.choose (p - v) (r - v) := by ring

lemma convex_aux (L v' h r : ℕ) (hL : 1 ≤ L) (hvh : v' + 1 ≤ h) (hh : h ≤ r) :
    L * Nat.choose h (v'+1) + (r - h) ≤ L * Nat.choose r (v'+1) := by
  induction r, hh using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have h1 : Nat.choose (r+1) (v'+1) = Nat.choose r v' + Nat.choose r (v'+1) :=
      Nat.choose_succ_succ' r v'
    have h2 : 0 < Nat.choose r v' := Nat.choose_pos (by omega)
    have h3 : 0 < L * Nat.choose r v' := Nat.mul_pos hL h2
    rw [h1, Nat.mul_add]
    generalize L * Nat.choose r v' = a at *
    generalize L * Nat.choose r (v'+1) = b at *
    generalize L * Nat.choose h (v'+1) = c at *
    omega

lemma convex (L v h r : ℕ) (hv : 1 ≤ v) (hL : 1 ≤ L) (hh : h ≤ r) :
    L * Nat.choose h v + (r - h) ≤ max r (L * Nat.choose r v) := by
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  by_cases hvh : v' + 1 ≤ h
  · exact (convex_aux L v' h r hL hvh hh).trans (le_max_right _ _)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.mul_zero, Nat.zero_add]
    exact (Nat.sub_le _ _).trans (le_max_left _ _)

lemma count_in {N p : ℕ} (σ : Fin N → Finset (Fin p)) (s L : ℕ) (hσ : ∀ i, (σ i).card = s)
    (hs : s ≤ p)
    (hL : ∀ S : Finset (Fin p), S.card = s → (Finset.univ.filter (fun i => σ i = S)).card = L)
    (I : Finset (Fin N)) (H : Finset (Fin p)) :
    (I.filter (fun i => (σ i)ᶜ ⊆ H)).card ≤ L * Nat.choose H.card (p - s) := by
  classical
  have hsub : I.filter (fun i => (σ i)ᶜ ⊆ H) ⊆
      (Finset.powersetCard (p - s) H).biUnion
        (fun T => Finset.univ.filter (fun i => σ i = Tᶜ)) := by
    intro i hi
    rw [Finset.mem_biUnion]
    refine ⟨(σ i)ᶜ, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨(Finset.mem_filter.1 hi).2, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hσ i]
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (compl_compl _).symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le_card_mul (Finset.powersetCard (p - s) H)
    (fun T => Finset.univ.filter (fun i => σ i = Tᶜ)) L (by
      intro T hT
      apply le_of_eq
      apply hL
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 hT).2]
      omega)
  rw [Finset.card_powersetCard] at h2
  rw [Nat.mul_comm]
  exact h1.trans h2

lemma exists_fibers {α : Type} [Fintype α] [DecidableEq α] (e : α → ℕ) (m : ℕ)
    (he : ∑ a, e a = m) :
    ∃ w : Fin m → α, ∀ a, (Finset.univ.filter (fun i => w i = a)).card = e a := by
  have hc : Fintype.card (Fin m) = Fintype.card (Σ a : α, Fin (e a)) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact he.symm
  obtain ⟨q⟩ : Nonempty (Fin m ≃ (Σ a : α, Fin (e a))) := ⟨Fintype.equivOfCardEq hc⟩
  refine ⟨fun i => (q i).1, fun a => ?_⟩
  have h1 : (Finset.univ.filter (fun i => (q i).1 = a)).card =
      (Finset.univ.filter (fun x : (Σ a : α, Fin (e a)) => x.1 = a)).card := by
    apply Finset.card_bij (fun i _ => q i)
    · intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    · intro i _ j _ hij
      exact q.injective hij
    · intro x hx
      refine ⟨q.symm x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Equiv.apply_symm_apply]
        exact (Finset.mem_filter.1 hx).2
      · exact Equiv.apply_symm_apply q x
  have h2 : (Finset.univ.filter (fun x : (Σ a : α, Fin (e a)) => x.1 = a)) =
      (Finset.univ : Finset (Fin (e a))).map
        (⟨fun l => (⟨a, l⟩ : Σ a : α, Fin (e a)), fun l l' h => eq_of_heq (Sigma.mk.inj h).2⟩ :
          Fin (e a) ↪ (Σ a : α, Fin (e a))) := by
    ext ⟨b, l⟩
    constructor
    · intro h
      have hb : b = a := (Finset.mem_filter.1 h).2
      subst hb
      exact Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩
    · intro h
      obtain ⟨l', _, hl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg Sigma.fst hl).symm⟩
  rw [h1, h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma prod_fibers {p m : ℕ} (w : Fin m → Fin p) (f : Fin p → ℝ) :
    ∏ i, f (w i) = ∏ a, f a ^ (Finset.univ.filter (fun i => w i = a)).card := by
  rw [← Finset.prod_fiberwise Finset.univ w (fun i => f (w i))]
  apply Finset.prod_congr rfl
  intro a _
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.prod_const]

end

end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

noncomputable section

def gk (n d : ℕ) : ℝ := J n ((d:ℤ) - 1)

lemma gk_pos (n d : ℕ) (h1 : 1 ≤ d) (h2 : d < 2*n) : 0 < gk n d :=
  jPos n (by omega) (by omega)

lemma rate_eq (n u : ℕ) : rate n (u+1) = gk n u / gk n (u+1) := by
  unfold rate gk
  have e : ((u+1 : ℕ) : ℤ) - 2 = (u:ℤ) - 1 := by
    push_cast
    ring
  rw [e]

lemma LC1 (n u u' : ℕ) (h1 : 1 ≤ u) (h2 : u < u') (h3 : u' + 1 < 2*n) :
    gk n u * gk n (u'+1) < gk n u' * gk n (u+1) := by
  have h := rate_lt (n := n) (u := u+1) (v := u'+1) (by omega) (by omega) h3
  rw [rate_eq, rate_eq, div_lt_div_iff₀ (gk_pos n _ (by omega) (by omega))
    (gk_pos n _ (by omega) (by omega))] at h
  exact h

lemma LC (n u u' : ℕ) (h1 : 1 ≤ u) (h2 : u < u') (δ : ℕ) (hδ : 1 ≤ δ) :
    u' + δ < 2*n → gk n u * gk n (u'+δ) < gk n u' * gk n (u+δ) := by
  induction δ, hδ using Nat.le_induction with
  | base => exact LC1 n u u' h1 h2
  | succ δ hδ ih =>
    intro h3
    have i1 := ih (by omega)
    have i2 := LC1 n (u+δ) (u'+δ) (by omega) (by omega) (by omega)
    have pa := gk_pos n u h1 (by omega)
    have pb := gk_pos n u' (by omega) (by omega)
    have pc := gk_pos n (u+δ) (by omega) (by omega)
    have pd := gk_pos n (u'+δ) (by omega) (by omega)
    have pe := gk_pos n (u+δ+1) (by omega) (by omega)
    have pf := gk_pos n (u'+δ+1) (by omega) (by omega)
    show gk n u * gk n (u'+δ+1) < gk n u' * gk n (u+δ+1)
    by_contra hle
    have hle' := not_lt.1 hle
    have k1 := mul_lt_mul'' i1 i2 (le_of_lt (mul_pos pa pd)) (le_of_lt (mul_pos pc pf))
    have k2 := mul_le_mul_of_nonneg_right hle' (le_of_lt (mul_pos pc pd))
    nlinarith [k1, k2]

lemma shift_cases {p : ℕ} [NeZero p] (a t : Fin p) :
    (a.val ≤ t.val ∧ shift a t = t.val - a.val) ∨
      (t.val < a.val ∧ shift a t = t.val + p - a.val) := by
  have e : shift a t = (t.val + (p - a.val)) % p := by
    unfold shift
    have h : ((t.val : ZMod p) - (a.val : ZMod p)) = ((t.val + (p - a.val) : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_sub a.isLt.le, ZMod.natCast_self]
      ring
    rw [h, ZMod.val_natCast]
  have ha := a.isLt
  have ht := t.isLt
  by_cases h : a.val ≤ t.val
  · left
    refine ⟨h, ?_⟩
    rw [e, show t.val + (p - a.val) = (t.val - a.val) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right
    refine ⟨by omega, ?_⟩
    rw [e, Nat.mod_eq_of_lt (by omega)]
    omega

lemma letter_facts {n : ℕ} [NeZero (2*n)] (t t' l : Fin (2*n)) (hl : l ≠ t) (hl' : l ≠ t')
    (htt : t ≠ t') :
    (shift l t' = shift l t + shift t t' ∨ shift l t + shift t t' = shift l t' + 2*n) ∧
    1 ≤ shift l t ∧ 1 ≤ shift l t' ∧ shift l t < 2*n ∧ shift l t' < 2*n ∧
    1 ≤ shift t t' ∧ shift t t' < 2*n := by
  have h1 := shift_cases l t
  have h2 := shift_cases l t'
  have h3 := shift_cases t t'
  have n1 : l.val ≠ t.val := fun h => hl (Fin.ext h)
  have n2 : l.val ≠ t'.val := fun h => hl' (Fin.ext h)
  have n3 : t.val ≠ t'.val := fun h => htt (Fin.ext h)
  have b1 := l.isLt
  have b2 := t.isLt
  have b3 := t'.isLt
  omega

lemma shift_ne {n : ℕ} [NeZero (2*n)] (t l l' : Fin (2*n)) (h : l ≠ l') :
    shift l t ≠ shift l' t := by
  have h1 := shift_cases l t
  have h2 := shift_cases l' t
  have n1 : l.val ≠ l'.val := fun h' => h (Fin.ext h')
  have b1 := l.isLt
  have b2 := t.isLt
  have b3 := l'.isLt
  omega

lemma kpos {n : ℕ} [NeZero (2*n)] (a t : Fin (2*n)) (h : t ≠ a) : 0 < kernel a t := by
  apply kernel_pos
  have h1 := shift_cases a t
  have n1 : t.val ≠ a.val := fun h' => h (Fin.ext h')
  have b1 := a.isLt
  have b2 := t.isLt
  omega

lemma pair_ne (n ua ub wa wb : ℕ)
    (h : (∃ δ, 1 ≤ δ ∧ wa = ua + δ ∧ wb = ub + δ ∧ 1 ≤ ua ∧ 1 ≤ ub ∧ wa < 2*n ∧ wb < 2*n) ∨
      (∃ c, 1 ≤ c ∧ ua = wa + c ∧ ub = wb + c ∧ 1 ≤ wa ∧ 1 ≤ wb ∧ ua < 2*n ∧ ub < 2*n))
    (hne : ua ≠ ub) : gk n wa * gk n ub ≠ gk n wb * gk n ua := by
  rcases h with ⟨δ, hδ, rfl, rfl, h1, h2, h3, h4⟩ | ⟨c, hc, rfl, rfl, h1, h2, h3, h4⟩
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h5 := LC n ua ub h1 hlt δ hδ h4
      intro h
      linarith
    · have h5 := LC n ub ua h2 hlt δ hδ h3
      intro h
      linarith
  · have hne' : wa ≠ wb := by omega
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have h5 := LC n wa wb h1 hlt c hc h4
      intro h
      linarith
    · have h5 := LC n wb wa h2 hlt c hc h3
      intro h
      linarith

lemma kpair {n : ℕ} [NeZero (2*n)] (t t' x y : Fin (2*n)) (hxy : x ≠ y)
    (hx : x ≠ t ∧ x ≠ t') (hy : y ≠ t ∧ y ≠ t') (htt : t ≠ t')
    (hsame : (shift x t' = shift x t + shift t t' ∧ shift y t' = shift y t + shift t t') ∨
      (shift x t + shift t t' = shift x t' + 2*n ∧ shift y t + shift t t' = shift y t' + 2*n)) :
    kernel x t' * kernel y t ≠ kernel y t' * kernel x t := by
  have fx := letter_facts t t' x hx.1 hx.2 htt
  have fy := letter_facts t t' y hy.1 hy.2 htt
  refine pair_ne n (shift x t) (shift y t) (shift x t') (shift y t') ?_ (shift_ne t x y hxy)
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨shift t t', by omega, h1, h2, by omega, by omega, by omega, by omega⟩
  · right
    exact ⟨2*n - shift t t', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma three {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (hS : 2 < S.card)
    (t t' : Fin (2*n)) (ht : t ∉ S) (ht' : t' ∉ S) (htt : t ≠ t') :
    ∃ a ∈ S, ∃ b ∈ S, kernel a t' * kernel b t ≠ kernel b t' * kernel a t := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hS
  have nat : ∀ l ∈ S, l ≠ t ∧ l ≠ t' := fun l hl =>
    ⟨fun h => ht (h ▸ hl), fun h => ht' (h ▸ hl)⟩
  have fa := (letter_facts t t' a (nat a ha).1 (nat a ha).2 htt).1
  have fb := (letter_facts t t' b (nat b hb).1 (nat b hb).2 htt).1
  have fc := (letter_facts t t' c (nat c hc).1 (nat c hc).2 htt).1
  rcases fa with fa | fa <;> rcases fb with fb | fb <;> rcases fc with fc | fc
  · exact ⟨a, ha, b, hb, kpair t t' a b hab (nat a ha) (nat b hb) htt (Or.inl ⟨fa, fb⟩)⟩
  · exact ⟨a, ha, b, hb, kpair t t' a b hab (nat a ha) (nat b hb) htt (Or.inl ⟨fa, fb⟩)⟩
  · exact ⟨a, ha, c, hc, kpair t t' a c hac (nat a ha) (nat c hc) htt (Or.inl ⟨fa, fc⟩)⟩
  · exact ⟨b, hb, c, hc, kpair t t' b c hbc (nat b hb) (nat c hc) htt (Or.inr ⟨fb, fc⟩)⟩
  · exact ⟨b, hb, c, hc, kpair t t' b c hbc (nat b hb) (nat c hc) htt (Or.inl ⟨fb, fc⟩)⟩
  · exact ⟨a, ha, c, hc, kpair t t' a c hac (nat a ha) (nat c hc) htt (Or.inr ⟨fa, fc⟩)⟩
  · exact ⟨a, ha, b, hb, kpair t t' a b hab (nat a ha) (nat b hb) htt (Or.inr ⟨fa, fb⟩)⟩
  · exact ⟨a, ha, b, hb, kpair t t' a b hab (nat a ha) (nat b hb) htt (Or.inr ⟨fa, fb⟩)⟩

lemma direction {ι τ : Type} [Fintype τ] [DecidableEq ι] (q : ι → τ → ℝ) (A : Finset ι) :
    (∀ b ∈ A, ∀ t, 0 < q b t) →
    ∃ c : ι → ℕ, (∀ b, 1 ≤ c b ∧ c b ≤ Fintype.card τ * Fintype.card τ + 1) ∧
      ∀ t t', (∃ b ∈ A, q b t ≠ q b t') →
        ∏ b ∈ A, q b t ^ c b ≠ ∏ b ∈ A, q b t' ^ c b := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => 1, fun _ => ⟨le_refl 1, Nat.le_add_left 1 _⟩,
      fun t t' ⟨b, hb, _⟩ => absurd hb (Finset.notMem_empty b)⟩
  | insert a A haA ih =>
    intro hq
    obtain ⟨c, hc, hcA⟩ := ih (fun b hb t => hq b (Finset.mem_insert_of_mem hb) t)
    have hqa : ∀ t, 0 < q a t := hq a (Finset.mem_insert_self a A)
    obtain ⟨P, hPdef⟩ : ∃ P : τ → ℝ, ∀ t, P t = ∏ b ∈ A, q b t ^ c b := ⟨_, fun _ => rfl⟩
    have hP : ∀ t, 0 < P t := fun t => by
      rw [hPdef]
      exact Finset.prod_pos (fun b hb => pow_pos (hq b (Finset.mem_insert_of_mem hb) t) _)
    obtain ⟨z, hz1, hz2, hz⟩ : ∃ z : ℕ, 1 ≤ z ∧ z ≤ Fintype.card τ * Fintype.card τ + 1 ∧
        ∀ t t', q a t ≠ q a t' → q a t ^ z * P t ≠ q a t' ^ z * P t' := by
      by_contra hcon
      have hbad : ∀ z : Fin (Fintype.card τ * Fintype.card τ + 1), ∃ tt : τ × τ,
          q a tt.1 ≠ q a tt.2 ∧
            q a tt.1 ^ (z.val+1) * P tt.1 = q a tt.2 ^ (z.val+1) * P tt.2 := by
        intro z
        by_contra hz
        apply hcon
        refine ⟨z.val+1, by omega, by
          have := z.isLt
          omega, ?_⟩
        intro t t' hne heq
        exact hz ⟨(t, t'), hne, heq⟩
      choose F hF1 hF2 using hbad
      have hinj : Function.Injective F := by
        intro z z' hzz
        have e1 := hF2 z
        have e2 := hF2 z'
        rw [← hzz] at e2
        have hr : q a (F z).1 / q a (F z).2 ≠ 1 := by
          intro h
          exact hF1 z ((div_eq_one_iff_eq (hqa _).ne').1 h)
        have hpos : 0 < q a (F z).1 / q a (F z).2 := div_pos (hqa _) (hqa _)
        have k1 : (q a (F z).1 / q a (F z).2) ^ (z.val+1) = P (F z).2 / P (F z).1 := by
          rw [div_pow, div_eq_div_iff (pow_pos (hqa _) _).ne' (hP _).ne']
          linarith
        have k2 : (q a (F z).1 / q a (F z).2) ^ (z'.val+1) = P (F z).2 / P (F z).1 := by
          rw [div_pow, div_eq_div_iff (pow_pos (hqa _) _).ne' (hP _).ne']
          linarith
        have k3 := pow_right_injective₀ hpos hr (k1.trans k2.symm)
        apply Fin.ext
        have k4 : z.val + 1 = z'.val + 1 := k3
        omega
      have h7 := Fintype.card_le_of_injective F hinj
      rw [Fintype.card_fin, Fintype.card_prod] at h7
      omega
    refine ⟨Function.update c a z, ?_, ?_⟩
    · intro b
      by_cases hb : b = a
      · rw [hb, Function.update_self]
        exact ⟨hz1, hz2⟩
      · rw [Function.update_of_ne hb]
        exact hc b
    · intro t t' hex
      have hprod : ∀ t, ∏ b ∈ insert a A, q b t ^ Function.update c a z b = q a t ^ z * P t := by
        intro t
        rw [Finset.prod_insert haA, Function.update_self, hPdef]
        congr 1
        apply Finset.prod_congr rfl
        intro b hb
        rw [Function.update_of_ne (fun h : b = a => haA (by
          rw [← h]
          exact hb))]
      rw [hprod, hprod]
      by_cases hne : q a t = q a t'
      · have hex2 : ∃ b ∈ A, q b t ≠ q b t' := by
          obtain ⟨b, hb, hbne⟩ := hex
          rcases Finset.mem_insert.1 hb with h8 | hbA
          · rw [h8] at hbne
            exact absurd hne hbne
          · exact ⟨b, hbA, hbne⟩
        have hPne := hcA t t' hex2
        rw [← hPdef, ← hPdef] at hPne
        rw [hne]
        intro h
        exact hPne (mul_left_cancel₀ (pow_pos (hqa t') z).ne' h)
      · exact hz t t' hne

lemma exists_dir {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (hS : 2 < S.card)
    (a0 : Fin (2*n)) (ha0 : a0 ∈ S) :
    ∃ c : Fin (2*n) → ℕ, (∀ b, 1 ≤ c b ∧ c b ≤ (2*n)*(2*n)+1) ∧
      ∀ t t', t ∉ S → t' ∉ S → t ≠ t' →
        ∏ b ∈ S.erase a0, (kernel b t / kernel a0 t) ^ c b ≠
          ∏ b ∈ S.erase a0, (kernel b t' / kernel a0 t') ^ c b := by
  classical
  have hpos : ∀ b ∈ S, ∀ t, t ∉ S → 0 < kernel b t := fun b hb t ht =>
    kpos b t (fun h => ht (h ▸ hb))
  obtain ⟨c, hc, hcA⟩ := direction (τ := {t : Fin (2*n) // t ∉ S})
    (fun b t => kernel b t.1 / kernel a0 t.1) (S.erase a0)
    (fun b hb t => div_pos (hpos b (Finset.mem_of_mem_erase hb) t.1 t.2) (hpos a0 ha0 t.1 t.2))
  have hcard : Fintype.card {t : Fin (2*n) // t ∉ S} ≤ 2*n := by
    have h1 := Fintype.card_subtype_le (fun t : Fin (2*n) => t ∉ S)
    rw [Fintype.card_fin] at h1
    exact h1
  refine ⟨c, fun b => ⟨(hc b).1, (hc b).2.trans (by
    have := Nat.mul_le_mul hcard hcard
    omega)⟩, ?_⟩
  intro t t' ht ht' htt
  apply hcA ⟨t, ht⟩ ⟨t', ht'⟩
  by_contra hcon
  have hall : ∀ b ∈ S, kernel b t * kernel a0 t' = kernel b t' * kernel a0 t := by
    intro b hb
    by_cases hba : b = a0
    · rw [hba]
      ring
    · have h1 : ¬ (kernel b t / kernel a0 t ≠ kernel b t' / kernel a0 t') := fun h =>
        hcon ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, h⟩
      have h2 := not_not.1 h1
      rw [div_eq_div_iff (hpos a0 ha0 t ht).ne' (hpos a0 ha0 t' ht').ne'] at h2
      exact h2
  obtain ⟨a, ha, b, hb, hne⟩ := three S hS t t' ht ht' htt
  apply hne
  apply mul_right_cancel₀ (hpos a0 ha0 t' ht').ne'
  linear_combination (kernel a t') * hall b hb - (kernel b t') * hall a ha

end

end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

noncomputable section

def exps {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ) (m lam : ℕ) :
    Fin (2*n) → ℕ :=
  fun a => if a = a0 then m - ∑ b ∈ S.erase a0, (1 + c b * lam)
    else if a ∈ S then 1 + c a * lam else 0

lemma erase_eq {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) :
    S.erase a0 = (Finset.univ.erase a0).filter (fun a => a ∈ S) := by
  ext a
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]

lemma exps_sum {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ)
    (m lam : ℕ) (hK : ∑ b ∈ S.erase a0, (1 + c b * lam) ≤ m) :
    ∑ a, exps S a0 c m lam a = m := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
  have h1 : exps S a0 c m lam a0 = m - ∑ b ∈ S.erase a0, (1 + c b * lam) := by
    unfold exps
    rw [if_pos rfl]
  have h2 : ∑ a ∈ Finset.univ.erase a0, exps S a0 c m lam a =
      ∑ b ∈ S.erase a0, (1 + c b * lam) := by
    rw [erase_eq S a0, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    unfold exps
    rw [if_neg (Finset.ne_of_mem_erase ha)]
  rw [h1, h2]
  omega

lemma exps_pos_iff {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ)
    (m lam : ℕ) (ha0 : a0 ∈ S) (hK : ∑ b ∈ S.erase a0, (1 + c b * lam) < m) (a : Fin (2*n)) :
    0 < exps S a0 c m lam a ↔ a ∈ S := by
  unfold exps
  by_cases h : a = a0
  · rw [if_pos h]
    constructor
    · intro _
      rw [h]
      exact ha0
    · intro _
      omega
  · rw [if_neg h]
    by_cases hS : a ∈ S
    · rw [if_pos hS]
      constructor
      · intro _
        exact hS
      · intro _
        omega
    · rw [if_neg hS]
      constructor
      · intro h0
        exact absurd h0 (lt_irrefl 0)
      · intro h0
        exact absurd h0 hS

lemma exps_prod {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ)
    (m lam : ℕ) (f : Fin (2*n) → ℝ) :
    ∏ a, f a ^ exps S a0 c m lam a =
      f a0 ^ (m - ∑ b ∈ S.erase a0, (1 + c b * lam)) *
        ∏ b ∈ S.erase a0, f b ^ (1 + c b * lam) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
  have h1 : exps S a0 c m lam a0 = m - ∑ b ∈ S.erase a0, (1 + c b * lam) := by
    unfold exps
    rw [if_pos rfl]
  have h2 : ∏ a ∈ Finset.univ.erase a0, f a ^ exps S a0 c m lam a =
      ∏ b ∈ S.erase a0, f b ^ (1 + c b * lam) := by
    rw [erase_eq S a0, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro a ha
    unfold exps
    rw [if_neg (Finset.ne_of_mem_erase ha)]
    by_cases hS : a ∈ S
    · rw [if_pos hS, if_pos hS]
    · rw [if_neg hS, if_neg hS, pow_zero]
  rw [h1, h2]

def base {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ)
    (t : Fin (2*n)) : ℝ :=
  ∏ b ∈ S.erase a0, (kernel b t / kernel a0 t) ^ c b

def wt0 {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (m : ℕ) (t : Fin (2*n)) : ℝ :=
  3^(m+1) * kernel a0 t ^ (m - (S.erase a0).card) * ∏ b ∈ S.erase a0, kernel b t

def Vec {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ) (m lam : ℕ) :
    Fin (2*n) → ℝ :=
  fun t => 3^(m+1) * ∏ a, kernel a t ^ exps S a0 c m lam a

lemma Ksum {n : ℕ} (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (c : Fin (2*n) → ℕ) (lam : ℕ) :
    ∑ b ∈ S.erase a0, (1 + c b * lam) =
      (S.erase a0).card + (∑ b ∈ S.erase a0, c b) * lam := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_mul]

lemma Vec_zero {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (a0 : Fin (2*n))
    (c : Fin (2*n) → ℕ) (m lam : ℕ) (ha0 : a0 ∈ S)
    (hK : ∑ b ∈ S.erase a0, (1 + c b * lam) < m) (t : Fin (2*n)) (ht : t ∈ S) :
    Vec S a0 c m lam t = 0 := by
  unfold Vec
  rw [Finset.prod_eq_zero (Finset.mem_univ t), mul_zero]
  rw [kernel_blind, zero_pow]
  exact ne_of_gt ((exps_pos_iff S a0 c m lam ha0 hK t).2 ht)

lemma Vec_shape {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (a0 : Fin (2*n))
    (c : Fin (2*n) → ℕ) (m lam : ℕ) (ha0 : a0 ∈ S)
    (hK : ∑ b ∈ S.erase a0, (1 + c b * lam) < m) (t : Fin (2*n)) (ht : t ∉ S) :
    Vec S a0 c m lam t = wt0 S a0 m t * base S a0 c t ^ lam := by
  have k0 : 0 < kernel a0 t := kpos a0 t (fun h => ht (h ▸ ha0))
  unfold Vec wt0 base
  rw [exps_prod]
  have hK2 := Ksum S a0 c lam
  have e1 : ∏ b ∈ S.erase a0, kernel b t ^ (1 + c b * lam) =
      (∏ b ∈ S.erase a0, kernel b t) * (∏ b ∈ S.erase a0, kernel b t ^ c b) ^ lam := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    rw [pow_add, pow_one, pow_mul]
  have e2 : ∏ b ∈ S.erase a0, (kernel b t / kernel a0 t) ^ c b =
      (∏ b ∈ S.erase a0, kernel b t ^ c b) / kernel a0 t ^ (∑ b ∈ S.erase a0, c b) := by
    simp only [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have e3 : kernel a0 t ^ (m - (S.erase a0).card) =
      kernel a0 t ^ (m - ∑ b ∈ S.erase a0, (1 + c b * lam)) *
        (kernel a0 t ^ (∑ b ∈ S.erase a0, c b)) ^ lam := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [e1, e2, e3, div_pow]
  have k1 : (kernel a0 t ^ (∑ b ∈ S.erase a0, c b)) ^ lam ≠ 0 := (pow_pos (pow_pos k0 _) _).ne'
  first | (field_simp; ring) | field_simp

lemma Usp_congr {N p : ℕ} (V V' : Fin N → Fin p → ℝ) (J : Finset (Fin N)) (H : Finset (Fin p))
    (h : ∀ j ∈ J, V j = V' j) : Usp V J H = Usp V' J H := by
  unfold Usp
  rw [Set.image_congr (fun j hj => h j hj)]

theorem seq {N p : ℕ} (F : Fin N → ℕ → Fin p → ℝ) (T : Fin N → Finset (Fin p)) (Λ : ℕ)
    (hbad : ∀ (i : Fin N) (U : Submodule ℝ (Fin p → ℝ)) (Z : Finset ℕ),
      (∃ t ∈ T i, eb t ∉ U) → (∀ z ∈ Z, z ≤ Λ ∧ F i z ∈ U) → Z.card ≤ p)
    (hΛ : 2^N * 2^p * p + N ≤ Λ) :
    ∃ lam : Fin N → ℕ, ∀ i : Fin N, lam i ≤ Λ ∧ (∀ j, j < i → lam j ≠ lam i) ∧
      ∀ (J' : Finset (Fin N)) (H : Finset (Fin p)), (∀ j ∈ J', j < i) →
        F i (lam i) ∈ Usp (fun j => F j (lam j)) J' H →
          ∀ t ∈ T i, eb t ∈ Usp (fun j => F j (lam j)) J' H := by
  classical
  have main : ∀ k : ℕ, ∃ lam : Fin N → ℕ, ∀ i : Fin N, i.val < k →
      (lam i ≤ Λ ∧ (∀ j, j < i → lam j ≠ lam i) ∧
      ∀ (J' : Finset (Fin N)) (H : Finset (Fin p)), (∀ j ∈ J', j < i) →
        F i (lam i) ∈ Usp (fun j => F j (lam j)) J' H →
          ∀ t ∈ T i, eb t ∈ Usp (fun j => F j (lam j)) J' H) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨lam, hlam⟩ := ih
      by_cases hk : k < N
      swap
      · exact ⟨lam, fun i hi => hlam i (by
          have := i.isLt
          omega)⟩
      obtain ⟨kk, hkk⟩ : ∃ kk : Fin N, kk.val = k := ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨BadZ, hBadZdef⟩ : ∃ BadZ : Finset (Fin N) × Finset (Fin p) → Finset ℕ,
          ∀ a, BadZ a = if (∃ t ∈ T kk, eb t ∉ Usp (fun j => F j (lam j)) a.1 a.2) then
            (Finset.range (Λ+1)).filter (fun z => F kk z ∈ Usp (fun j => F j (lam j)) a.1 a.2)
            else ∅ := ⟨_, fun _ => rfl⟩
      have hBadZ : ∀ a, (BadZ a).card ≤ p := by
        intro a
        rw [hBadZdef]
        by_cases h : ∃ t ∈ T kk, eb t ∉ Usp (fun j => F j (lam j)) a.1 a.2
        · rw [if_pos h]
          apply hbad kk _ _ h
          intro z hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
          have hz3 := Finset.mem_range.1 hz1
          exact ⟨by omega, hz2⟩
        · rw [if_neg h, Finset.card_empty]
          exact Nat.zero_le _
      have hBadc : ((Finset.univ.biUnion BadZ) ∪ (Finset.univ.image lam)).card <
          (Finset.range (Λ+1)).card := by
        have h1 := Finset.card_biUnion_le_card_mul Finset.univ BadZ p (fun a _ => hBadZ a)
        have h2 : (Finset.univ : Finset (Finset (Fin N) × Finset (Fin p))).card = 2^N * 2^p := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
            Fintype.card_fin, Fintype.card_fin]
        have h3 : (Finset.univ.image lam).card ≤ N := by
          have h5 := Finset.card_image_le (s := (Finset.univ : Finset (Fin N))) (f := lam)
          rw [Finset.card_univ, Fintype.card_fin] at h5
          exact h5
        have h4 := Finset.card_union_le (Finset.univ.biUnion BadZ) (Finset.univ.image lam)
        rw [h2] at h1
        rw [Finset.card_range]
        omega
      obtain ⟨z, hzr, hzB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBadc
      have hzΛ : z ≤ Λ := by
        have := Finset.mem_range.1 hzr
        omega
      refine ⟨Function.update lam kk z, ?_⟩
      intro i hi
      by_cases hik : i = kk
      · rw [hik]
        have hself : Function.update lam kk z kk = z := Function.update_self _ _ _
        have hupd : ∀ j : Fin N, j < kk → Function.update lam kk z j = lam j := fun j hj =>
          Function.update_of_ne (ne_of_lt hj) _ _
        refine ⟨by
          rw [hself]
          exact hzΛ, ?_, ?_⟩
        · intro j hj
          rw [hself, hupd j hj]
          intro h
          apply hzB
          rw [← h]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem lam (Finset.mem_univ j))
        · intro J' H hJ'
          have hU : Usp (fun j => F j (Function.update lam kk z j)) J' H =
              Usp (fun j => F j (lam j)) J' H :=
            Usp_congr _ _ J' H (fun j hj => by
              show F j _ = F j _
              rw [hupd j (hJ' j hj)])
          rw [hU, hself]
          intro hmem
          by_contra hcon
          have hex : ∃ t ∈ T kk, eb t ∉ Usp (fun j => F j (lam j)) J' H := by
            by_contra hne
            apply hcon
            intro t ht
            by_contra h
            exact hne ⟨t, ht, h⟩
          apply hzB
          apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          refine ⟨(J', H), Finset.mem_univ _, ?_⟩
          rw [hBadZdef, if_pos hex]
          exact Finset.mem_filter.2 ⟨hzr, hmem⟩
      · have hilt : i.val < k := by
          have h1 : i.val ≠ kk.val := fun h => hik (Fin.ext h)
          omega
        obtain ⟨g1, g2, g3⟩ := hlam i hilt
        have hupd : ∀ j : Fin N, j ≤ i → Function.update lam kk z j = lam j := by
          intro j hj
          apply Function.update_of_ne
          intro h
          have h2 : j.val ≤ i.val := hj
          rw [h] at h2
          omega
        refine ⟨by
          rw [hupd i le_rfl]
          exact g1, ?_, ?_⟩
        · intro j hj
          rw [hupd i le_rfl, hupd j hj.le]
          exact g2 j hj
        · intro J' H hJ'
          have hU : Usp (fun j => F j (Function.update lam kk z j)) J' H =
              Usp (fun j => F j (lam j)) J' H :=
            Usp_congr _ _ J' H (fun j hj => by
              show F j _ = F j _
              rw [hupd j (hJ' j hj).le])
          rw [hU, hupd i le_rfl]
          exact g3 J' H hJ'
  obtain ⟨lam, hlam⟩ := main N
  exact ⟨lam, fun i => hlam i i.isLt⟩

end

end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

noncomputable section

lemma base_pos {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (a0 : Fin (2*n))
    (c : Fin (2*n) → ℕ) (ha0 : a0 ∈ S) (t : Fin (2*n)) (ht : t ∉ S) : 0 < base S a0 c t := by
  unfold base
  apply Finset.prod_pos
  intro b hb
  exact pow_pos (div_pos (kpos b t (fun h => ht (h ▸ Finset.mem_of_mem_erase hb)))
    (kpos a0 t (fun h => ht (h ▸ ha0)))) _

lemma wt0_pos {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (a0 : Fin (2*n)) (m : ℕ)
    (ha0 : a0 ∈ S) (t : Fin (2*n)) (ht : t ∉ S) : 0 < wt0 S a0 m t := by
  unfold wt0
  apply mul_pos (mul_pos (by positivity) (pow_pos (kpos a0 t (fun h => ht (h ▸ ha0))) _))
  apply Finset.prod_pos
  intro b hb
  exact kpos b t (fun h => ht (h ▸ Finset.mem_of_mem_erase hb))

lemma bad_bound {n : ℕ} [NeZero (2*n)] (S : Finset (Fin (2*n))) (a0 : Fin (2*n))
    (c : Fin (2*n) → ℕ) (m Λ : ℕ) (ha0 : a0 ∈ S)
    (hinj : ∀ t t', t ∉ S → t' ∉ S → t ≠ t' → base S a0 c t ≠ base S a0 c t')
    (hK : ∀ z, z ≤ Λ → ∑ b ∈ S.erase a0, (1 + c b * z) < m)
    (U : Submodule ℝ (Fin (2*n) → ℝ)) (Z : Finset ℕ) (hex : ∃ t ∈ Sᶜ, eb t ∉ U)
    (hZ : ∀ z ∈ Z, z ≤ Λ ∧ Vec S a0 c m z ∈ U) : Z.card ≤ 2*n := by
  classical
  obtain ⟨t0, ht0, hebt0⟩ := hex
  obtain ⟨f, hf0, hfU⟩ := Submodule.exists_le_ker_of_notMem hebt0
  have hfy : ∀ y : Fin (2*n) → ℝ, f y = ∑ t, y t * f (eb t) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    rfl
  obtain ⟨Sx, hSx⟩ : ∃ Sx : Finset (Fin (2*n)), ∀ t, t ∈ Sx ↔ (t ∉ S ∧ f (eb t) ≠ 0) :=
    ⟨Finset.univ.filter (fun t => t ∉ S ∧ f (eb t) ≠ 0), fun t => by simp⟩
  have ht0S : t0 ∉ S := Finset.mem_compl.1 ht0
  haveI : Nonempty {t // t ∈ Sx} := ⟨⟨t0, (hSx t0).2 ⟨ht0S, hf0⟩⟩⟩
  have facts : ∀ t : {t // t ∈ Sx}, t.1 ∉ S ∧ f (eb t.1) ≠ 0 := fun t => (hSx t.1).1 t.2
  have key := expZeros (fun t : {t // t ∈ Sx} => base S a0 c t.1)
    (fun t : {t // t ∈ Sx} => f (eb t.1) * wt0 S a0 m t.1)
    (fun t => base_pos S a0 c ha0 t.1 (facts t).1)
    (by
      intro t u h
      by_contra hne
      exact hinj t.1 u.1 (facts t).1 (facts u).1 (fun h' => hne (Subtype.ext h')) h)
    (fun t => mul_ne_zero (facts t).2 (wt0_pos S a0 m ha0 t.1 (facts t).1).ne')
    Z (by
      intro z hz
      obtain ⟨hzΛ, hmem⟩ := hZ z hz
      have h0 : f (Vec S a0 c m z) = 0 := hfU hmem
      rw [hfy] at h0
      have e1 : ∑ t : {t // t ∈ Sx}, f (eb t.1) * wt0 S a0 m t.1 * base S a0 c t.1 ^ z =
          ∑ t ∈ Sx, Vec S a0 c m z t * f (eb t) := by
        rw [Finset.sum_coe_sort Sx (fun t => f (eb t) * wt0 S a0 m t * base S a0 c t ^ z)]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Vec_shape S a0 c m z ha0 (hK z hzΛ) t ((hSx t).1 ht).1]
        ring
      rw [e1, Finset.sum_subset (Finset.subset_univ Sx)]
      · exact h0
      · intro t _ ht
        by_cases hS : t ∈ S
        · rw [Vec_zero S a0 c m z ha0 (hK z hzΛ) t hS, zero_mul]
        · have h1 : f (eb t) = 0 := by
            by_contra h2
            exact ht ((hSx t).2 ⟨hS, h2⟩)
          rw [h1, mul_zero])
  rw [Fintype.card_coe] at key
  have h3 := Finset.card_le_univ Sx
  rw [Fintype.card_fin] at h3
  omega

lemma massR (k length : ℕ) (w : Fin (length+2) → Fin (2*(k+1))) (t : Fin (2*(k+1))) :
    ((posted k length w t : ℕ) : ℝ) = 3^(length+2+1) * ∏ i, kernel (w i) t := by
  haveI : NeZero (2*(k+1)) := ⟨by omega⟩
  rw [posted_eq]
  exact mass_eq (n := k+1) (m := length+2) (by omega) (by omega) w t

def Vof (k length : ℕ) {N : ℕ} (word : Fin N → Fin (length+2) → Fin (2*(k+1))) :
    Fin N → Fin (2*(k+1)) → ℝ :=
  fun i t => ((posted k length (word i) t : ℕ) : ℝ)

lemma Vof_used_zero (k length : ℕ) {N : ℕ} (word : Fin N → Fin (length+2) → Fin (2*(k+1)))
    (i : Fin N) (t : Fin (2*(k+1))) (h : ∃ j, word i j = t) : Vof k length word i t = 0 := by
  haveI : NeZero (2*(k+1)) := ⟨by omega⟩
  obtain ⟨j, hj⟩ := h
  unfold Vof
  rw [massR, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
  rw [hj]
  exact kernel_blind t

theorem part1 (k s length slots : ℕ) (hsp : s < 2*(k+1))
    (word : Fin slots → Fin (length+2) → Fin (2*(k+1)))
    (hw : ∀ i, ∃ Uset : Finset (Fin (2*(k+1))), s ≤ Uset.card ∧ ∀ t ∈ Uset, ∃ j, word i j = t)
    (r : ℕ) (hr : r + 1 < 2*(k+1)) :
    (∃ I, Low (Vof k length word) r I ∧ min slots r ≤ I.card) ∧
    (∃ I, Low (Vof k length word) r I ∧
      slots * Nat.choose r (2*(k+1) - s) ≤ Nat.choose (2*(k+1)) s * I.card) := by
  constructor
  · obtain ⟨I, h1, h2⟩ := lower1 (Vof k length word) r
    exact ⟨I, h1, le_of_eq h2.symm⟩
  · choose Uset hU1 hU2 using hw
    obtain ⟨I, h1, h2⟩ := lower2 (Vof k length word) (fun i => (Uset i)ᶜ) (2*(k+1) - s) r
      (by
        intro i
        rw [Finset.card_compl, Fintype.card_fin]
        have := hU1 i
        omega)
      (by
        intro i t ht
        exact Vof_used_zero k length word i t
          (hU2 i t (not_not.1 (fun h => ht (Finset.mem_compl.2 h)))))
      (Nat.sub_le _ _) (by omega)
    refine ⟨I, h1, ?_⟩
    rw [← Nat.choose_symm (le_of_lt hsp)]
    exact h2

theorem part2 (k s slots : ℕ) (hs : 3 ≤ s) (hsp : s < 2*(k+1)) :
    ∃ M : ℕ, ∀ length : ℕ, slots % Nat.choose (2*(k+1)) s = 0 → M ≤ length+2 →
      ∃ word : Fin slots → Fin (length+2) → Fin (2*(k+1)), Function.Injective word ∧
        ∃ σ : Fin slots → Finset (Fin (2*(k+1))), (∀ i, (σ i).card = s) ∧
          (∀ i t, t ∈ σ i ↔ ∃ j, word i j = t) ∧
          (∀ S : Finset (Fin (2*(k+1))), S.card = s →
            (Finset.univ.filter (fun i => σ i = S)).card = slots / Nat.choose (2*(k+1)) s) ∧
          ∀ r, r + 1 < 2*(k+1) → ∀ I, Low (Vof k length word) r I →
            I.card ≤ max (min slots r)
              (slots / Nat.choose (2*(k+1)) s * Nat.choose r (2*(k+1) - s)) := by
  classical
  haveI : NeZero (2*(k+1)) := ⟨by omega⟩
  refine ⟨(2*(k+1)) * (1 + ((2*(k+1))*(2*(k+1))+1) *
    (2^slots * 2^(2*(k+1)) * (2*(k+1)) + slots)) + 2, ?_⟩
  intro length hmod hM
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2^slots * 2^(2*(k+1)) * (2*(k+1)) + slots := ⟨_, rfl⟩
  rw [← hΛ] at hM
  obtain ⟨L, hLdef⟩ : ∃ L, L = slots / Nat.choose (2*(k+1)) s := ⟨_, rfl⟩
  rw [← hLdef]
  have hN : slots = Nat.choose (2*(k+1)) s * L := by
    rw [hLdef]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hcardα : Fintype.card {S : Finset (Fin (2*(k+1))) // S.card = s} =
      Nat.choose (2*(k+1)) s := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  obtain ⟨f, hf⟩ := exists_fibers (α := {S : Finset (Fin (2*(k+1))) // S.card = s})
    (fun _ => L) slots (by
      rw [Finset.sum_const, Finset.card_univ, hcardα, smul_eq_mul]
      exact hN.symm)
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin slots → Finset (Fin (2*(k+1))), ∀ i, σ i = (f i).1 :=
    ⟨_, fun _ => rfl⟩
  have hσ : ∀ i, (σ i).card = s := fun i => by
    rw [hσdef]
    exact (f i).2
  have hσL : ∀ S : Finset (Fin (2*(k+1))), S.card = s →
      (Finset.univ.filter (fun i => σ i = S)).card = L := by
    intro S hS
    rw [← hf ⟨S, hS⟩]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hσdef]
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      rw [h]
  have hdata : ∀ S : Finset (Fin (2*(k+1))), ∃ a0 : Fin (2*(k+1)),
      ∃ c : Fin (2*(k+1)) → ℕ, S.card = s →
        (a0 ∈ S ∧ (∀ b, 1 ≤ c b ∧ c b ≤ (2*(k+1))*(2*(k+1))+1) ∧
          ∀ t t', t ∉ S → t' ∉ S → t ≠ t' → base S a0 c t ≠ base S a0 c t') := by
    intro S
    by_cases hS : S.card = s
    · obtain ⟨a0, ha0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨c, hc1, hc2⟩ := exists_dir S (by omega) a0 ha0
      exact ⟨a0, c, fun _ => ⟨ha0, hc1, hc2⟩⟩
    · exact ⟨⟨0, by omega⟩, fun _ => 0, fun h => absurd h hS⟩
  choose A0 Cc hdata using hdata
  have hA0 : ∀ i, A0 (σ i) ∈ σ i := fun i => (hdata (σ i) (hσ i)).1
  have hK : ∀ (i : Fin slots) (z : ℕ), z ≤ Λ →
      ∑ b ∈ (σ i).erase (A0 (σ i)), (1 + Cc (σ i) b * z) < length + 2 := by
    intro i z hz
    have h1 : ∑ b ∈ (σ i).erase (A0 (σ i)), (1 + Cc (σ i) b * z) ≤
        ((σ i).erase (A0 (σ i))).card • (1 + ((2*(k+1))*(2*(k+1))+1) * Λ) :=
      Finset.sum_le_card_nsmul _ _ _ (fun b _ => by
        have h2 := ((hdata (σ i) (hσ i)).2.1 b).2
        have h3 := Nat.mul_le_mul h2 hz
        omega)
    have h2 : ((σ i).erase (A0 (σ i))).card ≤ 2*(k+1) := by
      have h4 := Finset.card_le_univ ((σ i).erase (A0 (σ i)))
      rw [Fintype.card_fin] at h4
      exact h4
    rw [smul_eq_mul] at h1
    have h3 := Nat.mul_le_mul_right (1 + ((2*(k+1))*(2*(k+1))+1) * Λ) h2
    exact lt_of_le_of_lt (h1.trans h3) (by omega)
  obtain ⟨lam, hlam⟩ := seq (N := slots) (p := 2*(k+1))
    (fun i z => Vec (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) z) (fun i => (σ i)ᶜ) Λ
    (by
      intro i U Z hex hZ
      exact bad_bound (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) Λ (hA0 i)
        (hdata (σ i) (hσ i)).2.2 (hK i) U Z hex hZ)
    (le_of_eq hΛ.symm)
  have hwex : ∀ i, ∃ w : Fin (length+2) → Fin (2*(k+1)), ∀ a,
      (Finset.univ.filter (fun j => w j = a)).card =
        exps (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) (lam i) a := fun i =>
    exists_fibers _ _ (exps_sum _ _ _ _ _ (le_of_lt (hK i (lam i) (hlam i).1)))
  choose word hword using hwex
  have hV : Vof k length word =
      fun i => Vec (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) (lam i) := by
    funext i t
    unfold Vof Vec
    rw [massR, prod_fibers (word i) (fun a => kernel a t)]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [hword i a]
  have hused : ∀ i t, t ∈ σ i ↔ ∃ j, word i j = t := by
    intro i t
    rw [← exps_pos_iff (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) (lam i) (hA0 i)
      (hK i (lam i) (hlam i).1) t, ← hword i t, Finset.card_pos]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, (Finset.mem_filter.1 hj).2⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hinjw : Function.Injective word := by
    intro i i' hii
    by_contra hne
    have hσeq : σ i = σ i' := by
      ext t
      rw [hused i t, hused i' t, hii]
    have hlamne : lam i ≠ lam i' := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hlam i').2.1 i h
      · exact ((hlam i).2.1 i' h).symm
    have hcard : 0 < ((σ i).erase (A0 (σ i))).card := by
      rw [Finset.card_erase_of_mem (hA0 i), hσ i]
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hcard
    have hbne := Finset.ne_of_mem_erase hb
    have hbS := Finset.mem_of_mem_erase hb
    have e1 : exps (σ i) (A0 (σ i)) (Cc (σ i)) (length+2) (lam i) b =
        exps (σ i') (A0 (σ i')) (Cc (σ i')) (length+2) (lam i') b := by
      rw [← hword i b, ← hword i' b, hii]
    rw [← hσeq] at e1
    unfold exps at e1
    rw [if_neg hbne, if_pos hbS, if_neg hbne, if_pos hbS] at e1
    have hc1 := ((hdata (σ i) (hσ i)).2.1 b).1
    apply hlamne
    have e2 : Cc (σ i) b * lam i = Cc (σ i) b * lam i' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) e2
  refine ⟨word, hinjw, σ, hσ, hused, hσL, ?_⟩
  intro r hr I hlow
  have hgen : ∀ (i : Fin slots) (J' : Finset (Fin slots)) (H : Finset (Fin (2*(k+1)))),
      (∀ j ∈ J', j < i) → Vof k length word i ∈ Usp (Vof k length word) J' H →
        ∀ t ∈ (σ i)ᶜ, eb t ∈ Usp (Vof k length word) J' H := by
    rw [hV]
    intro i J' H hJ'
    exact (hlam i).2.2 J' H hJ'
  obtain ⟨H, hH1, hH2⟩ := upper (Vof k length word) (fun i => (σ i)ᶜ) r hr hgen I hlow
  have h3 := count_in σ s L hσ (le_of_lt hsp) hσL I H
  have h4 : I.card ≤ slots := by
    have h5 := Finset.card_le_univ I
    rw [Fintype.card_fin] at h5
    exact h5
  by_cases hL0 : L = 0
  · have h6 : slots = 0 := by
      rw [hN, hL0, Nat.mul_zero]
    omega
  · have h5 := convex L (2*(k+1) - s) H.card r (by omega) (by omega) hH1
    have h6 : I.card ≤ max r (L * Nat.choose r (2*(k+1) - s)) :=
      (hH2.trans (Nat.add_le_add_right h3 _)).trans h5
    omega

end

end PEqualNP.Outside.L_lib_2735


namespace PEqualNP.Outside.L_lib_2735

lemma mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

lemma mem_image_g {α β : Type} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β d f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

end PEqualNP.Outside.L_lib_2735

theorem PEqualNP.Outside.L_lib_2735 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k s slots : Nat,
  let n := k+1
  let p := 2*n
  3 ≤ s → s < p →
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
    let used := fun (w : Fin m → Fin p) => Finset.univ.image w
    let worst := fun (word : Fin slots → Fin m → Fin p) (r : Nat) =>
      let free := fun (J : Finset (Fin slots)) =>
        ∀ y : Fin slots → ℝ, ∃ x : Fin p → ℝ, (∑ t, x t) = 0 ∧
          ∀ i ∈ J, readOut (word i) x = y i
      let low := fun (I : Finset (Fin slots)) => ∀ J ∈ I.powerset, J.card = r+1 → ¬ free J
      (((Finset.univ : Finset (Fin slots)).powerset).filter low).sup Finset.card
    let fits := fun (word : Fin slots → Fin m → Fin p) =>
      Function.Injective word ∧ ∀ i, s ≤ (used (word i)).card
    let blocks := Nat.choose p s
    (∀ word, fits word → ∀ r < p-1,
      min slots r ≤ worst word r ∧ slots * Nat.choose r (p-s) ≤ blocks * worst word r) ∧
    (slots % blocks = 0 → M ≤ m → ∃ word, fits word ∧
      (∀ S : Finset (Fin p), S.card = s →
        ((Finset.univ : Finset (Fin slots)).filter (fun i => used (word i) = S)).card = slots / blocks) ∧
      ∀ r < p-1, worst word r = max (min slots r) ((slots / blocks) * Nat.choose r (p-s)))) := by
  intro k s slots n p hs hsp
  obtain ⟨M, hM⟩ := PEqualNP.Outside.L_lib_2735.part2 k s slots hs hsp
  refine ⟨M, ?_⟩
  intro length m h bottom mass readOut used worst fits blocks
  have hp : p = 2*(k+1) := rfl
  have hle : ∀ (word : Fin slots → Fin m → Fin p) (r : ℕ) (I : Finset (Fin slots)),
      PEqualNP.Outside.L_lib_2735.Low (PEqualNP.Outside.L_lib_2735.Vof k length word) r I →
        I.card ≤ worst word r :=
    fun word r I hI => Finset.le_sup (f := Finset.card)
      (PEqualNP.Outside.L_lib_2735.mem_filter_g.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ I), hI⟩)
  have hlow1 : ∀ (word : Fin slots → Fin m → Fin p), fits word → ∀ r, r < p - 1 →
      min slots r ≤ worst word r ∧ slots * Nat.choose r (p-s) ≤ blocks * worst word r := by
    intro word hfit r hr
    have hw : ∀ i, ∃ Uset : Finset (Fin (2*(k+1))), s ≤ Uset.card ∧
        ∀ t ∈ Uset, ∃ j, word i j = t :=
      fun i => ⟨used (word i), hfit.2 i, fun t ht => by
        obtain ⟨j, _, hj⟩ := PEqualNP.Outside.L_lib_2735.mem_image_g.1 ht
        exact ⟨j, hj⟩⟩
    obtain ⟨⟨I1, hI1, hc1⟩, ⟨I2, hI2, hc2⟩⟩ :=
      PEqualNP.Outside.L_lib_2735.part1 k s length slots hsp word hw r (by omega)
    exact ⟨hc1.trans (hle word r I1 hI1),
      hc2.trans (Nat.mul_le_mul_left _ (hle word r I2 hI2))⟩
  refine ⟨hlow1, ?_⟩
  intro hmod hMm
  obtain ⟨word, hinj, σ, hσ, hused, hσL, hup⟩ := hM length hmod hMm
  have husedeq : ∀ i, used (word i) = σ i := by
    intro i
    ext t
    rw [hused i t]
    constructor
    · intro ht
      obtain ⟨j, _, hj⟩ := PEqualNP.Outside.L_lib_2735.mem_image_g.1 ht
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact PEqualNP.Outside.L_lib_2735.mem_image_g.2 ⟨j, Finset.mem_univ _, hj⟩
  have hfit : fits word := ⟨hinj, fun i => by rw [husedeq i, hσ i]⟩
  refine ⟨word, hfit, ?_, ?_⟩
  · intro S hS
    refine Eq.trans ?_ (hσL S hS)
    apply PEqualNP.Outside.L_lib_2735.countingCongr
    intro i
    rw [husedeq i]
  · intro r hr
    apply le_antisymm
    · exact Finset.sup_le (fun I hI => hup r (by omega) I (PEqualNP.Outside.L_lib_2735.mem_filter_g.1 hI).2)
    · obtain ⟨h1, h2⟩ := hlow1 word hfit r hr
      apply max_le h1
      have hb : 0 < blocks := Nat.choose_pos (le_of_lt hsp)
      have hN : blocks * (slots / blocks) = slots :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      apply Nat.le_of_mul_le_mul_left _ hb
      calc blocks * (slots / blocks * Nat.choose r (p-s))
          = (blocks * (slots / blocks)) * Nat.choose r (p-s) := (Nat.mul_assoc _ _ _).symm
        _ = slots * Nat.choose r (p-s) := by rw [hN]
        _ ≤ blocks * worst word r := h2
