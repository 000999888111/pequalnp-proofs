import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2414_aux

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

lemma stack_glue {n g p : ℕ} {H : ℕ → ℕ} {group : ℕ → Fin g}
    {C : Marked} {z : ℕ → ℤ} (size : ∀ i < n, 2 ≤ H i)
    (source : offsetFits n p H group C z) : stackFits n p H group C z := by
  classical
  obtain ⟨mid,rows,shift,witness⟩ := source
  have data : ∀ i : Fin n, ∃ w : ℤ, ∃ l r : ℕ → Rung,
      (w-z i.val) % (p:ℤ) = (shift (group i.val)) % (p:ℤ) ∧
      pathProper (H i.val) l ∧ pathProper (H i.val) r ∧
      l 0 = (holeEnds C i.val).leftBottom ∧ l (H i.val) = (holeEnds C i.val).leftTop ∧
      r 0 = (holeEnds C i.val).rightBottom ∧ r (H i.val) = (holeEnds C i.val).rightTop ∧
      (holeEnds C i.val).across + innerSum (H i.val) r - innerSum (H i.val) l = 6*w := by
    intro i
    obtain ⟨w,cong,l,r,lp,rp,l0,lH,r0,rH,value⟩ := witness i.val i.isLt
    exact ⟨w,l,r,cong,lp,rp,l0,lH,r0,rH,value⟩
  choose w l r congr lp rp l0 lH r0 rH value using data
  let left : ℕ → ℕ → Rung := fun i => if hi : i<n then l ⟨i,hi⟩ else fun _ => (0,1)
  let right : ℕ → ℕ → Rung := fun i => if hi : i<n then r ⟨i,hi⟩ else fun _ => (0,1)
  let P : Pieces n H C := {
    left := left
    right := right
    leftProper := fun i hi => by simpa [left,hi] using lp ⟨i,hi⟩
    rightProper := fun i hi => by simpa [right,hi] using rp ⟨i,hi⟩
    leftBottom := fun i hi => by simpa [left,hi] using l0 ⟨i,hi⟩
    leftTop := fun i hi => by simpa [left,hi] using lH ⟨i,hi⟩
    rightBottom := fun i hi => by simpa [right,hi] using r0 ⟨i,hi⟩
    rightTop := fun i hi => by simpa [right,hi] using rH ⟨i,hi⟩ }
  refine ⟨filled P mid,filled_proper rows size,?_,shift,?_⟩
  · intro i j hj
    rw [filled_marks P mid size hj,markRow_X]
  · intro i hi
    refine ⟨w ⟨i,hi⟩,congr ⟨i,hi⟩,?_⟩
    rw [filled_winding rows size hi]
    simpa [P,left,right,hi] using value ⟨i,hi⟩


def sharedArcs (n : ℕ) {g p : ℕ} (positive : 0 < p) (H : ℕ → ℕ)
    (group : ℕ → Fin g) (C : Marked) (z : ℕ → ℤ) : Prop :=
  ∀ b : Fin g, ∃ r : Fin p, ∀ i < n, group i = b →
    r ∈ arc positive ((holeEnds C i).first (H i)-z i) ((holeEnds C i).span (H i))

lemma offset_iff_arcs {n g p : ℕ} {H : ℕ → ℕ} {group : ℕ → Fin g}
    {C : Marked} {z : ℕ → ℤ} (positive : 0 < p) (height : ∀ i < n, 2 ≤ H i) :
    offsetFits n p H group C z ↔ ∃ mid, RowsGood n C mid ∧ sharedArcs n positive H group C z := by
  classical
  constructor
  · rintro ⟨mid,rows,shift,values⟩
    refine ⟨mid,rows,fun b => ⟨canonical positive (shift b),?_⟩⟩
    intro i hi inGroup
    obtain ⟨w,congruence,real⟩ := values i hi
    have h := height i hi
    obtain ⟨j,within,eq⟩ := (holeExact _ _ (by omega) (rows_good_ends rows hi) _).mp real
    refine mem_image.mpr ⟨j,mem_range.mpr within,?_⟩
    apply Fin.ext
    apply Int.ofNat_inj.mp
    change ((canonical positive ((holeEnds C i).first (H i)-z i+(j:ℤ))).val:ℤ) =
      ((canonical positive (shift b)).val:ℤ)
    rw [canonical_val,canonical_val,←inGroup,←congruence,eq]
    congr 1
    omega
  · rintro ⟨mid,rows,common⟩
    choose r hR using common
    refine ⟨mid,rows,fun b => ((r b).val:ℤ),?_⟩
    intro i hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp (hR (group i) i hi rfl)
    let w := (holeEnds C i).first (H i) + (j:ℤ)
    have lenPositive : 0 < H i := by have := height i hi; omega
    refine ⟨w,?_,(holeExact _ _ lenPositive (rows_good_ends rows hi) _).mpr
      ⟨j,mem_range.mp hj,rfl⟩⟩
    have base := canonical_val positive ((holeEnds C i).first (H i)-z i+(j:ℤ))
    change canonical positive ((holeEnds C i).first (H i)-z i+(j:ℤ)) = r (group i) at eq
    rw [eq] at base
    have rlim := (r (group i)).isLt
    have reduceR : ((r (group i)).val:ℤ) % (p:ℤ) = (r (group i)).val :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast rlim)
    rw [reduceR]
    dsimp [w]
    rw [show (holeEnds C i).first (H i) + (j:ℤ) - z i =
      (holeEnds C i).first (H i)-z i+(j:ℤ) by omega]
    exact base.symm

def minimumSpan (h : ℕ) : ℕ := 2*(h/3)-1

def groupMissing {g : ℕ} (p : ℕ) (H : ℕ → ℕ) (group : ℕ → Fin g) (b : Fin g) (i : ℕ) : ℕ :=
  if group i = b then p-minimumSpan (H i) else 0

lemma arcs_nonempty {n g p : ℕ} {H : ℕ → ℕ} {group : ℕ → Fin g}
    {C : Marked} {z : ℕ → ℤ} (positive : 0 < p) (height : ∀ i < n, 2 ≤ H i)
    (enough : ∀ b : Fin g, (∑ i ∈ range n, groupMissing p H group b i) < p) :
    sharedArcs n positive H group C z := by
  classical
  intro b
  let bad : ℕ → Finset (Fin p) := fun i =>
    if group i=b then
      arc positive ((holeEnds C i).first (H i)-z i+((holeEnds C i).span (H i):ℤ))
        (p-(holeEnds C i).span (H i))
    else ∅
  have sumBound : (∑ i ∈ range n, (bad i).card) ≤ ∑ i ∈ range n, groupMissing p H group b i := by
    apply sum_le_sum
    intro i hi
    by_cases same : group i=b
    · simp only [bad,groupMissing,if_pos same]
      have heightPos : 0 < H i := by have := height i (mem_range.mp hi); omega
      have lower : minimumSpan (H i) ≤ (holeEnds C i).span (H i) :=
        hole_span_floor _ heightPos
      exact le_trans (arc_card _ _ _) (Nat.sub_le_sub_left lower p)
    · simp [bad,groupMissing,same]
  obtain ⟨r,available⟩ := small_union_missing bad n (lt_of_le_of_lt sumBound (enough b))
  refine ⟨r,fun i hi same => ?_⟩
  by_contra absent
  have missing := (arc_complement _ _ _ _).mp absent
  exact available i hi (by simpa [bad,same] using missing)

lemma enough_increases {n g p : ℕ} {h H : ℕ → ℕ} {group : ℕ → Fin g}
    (larger : ∀ i < n, h i ≤ H i)
    (enough : ∀ b : Fin g, (∑ i ∈ range n, groupMissing p h group b i) < p) :
    ∀ b : Fin g, (∑ i ∈ range n, groupMissing p H group b i) < p := by
  intro b
  apply lt_of_le_of_lt ?_ (enough b)
  apply sum_le_sum
  intro i hi
  have monotone := larger i (mem_range.mp hi)
  by_cases same : group i=b
  · simp only [groupMissing,if_pos same]
    unfold minimumSpan
    omega
  · simp [groupMissing,same]


lemma ladderCount_shift {a b : Rung} (ap : rungProper a) (bp : rungProper b) (h : ℕ) (z : ℤ) :
    ladderCount h (shiftRung z a) (shiftRung z b) = ladderCount h a b := by
  have loss : orientationLoss (shiftRung z a) (shiftRung z b) = orientationLoss a b := by
    simp [orientationLoss,shiftRung_potential z ap,shiftRung_potential z bp]
  have base : ladderBase h (shiftRung z a) (shiftRung z b) = ladderBase h a b := by
    simp [ladderBase,shiftRung_potential z ap,shiftRung_potential z bp,loss]
  have old := ladderOffset_val h a b
  have shifted := ladderOffset_val h (shiftRung z a) (shiftRung z b)
  rw [base] at shifted
  change (ladderOffset h (shiftRung z a) (shiftRung z b):ℤ) =
    (2*(((shiftColor z b.2).val:ℤ)-(shiftColor z a.2).val-ladderBase h a b)) % 3 at shifted
  have A := shiftColor_val z a.2
  have B := shiftColor_val z b.2
  have eq : ladderOffset h (shiftRung z a) (shiftRung z b) = ladderOffset h a b := by omega
  simp [ladderCount,loss,eq]

lemma compatible_rotation : ∀ before next : Rung, ∃ z : Fin 3,
    consecutive before (shiftRung (z.val:ℤ) next) := by
  unfold consecutive
  decide +kernel

noncomputable def linkShift (a b : Rung) : ℤ := ((Classical.choose (compatible_rotation a b)).val:ℤ)

lemma linkShift_proper (a b : Rung) : consecutive a (shiftRung (linkShift a b) b) :=
  Classical.choose_spec (compatible_rotation a b)

noncomputable def beforeRung (a b : ℕ → Rung) : ℕ → Rung
  | 0 => (0,1)
  | i+1 => shiftRung (linkShift (beforeRung a b i) (a i)) (b i)

noncomputable def nextRung (a b : ℕ → Rung) (i : ℕ) : Rung :=
  shiftRung (linkShift (beforeRung a b i) (a i)) (a i)

noncomputable def sharpRung (a b : ℕ → Rung) (j : ℕ) : Rung :=
  if j % 2 = 0 then beforeRung a b (j/2) else nextRung a b ((j-1)/2)

lemma sharp_even (a b : ℕ → Rung) (i : ℕ) :
    sharpRung a b (2*i) = beforeRung a b i := by
  unfold sharpRung
  rw [if_pos (by omega),show 2*i/2=i by omega]

lemma sharp_odd (a b : ℕ → Rung) (i : ℕ) :
    sharpRung a b (2*i+1) = nextRung a b i := by
  unfold sharpRung
  rw [if_neg (by omega),show (2*i+1-1)/2=i by omega]

lemma sharp_proper {a b : ℕ → Rung} (ap : ∀ i, rungProper (a i)) (bp : ∀ i, rungProper (b i))
    (j : ℕ) : rungProper (sharpRung a b j) := by
  unfold sharpRung
  split
  · cases j/2 with
    | zero => unfold beforeRung rungProper; decide
    | succ i => exact shiftRung_proper _ (bp i)
  · exact shiftRung_proper _ (ap _)

def mirrorMark (row : ℕ → Rung) : Marked :=
  fun i j => if i=0 ∨ i=3 then (row j).1 else (row j).2

lemma mirror_good {n : ℕ} {row : ℕ → Rung}
    (proper : ∀ j, rungProper (row j))
    (seams : ∀ i, consecutive (row (2*i)) (row (2*i+1))) :
    RowsGood n (mirrorMark row) (fun j => (row j).1) := by
  constructor
  · intro j _ x hx
    have good := proper j
    interval_cases x
    · exact good
    · exact good.symm
    · exact good
    · exact good.symm
  · intro i _ x hx
    have seam := seams i
    interval_cases x
    · exact seam.1
    · exact seam.2
    · exact seam.1
    · exact seam.2
    · exact seam.1

lemma mirror_ends (row : ℕ → Rung) (i : ℕ) :
    holeEnds (mirrorMark row) i = symmetricEnds (row (2*i+1)) (row (2*i+2)) := by
  rfl

lemma minimizing_stack {n : ℕ} {H : ℕ → ℕ} (size : ∀ i < n, 2 ≤ H i) :
    ∃ C : Marked, ∃ mid, RowsGood n C mid ∧
      ∀ i < n, (holeEnds C i).span (H i) = minimumSpan (H i) := by
  classical
  have minima : ∀ i, ∃ a b : Rung, rungProper a ∧ rungProper b ∧
      (i<n → ladderCount (H i) a b = H i/3) := by
    intro i
    by_cases inside : i<n
    · have wide := size i inside
      obtain ⟨a,b,ap,bp,count⟩ := ladderMinimized (h:=H i) (by omega)
      exact ⟨a,b,ap,bp,fun _ => count⟩
    · have proper : rungProper (0,1) := by unfold rungProper; decide
      exact ⟨(0,1),(0,1),proper,proper,fun h => (inside h).elim⟩
  choose a b ap bp count using minima
  let row := sharpRung a b
  have seams (i : ℕ) : consecutive (row (2*i)) (row (2*i+1)) := by
    dsimp [row]
    rw [sharp_even,sharp_odd]
    exact linkShift_proper _ _
  refine ⟨mirrorMark row,fun i => (row i).1,mirror_good (sharp_proper ap bp) seams,?_⟩
  intro i hi
  rw [mirror_ends]
  apply symmetric_minimal
  dsimp [row]
  rw [sharp_odd,show 2*i+2=2*(i+1) by omega,sharp_even]
  change ladderCount (H i)
    (shiftRung (linkShift (beforeRung a b i) (a i)) (a i))
    (shiftRung (linkShift (beforeRung a b i) (a i)) (b i)) = H i/3
  rw [ladderCount_shift (ap i) (bp i),count i hi]


lemma failure_witness {n g p : ℕ} {h : ℕ → ℕ} {group : ℕ → Fin g}
    (positive : 0 < p) (height : ∀ i < n, 2 ≤ h i) (b : Fin g)
    (full : p ≤ ∑ i ∈ range n, groupMissing p h group b i) :
    ∃ H : ℕ → ℕ, (∀ i < n, h i ≤ H i) ∧ ∃ C : Marked, ∃ z : ℕ → ℤ,
      ¬ stackFits n p h group C z ∧ stackFits n p H group C z := by
  classical
  obtain ⟨C,mid,rows,sharp⟩ := minimizing_stack height
  let length := groupMissing p h group b
  let previousLength : ℕ → ℤ := fun i => ∑ j ∈ range i, (length j:ℤ)
  let z := fun i => (holeEnds C i).first (h i) + ((holeEnds C i).span (h i):ℤ) - previousLength i
  let H := fun i => h i + 3*p
  have bigger : ∀ i < n, h i ≤ H i := by intro i _; dsimp [H]; omega
  have high : ∀ i < n, 2 ≤ H i := fun i hi => le_trans (height i hi) (bigger i hi)
  refine ⟨H,bigger,C,z,?_,?_⟩
  · intro fit
    have arcFit := (offset_iff_arcs positive height).mp (stack_extract fit)
    obtain ⟨_,_,existsRight⟩ := arcFit
    obtain ⟨r,valid⟩ := existsRight b
    obtain ⟨i,hi,covered⟩ := prefix_arcs_full positive n length full r
    have same : group i=b := by
      by_contra different
      have zero : length i = 0 := by simp [length,groupMissing,different]
      simp [zero,arc] at covered
    have away := valid i hi same
    apply (arc_complement _ _ _ _).mpr ?_ away
    have shift : (holeEnds C i).first (h i)-z i+((holeEnds C i).span (h i):ℤ) = previousLength i := by
      dsimp [z]
      omega
    have count : p-(holeEnds C i).span (h i) = length i := by
      simp [length,groupMissing,same,sharp i hi]
    rw [shift,count]
    exact covered
  · have all : sharedArcs n positive H group C z := by
      intro _
      refine ⟨canonical positive 0,?_⟩
      intro i hi _
      rw [arc_mem_iff]
      have lim := Int.emod_lt_of_pos
        (((canonical positive 0).val:ℤ) - ((holeEnds C i).first (H i)-z i))
        (show (0:ℤ)<(p:ℤ) by exact_mod_cast positive)
      have wide := high i hi
      have floor := hole_span_floor (holeEnds C i) (h:=H i) (by omega)
      have big : p ≤ 2*(H i/3)-1 := by dsimp [H]; omega
      omega
    exact stack_glue high ((offset_iff_arcs positive high).mpr ⟨mid,rows,all⟩)

theorem stack_stability (n g p : ℕ) (positive : 0 < p) (h : ℕ → ℕ)
    (height : ∀ i < n, 2 ≤ h i) (group : ℕ → Fin g) :
    (∀ H : ℕ → ℕ, (∀ i < n, h i ≤ H i) → ∀ C : Marked, ∀ z : ℕ → ℤ,
      stackFits n p h group C z ↔ stackFits n p H group C z) ↔
    ∀ b : Fin g, (∑ i ∈ range n, groupMissing p h group b i) < p := by
  constructor
  · intro stable
    intro b
    by_contra! big
    obtain ⟨H,larger,C,z,small,big⟩ := failure_witness positive height b big
    exact small ((stable H larger C z).mpr big)
  · intro enough
    intro H increase C z
    have sizeH : ∀ i < n, 2 ≤ H i := fun i hi => le_trans (height i hi) (increase i hi)
    have enoughH := enough_increases increase enough
    constructor
    · intro fit
      obtain ⟨mid,rows,_⟩ := stack_extract fit
      apply stack_glue sizeH
      apply (offset_iff_arcs positive sizeH).mpr
      exact ⟨mid,rows,arcs_nonempty positive sizeH enoughH⟩
    · intro fit
      obtain ⟨mid,rows,_⟩ := stack_extract fit
      apply stack_glue height
      apply (offset_iff_arcs positive height).mpr
      exact ⟨mid,rows,arcs_nonempty positive height enough⟩

lemma classically_nat_eq {α : Type} (a b : ℕ) (yes no : α) :
    @ite α (a=b) (Classical.propDecidable _) yes no = (if a=b then yes else no) :=
  congrArg (fun decide => @ite α (a=b) decide yes no) (Subsingleton.elim _ _)

lemma classically_nat_lt {α : Type} (a b : ℕ) (yes no : α) :
    @ite α (a<b) (Classical.propDecidable _) yes no = (if a<b then yes else no) :=
  congrArg (fun decide => @ite α (a<b) decide yes no) (Subsingleton.elim _ _)

lemma classically_fin_eq {α : Type} {n : ℕ} (a b : Fin n) (yes no : α) :
    @ite α (a=b) (Classical.propDecidable _) yes no = (if a=b then yes else no) :=
  congrArg (fun decide => @ite α (a=b) decide yes no) (Subsingleton.elim _ _)


end PEqualNP.Outside.L_lib_2414_aux

open PEqualNP.Outside.L_lib_2414_aux

theorem PEqualNP.Outside.L_lib_2414 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n g p : Nat, 0 < n → 0 < p → ∀ h : Nat → Nat, (∀ i < n, 2 ≤ h i) →
  ∀ group : Nat → Fin g,
  let modulus := fun (_ : Nat) => p
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let fits := fun (H : Nat → Nat) (C : Fin 4 → Nat → Fin 3) (z : Nat → Int) =>
    let bottom := fun (i : Nat) => 1 + ∑ j ∈ Finset.range i, (H j+1)
    let ceilY := bottom n
    let X := fun (i : Fin 4) => if i.val < 2 then i.val else i.val+1
    let Y := fun (j : Nat) => if j = 0 then 0 else if j = 2*n+1 then ceilY else
      bottom ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)
    let live := fun (x y : Nat) => ∀ i < n, ¬ (x = 2 ∧ bottom i < y ∧ y < bottom i + H i)
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ 4, ∀ y ≤ ceilY, live x y →
        (x < 4 → live (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < ceilY → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ i : Fin 4, ∀ j ≤ 2*n+1, f (X i) (Y j) = C i j) ∧
      ∃ shift : Fin g → Int, ∀ i < n, ∃ w : Int,
        (w-z i) % (modulus i : Int) = (shift (group i)) % (modulus i : Int) ∧
        (∑ j ∈ Finset.range 2, (step (f (1+j) (bottom i)) (f (2+j) (bottom i)) -
          step (f (1+j) (bottom i+H i)) (f (2+j) (bottom i+H i)))) +
        (∑ j ∈ Finset.range (H i), (step (f 3 (bottom i+j)) (f 3 (bottom i+j+1)) -
          step (f 1 (bottom i+j)) (f 1 (bottom i+j+1)))) = 6*w
  (∀ H : Nat → Nat, (∀ i < n, h i ≤ H i) → ∀ C : Fin 4 → Nat → Fin 3, ∀ z : Nat → Int,
    fits h C z ↔ fits H C z) ↔
    ∀ b : Fin g, (∑ i ∈ Finset.range n, if group i = b then p - (2*(h i/3)-1) else 0) < p) := by
  simp only [classically_nat_eq,classically_nat_lt,classically_fin_eq]
  change ∀ (n g p : ℕ), 0 < n → 0 < p → ∀ h : ℕ → ℕ, (∀ i < n, 2 ≤ h i) →
    ∀ group : ℕ → Fin g,
    (∀ H : ℕ → ℕ, (∀ i < n, h i ≤ H i) → ∀ C : Marked, ∀ z : ℕ → ℤ,
      stackFits n p h group C z ↔ stackFits n p H group C z) ↔
    ∀ b : Fin g, (∑ i ∈ Finset.range n, groupMissing p h group b i) < p
  intro n g p _ positive h height group
  exact stack_stability n g p positive h height group
