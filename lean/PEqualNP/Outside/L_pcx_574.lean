import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_574

open Finset

theorem bot_top {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (hne : F.Nonempty)
    (hc : ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F ∧ X ∪ Y ∈ F) :
    ∃ B ∈ F, ∃ T ∈ F, ∀ X ∈ F, B ⊆ X ∧ X ⊆ T := by
  refine ⟨F.inf' hne id, ?_, F.sup' hne id, ?_, ?_⟩
  · exact Finset.inf'_mem (F : Set (Finset α)) (fun x hx y hy => (hc x hx y hy).1) F hne id
      (fun i hi => hi)
  · exact Finset.sup'_mem (F : Set (Finset α)) (fun x hx y hy => (hc x hx y hy).2) F hne id
      (fun i hi => hi)
  · intro X hX
    exact ⟨Finset.inf'_le id hX, Finset.le_sup' id hX⟩

theorem lat_bound {α : Type*} [DecidableEq α] : ∀ n : ℕ, ∀ F : Finset (Finset α), F.card = n →
    F.Nonempty →
    (∀ X ∈ F, ∀ Y ∈ F, X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F ∧ X ∪ Y ∈ F) →
    ∃ B ∈ F, ∃ T ∈ F, (∀ X ∈ F, B ⊆ X ∧ X ⊆ T) ∧ F.card ^ 2 * 2 ^ B.card ≤ 2 ^ T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hne hc
  obtain ⟨B, hB, T, hT, hBT⟩ := bot_top F hne (fun X hX Y hY => (hc X hX Y hY).2)
  refine ⟨B, hB, T, hT, hBT, ?_⟩
  by_cases hEq : T ⊆ B
  · have hF : F = {B} := by
      ext X
      simp only [Finset.mem_singleton]
      constructor
      · intro hX
        exact Finset.Subset.antisymm ((hBT X hX).2.trans hEq) (hBT X hX).1
      · rintro rfl; exact hB
    rw [hF, Finset.card_singleton, one_pow, one_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card (hBT T hT).1)
  · obtain ⟨x, hxT, hxB⟩ := Finset.not_subset.mp hEq
    set F1 := F.filter (fun X => x ∈ X) with hF1
    set F0 := F.filter (fun X => x ∉ X) with hF0
    have hT1 : T ∈ F1 := Finset.mem_filter.mpr ⟨hT, hxT⟩
    have hB0 : B ∈ F0 := Finset.mem_filter.mpr ⟨hB, hxB⟩
    have hsplit : F1.card + F0.card = F.card := Finset.card_filter_add_card_filter_not _
    have hp1 : 0 < F1.card := Finset.card_pos.mpr ⟨T, hT1⟩
    have hp0 : 0 < F0.card := Finset.card_pos.mpr ⟨B, hB0⟩
    have hc1 : ∀ X ∈ F1, ∀ Y ∈ F1, X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F1 ∧ X ∪ Y ∈ F1 := by
      intro X hX Y hY
      simp only [hF1, Finset.mem_filter] at hX hY ⊢
      obtain ⟨a, b, c⟩ := hc X hX.1 Y hY.1
      exact ⟨a, ⟨b, Finset.mem_inter.mpr ⟨hX.2, hY.2⟩⟩, ⟨c, Finset.mem_union_left _ hX.2⟩⟩
    have hc0 : ∀ X ∈ F0, ∀ Y ∈ F0, X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F0 ∧ X ∪ Y ∈ F0 := by
      intro X hX Y hY
      simp only [hF0, Finset.mem_filter] at hX hY ⊢
      obtain ⟨a, b, c⟩ := hc X hX.1 Y hY.1
      refine ⟨a, ⟨b, fun h => hX.2 (Finset.mem_inter.mp h).1⟩, ⟨c, ?_⟩⟩
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hX.2 h
      · exact hY.2 h
    obtain ⟨B1, hB1, T1, hT1', hBT1, h1⟩ := ih F1.card (by omega) F1 rfl ⟨T, hT1⟩ hc1
    obtain ⟨B0, hB0', T0, hT0', hBT0, h0⟩ := ih F0.card (by omega) F0 rfl ⟨B, hB0⟩ hc0
    have hB1F : B1 ∈ F := (Finset.mem_filter.mp hB1).1
    have hxB1 : x ∈ B1 := (Finset.mem_filter.mp hB1).2
    have hT0F : T0 ∈ F := (Finset.mem_filter.mp hT0').1
    have hxT0 : x ∉ T0 := (Finset.mem_filter.mp hT0').2
    have hT1F : T1 ∈ F := (Finset.mem_filter.mp hT1').1
    have hB0F : B0 ∈ F := (Finset.mem_filter.mp hB0').1
    have e1 : B.card + 2 ≤ B1.card := by
      have hs : B ⊂ B1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨(hBT B1 hB1F).1, fun h => hxB (h ▸ hxB1)⟩
      have := Finset.card_lt_card hs
      have hpar := (hc B hB B1 hB1F).1
      omega
    have e2 : T1.card ≤ T.card := Finset.card_le_card (hBT T1 hT1F).2
    have e3 : T0.card + 2 ≤ T.card := by
      have hs : T0 ⊂ T := Finset.ssubset_iff_subset_ne.mpr
        ⟨(hBT T0 hT0F).2, fun h => hxT0 (h ▸ hxT)⟩
      have := Finset.card_lt_card hs
      have hpar := (hc T0 hT0F T hT).1
      omega
    have e4 : B.card ≤ B0.card := Finset.card_le_card (hBT B0 hB0F).1
    have k1 : F1.card ^ 2 * 2 ^ B.card * 4 ≤ 2 ^ T.card := by
      calc F1.card ^ 2 * 2 ^ B.card * 4 = F1.card ^ 2 * 2 ^ (B.card + 2) := by ring
        _ ≤ F1.card ^ 2 * 2 ^ B1.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) e1)
        _ ≤ 2 ^ T1.card := h1
        _ ≤ 2 ^ T.card := Nat.pow_le_pow_right (by norm_num) e2
    have k0 : F0.card ^ 2 * 2 ^ B.card * 4 ≤ 2 ^ T.card := by
      calc F0.card ^ 2 * 2 ^ B.card * 4 ≤ F0.card ^ 2 * 2 ^ B0.card * 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) e4))
        _ ≤ 2 ^ T0.card * 4 := Nat.mul_le_mul_right _ h0
        _ = 2 ^ (T0.card + 2) := by ring
        _ ≤ 2 ^ T.card := Nat.pow_le_pow_right (by norm_num) e3
    rw [← hsplit]
    have hP : (0 : ℤ) ≤ 2 ^ B.card := by positivity
    zify at k1 k0 ⊢
    nlinarith [mul_nonneg (sq_nonneg ((F1.card : ℤ) - F0.card)) hP]

theorem lower {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} (F : Fin r → Finset (Finset α))
    (hcov : ∀ X : Finset α, ∃ i, X ∈ F i) (hdis : ∀ i j X, X ∈ F i → X ∈ F j → i = j)
    (hlat : ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i, X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i)
    (s : ℝ) (hs : 1 < s) :
    ((2:ℝ) ^ s) ^ (Fintype.card α) ≤
      (r:ℝ) ^ (s - 1) * ((2:ℝ) ^ (s / 2) + (2:ℝ) ^ (-(s / 2))) ^ (Fintype.card α) := by
  have key : ∀ i, ∃ B T : Finset α, (F i).Nonempty →
      B ∈ F i ∧ T ∈ F i ∧ (F i).card ^ 2 * 2 ^ B.card ≤ 2 ^ T.card := by
    intro i
    by_cases h : (F i).Nonempty
    · obtain ⟨B, hB, T, hT, -, hb⟩ := lat_bound _ (F i) rfl h (hlat i)
      exact ⟨B, T, fun _ => ⟨hB, hT, hb⟩⟩
    · exact ⟨∅, ∅, fun h' => absurd h' h⟩
  choose B T hBT using key
  set I := (Finset.univ : Finset (Fin r)).filter (fun i => (F i).Nonempty) with hI
  set n := Fintype.card α with hn
  have hsumN : ∑ i ∈ I, (F i).card = 2 ^ n := by
    rw [Finset.sum_filter_of_ne (fun i _ h => Finset.card_ne_zero.mp h)]
    rw [← Finset.card_biUnion]
    · have : (Finset.univ : Finset (Fin r)).biUnion F = Finset.univ := by
        ext X
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact hcov X
      rw [this, Finset.card_univ, Fintype.card_finset]
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr (fun X h1 h2 => hij (hdis i j X h1 h2))
  have hmem : ∀ i ∈ I, (F i).Nonempty := fun i hi => (Finset.mem_filter.mp hi).2
  set y : ℝ := (2:ℝ) ^ (s / 2) with hy
  set z : ℝ := (2:ℝ) ^ (-(s / 2)) with hz
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hz0 : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hyz : y * z = 1 := by
    rw [hy, hz, ← Real.rpow_add (by norm_num)]
    simp
  let u : Fin r → ℝ := fun i => (2:ℝ) ^ ((((T i).card : ℝ) - (B i).card) / 2)
  have hu0 : ∀ i, 0 ≤ u i := fun i => Real.rpow_nonneg (by norm_num) _
  have hu_card : ∀ i ∈ I, ((F i).card : ℝ) ≤ u i := by
    intro i hi
    obtain ⟨-, -, h⟩ := hBT i (hmem i hi)
    have h' : ((F i).card : ℝ) ^ 2 * 2 ^ (B i).card ≤ 2 ^ (T i).card := by exact_mod_cast h
    have hu2 : (u i) ^ 2 * 2 ^ (B i).card = 2 ^ (T i).card := by
      simp only [u]
      rw [← Real.rpow_natCast ((2:ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2:ℝ) (B i).card, ← Real.rpow_add (by norm_num),
        ← Real.rpow_natCast (2:ℝ) (T i).card]
      congr 1
      push_cast
      ring
    have h2 : ((F i).card : ℝ) ^ 2 ≤ (u i) ^ 2 :=
      le_of_mul_le_mul_right (h'.trans hu2.symm.le) (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) (hu0 i) two_ne_zero).mp h2
  have hS1 : (2:ℝ) ^ n ≤ ∑ i ∈ I, u i := by
    calc (2:ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
      _ = ∑ i ∈ I, ((F i).card : ℝ) := by rw [← hsumN]; push_cast; rfl
      _ ≤ ∑ i ∈ I, u i := Finset.sum_le_sum hu_card
  have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg I hs.le (fun i _ => hu0 i)
  let a : Fin r → ℝ := fun i => y ^ (T i).card
  let b : Fin r → ℝ := fun i => z ^ (B i).card
  have hus : ∀ i, (u i) ^ s = a i * b i := by
    intro i
    simp only [u, a, b, hy, hz]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2:ℝ) ^ (s / 2)),
      ← Real.rpow_natCast ((2:ℝ) ^ (-(s / 2))), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have binom : ∀ w : ℝ, 0 ≤ w → ∀ V : Fin r → Finset α, Set.InjOn V I →
      ∑ i ∈ I, w ^ (V i).card ≤ (w + 1) ^ n := by
    intro w hw V hV
    rw [← Finset.sum_image (f := fun X => w ^ X.card) hV]
    calc ∑ X ∈ I.image V, w ^ X.card ≤ ∑ X ∈ (Finset.univ : Finset (Finset α)), w ^ X.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
      _ = (w + 1) ^ n := by
          rw [← Finset.powerset_univ]
          have := Finset.sum_pow_mul_eq_add_pow w 1 (Finset.univ : Finset α)
          simpa [hn] using this
  have injT : Set.InjOn T I := by
    intro i hi j hj h
    exact hdis i j (T i) (hBT i (hmem i hi)).2.1 (h ▸ (hBT j (hmem j hj)).2.1)
  have injB : Set.InjOn B I := by
    intro i hi j hj h
    exact hdis i j (B i) (hBT i (hmem i hi)).1 (h ▸ (hBT j (hmem j hj)).1)
  have ha2 : ∑ i ∈ I, (a i) ^ 2 ≤ (y ^ 2 + 1) ^ n := by
    have := binom (y ^ 2) (by positivity) T injT
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun i _ => ?_)) this
    simp only [a]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hb2 : ∑ i ∈ I, (b i) ^ 2 ≤ (z ^ 2 + 1) ^ n := by
    have := binom (z ^ 2) (by positivity) B injB
    refine le_of_eq_of_le (Finset.sum_congr rfl (fun i _ => ?_)) this
    simp only [b]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I a b
  have hab0 : 0 ≤ ∑ i ∈ I, a i * b i := Finset.sum_nonneg (fun i _ => by positivity)
  have hab : ∑ i ∈ I, a i * b i ≤ (y + z) ^ n := by
    have e : (y ^ 2 + 1) * (z ^ 2 + 1) = (y + z) ^ 2 := by
      have : y ^ 2 * z ^ 2 = 1 := by rw [← mul_pow, hyz, one_pow]
      nlinarith
    have h2 : (∑ i ∈ I, a i * b i) ^ 2 ≤ ((y + z) ^ n) ^ 2 := by
      calc (∑ i ∈ I, a i * b i) ^ 2 ≤ (∑ i ∈ I, (a i) ^ 2) * ∑ i ∈ I, (b i) ^ 2 := hcs
        _ ≤ (y ^ 2 + 1) ^ n * (z ^ 2 + 1) ^ n :=
          mul_le_mul ha2 hb2 (Finset.sum_nonneg (fun i _ => by positivity)) (by positivity)
        _ = ((y + z) ^ n) ^ 2 := by rw [← mul_pow, e, ← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ hab0 (by positivity) two_ne_zero).mp h2
  have hIr : (I.card : ℝ) ≤ r := by
    have : I.card ≤ r := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  calc ((2:ℝ) ^ s) ^ n = ((2:ℝ) ^ n) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2:ℝ) n,
          ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (∑ i ∈ I, u i) ^ s := Real.rpow_le_rpow (by positivity) hS1 (by linarith)
    _ ≤ (I.card : ℝ) ^ (s - 1) * ∑ i ∈ I, (u i) ^ s := hpm
    _ ≤ (r : ℝ) ^ (s - 1) * (y + z) ^ n := by
        apply mul_le_mul (Real.rpow_le_rpow (by positivity) hIr (by linarith))
        · rw [Finset.sum_congr rfl (fun i _ => hus i)]
          exact hab
        · exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hu0 i) _)
        · positivity

def Good {α ι : Type*} [DecidableEq α] (p : Finset α → Prop) (F : ι → Finset (Finset α)) : Prop :=
  (∀ X, p X ↔ ∃ i, X ∈ F i) ∧ (∀ i j X, X ∈ F i → X ∈ F j → i = j) ∧
    ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i, X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i

def tgt {α : Type*} (c : ℕ) (X : Finset α) : Prop := c = 2 ∨ X.card % 2 = c

def P (m c r : ℕ) : Prop := ∃ F : Fin r → Finset (Finset (Fin m)), Good (tgt c) F

theorem Good_congr {α ι : Type*} [DecidableEq α] {p q : Finset α → Prop}
    {F : ι → Finset (Finset α)} (hpq : ∀ X, p X ↔ q X) (h : Good p F) : Good q F :=
  ⟨fun X => (hpq X).symm.trans (h.1 X), h.2.1, h.2.2⟩

theorem reindex {α ι κ : Type*} [DecidableEq α] {p : Finset α → Prop}
    {F : ι → Finset (Finset α)} (h : Good p F) (e : ι ≃ κ) : Good p (fun k => F (e.symm k)) := by
  obtain ⟨hc, hd, hl⟩ := h
  refine ⟨fun X => ?_, fun i j X h1 h2 => e.symm.injective (hd _ _ X h1 h2), fun i => hl _⟩
  rw [hc X]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, by simpa using hi⟩
  · rintro ⟨k, hk⟩; exact ⟨_, hk⟩

theorem transport {α β ι : Type*} [DecidableEq α] [DecidableEq β] [Fintype β] (e : β ≃ α)
    (p : Finset α → Prop) (F : ι → Finset (Finset α)) (h : Good p F) :
    Good (fun Y => p (Y.map e.toEmbedding))
      (fun i => Finset.univ.filter (fun Y => Y.map e.toEmbedding ∈ F i)) := by
  obtain ⟨hc, hd, hl⟩ := h
  refine ⟨fun Y => ?_, fun i j Y h1 h2 => ?_, fun i X hX Y hY => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc _
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hd i j _ h1 h2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
    obtain ⟨a, b, c⟩ := hl i _ hX _ hY
    refine ⟨by simpa [Finset.card_map] using a, by rwa [Finset.map_inter], by rwa [Finset.map_union]⟩

theorem ds_inter {α β : Type*} [DecidableEq α] [DecidableEq β] (A B : Finset α) (C D : Finset β) :
    (A.disjSum C) ∩ (B.disjSum D) = (A ∩ B).disjSum (C ∩ D) := by
  rw [eq_comm, Finset.disjSum_eq_iff, Finset.toLeft_inter, Finset.toRight_inter]
  simp

theorem ds_union {α β : Type*} [DecidableEq α] [DecidableEq β] (A B : Finset α) (C D : Finset β) :
    (A.disjSum C) ∪ (B.disjSum D) = (A ∪ B).disjSum (C ∪ D) := by
  rw [eq_comm, Finset.disjSum_eq_iff, Finset.toLeft_union, Finset.toRight_union]
  simp

theorem fin1 : ∀ R S : Finset (Fin 1), R.card % 2 = S.card % 2 → R = S := by decide

theorem card_split {α β : Type*} (Z : Finset (α ⊕ β)) : Z.card = Z.toLeft.card + Z.toRight.card :=
  (Finset.card_toLeft_add_card_toRight).symm

theorem slice {α ι : Type*} [Fintype α] [DecidableEq α] (c : ℕ) (hc : c < 2)
    (F : ι → Finset (Finset (α ⊕ Fin 1))) (h : Good (fun X => X.card % 2 = c) F) :
    Good (fun _ => True) (fun q : ι × Bool => Finset.univ.filter
      (fun X : Finset α => X.disjSum (if q.2 then (Finset.univ : Finset (Fin 1)) else ∅) ∈ F q.1)) := by
  obtain ⟨hcov, hd, hl⟩ := h
  have hpar : ∀ i Z, Z ∈ F i → Z.card % 2 = c := fun i Z hZ => (hcov Z).mpr ⟨i, hZ⟩
  have hcard : ∀ (b : Bool) (X : Finset α),
      (X.disjSum (if b then (Finset.univ : Finset (Fin 1)) else ∅)).card =
        X.card + (if b then 1 else 0) := by
    intro b X
    cases b <;> simp [Finset.card_disjSum]
  refine ⟨fun X => ?_, fun q q' X h1 h2 => ?_, fun q X hX Y hY => ?_⟩
  · simp only [true_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hX : X.card % 2 = c
    · obtain ⟨i, hi⟩ := (hcov (X.disjSum (if false then (Finset.univ : Finset (Fin 1)) else ∅))).mp
        (by show _ % 2 = c; rw [hcard]; simpa using hX)
      exact ⟨(i, false), hi⟩
    · obtain ⟨i, hi⟩ := (hcov (X.disjSum (if true then (Finset.univ : Finset (Fin 1)) else ∅))).mp
        (by show _ % 2 = c; rw [hcard]; simp only [ite_true]; omega)
      exact ⟨(i, true), hi⟩
  · obtain ⟨i, b⟩ := q
    obtain ⟨j, b'⟩ := q'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have p1 := hpar _ _ h1
    have p2 := hpar _ _ h2
    rw [hcard] at p1 p2
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at p1 p2 ⊢ <;> omega
    subst hb
    rw [hd i j _ h1 h2]
  · obtain ⟨i, b⟩ := q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
    obtain ⟨a1, a2, a3⟩ := hl i _ hX _ hY
    rw [hcard, hcard] at a1
    rw [ds_inter, Finset.inter_self] at a2
    rw [ds_union, Finset.union_self] at a3
    exact ⟨by omega, a2, a3⟩

theorem extend {α ι : Type*} [Fintype α] [DecidableEq α] (c : ℕ) (hc : c < 2)
    (F : ι → Finset (Finset α)) (h : Good (fun _ => True) F) :
    Good (fun Z : Finset (α ⊕ Fin 1) => Z.card % 2 = c)
      (fun i => Finset.univ.filter (fun Z => Z.card % 2 = c ∧ Z.toLeft ∈ F i)) := by
  obtain ⟨hcov, hd, hl⟩ := h
  refine ⟨fun Z => ?_, fun i j Z h1 h2 => ?_, fun i Z hZ W hW => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hZ
      obtain ⟨i, hi⟩ := (hcov Z.toLeft).mp trivial
      exact ⟨i, hZ, hi⟩
    · rintro ⟨i, hi, -⟩; exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hd i j _ h1.2 h2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ hW ⊢
    obtain ⟨a1, a2, a3⟩ := hl i _ hZ.2 _ hW.2
    obtain ⟨b1, -, -⟩ := hl i _ hZ.2 _ a2
    obtain ⟨c1, -, -⟩ := hl i _ hZ.2 _ a3
    have eZ := card_split Z
    have eW := card_split W
    have hR : Z.toRight = W.toRight := fin1 _ _ (by omega)
    have eI := card_split (Z ∩ W)
    have eU := card_split (Z ∪ W)
    rw [Finset.toLeft_inter, Finset.toRight_inter, ← hR, Finset.inter_self] at eI
    rw [Finset.toLeft_union, Finset.toRight_union, ← hR, Finset.union_self] at eU
    refine ⟨by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · rw [Finset.toLeft_inter]; exact a2
    · rw [Finset.toLeft_union]; exact a3

theorem prod {α β ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : ι → Finset (Finset α)) (G : κ → Finset (Finset β))
    (hF : Good (fun _ => True) F) (hG : Good (fun _ => True) G) :
    Good (fun _ => True) (fun q : ι × κ => Finset.univ.filter
      (fun Z : Finset (α ⊕ β) => Z.toLeft ∈ F q.1 ∧ Z.toRight ∈ G q.2)) := by
  obtain ⟨fc, fd, fl⟩ := hF
  obtain ⟨gc, gd, gl⟩ := hG
  refine ⟨fun Z => ?_, fun q q' Z h1 h2 => ?_, fun q Z hZ W hW => ?_⟩
  · simp only [true_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨i, hi⟩ := (fc Z.toLeft).mp trivial
    obtain ⟨k, hk⟩ := (gc Z.toRight).mp trivial
    exact ⟨(i, k), hi, hk⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Prod.ext (fd _ _ _ h1.1 h2.1) (gd _ _ _ h1.2 h2.2)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ hW ⊢
    obtain ⟨a1, a2, a3⟩ := fl _ _ hZ.1 _ hW.1
    obtain ⟨b1, b2, b3⟩ := gl _ _ hZ.2 _ hW.2
    have eZ := card_split Z
    have eW := card_split W
    rw [Finset.toLeft_inter, Finset.toRight_inter, Finset.toLeft_union, Finset.toRight_union]
    exact ⟨by omega, ⟨a2, b2⟩, ⟨a3, b3⟩⟩

theorem P_prod {a b r q : ℕ} (h1 : P a 2 r) (h2 : P b 2 q) : P (a + b) 2 (r * q) := by
  obtain ⟨F, hF⟩ := h1
  obtain ⟨G, hG⟩ := h2
  have hF' : Good (fun _ => True) F := Good_congr (fun X => by simp [tgt]) hF
  have hG' : Good (fun _ => True) G := Good_congr (fun X => by simp [tgt]) hG
  have H := prod F G hF' hG'
  have H2 := transport (finSumFinEquiv.symm : Fin (a + b) ≃ Fin a ⊕ Fin b) _ _ H
  have H3 := reindex H2 (finProdFinEquiv : Fin r × Fin q ≃ Fin (r * q))
  exact ⟨_, Good_congr (fun X => by simp [tgt]) H3⟩

theorem P_slice {m c r : ℕ} (hc : c < 2) (h : P (m + 1) c r) : P m 2 (r * 2) := by
  obtain ⟨F, hF⟩ := h
  have H := transport (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1)) _ F hF
  have H' : Good (fun X : Finset (Fin m ⊕ Fin 1) => X.card % 2 = c) _ := Good_congr (fun Y => by
    simp only [tgt, Finset.card_map]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · intro h; exact Or.inr h) H
  have S := slice c hc _ H'
  have R := reindex S ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)
  exact ⟨_, Good_congr (fun X => by simp [tgt]) R⟩

theorem P_ext {m c r : ℕ} (hc : c < 2) (h : P m 2 r) : P (m + 1) c r := by
  obtain ⟨F, hF⟩ := h
  have hF' : Good (fun _ => True) F := Good_congr (fun X => by simp [tgt]) hF
  have E := extend c hc F hF'
  have T := transport (finSumFinEquiv.symm : Fin (m + 1) ≃ Fin m ⊕ Fin 1) _ _ E
  refine ⟨_, Good_congr (fun Y => ?_) T⟩
  simp only [tgt, Finset.card_map]
  constructor
  · intro h; exact Or.inr h
  · rintro (h | h)
    · omega
    · exact h

theorem P_223 : P 2 2 3 := by
  refine ⟨![{∅, Finset.univ}, {{0}}, {{1}}], ?_⟩
  unfold Good tgt
  decide

theorem P_122 : P 1 2 2 := by
  refine ⟨![{∅}, {Finset.univ}], ?_⟩
  unfold Good tgt
  decide

theorem P_021 : P 0 2 1 := by
  refine ⟨![{∅}], ?_⟩
  unfold Good tgt
  decide

theorem P_pos {m r : ℕ} (h : P m 2 r) : 0 < r := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨i, -⟩ := (hF.1 ∅).mp (Or.inl rfl)
  exact Fin.pos i

theorem main_P :
    let rate := sInf {z : ℝ | ∃ m r : Nat, 0 < m ∧ P m 2 r ∧ z = (r : ℝ) ^ (1 / (m : ℝ))}
    rate ≤ Real.sqrt 3 ∧
      (∀ s : ℝ, 1 < s →
        (2 : ℝ) ^ s / ((2 : ℝ) ^ (s / 2) + (2 : ℝ) ^ (-(s / 2))) ≤ rate ^ (s - 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ m c : Nat, c < 2 →
        (∀ r : Nat, P (m + 1) c r → rate ^ m ≤ 2 * (r : ℝ)) ∧
          ∃ r : Nat, P (m + 1) c r ∧ (r : ℝ) ≤ K * (rate + ε) ^ m := by
  intro rate
  have hne : {z : ℝ | ∃ m r : Nat, 0 < m ∧ P m 2 r ∧ z = (r : ℝ) ^ (1 / (m : ℝ))}.Nonempty :=
    ⟨_, 2, 3, by norm_num, P_223, rfl⟩
  have hbdd : BddBelow {z : ℝ | ∃ m r : Nat, 0 < m ∧ P m 2 r ∧ z = (r : ℝ) ^ (1 / (m : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro z ⟨m, r, -, -, rfl⟩
    positivity
  have hge1 : ∀ z ∈ {z : ℝ | ∃ m r : Nat, 0 < m ∧ P m 2 r ∧ z = (r : ℝ) ^ (1 / (m : ℝ))},
      1 ≤ z := by
    rintro z ⟨m, r, hm, hP, rfl⟩
    have : (1 : ℝ) ≤ r := by exact_mod_cast P_pos hP
    exact Real.one_le_rpow this (by positivity)
  have hrate1 : 1 ≤ rate := le_csInf hne hge1
  have hle : ∀ m r, 0 < m → P m 2 r → rate ≤ (r : ℝ) ^ (1 / (m : ℝ)) :=
    fun m r hm hP => csInf_le hbdd ⟨m, r, hm, hP, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have := hle 2 3 (by norm_num) P_223
    rw [Real.sqrt_eq_rpow]
    convert this using 2
  · intro s hs
    have hyz : 0 < (2 : ℝ) ^ (s / 2) + (2 : ℝ) ^ (-(s / 2)) := by positivity
    set C := (2 : ℝ) ^ s / ((2 : ℝ) ^ (s / 2) + (2 : ℝ) ^ (-(s / 2))) with hCdef
    have hC : 0 < C := by positivity
    have hs1 : 0 < s - 1 := by linarith
    have key : C ^ (1 / (s - 1)) ≤ rate := by
      apply le_csInf hne
      rintro w ⟨m, r, hm, hP, rfl⟩
      obtain ⟨F, hF⟩ := hP
      have hL := lower F (fun X => (hF.1 X).mp (Or.inl rfl)) hF.2.1 hF.2.2 s hs
      simp only [Fintype.card_fin] at hL
      have hCm : C ^ m ≤ (r : ℝ) ^ (s - 1) := by
        rw [hCdef, div_pow, div_le_iff₀ (by positivity)]
        exact hL
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      calc C ^ (1 / (s - 1)) = (C ^ m) ^ (1 / ((s - 1) * m)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
            congr 1
            field_simp
        _ ≤ ((r : ℝ) ^ (s - 1)) ^ (1 / ((s - 1) * m)) :=
            Real.rpow_le_rpow (by positivity) hCm (by positivity)
        _ = (r : ℝ) ^ (1 / (m : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]
            congr 1
            field_simp
    calc C = (C ^ (1 / (s - 1))) ^ (s - 1) := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hs1.ne', Real.rpow_one]
      _ ≤ rate ^ (s - 1) := Real.rpow_le_rpow (by positivity) key hs1.le
  · intro ε hε
    have hlt : rate < rate + ε := by linarith
    obtain ⟨w, ⟨m0, r0, hm0, hP0, rfl⟩, hw⟩ := exists_lt_of_csInf_lt hne hlt
    have hq1 : 1 ≤ rate + ε := by linarith
    have hr0 : (r0 : ℝ) ≤ (rate + ε) ^ m0 := by
      have hm0R : (0 : ℝ) < m0 := by exact_mod_cast hm0
      have : ((r0 : ℝ) ^ (1 / (m0 : ℝ))) ^ m0 = r0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hm0R.ne',
          Real.rpow_one]
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) hw.le m0
    refine ⟨2 ^ m0, one_le_pow₀ (by norm_num), fun m c hc => ⟨?_, ?_⟩⟩
    · intro r hP
      have h2 := P_slice hc hP
      have hpos := P_pos h2
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [pow_zero]
        linarith
      · have := hle m (r * 2) hm h2
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        calc rate ^ m ≤ ((((r * 2 : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by linarith) this m
          _ = 2 * r := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hmR.ne',
                Real.rpow_one]
              push_cast
              ring
    · have hpow : ∀ k, P (m0 * k) 2 (r0 ^ k) := by
        intro k
        induction k with
        | zero => simpa using P_021
        | succ k ih =>
          rw [Nat.mul_succ, pow_succ]
          exact P_prod ih hP0
      have hpad : ∀ n q' j, P n 2 q' → P (n + j) 2 (q' * 2 ^ j) := by
        intro n q' j h
        induction j with
        | zero => simpa using h
        | succ j ih =>
          rw [← add_assoc, pow_succ, ← mul_assoc]
          exact P_prod ih P_122
      have hm : m0 * (m / m0) + m % m0 = m := Nat.div_add_mod m m0
      have hP := P_ext hc (hpad _ _ (m % m0) (hpow (m / m0)))
      rw [hm] at hP
      refine ⟨_, hP, ?_⟩
      push_cast
      have hj : (2 : ℝ) ^ (m % m0) ≤ 2 ^ m0 :=
        pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ hm0).le
      have hk : (r0 : ℝ) ^ (m / m0) ≤ (rate + ε) ^ m := by
        calc (r0 : ℝ) ^ (m / m0) ≤ ((rate + ε) ^ m0) ^ (m / m0) :=
              pow_le_pow_left₀ (by positivity) hr0 _
          _ = (rate + ε) ^ (m0 * (m / m0)) := by rw [pow_mul]
          _ ≤ (rate + ε) ^ m := pow_le_pow_right₀ hq1 (Nat.mul_div_le m m0)
      calc (r0 : ℝ) ^ (m / m0) * 2 ^ (m % m0) ≤ (rate + ε) ^ m * 2 ^ m0 :=
            mul_le_mul hk hj (by positivity) (by positivity)
        _ = 2 ^ m0 * (rate + ε) ^ m := mul_comm _ _

end PEqualNP.Outside.L_pcx_574

theorem PEqualNP.Outside.L_pcx_574 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let part := fun (m c r : Nat) =>
  ∃ F : Fin r → Finset (Finset (Fin m)),
    (∀ X : Finset (Fin m), (c = 2 ∨ X.card % 2 = c) ↔ ∃ i, X ∈ F i) ∧
    (∀ i j X, X ∈ F i → X ∈ F j → i = j) ∧
    ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i,
      X.card % 2 = Y.card % 2 ∧ X ∩ Y ∈ F i ∧ X ∪ Y ∈ F i
let rate := sInf {z : ℝ | ∃ m r : Nat, 0 < m ∧ part m 2 r ∧ z = (r : ℝ)^(1/(m : ℝ))}
rate ≤ Real.sqrt 3 ∧
  (∀ s : ℝ, 1 < s →
    (2 : ℝ)^s / ((2 : ℝ)^(s/2) + (2 : ℝ)^(-(s/2))) ≤ rate^(s-1)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ m c : Nat, c < 2 →
    (∀ r : Nat, part (m+1) c r → rate^m ≤ 2*(r : ℝ)) ∧
      ∃ r : Nat, part (m+1) c r ∧ (r : ℝ) ≤ K * (rate+ε)^m := by
  intro part rate
  have hP : ∀ m c r, part m c r ↔ PEqualNP.Outside.L_pcx_574.P m c r := by
    intro m c r
    simp only [part, PEqualNP.Outside.L_pcx_574.P, PEqualNP.Outside.L_pcx_574.Good,
      PEqualNP.Outside.L_pcx_574.tgt]
    constructor
    · rintro ⟨F, h⟩
      exact ⟨F, by convert h⟩
    · rintro ⟨F, h⟩
      exact ⟨F, by convert h⟩
  have hS : rate = sInf {z : ℝ | ∃ m r : Nat, 0 < m ∧ PEqualNP.Outside.L_pcx_574.P m 2 r ∧
      z = (r : ℝ) ^ (1 / (m : ℝ))} := by
    simp only [rate, hP]
  have key := PEqualNP.Outside.L_pcx_574.main_P
  simp only [hP]
  rw [hS]
  exact key
