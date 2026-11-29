import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1836_aux

noncomputable section

open scoped Classical

def cell {k m : Nat} (A : Fin k → Fin m → Fin 3) (b : Fin m → Fin 3)
    (S : Finset (Fin k)) (x : Fin k → Fin 3) (z : Fin 3) : ℚ :=
  ∑ j : Fin m, ∑ sign : Bool,
    if (if sign then b j else -b j) = z ∧
      (∀ i ∈ S, (if sign then A i j else -A i j) = x i) then (1 : ℚ) else 0

lemma fin3_neg_neg (x : Fin 3) : -(-x) = x := by
  revert x; decide

lemma fin3_neg_one : -(1 : Fin 3) = 2 := by decide

lemma fin3_neg_two : -(2 : Fin 3) = 1 := by decide

lemma fin3_neg_zero : -(0 : Fin 3) = 0 := by decide

lemma fin3_sign_props (x : Fin 3) (hx : x = 1 ∨ x = 2) :
    (-x = 1 ∨ -x = 2) ∧ (-x = 2 ↔ x ≠ 2) := by
  revert x hx; decide

lemma zero_marginals_support_ge (k : Nat) :
    ∀ (r : Nat) (g : (Fin k → Fin 3) → ℚ),
      (∀ S : Finset (Fin k), S.card < r → ∀ x : Fin k → Fin 3,
        ∑ u : Fin k → Fin 3, (if ∀ i ∈ S, u i = x i then g u else 0) = 0) →
      (∃ u, g u ≠ 0) →
      2 ^ r ≤ (Finset.univ.filter (fun u : Fin k → Fin 3 => g u ≠ 0)).card := by
  intro r
  induction r with
  | zero =>
    intro g _ ⟨u, hu⟩
    have hpos : 0 < (Finset.univ.filter (fun v : Fin k → Fin 3 => g v ≠ 0)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    simpa using hpos
  | succ r ih =>
    intro g hmarg ⟨u₁, hu₁⟩
    have hsum0 : ∑ u : Fin k → Fin 3, g u = 0 := by
      have h0 := hmarg ∅ (by simp) u₁
      simpa using h0
    have hex2 : ∃ u₂ : Fin k → Fin 3, u₂ ≠ u₁ ∧ g u₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsingle : ∑ u : Fin k → Fin 3, g u = g u₁ := by
        rw [Finset.sum_eq_single u₁]
        · intro u _ hne; exact hall u hne
        · intro h; exact absurd (Finset.mem_univ u₁) h
      rw [hsingle] at hsum0
      exact hu₁ hsum0
    rcases hex2 with ⟨u₂, hu12, hu₂⟩
    have hdiff : ∃ i₀ : Fin k, u₁ i₀ ≠ u₂ i₀ := by
      by_contra hall
      push Not at hall
      exact hu12 (funext fun i => (hall i).symm)
    rcases hdiff with ⟨i₀, hi₀⟩
    let slice : Fin 3 → (Fin k → Fin 3) → ℚ := fun c u => if u i₀ = c then g u else 0
    have hslice_marg : ∀ (c : Fin 3) (S : Finset (Fin k)), S.card < r → ∀ x : Fin k → Fin 3,
        ∑ u : Fin k → Fin 3, (if ∀ i ∈ S, u i = x i then slice c u else 0) = 0 := by
      intro c S hSr x
      by_cases hiS : i₀ ∈ S
      · by_cases hxc : x i₀ = c
        · have heq : ∀ u : Fin k → Fin 3,
              (if ∀ i ∈ S, u i = x i then slice c u else 0) =
              (if ∀ i ∈ S, u i = x i then g u else 0) := by
            intro u
            by_cases hS : ∀ i ∈ S, u i = x i
            · have hui : u i₀ = c := (hS i₀ hiS).trans hxc
              simp [slice, hS, hui]
            · simp [hS]
          simp_rw [heq]
          exact hmarg S (by omega) x
        · apply Finset.sum_eq_zero
          intro u _
          by_cases hS : ∀ i ∈ S, u i = x i
          · have hui : u i₀ ≠ c := fun h => hxc ((hS i₀ hiS).symm.trans h)
            simp [slice, hS, hui]
          · simp [hS]
      · let S' := insert i₀ S
        let x' := Function.update x i₀ c
        have hS'card : S'.card < r + 1 := by
          rw [Finset.card_insert_of_notMem hiS]; omega
        have heq : ∀ u : Fin k → Fin 3,
            (if ∀ i ∈ S, u i = x i then slice c u else 0) =
            (if ∀ i ∈ S', u i = x' i then g u else 0) := by
          intro u
          have hiff : ((∀ i ∈ S, u i = x i) ∧ u i₀ = c) ↔ (∀ i ∈ S', u i = x' i) := by
            constructor
            · rintro ⟨hS, hui⟩ i hi
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · simp [x', hui]
              · have hne : i ≠ i₀ := fun h => hiS (h ▸ hi')
                simp [x', hne, hS i hi']
            · intro hS'
              refine ⟨fun i hi => ?_, ?_⟩
              · have hne : i ≠ i₀ := fun h => hiS (h ▸ hi)
                have := hS' i (Finset.mem_insert_of_mem hi)
                simpa [x', hne] using this
              · have := hS' i₀ (Finset.mem_insert_self i₀ S)
                simpa [x'] using this
          by_cases h1 : ∀ i ∈ S, u i = x i
          · by_cases h2 : u i₀ = c
            · have h3 : ∀ i ∈ S', u i = x' i := hiff.mp ⟨h1, h2⟩
              rw [if_pos h1, if_pos h3]
              simp [slice, h2]
            · have h3 : ¬ ∀ i ∈ S', u i = x' i := fun h => h2 (hiff.mpr h).2
              rw [if_pos h1, if_neg h3]
              simp [slice, h2]
          · have h3 : ¬ ∀ i ∈ S', u i = x' i := fun h => h1 (hiff.mpr h).1
            rw [if_neg h1, if_neg h3]
        simp_rw [heq]
        exact hmarg S' hS'card x'
    have h1 := ih (slice (u₁ i₀)) (hslice_marg (u₁ i₀)) ⟨u₁, by simp [slice, hu₁]⟩
    have h2 := ih (slice (u₂ i₀)) (hslice_marg (u₂ i₀)) ⟨u₂, by simp [slice, hu₂]⟩
    let F1 := Finset.univ.filter (fun u : Fin k → Fin 3 => slice (u₁ i₀) u ≠ 0)
    let F2 := Finset.univ.filter (fun u : Fin k → Fin 3 => slice (u₂ i₀) u ≠ 0)
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro u huF1 huF2
      have ha : slice (u₁ i₀) u ≠ 0 := (Finset.mem_filter.mp huF1).2
      have hb : slice (u₂ i₀) u ≠ 0 := (Finset.mem_filter.mp huF2).2
      have h1' : u i₀ = u₁ i₀ := by by_contra h; simp [slice, h] at ha
      have h2' : u i₀ = u₂ i₀ := by by_contra h; simp [slice, h] at hb
      exact hi₀ (h1'.symm.trans h2')
    have hsub : F1 ∪ F2 ⊆ Finset.univ.filter (fun u : Fin k → Fin 3 => g u ≠ 0) := by
      intro u hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, ?_⟩
      rcases Finset.mem_union.mp hu with h | h
      · have ha : slice (u₁ i₀) u ≠ 0 := (Finset.mem_filter.mp h).2
        intro hg0; simp [slice, hg0] at ha
      · have hb : slice (u₂ i₀) u ≠ 0 := (Finset.mem_filter.mp h).2
        intro hg0; simp [slice, hg0] at hb
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [F1, F2] at hcard
    rw [pow_succ]
    omega

lemma linear_of_lt {k m r : Nat} (hm : m < 2 ^ (r - 1)) (hr : 0 < r)
    (A : Fin k → Fin m → Fin 3) (v : Fin k → Fin 3) (z : Fin 3) :
    ∃ (a : ℚ) (w : Finset (Fin k) → (Fin k → Fin 3) → Fin 3 → ℚ), ∀ b : Fin m → Fin 3,
      cell A b Finset.univ v z = a +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
          ∑ x : Fin k → Fin 3, ∑ t : Fin 3, w S x t * cell A b S x t := by
  let col : Fin m × Bool → (Fin k → Fin 3) := fun p i =>
    if p.2 then A i p.1 else -A i p.1
  let P : Finset (Fin k → Fin 3) := Finset.univ.image col
  have hPcard : P.card < 2 ^ r := by
    have hle : P.card ≤ 2 * m := by
      calc P.card ≤ (Finset.univ : Finset (Fin m × Bool)).card := Finset.card_image_le
        _ = m * 2 := by simp
        _ = 2 * m := by ring
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    omega
  let Idx := {p : Finset (Fin k) × (Fin k → Fin 3) // p.1.card < r}
  let M : Matrix Idx (↥P) ℚ := fun idx u =>
    if ∀ i ∈ idx.val.1, u.val i = idx.val.2 i then 1 else 0
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    let G : (Fin k → Fin 3) → ℚ := fun u => if hu : u ∈ P then g ⟨u, hu⟩ else 0
    have hmarg : ∀ S : Finset (Fin k), S.card < r → ∀ x : Fin k → Fin 3,
        ∑ u : Fin k → Fin 3, (if ∀ i ∈ S, u i = x i then G u else 0) = 0 := by
      intro S hSr x
      have h0 : M.mulVec g ⟨(S, x), hSr⟩ = 0 := congrFun hg ⟨(S, x), hSr⟩
      calc ∑ u : Fin k → Fin 3, (if ∀ i ∈ S, u i = x i then G u else 0)
          = ∑ u ∈ P, (if ∀ i ∈ S, u i = x i then G u else 0) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ P)
            intro u _ huP
            simp [G, huP]
        _ = ∑ u : ↥P, (if ∀ i ∈ S, u.val i = x i then G u.val else 0) :=
            (Finset.sum_coe_sort P (fun u => if ∀ i ∈ S, u i = x i then G u else 0)).symm
        _ = M.mulVec g ⟨(S, x), hSr⟩ := by
            simp only [Matrix.mulVec, dotProduct, M]
            apply Finset.sum_congr rfl
            intro u _
            simp only [G, dif_pos u.property]
            by_cases h : ∀ i ∈ S, u.val i = x i <;> simp [h]
        _ = 0 := h0
    have hG0 : ∀ u, G u = 0 := by
      by_contra hne
      push Not at hne
      have hge := zero_marginals_support_ge k r G hmarg hne
      have hsub : Finset.univ.filter (fun u : Fin k → Fin 3 => G u ≠ 0) ⊆ P := by
        intro u hu
        have hnz := (Finset.mem_filter.mp hu).2
        by_contra huP; simp [G, huP] at hnz
      have hle := Finset.card_le_card hsub
      omega
    funext u
    have := hG0 u.val
    simpa [G, u.property] using this
  have hrank : M.rank = Module.finrank ℚ (↥P → ℚ) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero] at hnull
    exact hnull
  have htr_range : LinearMap.range M.transpose.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have htr : M.transpose.rank = M.rank := Matrix.rank_transpose M
    exact htr.trans hrank
  let y : ↥P → ℚ := fun u => if u.val = v then 1 else 0
  have hy : y ∈ LinearMap.range M.transpose.mulVecLin := htr_range ▸ Submodule.mem_top
  rcases hy with ⟨w₀, hw₀⟩
  let w : Finset (Fin k) → (Fin k → Fin 3) → Fin 3 → ℚ := fun S x t =>
    if hS : S.card < r then if t = z then w₀ ⟨(S, x), hS⟩ else 0 else 0
  refine ⟨0, w, fun b => ?_⟩
  rw [zero_add]
  have hpoint : ∀ u : ↥P,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
        ∑ x : Fin k → Fin 3,
          (if hS : S.card < r then w₀ ⟨(S, x), hS⟩ else 0) *
            (if ∀ i ∈ S, u.val i = x i then (1 : ℚ) else 0) =
      if u.val = v then 1 else 0 := by
    intro u
    have hu := congrFun hw₀ u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, y] at hu
    rw [← hu]
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
        ∑ x : Fin k → Fin 3,
          (if hS : S.card < r then w₀ ⟨(S, x), hS⟩ else 0) *
            (if ∀ i ∈ S, u.val i = x i then (1 : ℚ) else 0) =
        ∑ p ∈ (Finset.univ.filter (fun S : Finset (Fin k) => S.card < r)) ×ˢ (Finset.univ : Finset (Fin k → Fin 3)),
          (if hS : p.1.card < r then w₀ ⟨p, hS⟩ else 0) *
            (if ∀ i ∈ p.1, u.val i = p.2 i then (1 : ℚ) else 0) := by
      rw [Finset.sum_product]
    rw [hbij]
    apply Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩ : Idx))
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro idx _
      exact ⟨idx.val, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.property⟩, Finset.mem_univ _⟩, rfl⟩
    · intro p hp
      have hSr : p.1.card < r := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      rw [dif_pos hSr, mul_comm]
      rfl
  have hrhs : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
      ∑ x : Fin k → Fin 3, ∑ t : Fin 3, w S x t * cell A b S x t =
      ∑ j : Fin m, ∑ sign : Bool,
        (if (if sign then b j else -b j) = z then (1 : ℚ) else 0) *
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
          ∑ x : Fin k → Fin 3,
            (if hS : S.card < r then w₀ ⟨(S, x), hS⟩ else 0) *
              (if ∀ i ∈ S, col (j, sign) i = x i then (1 : ℚ) else 0)) := by
    have hinner : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
        ∀ x : Fin k → Fin 3,
          ∑ t : Fin 3, w S x t * cell A b S x t =
          (if hS : S.card < r then w₀ ⟨(S, x), hS⟩ else 0) * cell A b S x z := by
      intro S hS x
      have hSr : S.card < r := (Finset.mem_filter.mp hS).2
      rw [Finset.sum_eq_single z]
      · simp [w, hSr]
      · intro t _ htz; simp [w, hSr, htz]
      · intro h; exact absurd (Finset.mem_univ z) h
    have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
        ∑ x : Fin k → Fin 3, ∑ t : Fin 3, w S x t * cell A b S x t =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card < r),
          ∑ x : Fin k → Fin 3,
            (if hS : S.card < r then w₀ ⟨(S, x), hS⟩ else 0) * cell A b S x z := by
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro x _
      exact hinner S hS x
    rw [h1]
    simp_rw [cell, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sign _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro x _
    by_cases h1' : (if sign then b j else -b j) = z <;>
    by_cases h2' : ∀ i ∈ S, col (j, sign) i = x i <;>
    simp [col, h1', h2']
  rw [hrhs]
  unfold cell
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro sign _
  have hmem : col (j, sign) ∈ P := Finset.mem_image_of_mem col (Finset.mem_univ (j, sign))
  rw [hpoint ⟨col (j, sign), hmem⟩]
  have hiff : (∀ i : Fin k, (if sign then A i j else -A i j) = v i) ↔
      col (j, sign) = v := by
    constructor
    · intro h; funext i; exact h i
    · intro h i; exact congrFun h i
  by_cases h1' : (if sign then b j else -b j) = z <;>
  by_cases h2' : col (j, sign) = v <;>
  simp [h1', h2', hiff]

lemma nat_bits_sum_lt (d : Nat) (f : Fin d → Bool) :
    (∑ t : Fin d, if f t then 2 ^ t.val else 0) < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih (fun t => f t.castSucc)
    have h2 : (if f (Fin.last d) then 2 ^ (Fin.last d).val else 0) ≤ 2 ^ d := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc] at *
    omega

lemma nat_bits_sum_testBit (d : Nat) (f : Fin d → Bool) (i : Fin d) :
    (∑ t : Fin d, if f t then 2 ^ t.val else 0).testBit i.val = f i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set S := ∑ t : Fin d, if f t.castSucc then 2 ^ t.val else 0
    have hSlt : S < 2 ^ d := nat_bits_sum_lt d (fun t => f t.castSucc)
    by_cases hlast : i = Fin.last d
    · subst hlast
      simp only [Fin.val_last]
      by_cases hf : f (Fin.last d) = true
      · rw [if_pos hf]
        have h1 : (S + 2 ^ d) / 2 ^ d = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, hf]
        rfl
      · have hff : f (Fin.last d) = false := Bool.eq_false_iff.mpr hf
        rw [if_neg hf, add_zero, hff]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hSlt]
        rfl
    · have hilt : i.val < d := by have := i.isLt; have : i.val ≠ d := fun h => hlast (Fin.ext h); omega
      let i' : Fin d := ⟨i.val, hilt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq, ← ih (fun t => f t.castSucc) i']
      by_cases hf : f (Fin.last d) = true
      · rw [if_pos hf]
        simp only [Fin.val_castSucc]
        have hdiv : 2 ^ d = 2 ^ i'.val * 2 ^ (d - i'.val) := by
          rw [← pow_add]; congr 1; omega
        have h2 : 2 ∣ 2 ^ (d - i'.val) := dvd_pow_self 2 (by omega)
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hq : (S + 2 ^ d) / 2 ^ i'.val = S / 2 ^ i'.val + 2 ^ (d - i'.val) := by
          rw [hdiv, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity))]
        rw [hq]
        rcases h2 with ⟨q, hq2⟩
        rw [hq2, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
            Nat.add_mul_mod_self_left]
      · rw [if_neg hf, add_zero]; rfl

lemma nat_eq_of_testBit_eq (d a b : Nat) (ha : a < 2 ^ d) (hb : b < 2 ^ d)
    (h : ∀ t : Fin d, a.testBit t.val = b.testBit t.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · exact h ⟨i, hi⟩
  · have ha2 : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have hb2 : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha2, Nat.testBit_lt_two_pow hb2]

lemma exists_counterexample {k m r : Nat} (hr : 0 < r) (hrk : r ≤ k) (hm : 2 ^ (r - 1) ≤ m) :
    ∃ (A : Fin k → Fin m → Fin 3) (b c d e : Fin m → Fin 3),
      (∀ (S : Finset (Fin k)) (x : Fin k → Fin 3) (z : Fin 3), S.card < r →
        cell A b S x z + cell A c S x z = cell A d S x z + cell A e S x z) ∧
      ∃ (v : Fin k → Fin 3) (z : Fin 3),
        cell A b Finset.univ v z + cell A c Finset.univ v z ≠
        cell A d Finset.univ v z + cell A e Finset.univ v z := by
  set M := 2 ^ (r - 1)
  let A : Fin k → Fin m → Fin 3 := fun i j =>
    if j.val < M then
      if i.val = 0 then 1
      else if i.val < r then if j.val.testBit (i.val - 1) then 2 else 1
      else 0
    else 0
  let par : (Fin k → Fin 3) → Bool := fun u =>
    decide ((Finset.univ.filter (fun i : Fin k => i.val < r ∧ u i = 2)).card % 2 = 1)
  let Q : Finset (Fin k → Fin 3) := Finset.univ.filter (fun u =>
    (∀ i : Fin k, i.val < r → u i = 1 ∨ u i = 2) ∧ (∀ i : Fin k, r ≤ i.val → u i = 0))
  let col : Fin m → Bool → (Fin k → Fin 3) := fun j sign i =>
    if sign then A i j else -A i j
  let pj : Fin m → Bool := fun j => par (fun i => A i j)
  let b : Fin m → Fin 3 := fun j =>
    if j.val < M then
      if r % 2 = 0 then (if pj j then 1 else 0) else (if pj j then 2 else 1)
    else 0
  let c : Fin m → Fin 3 := fun j =>
    if j.val < M then
      if r % 2 = 0 then (if pj j then 2 else 0) else (if pj j then 2 else 1)
    else 0
  let d : Fin m → Fin 3 := fun j =>
    if j.val < M then
      if r % 2 = 0 then (if pj j then 0 else 1) else (if pj j then 1 else 2)
    else 0
  let e : Fin m → Fin 3 := fun j =>
    if j.val < M then
      if r % 2 = 0 then (if pj j then 0 else 2) else (if pj j then 1 else 2)
    else 0
  let δ : Bool → Fin 3 → ℚ := fun p z =>
    if r % 2 = 0 then (if p then -1 else 1) * (if z = 0 then 2 else -1)
    else (if p then -1 else 1) * (if z = 0 then 0 else if z = 1 then 2 else -2)
  have hpar_neg : ∀ u ∈ Q, par (fun i => -u i) = if r % 2 = 0 then par u else !par u := by
    intro u hu
    have huQ := (Finset.mem_filter.mp hu).2
    let S1 := Finset.univ.filter (fun i : Fin k => i.val < r ∧ u i = 2)
    let S2 := Finset.univ.filter (fun i : Fin k => i.val < r ∧ -u i = 2)
    let R := Finset.univ.filter (fun i : Fin k => i.val < r)
    have hRcard : R.card = r := by
      have : R.card = (Finset.univ : Finset (Fin r)).card := by
        apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      rw [this, Finset.card_fin]
    have hunion : S1 ∪ S2 = R := by
      ext i
      simp only [S1, S2, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have h12 := huQ.1 i hi
        have hp := (fin3_sign_props (u i) h12).2
        by_cases h2 : u i = 2
        · left; exact ⟨hi, h2⟩
        · right; exact ⟨hi, hp.mpr h2⟩
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hi, hu2⟩
      have hneg := (Finset.mem_filter.mp h2).2.2
      rw [hu2, fin3_neg_two] at hneg
      exact absurd hneg (by decide)
    have hsum : S1.card + S2.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hRcard]
    dsimp only [par]
    change decide (S2.card % 2 = 1) = if r % 2 = 0 then decide (S1.card % 2 = 1) else !decide (S1.card % 2 = 1)
    by_cases hre : r % 2 = 0 <;> by_cases h1 : S1.card % 2 = 1 <;> simp [hre, h1] <;> omega
  have hcol_mem_Q : ∀ j : Fin m, j.val < M → ∀ sign : Bool, col j sign ∈ Q := by
    intro j hj sign
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i hir
      have hA12 : A i j = 1 ∨ A i j = 2 := by
        dsimp only [A]; rw [if_pos hj]
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]; left; rfl
        · rw [if_neg hi0, if_pos hir]
          by_cases hb : j.val.testBit (i.val - 1) = true <;> simp [hb]
      dsimp only [col]
      cases sign
      · exact (fin3_sign_props _ hA12).1
      · exact hA12
    · intro i hir
      have hA0 : A i j = 0 := by
        dsimp only [A]; rw [if_pos hj, if_neg (by omega), if_neg (by omega)]
      dsimp only [col]
      cases sign <;> simp [hA0, fin3_neg_zero]
  have hweight : ∀ j : Fin m, j.val < M → ∀ (sign : Bool) (z : Fin 3),
      (if (if sign then b j else -b j) = z then (1 : ℚ) else 0) +
      (if (if sign then c j else -c j) = z then (1 : ℚ) else 0) -
      (if (if sign then d j else -d j) = z then (1 : ℚ) else 0) -
      (if (if sign then e j else -e j) = z then (1 : ℚ) else 0) =
      δ (par (col j sign)) z := by
    intro j hj sign z
    have hpar_col : par (col j sign) = if sign then pj j else if r % 2 = 0 then pj j else !pj j := by
      cases sign
      · exact hpar_neg (fun i => A i j) (hcol_mem_Q j hj true)
      · rfl
    rw [hpar_col]
    by_cases hre : r % 2 = 0
    · simp only [b, c, d, e, δ, hj, hre, ↓reduceIte]
      cases sign <;> cases pj j <;> fin_cases z <;> simp [fin3_neg_zero, fin3_neg_one, fin3_neg_two] <;> norm_num
    · simp only [b, c, d, e, δ, hj, hre, ↓reduceIte]
      cases sign <;> cases pj j <;> fin_cases z <;> simp [fin3_neg_zero, fin3_neg_one, fin3_neg_two] <;> norm_num
  have hdiff_eq : ∀ (S : Finset (Fin k)) (x : Fin k → Fin 3) (z : Fin 3),
      cell A b S x z + cell A c S x z - (cell A d S x z + cell A e S x z) =
      ∑ u ∈ Q.filter (fun u => ∀ i ∈ S, u i = x i), δ (par u) z := by
    intro S x z
    unfold cell
    have hcomb : ∀ j : Fin m, ∀ sign : Bool,
        (if (if sign then b j else -b j) = z ∧ ∀ i ∈ S, col j sign i = x i then (1 : ℚ) else 0) +
        (if (if sign then c j else -c j) = z ∧ ∀ i ∈ S, col j sign i = x i then (1 : ℚ) else 0) -
        ((if (if sign then d j else -d j) = z ∧ ∀ i ∈ S, col j sign i = x i then (1 : ℚ) else 0) +
         (if (if sign then e j else -e j) = z ∧ ∀ i ∈ S, col j sign i = x i then (1 : ℚ) else 0)) =
        if j.val < M ∧ ∀ i ∈ S, col j sign i = x i then δ (par (col j sign)) z else 0 := by
      intro j sign
      by_cases hj : j.val < M
      · by_cases hS : ∀ i ∈ S, col j sign i = x i
        · have hw := hweight j hj sign z
          have hiff : ∀ P : Prop, (P ∧ ∀ i ∈ S, col j sign i = x i) ↔ P := fun P => and_iff_left hS
          simp only [hiff, hj, ↓reduceIte]
          linarith
        · have hiff : ∀ P : Prop, (P ∧ ∀ i ∈ S, col j sign i = x i) ↔ False :=
            fun P => ⟨fun h => hS h.2, False.elim⟩
          simp only [hiff, ↓reduceIte]
          ring
      · simp only [b, c, d, e, hj, ↓reduceIte, false_and]
        ring
    have hsum1 : (∑ j : Fin m, ∑ sign : Bool,
          if (if sign then b j else -b j) = z ∧ ∀ i ∈ S, (if sign then A i j else -A i j) = x i then (1 : ℚ) else 0) +
        (∑ j : Fin m, ∑ sign : Bool,
          if (if sign then c j else -c j) = z ∧ ∀ i ∈ S, (if sign then A i j else -A i j) = x i then (1 : ℚ) else 0) -
        ((∑ j : Fin m, ∑ sign : Bool,
          if (if sign then d j else -d j) = z ∧ ∀ i ∈ S, (if sign then A i j else -A i j) = x i then (1 : ℚ) else 0) +
         (∑ j : Fin m, ∑ sign : Bool,
          if (if sign then e j else -e j) = z ∧ ∀ i ∈ S, (if sign then A i j else -A i j) = x i then (1 : ℚ) else 0)) =
        ∑ p : Fin m × Bool, if p.1.val < M ∧ ∀ i ∈ S, col p.1 p.2 i = x i then δ (par (col p.1 p.2)) z else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro sign _
      exact hcomb j sign
    rw [hsum1, ← Finset.sum_filter]
    apply Finset.sum_bij (fun p _ => col p.1 p.2)
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hj, hS⟩
      exact Finset.mem_filter.mpr ⟨hcol_mem_Q p.1 hj p.2, hS⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hj₁ : p₁.1.val < M := (Finset.mem_filter.mp hp₁).2.1
      have hj₂ : p₂.1.val < M := (Finset.mem_filter.mp hp₂).2.1
      have h0 := congrFun heq ⟨0, by omega⟩
      dsimp only [col, A] at h0
      rw [if_pos hj₁, if_pos hj₂, if_pos rfl, if_pos rfl] at h0
      have hs : p₁.2 = p₂.2 := by
        cases h1 : p₁.2 <;> cases h2 : p₂.2 <;> simp [h1, h2] at h0 ⊢
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      have hj : p₁.1 = p₂.1 := by
        apply Fin.ext
        apply nat_eq_of_testBit_eq (r - 1) p₁.1.val p₂.1.val hj₁ hj₂
        intro t
        have htlt := t.isLt
        have ht := congrFun heq ⟨t.val + 1, by omega⟩
        have htr : t.val + 1 < r := by omega
        simp only [col, A, hj₁, hj₂, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          htr, Nat.add_sub_cancel, hs] at ht
        cases h2 : p₂.2 <;>
        by_cases b1 : p₁.1.val.testBit t.val = true <;>
        by_cases b2 : p₂.1.val.testBit t.val = true <;>
        simp [h2, b1, b2, fin3_neg_one, fin3_neg_two] at ht ⊢
      exact Prod.ext hj hs
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huQ, huS⟩
      have huQ' := (Finset.mem_filter.mp huQ).2
      let sign : Bool := decide (u ⟨0, by omega⟩ = 1)
      let u' : Fin k → Fin 3 := fun i => if sign then u i else -u i
      have hu'0 : u' ⟨0, by omega⟩ = 1 := by
        have h0 := huQ'.1 ⟨0, by omega⟩ (by simp [hr])
        dsimp only [u', sign]
        rcases h0 with h | h <;> simp [h, fin3_neg_two]
      let bits : Fin (r - 1) → Bool := fun t => decide (u' ⟨t.val + 1, by omega⟩ = 2)
      let jval : Nat := ∑ t : Fin (r - 1), if bits t then 2 ^ t.val else 0
      have hjlt : jval < M := nat_bits_sum_lt (r - 1) bits
      let j : Fin m := ⟨jval, lt_of_lt_of_le hjlt hm⟩
      have hcol_eq : col j sign = u := by
        funext i
        have hA_eq : A i j = u' i := by
          dsimp only [A]
          rw [if_pos hjlt]
          by_cases hi0 : i.val = 0
          · rw [if_pos hi0]
            have : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [this, hu'0]
          · rw [if_neg hi0]
            by_cases hir : i.val < r
            · rw [if_pos hir]
              let t : Fin (r - 1) := ⟨i.val - 1, by omega⟩
              have htb : jval.testBit t.val = bits t := nat_bits_sum_testBit (r - 1) bits t
              have hval_eq : (⟨t.val + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp [t]; omega)
              dsimp only [j]
              rw [show i.val - 1 = t.val from rfl, htb]
              simp only [bits, hval_eq]
              have hu'12 : u' i = 1 ∨ u' i = 2 := by
                have h := huQ'.1 i hir
                dsimp only [u']; cases sign
                · exact (fin3_sign_props _ h).1
                · exact h
              rcases hu'12 with h1 | h2
              · simp [h1]
              · simp [h2]
            · rw [if_neg hir]
              have hu0 := huQ'.2 i (by omega)
              dsimp only [u']; cases sign <;> simp [hu0, fin3_neg_zero]
        dsimp only [col]
        rw [hA_eq]
        dsimp only [u']
        cases sign
        · simp [fin3_neg_neg]
        · rfl
      refine ⟨(j, sign), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, ?_⟩, hcol_eq⟩
      simpa [hcol_eq] using huS
    · intro _ _; rfl
  refine ⟨A, b, c, d, e, ?_, ?_⟩
  · intro S x z hSr
    have hdiff := hdiff_eq S x z
    suffices h0 : ∑ u ∈ Q.filter (fun u => ∀ i ∈ S, u i = x i), δ (par u) z = 0 by linarith
    let R := Finset.univ.filter (fun i : Fin k => i.val < r)
    have hRcard : R.card = r := by
      have : R.card = (Finset.univ : Finset (Fin r)).card := by
        apply Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      rw [this, Finset.card_fin]
    have hex : ∃ i₀ ∈ R, i₀ ∉ S := by
      by_contra hall
      push Not at hall
      have hsub : R ⊆ S := fun i hi => hall i hi
      have := Finset.card_le_card hsub
      omega
    rcases hex with ⟨i₀, hi₀R, hi₀S⟩
    have hi₀r : i₀.val < r := (Finset.mem_filter.mp hi₀R).2
    let flip : (Fin k → Fin 3) → (Fin k → Fin 3) := fun u => Function.update u i₀ (-u i₀)
    have hflip_invol : ∀ u, flip (flip u) = u := by
      intro u; funext i
      by_cases hi : i = i₀
      · subst hi; simp [flip, fin3_neg_neg]
      · simp [flip, hi]
    let T := Q.filter (fun u => ∀ i ∈ S, u i = x i)
    have hflip_mem : ∀ u ∈ T, flip u ∈ T := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huQ, huS⟩
      have huQ' := (Finset.mem_filter.mp huQ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro i hir
        by_cases hi : i = i₀
        · subst hi; simp [flip, (fin3_sign_props _ (huQ'.1 i hir)).1]
        · simp [flip, hi, huQ'.1 i hir]
      · intro i hir
        have hne : i ≠ i₀ := fun h => by subst h; omega
        simp [flip, hne, huQ'.2 i hir]
      · intro i hiS
        have hne : i ≠ i₀ := fun h => hi₀S (h ▸ hiS)
        simp [flip, hne, huS i hiS]
    have hflip_par : ∀ u ∈ T, par (flip u) = !par u := by
      intro u hu
      have huQ' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      let C1 := Finset.univ.filter (fun i : Fin k => i.val < r ∧ u i = 2)
      let C2 := Finset.univ.filter (fun i : Fin k => i.val < r ∧ flip u i = 2)
      have hprop := (fin3_sign_props (u i₀) (huQ'.1 i₀ hi₀r)).2
      by_cases h2 : u i₀ = 2
      · have hC1 : i₀ ∈ C1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀r, h2⟩
        have hC2_eq : C2 = C1.erase i₀ := by
          ext i
          simp only [C1, C2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i = i₀
          · subst hi; simp [flip, h2, fin3_neg_two]
          · simp [flip, hi]
        have hcard : C2.card + 1 = C1.card := by
          rw [hC2_eq, Finset.card_erase_add_one hC1]
        dsimp only [par]
        change decide (C2.card % 2 = 1) = !decide (C1.card % 2 = 1)
        by_cases hp : C1.card % 2 = 1 <;> simp [hp] <;> omega
      · have hC1 : i₀ ∉ C1 := fun h => h2 (Finset.mem_filter.mp h).2.2
        have hC2_eq : C2 = insert i₀ C1 := by
          ext i
          simp only [C1, C2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i = i₀
          · subst hi; simp [flip, hi₀r, hprop.mpr h2]
          · simp [flip, hi]
        have hcard : C2.card = C1.card + 1 := by
          rw [hC2_eq, Finset.card_insert_of_notMem hC1]
        dsimp only [par]
        change decide (C2.card % 2 = 1) = !decide (C1.card % 2 = 1)
        by_cases hp : C1.card % 2 = 1 <;> simp [hp] <;> omega
    have hδ_neg : ∀ p : Bool, δ (!p) z = -δ p z := by
      intro p
      dsimp only [δ]
      fin_cases z <;> by_cases hre : r % 2 = 0 <;> cases p <;> simp [hre]
    have hsum_neg : ∑ u ∈ T, δ (par u) z = -∑ u ∈ T, δ (par u) z := by
      calc ∑ u ∈ T, δ (par u) z
          = ∑ u ∈ T, δ (par (flip u)) z := by
            apply Finset.sum_bij (fun u _ => flip u)
            · exact hflip_mem
            · intro u₁ _ u₂ _ h
              have := congrArg flip h
              rwa [hflip_invol, hflip_invol] at this
            · intro u hu; exact ⟨flip u, hflip_mem u hu, hflip_invol u⟩
            · intro u _; rw [hflip_invol]
        _ = ∑ u ∈ T, -δ (par u) z := by
            apply Finset.sum_congr rfl; intro u hu
            rw [hflip_par u hu, hδ_neg]
        _ = -∑ u ∈ T, δ (par u) z := by rw [Finset.sum_neg_distrib]
    linarith
  · let v : Fin k → Fin 3 := fun i => if i.val < r then 1 else 0
    let z : Fin 3 := if r % 2 = 0 then 0 else 1
    refine ⟨v, z, ?_⟩
    have hvQ : v ∈ Q := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => by simp [v, hi], fun i hi => by simp [v, show ¬ i.val < r by omega]⟩
    have hfilt : Q.filter (fun u => ∀ i ∈ (Finset.univ : Finset (Fin k)), u i = v i) = {v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_implies, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact funext h
      · rintro rfl; exact ⟨hvQ, fun _ => rfl⟩
    have hparv : par v = false := by
      have hem : Finset.univ.filter (fun i : Fin k => i.val < r ∧ v i = 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hir, h2⟩
        simp only [v, if_pos hir] at h2
        exact absurd h2 (by decide)
      simp [par, hem]
    have hdiff := hdiff_eq Finset.univ v z
    rw [hfilt, Finset.sum_singleton, hparv] at hdiff
    have hδ2 : δ false z = 2 := by
      dsimp only [δ, z]
      by_cases hre : r % 2 = 0 <;> simp [hre]
    rw [hδ2] at hdiff
    intro heq
    linarith

end

end PEqualNP.Outside.L_lib_1836_aux

theorem PEqualNP.Outside.L_lib_1836 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m r : Nat), 0 < r → r ≤ k →
  let Word := Fin k → Fin 3
  let Mask := Finset (Fin k)
  let Mat := Fin k → Fin m → Fin 3
  let Row := Fin m → Fin 3
  let cell := fun (A : Mat) (b : Row) (S : Mask) (x : Word) (z : Fin 3) =>
    ∑ j : Fin m, ∑ sign : Bool,
      if (if sign then b j else -b j) = z ∧
        (∀ i ∈ S, (if sign then A i j else -A i j) = x i) then (1 : ℚ) else 0
  let linear := ∀ (A : Mat) (v : Word) (z : Fin 3),
    ∃ (a : ℚ) (w : Mask → Word → Fin 3 → ℚ), ∀ b : Row,
      cell A b Finset.univ v z = a +
        ∑ S ∈ Finset.univ.filter (fun S : Mask => S.card < r),
          ∑ x : Word, ∑ t : Fin 3, w S x t * cell A b S x t
  (linear ↔ m < 2^(r-1)) ∧
  (2^(r-1) ≤ m → ∃ (A : Mat) (b c d e : Row),
    (∀ (S : Mask) (x : Word) (z : Fin 3), S.card < r →
      cell A b S x z + cell A c S x z = cell A d S x z + cell A e S x z) ∧
    ∃ (v : Word) (z : Fin 3),
      cell A b Finset.univ v z + cell A c Finset.univ v z ≠
      cell A d Finset.univ v z + cell A e Finset.univ v z) := by
  intro k m r hr hrk Word Mask Mat Row cell linear
  have hcell_eq : ∀ A b S x z, cell A b S x z = PEqualNP.Outside.L_lib_1836_aux.cell A b S x z := by
    intro A b S x z
    dsimp only [cell, PEqualNP.Outside.L_lib_1836_aux.cell]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro sign _
    split_ifs <;> tauto
  have hcex : 2 ^ (r - 1) ≤ m →
      ∃ (A : Mat) (b c d e : Row),
        (∀ (S : Mask) (x : Word) (z : Fin 3), S.card < r →
          cell A b S x z + cell A c S x z = cell A d S x z + cell A e S x z) ∧
        ∃ (v : Word) (z : Fin 3),
          cell A b Finset.univ v z + cell A c Finset.univ v z ≠
          cell A d Finset.univ v z + cell A e Finset.univ v z := by
    intro hm
    rcases PEqualNP.Outside.L_lib_1836_aux.exists_counterexample hr hrk hm with
      ⟨A, b, c, d, e, hmarg, v, z, hne⟩
    refine ⟨A, b, c, d, e, fun S x t hSr => ?_, v, z, ?_⟩
    · simp only [hcell_eq]; exact hmarg S x t hSr
    · simp only [hcell_eq]; exact hne
  refine ⟨⟨?_, ?_⟩, hcex⟩
  · intro hlin
    by_contra hnot
    push Not at hnot
    rcases hcex hnot with ⟨A, b, c, d, e, hmarg, v, z, hne⟩
    rcases hlin A v z with ⟨a, w, hw⟩
    have hb := hw b
    have hc := hw c
    have hd := hw d
    have he := hw e
    apply hne
    rw [hb, hc, hd, he]
    have hadd : ∀ p q u v' : ℚ, p + q = u + v' → (a + p) + (a + q) = (a + u) + (a + v') := by
      intros; linarith
    apply hadd
    simp only [← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_congr rfl; intro S hS
    have hSr : S.card < r := by simpa using hS
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro t _
    rw [hmarg S x t hSr]
  · intro hm A v z
    rcases PEqualNP.Outside.L_lib_1836_aux.linear_of_lt hm hr A v z with ⟨a, w, hw⟩
    refine ⟨a, w, fun b => ?_⟩
    have hb := hw b
    simp only [hcell_eq]
    rw [hb]
    congr 1
    apply Finset.sum_congr
    · ext S; simp
    · intro S _
      apply Finset.sum_congr
      · ext x; simp
      · intro _ _; rfl
