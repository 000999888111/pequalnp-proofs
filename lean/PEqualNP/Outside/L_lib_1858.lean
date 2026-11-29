import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1858_aux

noncomputable section

open scoped Classical

-- =====================================================================
-- Section 1: Fin 3 arithmetic and single-form hitting bound
-- =====================================================================

private def dot3 {n : Nat} (c w : Fin n → Fin 3) : Fin 3 :=
  ∑ i : Fin n, c i * w i

private def hit3 {n : Nat} (w1 w2 w3 c : Fin n → Fin 3) : Prop :=
  dot3 c w1 ≠ dot3 c w2 ∧ dot3 c w1 ≠ dot3 c w3 ∧ dot3 c w2 ≠ dot3 c w3

private lemma fin3_mul_self_of_ne_zero (a : Fin 3) (ha : a ≠ 0) : a * a = 1 := by
  fin_cases a <;> simp_all

private lemma fin3_eq_two_of_ne (a : Fin 3) (h0 : a ≠ 0) (h1 : a ≠ 1) : a = 2 := by
  fin_cases a <;> simp_all

private lemma fin3_hit_of_neg (x : Fin 3) (hx : x ≠ 0) : x ≠ 0 ∧ 2 * x ≠ 0 ∧ x ≠ 2 * x := by
  fin_cases x <;> simp_all

private lemma dot3_sub {n : Nat} (c w1 w2 : Fin n → Fin 3) :
    dot3 c (fun i => w1 i - w2 i) = dot3 c w1 - dot3 c w2 := by
  simp only [dot3, mul_sub, Finset.sum_sub_distrib]

private lemma dot3_smul {n : Nat} (a : Fin 3) (c u : Fin n → Fin 3) :
    dot3 c (fun i => a * u i) = a * dot3 c u := by
  simp only [dot3, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; exact mul_left_comm (c i) a (u i)

private lemma dot3_update_add {n : Nat} (c u : Fin n → Fin 3) (p : Fin n) (d : Fin 3) :
    dot3 (Function.update c p (c p + d)) u = dot3 c u + d * u p := by
  dsimp only [dot3]
  have h1 : ∀ i : Fin n, Function.update c p (c p + d) i * u i =
      c i * u i + if i = p then d * u p else 0 := by
    intro i
    by_cases h : i = p
    · subst h; simp [add_mul]
    · simp [h]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
  simp

private lemma dot3_update2_add {n : Nat} (c u : Fin n → Fin 3) (p q : Fin n) (hpq : p ≠ q)
    (dp dq : Fin 3) :
    dot3 (Function.update (Function.update c p (c p + dp)) q (c q + dq)) u =
      dot3 c u + dp * u p + dq * u q := by
  have hq : Function.update c p (c p + dp) q = c q := Function.update_of_ne hpq.symm _ _
  rw [← hq, dot3_update_add, dot3_update_add]

private lemma card_fiber_eq_single {n : Nat} (u : Fin n → Fin 3) (p : Fin n) (hp : u p ≠ 0)
    (a : Fin 3) :
    (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = a)).card =
      (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0)).card := by
  refine Finset.card_bij (fun c _ => Function.update c p (c p - a * u p)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have hsub : c p - a * u p = c p + (-a * u p) := by rw [sub_eq_add_neg, neg_mul]
    rw [hsub, dot3_update_add, hc]
    have hsq := fin3_mul_self_of_ne_zero (u p) hp
    calc a + -a * u p * u p = a - a * (u p * u p) := by rw [mul_assoc, neg_mul, ← sub_eq_add_neg]
      _ = a - a * 1 := by rw [hsq]
      _ = 0 := by rw [mul_one, sub_self]
  · intro c1 _ c2 _ heq
    funext i
    by_cases h : i = p
    · subst h
      have h0 := congrFun heq i
      simp only [Function.update_self] at h0
      calc c1 i = (c1 i - a * u i) + a * u i := (sub_add_cancel _ _).symm
        _ = (c2 i - a * u i) + a * u i := by rw [h0]
        _ = c2 i := sub_add_cancel _ _
    · have h0 := congrFun heq i
      simpa [Function.update_of_ne h] using h0
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨Function.update c p (c p + a * u p), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dot3_update_add, hc]
      have hsq := fin3_mul_self_of_ne_zero (u p) hp
      calc 0 + a * u p * u p = a * (u p * u p) := by rw [zero_add, mul_assoc]
        _ = a * 1 := by rw [hsq]
        _ = a := mul_one a
    · funext i
      by_cases h : i = p
      · subst h; simp
      · simp [Function.update_of_ne h]

private lemma fin3_cramer_u (a b up uq vp vq det : Fin 3) :
    det * (-a * vq + b * uq) * up + det * (a * vp - b * up) * uq =
      -a * (det * (up * vq - uq * vp)) := by
  have h : (-a * vq + b * uq) * up + (a * vp - b * up) * uq = -a * (up * vq - uq * vp) := by
    rw [add_mul, sub_mul, mul_sub]
    have h1 : -a * (up * vq) = -a * vq * up := by rw [mul_comm up vq, mul_assoc]
    have h2 : -a * (uq * vp) = -(a * vp * uq) := by rw [neg_mul, mul_comm uq vp, mul_assoc]
    have h3 : b * uq * up = b * up * uq := by rw [mul_assoc, mul_comm uq up, ← mul_assoc]
    rw [h1, h2, h3, sub_neg_eq_add]
    abel
  calc det * (-a * vq + b * uq) * up + det * (a * vp - b * up) * uq
      = det * ((-a * vq + b * uq) * up + (a * vp - b * up) * uq) := by
        rw [mul_assoc, mul_assoc, ← mul_add]
    _ = det * (-a * (up * vq - uq * vp)) := by rw [h]
    _ = -a * (det * (up * vq - uq * vp)) := mul_left_comm det (-a) _

private lemma fin3_cramer_v (a b up uq vp vq det : Fin 3) :
    det * (-a * vq + b * uq) * vp + det * (a * vp - b * up) * vq =
      -b * (det * (up * vq - uq * vp)) := by
  have h : (-a * vq + b * uq) * vp + (a * vp - b * up) * vq = -b * (up * vq - uq * vp) := by
    rw [add_mul, sub_mul, mul_sub]
    have h1 : -a * vq * vp = -(a * vp * vq) := by rw [neg_mul, neg_mul, mul_assoc, mul_comm vq vp, ← mul_assoc]
    have h2 : -b * (up * vq) = -(b * up * vq) := by rw [neg_mul, mul_assoc]
    have h3 : -b * (uq * vp) = -(b * uq * vp) := by rw [neg_mul, mul_assoc]
    rw [h1, h2, h3, sub_neg_eq_add]
    abel
  calc det * (-a * vq + b * uq) * vp + det * (a * vp - b * up) * vq
      = det * ((-a * vq + b * uq) * vp + (a * vp - b * up) * vq) := by
        rw [mul_assoc, mul_assoc, ← mul_add]
    _ = det * (-b * (up * vq - uq * vp)) := by rw [h]
    _ = -b * (det * (up * vq - uq * vp)) := mul_left_comm det (-b) _

private lemma card_fiber_eq_pair {n : Nat} (u v : Fin n → Fin 3) (p q : Fin n) (hpq : p ≠ q)
    (hdet : u p * v q - u q * v p ≠ 0) (a b : Fin 3) :
    (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = a ∧ dot3 c v = b)).card =
      (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0 ∧ dot3 c v = 0)).card := by
  let det : Fin 3 := u p * v q - u q * v p
  have hsq : det * det = 1 := fin3_mul_self_of_ne_zero det hdet
  let dp : Fin 3 := det * (-a * v q + b * u q)
  let dq : Fin 3 := det * (a * v p - b * u p)
  have hdu : dp * u p + dq * u q = -a := by
    calc dp * u p + dq * u q = -a * (det * (u p * v q - u q * v p)) :=
          fin3_cramer_u a b (u p) (u q) (v p) (v q) det
      _ = -a * (det * det) := rfl
      _ = -a * 1 := by rw [hsq]
      _ = -a := mul_one (-a)
  have hdv : dp * v p + dq * v q = -b := by
    calc dp * v p + dq * v q = -b * (det * (u p * v q - u q * v p)) :=
          fin3_cramer_v a b (u p) (u q) (v p) (v q) det
      _ = -b * (det * det) := rfl
      _ = -b * 1 := by rw [hsq]
      _ = -b := mul_one (-b)
  refine Finset.card_bij
    (fun c _ => Function.update (Function.update c p (c p + dp)) q (c q + dq)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [dot3_update2_add c u p q hpq dp dq, dot3_update2_add c v p q hpq dp dq, hc.1, hc.2]
    constructor
    · calc a + dp * u p + dq * u q = a + (dp * u p + dq * u q) := add_assoc _ _ _
        _ = a + -a := by rw [hdu]
        _ = 0 := add_neg_cancel a
    · calc b + dp * v p + dq * v q = b + (dp * v p + dq * v q) := add_assoc _ _ _
        _ = b + -b := by rw [hdv]
        _ = 0 := add_neg_cancel b
  · intro c1 _ c2 _ heq
    funext i
    by_cases hq : i = q
    · subst hq
      have h0 := congrFun heq i
      simp only [Function.update_self] at h0
      calc c1 i = (c1 i + dq) - dq := (add_sub_cancel_right _ _).symm
        _ = (c2 i + dq) - dq := by rw [h0]
        _ = c2 i := add_sub_cancel_right _ _
    · by_cases hp : i = p
      · subst hp
        have h0 := congrFun heq i
        simp only [Function.update_of_ne hq, Function.update_self] at h0
        calc c1 i = (c1 i + dp) - dp := (add_sub_cancel_right _ _).symm
          _ = (c2 i + dp) - dp := by rw [h0]
          _ = c2 i := add_sub_cancel_right _ _
      · have h0 := congrFun heq i
        simpa [Function.update_of_ne hq, Function.update_of_ne hp] using h0
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨Function.update (Function.update c p (c p + (-dp))) q (c q + (-dq)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dot3_update2_add c u p q hpq (-dp) (-dq), dot3_update2_add c v p q hpq (-dp) (-dq),
        hc.1, hc.2]
      constructor
      · calc 0 + -dp * u p + -dq * u q = -(dp * u p + dq * u q) := by
              rw [zero_add, neg_mul, neg_mul, ← neg_add]
          _ = -(-a) := by rw [hdu]
          _ = a := neg_neg a
      · calc 0 + -dp * v p + -dq * v q = -(dp * v p + dq * v q) := by
              rw [zero_add, neg_mul, neg_mul, ← neg_add]
          _ = -(-b) := by rw [hdv]
          _ = b := neg_neg b
    · funext i
      by_cases hq : i = q
      · subst hq; simp
      · by_cases hp : i = p
        · subst hp; simp [Function.update_of_ne hq]
        · simp [Function.update_of_ne hq, Function.update_of_ne hp]

private lemma hit3_card_ge {n : Nat} (w1 w2 w3 : Fin n → Fin 3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) :
    2 * 3 ^ n ≤ 9 * (Finset.univ.filter (hit3 w1 w2 w3)).card := by
  let u : Fin n → Fin 3 := fun i => w1 i - w2 i
  let v : Fin n → Fin 3 := fun i => w1 i - w3 i
  have hhit_iff : ∀ c, hit3 w1 w2 w3 c ↔ dot3 c u ≠ 0 ∧ dot3 c v ≠ 0 ∧ dot3 c u ≠ dot3 c v := by
    intro c
    have hu : dot3 c u = dot3 c w1 - dot3 c w2 := dot3_sub c w1 w2
    have hv : dot3 c v = dot3 c w1 - dot3 c w3 := dot3_sub c w1 w3
    dsimp only [hit3]
    rw [hu, hv]
    constructor
    · rintro ⟨a, b, d⟩
      exact ⟨sub_ne_zero.mpr a, sub_ne_zero.mpr b, fun heq => d (by
        have h1 : dot3 c w2 = dot3 c w1 - (dot3 c w1 - dot3 c w2) := (sub_sub_cancel _ _).symm
        rw [h1, heq, sub_sub_cancel])⟩
    · rintro ⟨a, b, d⟩
      exact ⟨sub_ne_zero.mp a, sub_ne_zero.mp b, fun heq => d (by rw [heq])⟩
  have hp_ex : ∃ p : Fin n, u p ≠ 0 := by
    by_contra h
    push Not at h
    apply h12
    funext i
    exact sub_eq_zero.mp (h i)
  obtain ⟨p, hp⟩ := hp_ex
  have hcard_univ : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
    simp [Fintype.card_fin]
  by_cases hdep : ∃ α : Fin 3, ∀ i, v i = α * u i
  · obtain ⟨α, hα⟩ := hdep
    have hα0 : α ≠ 0 := by
      intro h0; subst h0; apply h13; funext i
      have := hα i; simp only [zero_mul, v] at this; exact sub_eq_zero.mp this
    have hα1 : α ≠ 1 := by
      intro h1; subst h1; apply h23; funext i
      have := hα i; simp only [one_mul, u, v] at this
      calc w2 i = w1 i - (w1 i - w2 i) := (sub_sub_cancel _ _).symm
        _ = w1 i - (w1 i - w3 i) := by rw [← this]
        _ = w3 i := sub_sub_cancel _ _
    have hα2 : α = 2 := fin3_eq_two_of_ne α hα0 hα1
    have hhit_eq : Finset.univ.filter (hit3 w1 w2 w3) =
        Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u ≠ 0) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff]
      have hdv : dot3 c v = 2 * dot3 c u := by
        have hv2 : v = fun i => 2 * u i := by funext i; rw [hα i, hα2]
        rw [hv2, dot3_smul]
      rw [hdv]
      exact ⟨fun h => h.1, fun h => fin3_hit_of_neg (dot3 c u) h⟩
    rw [hhit_eq]
    have hpart : (Finset.univ : Finset (Fin n → Fin 3)).card =
        ∑ a : Fin 3, (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = a)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c; simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro c h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hab (h1.symm.trans h2)
    have hsum3 : (∑ a : Fin 3, (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = a)).card) =
        3 * (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0)).card := by
      rw [Finset.sum_congr rfl (fun a _ => card_fiber_eq_single u p hp a)]
      simp
    have h30 : 3 ^ n = 3 * (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0)).card := by
      rw [← hcard_univ, hpart, hsum3]
    have hcomp : (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u ≠ 0)).card +
        (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0)).card = 3 ^ n := by
      rw [← hcard_univ]
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin 3))) (p := fun c => dot3 c u = 0)
      have hne : (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u ≠ 0)) =
          (Finset.univ.filter (fun c : Fin n → Fin 3 => ¬ dot3 c u = 0)) := by
        ext c; simp
      rw [hne, add_comm]
      exact h1
    rw [h30] at hcomp
    omega
  · let α : Fin 3 := v p * u p
    have hαp : v p = α * u p := by
      have hsq := fin3_mul_self_of_ne_zero (u p) hp
      calc v p = v p * 1 := (mul_one _).symm
        _ = v p * (u p * u p) := by rw [hsq]
        _ = (v p * u p) * u p := (mul_assoc _ _ _).symm
    have hq_ex : ∃ q : Fin n, v q ≠ α * u q := by
      by_contra h
      push Not at h
      exact hdep ⟨α, h⟩
    obtain ⟨q, hq⟩ := hq_ex
    have hpq : p ≠ q := by
      intro heq; subst heq; exact hq hαp
    have hdet : u p * v q - u q * v p ≠ 0 := by
      intro h0
      apply hq
      have hsq := fin3_mul_self_of_ne_zero (u p) hp
      have hstep : ∀ up uq vp vq : Fin 3,
          (up * up) * vq = up * (up * vq - uq * vp) + (vp * up) * uq := by
        intro up uq vp vq
        have ht : up * (uq * vp) = vp * up * uq := by
          rw [mul_comm uq vp, mul_left_comm up vp uq, mul_assoc]
        rw [mul_sub, mul_assoc up up vq, ht, sub_add_cancel]
      calc v q = 1 * v q := (one_mul _).symm
        _ = (u p * u p) * v q := by rw [hsq]
        _ = u p * (u p * v q - u q * v p) + (v p * u p) * u q := hstep (u p) (u q) (v p) (v q)
        _ = u p * 0 + α * u q := by rw [h0]
        _ = α * u q := by rw [mul_zero, zero_add]
    have hpart : (Finset.univ : Finset (Fin n → Fin 3)).card =
        ∑ ab : Fin 3 × Fin 3,
          (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = ab.1 ∧ dot3 c v = ab.2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c; simp
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro c h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hxy (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hsum9 : (∑ ab : Fin 3 × Fin 3,
          (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = ab.1 ∧ dot3 c v = ab.2)).card) =
        9 * (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0 ∧ dot3 c v = 0)).card := by
      rw [Finset.sum_congr rfl (fun ab _ => card_fiber_eq_pair u v p q hpq hdet ab.1 ab.2)]
      simp
    let S12 := Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 1 ∧ dot3 c v = 2)
    let S21 := Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 2 ∧ dot3 c v = 1)
    have hdisj : Disjoint S12 S21 := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [S12, S21, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have : (1 : Fin 3) = 2 := h1.1.symm.trans h2.1
      exact absurd this (by decide)
    have hsub : S12 ∪ S21 ⊆ Finset.univ.filter (hit3 w1 w2 w3) := by
      intro c hc
      simp only [Finset.mem_union, S12, S21, Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff] at hc ⊢
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hc12 : S12.card = (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0 ∧ dot3 c v = 0)).card :=
      card_fiber_eq_pair u v p q hpq hdet 1 2
    have hc21 : S21.card = (Finset.univ.filter (fun c : Fin n → Fin 3 => dot3 c u = 0 ∧ dot3 c v = 0)).card :=
      card_fiber_eq_pair u v p q hpq hdet 2 1
    omega

private lemma exists_good_coeff (n : Nat) :
    ∃ coeff : Fin (96 * (n + 1)) → Fin n → Fin 3,
      ∀ w1 w2 w3 : Fin n → Fin 3, w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
        6 * (n + 1) < (Finset.univ.filter (fun j : Fin (96 * (n + 1)) =>
          hit3 w1 w2 w3 (coeff j))).card := by
  let W := Fin n → Fin 3
  let r := 96 * (n + 1)
  let J := Fin r
  let T : Finset (W × W × W) :=
    Finset.univ.filter (fun t : W × W × W => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  let wt : (W × W × W) → (J → W) → Nat := fun t coeff =>
    ∏ j : J, if hit3 t.1 t.2.1 t.2.2 (coeff j) then 1 else 2
  have hwt_prod : ∀ t ∈ T,
      9 ^ r * (∑ coeff : J → W, wt t coeff) ≤ (16 * 3 ^ n) ^ r := by
    intro t ht
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hsum_prod : (∑ coeff : J → W, wt t coeff) =
        ∏ _j : J, ∑ c : W, (if hit3 t.1 t.2.1 t.2.2 c then 1 else 2) := by
      dsimp only [wt]
      exact (Fintype.prod_sum (fun (_ : J) (c : W) =>
        if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 2)).symm
    rw [hsum_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    have hhit := hit3_card_ge t.1 t.2.1 t.2.2 ht.1 ht.2.1 ht.2.2
    have hW : (Finset.univ : Finset W).card = 3 ^ n := by
      simp [W, Fintype.card_fun, Fintype.card_fin]
    have hsplit : (∑ c : W, if hit3 t.1 t.2.1 t.2.2 c then 1 else 2) +
        (Finset.univ.filter (hit3 t.1 t.2.1 t.2.2)).card = 2 * 3 ^ n := by
      have h1 : ∀ c : W, (if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 2) +
          (if hit3 t.1 t.2.1 t.2.2 c then 1 else 0) = 2 := by
        intro c; by_cases h : hit3 t.1 t.2.1 t.2.2 c <;> simp [h]
      have h2 := Finset.sum_add_distrib (s := (Finset.univ : Finset W))
        (f := fun c => if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 2)
        (g := fun c => if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 0)
      have h3 : (∑ c : W, if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 0) =
          (Finset.univ.filter (hit3 t.1 t.2.1 t.2.2)).card := by
        simp [Finset.sum_boole]
      have h4 : (∑ c : W, ((if hit3 t.1 t.2.1 t.2.2 c then (1 : Nat) else 2) +
          (if hit3 t.1 t.2.1 t.2.2 c then 1 else 0))) = 2 * 3 ^ n := by
        rw [Finset.sum_congr rfl (fun c _ => h1 c)]
        simp [hW, mul_comm]
      omega
    omega
  have htotal : 9 ^ r * (∑ coeff : J → W, ∑ t ∈ T, wt t coeff) ≤
      3 ^ (3 * n) * (16 * 3 ^ n) ^ r := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ t ∈ T, 9 ^ r * ∑ coeff : J → W, wt t coeff
        ≤ ∑ _t ∈ T, (16 * 3 ^ n) ^ r := Finset.sum_le_sum (fun t ht => hwt_prod t ht)
      _ = T.card * (16 * 3 ^ n) ^ r := by simp
      _ ≤ 3 ^ (3 * n) * (16 * 3 ^ n) ^ r := by
        apply Nat.mul_le_mul_right
        calc T.card ≤ (Finset.univ : Finset (W × W × W)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 3 ^ n * (3 ^ n * 3 ^ n) := by simp [W, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
          _ = 3 ^ (3 * n) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  by_contra hnone
  push Not at hnone
  have hlow : ∀ coeff : J → W, 2 ^ (90 * (n + 1)) ≤ ∑ t ∈ T, wt t coeff := by
    intro coeff
    obtain ⟨w1, w2, w3, h12, h13, h23, hle⟩ := hnone coeff
    have ht_mem : (w1, w2, w3) ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h12, h13, h23⟩
    have hle_sum : wt (w1, w2, w3) coeff ≤ ∑ t ∈ T, wt t coeff :=
      Finset.single_le_sum (f := fun t => wt t coeff) (fun _ _ => Nat.zero_le _) ht_mem
    let H := Finset.univ.filter (fun j : J => hit3 w1 w2 w3 (coeff j))
    let Hc := Finset.univ.filter (fun j : J => ¬ hit3 w1 w2 w3 (coeff j))
    have hwt_val : wt (w1, w2, w3) coeff = 2 ^ Hc.card := by
      dsimp only [wt]
      have hdisj : Disjoint H Hc := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [H, Hc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2 h1
      have hunion : (Finset.univ : Finset J) = H ∪ Hc := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, H, Hc, Finset.mem_filter, true_and]
        exact ⟨fun _ => em _, fun _ => trivial⟩
      rw [hunion, Finset.prod_union hdisj]
      have p1 : (∏ j ∈ H, if hit3 w1 w2 w3 (coeff j) then 1 else 2) = 1 := by
        apply Finset.prod_eq_one
        intro j hj; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
      have p2 : (∏ j ∈ Hc, if hit3 w1 w2 w3 (coeff j) then 1 else 2) = 2 ^ Hc.card := by
        trans ∏ _j ∈ Hc, (2 : Nat)
        · apply Finset.prod_congr rfl
          intro j hj
          simp only [Hc, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
        · simp
      rw [p1, p2, one_mul]
    have hHc : 90 * (n + 1) ≤ Hc.card := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset J)) (p := fun j => hit3 w1 w2 w3 (coeff j))
      have hJ : (Finset.univ : Finset J).card = r := by simp [J]
      rw [hJ] at hadd
      have hH_eq : H.card = (Finset.univ.filter (fun j : J => hit3 w1 w2 w3 (coeff j))).card := rfl
      have hHc_eq : Hc.card = (Finset.univ.filter (fun j : J => ¬ hit3 w1 w2 w3 (coeff j))).card := rfl
      have hle' : H.card ≤ 6 * (n + 1) := hle
      dsimp only [r] at hadd
      omega
    calc 2 ^ (90 * (n + 1)) ≤ 2 ^ Hc.card := Nat.pow_le_pow_right (by omega) hHc
      _ = wt (w1, w2, w3) coeff := hwt_val.symm
      _ ≤ ∑ t ∈ T, wt t coeff := hle_sum
  have hsum_low : (3 ^ n) ^ r * 2 ^ (90 * (n + 1)) ≤ ∑ coeff : J → W, ∑ t ∈ T, wt t coeff := by
    have hcard : (Finset.univ : Finset (J → W)).card = (3 ^ n) ^ r := by
      simp [J, W, Fintype.card_fin]
    calc (3 ^ n) ^ r * 2 ^ (90 * (n + 1))
        = ∑ _coeff : J → W, 2 ^ (90 * (n + 1)) := by simp [hcard]
      _ ≤ ∑ coeff : J → W, ∑ t ∈ T, wt t coeff := Finset.sum_le_sum (fun c _ => hlow c)
  have hcomb : 9 ^ r * ((3 ^ n) ^ r * 2 ^ (90 * (n + 1))) ≤ 3 ^ (3 * n) * (16 * 3 ^ n) ^ r :=
    le_trans (Nat.mul_le_mul_left (9 ^ r) hsum_low) htotal
  have hcancel : 9 ^ r * 2 ^ (90 * (n + 1)) ≤ 3 ^ (3 * n) * 16 ^ r := by
    rw [Nat.mul_pow] at hcomb
    have hpos : 0 < (3 ^ n) ^ r := by positivity
    have hcomb' : (9 ^ r * 2 ^ (90 * (n + 1))) * (3 ^ n) ^ r ≤
        (3 ^ (3 * n) * 16 ^ r) * (3 ^ n) ^ r := by
      have : 9 ^ r * ((3 ^ n) ^ r * 2 ^ (90 * (n + 1))) =
          (9 ^ r * 2 ^ (90 * (n + 1))) * (3 ^ n) ^ r := by ring
      have h2 : 3 ^ (3 * n) * (16 ^ r * (3 ^ n) ^ r) =
          (3 ^ (3 * n) * 16 ^ r) * (3 ^ n) ^ r := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hcomb' hpos
  have hL : 9 ^ r * 2 ^ (90 * (n + 1)) = 3 ^ (192 * (n + 1)) * 2 ^ (90 * (n + 1)) := by
    have h9 : (9 : Nat) = 3 ^ 2 := by decide
    rw [h9, ← Nat.pow_mul]
    have he : 2 * r = 192 * (n + 1) := by dsimp [r]; omega
    rw [he]
  have hR : 3 ^ (3 * n) * 16 ^ r = 3 ^ (3 * n) * 2 ^ (294 * (n + 1)) * 2 ^ (90 * (n + 1)) := by
    have h16 : (16 : Nat) = 2 ^ 4 := by decide
    rw [h16, ← Nat.pow_mul, mul_assoc (3 ^ (3 * n)), ← Nat.pow_add]
    have he : 4 * r = 294 * (n + 1) + 90 * (n + 1) := by dsimp [r]; omega
    rw [he]
  rw [hL, hR] at hcancel
  have hstep2 : 3 ^ (192 * (n + 1)) ≤ 3 ^ (3 * n) * 2 ^ (294 * (n + 1)) :=
    Nat.le_of_mul_le_mul_right hcancel (by positivity)
  have hbase : 2 ^ 294 < 3 ^ 189 := by
    have h19 : 2 ^ 19 < 3 ^ 12 := by decide
    have h9 : 2 ^ 9 < 3 ^ 6 := by decide
    have h285 : (2 ^ 19) ^ 15 < (3 ^ 12) ^ 15 := Nat.pow_lt_pow_left h19 (by omega)
    have h294 : 2 ^ 294 < 3 ^ 186 := by
      calc 2 ^ 294 = (2 ^ 19) ^ 15 * 2 ^ 9 := by rw [← Nat.pow_mul, ← Nat.pow_add]
        _ < (3 ^ 12) ^ 15 * 3 ^ 6 := Nat.mul_lt_mul_of_lt_of_lt h285 h9
        _ = 3 ^ 186 := by rw [← Nat.pow_mul, ← Nat.pow_add]
    exact lt_trans h294 (Nat.pow_lt_pow_right (by omega) (by omega))
  have hpow : 2 ^ (294 * (n + 1)) < 3 ^ (189 * (n + 1)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left hbase (by omega)
  have hstrict : 3 ^ (3 * n) * 2 ^ (294 * (n + 1)) < 3 ^ (192 * (n + 1)) := by
    calc 3 ^ (3 * n) * 2 ^ (294 * (n + 1))
        < 3 ^ (3 * n) * 3 ^ (189 * (n + 1)) := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 3 ^ (3 * n + 189 * (n + 1)) := by rw [← Nat.pow_add]
      _ < 3 ^ (192 * (n + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

-- =====================================================================
-- Section 2: Walk potentials and median-coloring contradiction
-- =====================================================================

private def step0 {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (f : Fin (h + 1) → Fin 3) (e : Fin m) : Int :=
  if ((f (src e)).val + 1) % 3 = (f (dst e)).val then 1 else -1

private def circ0 {h m : Nat} (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int) : Prop :=
  ∀ v : Fin (h + 1),
    (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0

private def adj0 {h m : Nat} (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1)) : Prop :=
  ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

private lemma step0_props (a b : Fin 3) :
    ((if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = 1 ∨
      (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = -1) ∧
    (a ≠ b → ((a.val : Int) + (if (a.val + 1) % 3 = b.val then (1 : Int) else -1)) % 3 = (b.val : Int)) := by
  fin_cases a <;> fin_cases b <;> decide

private inductive Walk {h m : Nat} (src dst : Fin m → Fin (h + 1)) :
    Fin (h + 1) → Fin (h + 1) → List (Fin m × Bool) → Prop
  | nil (a : Fin (h + 1)) : Walk src dst a a []
  | fwd {a b : Fin (h + 1)} (e : Fin m) {l : List (Fin m × Bool)} :
      src e = a → Walk src dst (dst e) b l → Walk src dst a b ((e, true) :: l)
  | bwd {a b : Fin (h + 1)} (e : Fin m) {l : List (Fin m × Bool)} :
      dst e = a → Walk src dst (src e) b l → Walk src dst a b ((e, false) :: l)

private def walkSum {m : Nat} (δ : Fin m → Int) : List (Fin m × Bool) → Int
  | [] => 0
  | (e, true) :: l => δ e + walkSum δ l
  | (e, false) :: l => -δ e + walkSum δ l

private def walkFlow {m : Nat} : List (Fin m × Bool) → Fin m → Int
  | [], _ => 0
  | (e', true) :: l, e => (if e = e' then 1 else 0) + walkFlow l e
  | (e', false) :: l, e => (if e = e' then -1 else 0) + walkFlow l e

private def revWalk {m : Nat} : List (Fin m × Bool) → List (Fin m × Bool)
  | [] => []
  | (e, b) :: l => revWalk l ++ [(e, !b)]

private lemma walk_append {h m : Nat} {src dst : Fin m → Fin (h + 1)} {a b c : Fin (h + 1)}
    {l1 l2 : List (Fin m × Bool)}
    (h1 : Walk src dst a b l1) (h2 : Walk src dst b c l2) :
    Walk src dst a c (l1 ++ l2) := by
  induction h1 with
  | nil _ => exact h2
  | fwd e hs _ ih => exact Walk.fwd e hs (ih h2)
  | bwd e hd _ ih => exact Walk.bwd e hd (ih h2)

private lemma walk_rev {h m : Nat} {src dst : Fin m → Fin (h + 1)} {a b : Fin (h + 1)}
    {l : List (Fin m × Bool)} (hw : Walk src dst a b l) :
    Walk src dst b a (revWalk l) := by
  induction hw with
  | nil _ => exact Walk.nil _
  | fwd e hs _ ih =>
    exact walk_append ih (Walk.bwd e rfl (hs.symm ▸ Walk.nil _))
  | bwd e hd _ ih =>
    exact walk_append ih (Walk.fwd e rfl (hd.symm ▸ Walk.nil _))

private lemma walkSum_append {m : Nat} (δ : Fin m → Int) (l1 l2 : List (Fin m × Bool)) :
    walkSum δ (l1 ++ l2) = walkSum δ l1 + walkSum δ l2 := by
  induction l1 with
  | nil => simp [walkSum]
  | cons p l ih =>
    rcases p with ⟨e, _ | _⟩ <;> simp [walkSum, ih, add_assoc]

private lemma walkSum_rev {m : Nat} (δ : Fin m → Int) (l : List (Fin m × Bool)) :
    walkSum δ (revWalk l) = -walkSum δ l := by
  induction l with
  | nil => simp [revWalk, walkSum]
  | cons p l ih =>
    rcases p with ⟨e, _ | _⟩ <;> simp [revWalk, walkSum, walkSum_append, ih] <;> ring

private lemma walkSum_eq_flow {m : Nat} (δ : Fin m → Int) (l : List (Fin m × Bool)) :
    walkSum δ l = ∑ e : Fin m, walkFlow l e * δ e := by
  induction l with
  | nil => simp [walkSum, walkFlow]
  | cons p l ih =>
    rcases p with ⟨e', _ | _⟩
    · simp only [walkSum, walkFlow, add_mul, Finset.sum_add_distrib, ih]
      have h1 : (∑ e : Fin m, (if e = e' then (-1 : Int) else 0) * δ e) = -δ e' := by
        rw [Finset.sum_eq_single e']
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ e') h
      rw [h1]
    · simp only [walkSum, walkFlow, add_mul, Finset.sum_add_distrib, ih]
      have h1 : (∑ e : Fin m, (if e = e' then (1 : Int) else 0) * δ e) = δ e' := by
        rw [Finset.sum_eq_single e']
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ e') h
      rw [h1]

private lemma walkFlow_div {h m : Nat} {src dst : Fin m → Fin (h + 1)} {a b : Fin (h + 1)}
    {l : List (Fin m × Bool)} (hw : Walk src dst a b l) :
    ∀ v : Fin (h + 1),
      (∑ e : Fin m, if src e = v then walkFlow l e else 0) -
        (∑ e : Fin m, if dst e = v then walkFlow l e else 0) =
      (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
  induction hw with
  | nil x =>
    intro v; simp [walkFlow]
  | @fwd a b e' l hs _ ih =>
    intro v
    have h1 : ∀ e : Fin m,
        (if src e = v then walkFlow ((e', true) :: l) e else 0) =
        (if e = e' then (if src e' = v then (1 : Int) else 0) else 0) +
        (if src e = v then walkFlow l e else 0) := by
      intro e
      by_cases he : e = e'
      · subst he; by_cases hv : src e = v <;> simp [walkFlow, hv]
      · by_cases hv : src e = v <;> simp [walkFlow, he, hv]
    have h2 : ∀ e : Fin m,
        (if dst e = v then walkFlow ((e', true) :: l) e else 0) =
        (if e = e' then (if dst e' = v then (1 : Int) else 0) else 0) +
        (if dst e = v then walkFlow l e else 0) := by
      intro e
      by_cases he : e = e'
      · subst he; by_cases hv : dst e = v <;> simp [walkFlow, hv]
      · by_cases hv : dst e = v <;> simp [walkFlow, he, hv]
    rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs]
    have hih := ih v
    have hveq1 : (if a = v then (1 : Int) else 0) = if v = a then 1 else 0 := by
      by_cases h : v = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have hveq2 : (if dst e' = v then (1 : Int) else 0) = if v = dst e' then 1 else 0 := by
      by_cases h : v = dst e'
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hveq1, hveq2]
    omega
  | @bwd a b e' l hd _ ih =>
    intro v
    have h1 : ∀ e : Fin m,
        (if src e = v then walkFlow ((e', false) :: l) e else 0) =
        (if e = e' then (if src e' = v then (-1 : Int) else 0) else 0) +
        (if src e = v then walkFlow l e else 0) := by
      intro e
      by_cases he : e = e'
      · subst he; by_cases hv : src e = v <;> simp [walkFlow, hv]
      · by_cases hv : src e = v <;> simp [walkFlow, he, hv]
    have h2 : ∀ e : Fin m,
        (if dst e = v then walkFlow ((e', false) :: l) e else 0) =
        (if e = e' then (if dst e' = v then (-1 : Int) else 0) else 0) +
        (if dst e = v then walkFlow l e else 0) := by
      intro e
      by_cases he : e = e'
      · subst he; by_cases hv : dst e = v <;> simp [walkFlow, hv]
      · by_cases hv : dst e = v <;> simp [walkFlow, he, hv]
    rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hd]
    have hih := ih v
    have hveq1 : (if a = v then (-1 : Int) else 0) = -(if v = a then 1 else 0) := by
      by_cases h : v = a
      · subst h; simp
      · simp [h, Ne.symm h]
    have hveq2 : (if src e' = v then (-1 : Int) else 0) = -(if v = src e' then 1 else 0) := by
      by_cases h : v = src e'
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hveq1, hveq2]
    omega

private lemma walk_of_reflTransGen {h m : Nat} {src dst : Fin m → Fin (h + 1)} {a b : Fin (h + 1)}
    (hr : Relation.ReflTransGen (adj0 src dst) a b) :
    ∃ l, Walk src dst a b l := by
  induction hr with
  | refl => exact ⟨[], Walk.nil a⟩
  | @tail y z _ hyz ih =>
    obtain ⟨l, hl⟩ := ih
    rcases hyz with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨l ++ [(e, true)], walk_append hl (Walk.fwd e rfl (Walk.nil (dst e)))⟩
    · exact ⟨l ++ [(e, false)], walk_append hl (Walk.bwd e rfl (Walk.nil (src e)))⟩

private lemma exists_potential {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adj0 src dst) 0 x)
    (u : Fin (h + 1)) (δ : Fin m → Int)
    (hcirc : ∀ z, circ0 src dst z → (∑ e : Fin m, z e * δ e) = 0) :
    ∃ Δ : Fin (h + 1) → Int, Δ u = 0 ∧ ∀ e : Fin m, Δ (dst e) - Δ (src e) = δ e := by
  have hall : ∀ x : Fin (h + 1), ∃ l, Walk src dst u x l := by
    intro x
    obtain ⟨lu, hlu⟩ := walk_of_reflTransGen (hconn u)
    obtain ⟨lx, hlx⟩ := walk_of_reflTransGen (hconn x)
    exact ⟨revWalk lu ++ lx, walk_append (walk_rev hlu) hlx⟩
  have hclosed : ∀ l, Walk src dst u u l → walkSum δ l = 0 := by
    intro l hl
    rw [walkSum_eq_flow]
    apply hcirc
    intro v
    have hd := walkFlow_div hl v
    omega
  let Δ : Fin (h + 1) → Int := fun x => walkSum δ (Classical.choose (hall x))
  refine ⟨Δ, ?_, ?_⟩
  · exact hclosed _ (Classical.choose_spec (hall u))
  · intro e
    let l1 := Classical.choose (hall (src e))
    let l2 := Classical.choose (hall (dst e))
    have h1 : Walk src dst u (src e) l1 := Classical.choose_spec (hall (src e))
    have h2 : Walk src dst u (dst e) l2 := Classical.choose_spec (hall (dst e))
    have hc : Walk src dst u u (l1 ++ [(e, true)] ++ revWalk l2) :=
      walk_append (walk_append h1 (Walk.fwd e rfl (Walk.nil _))) (walk_rev h2)
    have h0 := hclosed _ hc
    rw [walkSum_append, walkSum_append, walkSum_rev] at h0
    dsimp only [walkSum, l1, l2] at h0
    dsimp only [Δ]
    omega

private lemma rtg_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (hsym _ _ hab) ih

private lemma potential_even_mod3_clean {h m : Nat} (src dst : Fin m → Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adj0 src dst) 0 x)
    (fa fb : Fin (h + 1) → Fin 3)
    (hfa : ∀ e, fa (src e) ≠ fa (dst e)) (hfb : ∀ e, fb (src e) ≠ fb (dst e))
    (u : Fin (h + 1)) (Δ : Fin (h + 1) → Int)
    (hΔu : Δ u = 0) (hΔe : ∀ e, Δ (dst e) - Δ (src e) = step0 src dst fb e - step0 src dst fa e) :
    ∀ x, 2 ∣ Δ x ∧
      (Δ x + (fb u).val - (fa u).val) % 3 = (((fb x).val : Int) - (fa x).val) % 3 := by
  have hsym : ∀ a b, adj0 src dst a b → adj0 src dst b a := by
    rintro a b ⟨e, h1 | h1⟩
    · exact ⟨e, Or.inr h1⟩
    · exact ⟨e, Or.inl h1⟩
  have hreach : ∀ x, Relation.ReflTransGen (adj0 src dst) u x := by
    intro x
    exact Relation.ReflTransGen.trans (rtg_symm hsym (hconn u)) (hconn x)
  intro x
  induction hreach x with
  | refl =>
    rw [hΔu]
    exact ⟨⟨0, by ring⟩, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨⟨t, ht⟩, hmod⟩ := ih
    rcases hab with ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩
    · have hed := hΔe e
      rw [hs, hd] at hed
      have hsa := step0_props (fa (src e)) (fa (dst e))
      have hsb := step0_props (fb (src e)) (fb (dst e))
      have hma := hsa.2 (hfa e)
      have hmb := hsb.2 (hfb e)
      rw [hs, hd] at hma hmb
      have ha1 : step0 src dst fa e = 1 ∨ step0 src dst fa e = -1 := hsa.1
      have hb1 : step0 src dst fb e = 1 ∨ step0 src dst fb e = -1 := hsb.1
      dsimp only [step0] at hed ha1 hb1
      rw [hs, hd] at hed ha1 hb1
      constructor
      · rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
          refine ⟨t + (Δ b - Δ a) / 2, by omega⟩
      · have hfa_lt := (fa a).isLt; have hfb_lt := (fb a).isLt
        have hfa_lt2 := (fa b).isLt; have hfb_lt2 := (fb b).isLt
        omega
    · have hed := hΔe e
      rw [hs, hd] at hed
      have hsa := step0_props (fa (src e)) (fa (dst e))
      have hsb := step0_props (fb (src e)) (fb (dst e))
      have hma := hsa.2 (hfa e)
      have hmb := hsb.2 (hfb e)
      rw [hs, hd] at hma hmb
      have ha1 : step0 src dst fa e = 1 ∨ step0 src dst fa e = -1 := hsa.1
      have hb1 : step0 src dst fb e = 1 ∨ step0 src dst fb e = -1 := hsb.1
      dsimp only [step0] at hed ha1 hb1
      rw [hs, hd] at hed ha1 hb1
      constructor
      · rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
          refine ⟨t + (Δ b - Δ a) / 2, by omega⟩
      · have hfa_lt := (fa a).isLt; have hfb_lt := (fb a).isLt
        have hfa_lt2 := (fa b).isLt; have hfb_lt2 := (fb b).isLt
        omega

private def med3 (a b c : Int) : Int :=
  if (b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b) then a
  else if (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) then b
  else c

private def pick3 (a b c : Int) (ca cb cc : Fin 3) : Fin 3 :=
  if (b ≤ a ∧ a ≤ c) ∨ (c ≤ a ∧ a ≤ b) then ca
  else if (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a) then cb
  else cc

private lemma med3_shift (a b c s : Int) :
    med3 (a + s) (b + s) (c + s) = med3 a b c + s := by
  dsimp only [med3]
  split_ifs <;> omega

private lemma med3_step (a b c da db dc : Int)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hc : 2 ∣ c)
    (hda : da = 1 ∨ da = -1) (hdb : db = 1 ∨ db = -1) (hdc : dc = 1 ∨ dc = -1) :
    med3 (a + da) (b + db) (c + dc) - med3 a b c = 1 ∨
    med3 (a + da) (b + db) (c + dc) - med3 a b c = -1 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  dsimp only [med3]
  rcases hda with rfl | rfl <;> rcases hdb with rfl | rfl <;> rcases hdc with rfl | rfl <;>
    split_ifs <;> omega

private lemma pick3_mem (a b c : Int) (ca cb cc : Fin 3) :
    pick3 a b c ca cb cc = ca ∨ pick3 a b c ca cb cc = cb ∨ pick3 a b c ca cb cc = cc := by
  dsimp only [pick3]
  split_ifs <;> simp

private lemma pick3_mod3 (a b c : Int) (ca cb cc : Fin 3)
    (ha : a % 3 = 0)
    (hb : b % 3 = (((cb.val : Int) - ca.val) % 3))
    (hc : c % 3 = (((cc.val : Int) - ca.val) % 3)) :
    (((pick3 a b c ca cb cc).val : Int) - ca.val) % 3 = med3 a b c % 3 := by
  dsimp only [pick3, med3]
  split_ifs
  · simp [ha]
  · exact hb.symm
  · exact hc.symm

private lemma fin3_tri_cover (x1 x2 x3 c : Fin 3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    x1 = c ∨ x2 = c ∨ x3 = c := by
  fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases c <;> simp_all

private lemma profile_card_le_two {n h m : Nat}
    (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3)
    (hcoeff : ∀ w1 w2 w3 : Fin n → Fin 3, w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      6 * (n + 1) < (Finset.univ.filter (fun j : Fin (96 * (n + 1)) =>
        hit3 w1 w2 w3 (coeff j))).card)
    (lost : Finset (Fin (96 * (n + 1)))) (hlost : lost.card ≤ 6 * (n + 1))
    (src dst : Fin m → Fin (h + 1))
    (pos neg : Fin (96 * (n + 1)) → Fin (h + 1))
    (A : Fin (h + 1) → Fin 3 → Bool)
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adj0 src dst) 0 x)
    (hsound : ∀ f : Fin (h + 1) → Fin 3,
      ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) →
      ∃ w : Fin n → Fin 3, ∀ j, j ∉ lost →
        f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w))
    (g : Fin (h + 1) → Fin 3) :
    (Finset.univ.filter (fun w : Fin n → Fin 3 =>
      ∃ f : Fin (h + 1) → Fin 3,
        ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
        (∀ j, j ∉ lost → f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)) ∧
        ∀ z, circ0 src dst z →
          (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)).card ≤ 2 := by
  let P := Finset.univ.filter (fun w : Fin n → Fin 3 =>
    ∃ f : Fin (h + 1) → Fin 3,
      ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
      (∀ j, j ∉ lost → f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)) ∧
      ∀ z, circ0 src dst z →
        (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)
  change P.card ≤ 2
  by_contra hgt
  have hge3 : 2 < P.card := by omega
  obtain ⟨w1, hw1, w2, hw2, w3, hw3, h12, h13, h23⟩ :
      ∃ w1 ∈ P, ∃ w2 ∈ P, ∃ w3 ∈ P, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    have hP1 : 1 < (P.erase w1).card := by rw [Finset.card_erase_of_mem hw1]; omega
    obtain ⟨w2, hw2'⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase w1).card)
    have hP2 : 0 < ((P.erase w1).erase w2).card := by rw [Finset.card_erase_of_mem hw2']; omega
    obtain ⟨w3, hw3'⟩ := Finset.card_pos.mp hP2
    simp only [Finset.mem_erase] at hw2' hw3'
    exact ⟨w1, hw1, w2, hw2'.2, w3, hw3'.2.2, hw2'.1.symm, hw3'.2.1.symm, hw3'.1.symm⟩
  have hhits := hcoeff w1 w2 w3 h12 h13 h23
  let Hset := Finset.univ.filter (fun j : Fin (96 * (n + 1)) => hit3 w1 w2 w3 (coeff j))
  have hexj : ∃ j ∈ Hset, j ∉ lost := by
    by_contra hall
    push Not at hall
    have hsub : Hset ⊆ lost := fun j hj => hall j hj
    have hcard_le := Finset.card_le_card hsub
    have hhits' : 6 * (n + 1) < Hset.card := hhits
    omega
  obtain ⟨j, hjH, hjlost⟩ := hexj
  have hjH' : hit3 w1 w2 w3 (coeff j) := (Finset.mem_filter.mp hjH).2
  dsimp only [hit3] at hjH'
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2 hw3
  obtain ⟨f1, hv1, hr1, hc1⟩ := hw1
  obtain ⟨f2, hv2, hr2, hc2⟩ := hw2
  obtain ⟨f3, hv3, hr3, hc3⟩ := hw3
  have hex_val : ∀ c : Fin 3, ∃ f : Fin (h + 1) → Fin 3,
      ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
      f (pos j) = c ∧ f (neg j) = -c ∧
      (∀ z, circ0 src dst z →
        (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e) := by
    intro c
    have h1 := hr1 j hjlost
    have h2 := hr2 j hjlost
    have h3 := hr3 j hjlost
    have htri : dot3 (coeff j) w1 = c ∨ dot3 (coeff j) w2 = c ∨ dot3 (coeff j) w3 = c :=
      fin3_tri_cover _ _ _ c hjH'.1 hjH'.2.1 hjH'.2.2
    rcases htri with h | h | h
    · exact ⟨f1, hv1, h1.1.trans h, h1.2.trans (congrArg Neg.neg h), hc1⟩
    · exact ⟨f2, hv2, h2.1.trans h, h2.2.trans (congrArg Neg.neg h), hc2⟩
    · exact ⟨f3, hv3, h3.1.trans h, h3.2.trans (congrArg Neg.neg h), hc3⟩
  obtain ⟨fa, hva, hau, hav, hca⟩ := hex_val 0
  obtain ⟨fb, hvb, hbu, hbv, hcb⟩ := hex_val 1
  obtain ⟨fc, hvc, hcu, hcv, hcc⟩ := hex_val 2
  let u := pos j
  let v := neg j
  have hcirc_b : ∀ z, circ0 src dst z →
      (∑ e : Fin m, z e * (step0 src dst fb e - step0 src dst fa e)) = 0 := by
    intro z hz
    simp only [mul_sub, Finset.sum_sub_distrib, hcb z hz, hca z hz, sub_self]
  have hcirc_c : ∀ z, circ0 src dst z →
      (∑ e : Fin m, z e * (step0 src dst fc e - step0 src dst fa e)) = 0 := by
    intro z hz
    simp only [mul_sub, Finset.sum_sub_distrib, hcc z hz, hca z hz, sub_self]
  obtain ⟨Δb, hΔbu, hΔbe⟩ := exists_potential src dst hconn u _ hcirc_b
  obtain ⟨Δc, hΔcu, hΔce⟩ := exists_potential src dst hconn u _ hcirc_c
  have hpb := potential_even_mod3_clean src dst hconn fa fb hva.1 hvb.1 u Δb hΔbu hΔbe
  have hpc := potential_even_mod3_clean src dst hconn fa fc hva.1 hvc.1 u Δc hΔcu hΔce
  let y1 : Fin (h + 1) → Int := fun _ => 0
  let y2 : Fin (h + 1) → Int := fun x => Δb x - 2
  let y3 : Fin (h + 1) → Int := fun x => Δc x + 2
  have hmed_valid : ∀ k1 k2 k3 : Int,
      let M : Fin (h + 1) → Fin 3 := fun x =>
        pick3 (y1 x + 6 * k1) (y2 x + 6 * k2) (y3 x + 6 * k3) (fa x) (fb x) (fc x)
      (∀ e, M (src e) ≠ M (dst e)) ∧ ∀ x, A x (M x) = true := by
    intro k1 k2 k3
    let M : Fin (h + 1) → Fin 3 := fun x =>
      pick3 (y1 x + 6 * k1) (y2 x + 6 * k2) (y3 x + 6 * k3) (fa x) (fb x) (fc x)
    constructor
    · intro e
      let a := src e
      let b := dst e
      have hev1 : 2 ∣ (y1 a + 6 * k1) := ⟨3 * k1, by dsimp [y1]; ring⟩
      have hev2 : 2 ∣ (y2 a + 6 * k2) := by
        obtain ⟨t, ht⟩ := (hpb a).1; exact ⟨t - 1 + 3 * k2, by dsimp [y2]; omega⟩
      have hev3 : 2 ∣ (y3 a + 6 * k3) := by
        obtain ⟨t, ht⟩ := (hpc a).1; exact ⟨t + 1 + 3 * k3, by dsimp [y3]; omega⟩
      have hda := (step0_props (fa a) (fa b)).1
      have hdb := (step0_props (fb a) (fb b)).1
      have hdc := (step0_props (fc a) (fc b)).1
      have hst := med3_step (y1 a + 6 * k1) (y2 a + 6 * k2) (y3 a + 6 * k3)
        (step0 src dst fa e) (step0 src dst fb e) (step0 src dst fc e)
        hev1 hev2 hev3 hda hdb hdc
      have hz1 : y1 b + 6 * k1 + step0 src dst fa e = (y1 a + 6 * k1) + step0 src dst fa e := by
        dsimp [y1]
      have hz2 : y2 b + 6 * k2 + step0 src dst fa e = (y2 a + 6 * k2) + step0 src dst fb e := by
        have := hΔbe e; dsimp [y2, a, b] at this ⊢; omega
      have hz3 : y3 b + 6 * k3 + step0 src dst fa e = (y3 a + 6 * k3) + step0 src dst fc e := by
        have := hΔce e; dsimp [y3, a, b] at this ⊢; omega
      have hsh : med3 (y1 b + 6 * k1) (y2 b + 6 * k2) (y3 b + 6 * k3) + step0 src dst fa e =
          med3 ((y1 a + 6 * k1) + step0 src dst fa e)
            ((y2 a + 6 * k2) + step0 src dst fb e)
            ((y3 a + 6 * k3) + step0 src dst fc e) := by
        rw [← med3_shift, hz1, hz2, hz3]
      have hmod_x : ∀ x, (((M x).val : Int) - (fa x).val) % 3 =
          med3 (y1 x + 6 * k1) (y2 x + 6 * k2) (y3 x + 6 * k3) % 3 := by
        intro x
        apply pick3_mod3
        · dsimp [y1]; omega
        · have hb := (hpb x).2; rw [hbu, hau] at hb; dsimp [y2]; omega
        · have hc := (hpc x).2; rw [hcu, hau] at hc; dsimp [y3]; omega
      have hma := hmod_x a
      have hmb := hmod_x b
      have hstep_fa := (step0_props (fa a) (fa b)).2 (hva.1 e)
      intro heq
      have hvaleq : (M a).val = (M b).val := congrArg Fin.val heq
      have h1lt := (fa a).isLt; have h2lt := (fa b).isLt
      have h3lt := (M a).isLt
      dsimp only [step0, a, b] at hsh hst hma hmb hstep_fa hvaleq h1lt h2lt h3lt
      omega
    · intro x
      rcases pick3_mem (y1 x + 6 * k1) (y2 x + 6 * k2) (y3 x + 6 * k3) (fa x) (fb x) (fc x) with
        h | h | h
      · dsimp only; rw [h]; exact hva.2 x
      · dsimp only; rw [h]; exact hvb.2 x
      · dsimp only; rw [h]; exact hvc.2 x
  have hcontra_of_bad : ∀ k1 k2 k3 : Int,
      let M : Fin (h + 1) → Fin 3 := fun x =>
        pick3 (y1 x + 6 * k1) (y2 x + 6 * k2) (y3 x + 6 * k3) (fa x) (fb x) (fc x)
      M v ≠ -(M u) → False := by
    intro k1 k2 k3 M hne
    obtain ⟨w, hw⟩ := hsound M (hmed_valid k1 k2 k3)
    have hj := hw j hjlost
    apply hne
    rw [hj.2, ← hj.1]
  have hy2v : y2 v % 6 = 2 := by
    obtain ⟨t, ht⟩ := (hpb v).1
    have hm := (hpb v).2
    rw [hau, hbu, hav, hbv] at hm
    have h0 : ((0 : Fin 3).val : Int) = 0 := rfl
    have h1 : ((1 : Fin 3).val : Int) = 1 := rfl
    have hn0 : ((-(0 : Fin 3)).val : Int) = 0 := rfl
    have hn1 : ((-(1 : Fin 3)).val : Int) = 2 := rfl
    rw [h0, h1, hn0, hn1] at hm
    dsimp [y2]
    omega
  have hy3v : y3 v % 6 = 4 := by
    obtain ⟨t, ht⟩ := (hpc v).1
    have hm := (hpc v).2
    rw [hau, hcu, hav, hcv] at hm
    have h0 : ((0 : Fin 3).val : Int) = 0 := rfl
    have h2 : ((2 : Fin 3).val : Int) = 2 := rfl
    have hn0 : ((-(0 : Fin 3)).val : Int) = 0 := rfl
    have hn2 : ((-(2 : Fin 3)).val : Int) = 1 := rfl
    rw [h0, h2, hn0, hn2] at hm
    dsimp [y3]
    omega
  let q2 : Int := y2 v / 6
  let q3 : Int := y3 v / 6
  have hq2 : y2 v = 6 * q2 + 2 := by dsimp [q2]; omega
  have hq3 : y3 v = 6 * q3 + 4 := by dsimp [q3]; omega
  have hyu : y1 u = 0 ∧ y2 u = -2 ∧ y3 u = 2 := by
    dsimp [y1, y2, y3]; rw [hΔbu, hΔcu]; omega
  by_cases h1 : 0 ≤ q2
  · let k3 : Int := q2 + |q3| + 10
    apply hcontra_of_bad 0 0 k3
    dsimp only [pick3]
    rw [hyu.1, hyu.2.1, hyu.2.2, hq2, hq3, hau, hbu, hcu, hav, hbv, hcv]
    have hk3 : 0 ≤ |q3| := abs_nonneg q3
    have hq3le : -|q3| ≤ q3 := neg_abs_le q3
    split_ifs <;> first | omega | decide
  · by_cases h2 : q2 ≤ -2
    · let k2 : Int := -q2 - 1
      let k3 : Int := -(|q2| + |q3| + 10)
      apply hcontra_of_bad 0 k2 k3
      dsimp only [pick3]
      rw [hyu.1, hyu.2.1, hyu.2.2, hq2, hq3, hau, hbu, hcu, hav, hbv, hcv]
      have ha2 : 0 ≤ |q2| := abs_nonneg q2
      have ha3 : 0 ≤ |q3| := abs_nonneg q3
      have hq3le : q3 ≤ |q3| := le_abs_self q3
      split_ifs <;> first | omega | decide
    · have hq2eq : q2 = -1 := by omega
      by_cases h3 : 1 ≤ q3
      · let k2 : Int := q3 + 10
        apply hcontra_of_bad 0 k2 (-1)
        dsimp only [pick3]
        rw [hyu.1, hyu.2.1, hyu.2.2, hq2, hq3, hq2eq, hau, hbu, hcu, hav, hbv, hcv]
        split_ifs <;> first | omega | decide
      · by_cases h4 : q3 ≤ -1
        · let k3 : Int := -q3 - 1
          let k2 : Int := -(|q3| + 10)
          apply hcontra_of_bad 0 k2 k3
          dsimp only [pick3]
          rw [hyu.1, hyu.2.1, hyu.2.2, hq2, hq3, hq2eq, hau, hbu, hcu, hav, hbv, hcv]
          have ha3 : 0 ≤ |q3| := abs_nonneg q3
          split_ifs <;> first | omega | decide
        · have hq3eq : q3 = 0 := by omega
          apply hcontra_of_bad 10 1 0
          dsimp only [pick3]
          rw [hyu.1, hyu.2.1, hyu.2.2, hq2, hq3, hq2eq, hq3eq, hau, hbu, hcu, hav, hbv, hcv]
          split_ifs <;> first | omega | decide

-- =====================================================================
-- Section 3: Small host graph construction
-- =====================================================================

private def third3 (a b : Fin 3) : Fin 3 :=
  if a = b then a + 1 else -(a + b)

private def forbidAllow (a b : Fin 3) : Fin 3 → Fin 3 → Bool
  | 0, c => decide (c = a ∨ c = third3 a b)
  | 1, c => if a = b then decide (c = a + 1 ∨ c = a + 2) else decide (c = third3 a b ∨ c = a)
  | 2, c => if a = b then decide (c = a + 2 ∨ c = a) else decide (c = a ∨ c = b)

private lemma forbidAllow_iff (a b x y : Fin 3) :
    (∃ p0 p1 p2 : Fin 3,
      forbidAllow a b 0 p0 = true ∧ forbidAllow a b 1 p1 = true ∧ forbidAllow a b 2 p2 = true ∧
      x ≠ p0 ∧ p0 ≠ p1 ∧ p1 ≠ p2 ∧ p2 ≠ y) ↔ ¬ (x = a ∧ y = b) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> decide

private def BaseNode (n : Nat) : Type :=
  Fin n ⊕
  (Fin (96 * (n + 1)) × Fin (n + 1)) ⊕
  Fin (96 * (n + 1)) ⊕
  (Fin (96 * (n + 1)) × Fin n × Fin 3 × Fin 3)

private instance (n : Nat) : Fintype (BaseNode n) := by
  unfold BaseNode; infer_instance

private instance (n : Nat) : DecidableEq (BaseNode n) := by
  unfold BaseNode; infer_instance

private def bInp {n : Nat} (i : Fin n) : BaseNode n := Sum.inl i
private def bAcc {n : Nat} (j : Fin (96 * (n + 1))) (t : Fin (n + 1)) : BaseNode n :=
  Sum.inr (Sum.inl (j, t))
private def bNeg {n : Nat} (j : Fin (96 * (n + 1))) : BaseNode n :=
  Sum.inr (Sum.inr (Sum.inl j))
private def bCls {n : Nat} (j : Fin (96 * (n + 1))) (i : Fin n) (a d : Fin 3) : BaseNode n :=
  Sum.inr (Sum.inr (Sum.inr (j, i, a, d)))

private def Cons (n : Nat) : Type :=
  (Fin (96 * (n + 1)) × Fin 3 × Fin 2) ⊕
  (Fin (96 * (n + 1)) × Fin n × Fin 3 × Fin 3) ⊕
  (Fin (96 * (n + 1)) × Fin n × Fin 3 × Fin 3) ⊕
  (Fin (96 * (n + 1)) × Fin n × Fin 3 × Fin 3 × Fin 2)

private instance (n : Nat) : Fintype (Cons n) := by
  unfold Cons; infer_instance

private instance (n : Nat) : DecidableEq (Cons n) := by
  unfold Cons; infer_instance

private def offFin3 (o : Fin 2) : Fin 3 := if o.val = 0 then 1 else 2

private lemma fin3_eq_of_ne_offs (x y : Fin 3)
    (h0 : x ≠ y + offFin3 0) (h1 : x ≠ y + offFin3 1) : x = y := by
  fin_cases x <;> fin_cases y <;> simp [offFin3] at h0 h1 ⊢

private lemma fin3_ne_add_off (y : Fin 3) (o : Fin 2) : y ≠ y + offFin3 o := by
  fin_cases y <;> fin_cases o <;> decide

private def consData {n : Nat} (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3) :
    Cons n → BaseNode n × BaseNode n × Fin 3 × Fin 3
  | Sum.inl (j, a, o) =>
      (bAcc j (Fin.last n), bNeg j, a, -a + offFin3 o)
  | Sum.inr (Sum.inl (j, i, a, d)) =>
      (bAcc j i.castSucc, bCls j i a d, a, 0)
  | Sum.inr (Sum.inr (Sum.inl (j, i, a, d))) =>
      (bInp i, bCls j i a d, d, 1)
  | Sum.inr (Sum.inr (Sum.inr (j, i, a, d, o))) =>
      (bAcc j i.succ, bCls j i a d, (a + coeff j i * d) + offFin3 o, 2)

private def HostNode (n : Nat) : Type := BaseNode n ⊕ (Cons n × Fin 3)
private def HostEdge (n : Nat) : Type := Cons n × Fin 4

private instance (n : Nat) : Fintype (HostNode n) := by
  unfold HostNode; infer_instance

private instance (n : Nat) : Fintype (HostEdge n) := by
  unfold HostEdge; infer_instance

private def hostSrc {n : Nat} (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3) :
    HostEdge n → HostNode n
  | (c, ⟨0, _⟩) => Sum.inl (consData coeff c).1
  | (c, ⟨1, _⟩) => Sum.inr (c, 0)
  | (c, ⟨2, _⟩) => Sum.inr (c, 1)
  | (c, ⟨3, _⟩) => Sum.inr (c, 2)

private def hostDst {n : Nat} (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3) :
    HostEdge n → HostNode n
  | (c, ⟨0, _⟩) => Sum.inr (c, 0)
  | (c, ⟨1, _⟩) => Sum.inr (c, 1)
  | (c, ⟨2, _⟩) => Sum.inr (c, 2)
  | (c, ⟨3, _⟩) => Sum.inl (consData coeff c).2.1

private def hostAllow {n : Nat} (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3) :
    HostNode n → Fin 3 → Bool
  | Sum.inl (Sum.inr (Sum.inl (_, t))), col => if t.val = 0 then decide (col = 0) else true
  | Sum.inl _, _ => true
  | Sum.inr (c, k), col =>
      let d := consData coeff c
      forbidAllow d.2.2.1 d.2.2.2 k col

private lemma host_card_bound (n : Nat) (hn : 0 < n) :
    0 < Fintype.card (HostNode n) ∧ Fintype.card (HostNode n) ≤ 100000 * (n + 1) ^ 2 := by
  have hB : Fintype.card (BaseNode n) =
      n + 96 * (n + 1) * (n + 1) + 96 * (n + 1) + 96 * (n + 1) * n * 9 := by
    simp only [BaseNode, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hC : Fintype.card (Cons n) =
      96 * (n + 1) * 6 + 96 * (n + 1) * n * 9 + 96 * (n + 1) * n * 9 + 96 * (n + 1) * n * 18 := by
    simp only [Cons, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hN : Fintype.card (HostNode n) = Fintype.card (BaseNode n) + Fintype.card (Cons n) * 3 := by
    simp only [HostNode, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hN, hB, hC]
  constructor
  · omega
  · nlinarith

private lemma exists_small_host (n : Nat) (hn : 0 < n)
    (coeff : Fin (96 * (n + 1)) → Fin n → Fin 3)
    (lost : Finset (Fin (96 * (n + 1)))) :
    ∃ h m : Nat, ∃ src dst : Fin m → Fin (h + 1),
      ∃ pos neg : Fin (96 * (n + 1)) → Fin (h + 1),
      ∃ A : Fin (h + 1) → Fin 3 → Bool,
        h + 1 ≤ 100000 * (n + 1) ^ 2 ∧
        (∀ x : Fin (h + 1), Relation.ReflTransGen (adj0 src dst) 0 x) ∧
        (∀ f : Fin (h + 1) → Fin 3,
          ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) →
          ∃ w : Fin n → Fin 3, ∀ j, j ∉ lost →
            f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)) ∧
        (∀ w : Fin n → Fin 3, ∃ f : Fin (h + 1) → Fin 3,
          ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
          ∀ j, j ∉ lost → f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)) := by
  have hcb := host_card_bound n hn
  let h := Fintype.card (HostNode n) - 1
  have hh : h + 1 = Fintype.card (HostNode n) := by omega
  let m := Fintype.card (HostEdge n)
  let eV' : HostNode n ≃ Fin (h + 1) := Fintype.equivFinOfCardEq hh.symm
  let eE' : HostEdge n ≃ Fin m := Fintype.equivFin (HostEdge n)
  let src : Fin m → Fin (h + 1) := fun e => eV' (hostSrc coeff (eE'.symm e))
  let dst : Fin m → Fin (h + 1) := fun e => eV' (hostDst coeff (eE'.symm e))
  let pos : Fin (96 * (n + 1)) → Fin (h + 1) := fun j => eV' (Sum.inl (bAcc j (Fin.last n)))
  let neg : Fin (96 * (n + 1)) → Fin (h + 1) := fun j => eV' (Sum.inl (bNeg j))
  let A : Fin (h + 1) → Fin 3 → Bool := fun x col => hostAllow coeff (eV'.symm x) col
  let hadj : HostNode n → HostNode n → Prop := fun x y =>
    ∃ e : HostEdge n, (hostSrc coeff e = x ∧ hostDst coeff e = y) ∨
      (hostSrc coeff e = y ∧ hostDst coeff e = x)
  have hadj_sym : ∀ x y, hadj x y → hadj y x := by
    rintro x y ⟨e, h1 | h1⟩
    · exact ⟨e, Or.inr h1⟩
    · exact ⟨e, Or.inl h1⟩
  have hcons_conn : ∀ c : Cons n,
      Relation.ReflTransGen hadj (Sum.inl (consData coeff c).1) (Sum.inr (c, 0)) ∧
      Relation.ReflTransGen hadj (Sum.inl (consData coeff c).1) (Sum.inr (c, 1)) ∧
      Relation.ReflTransGen hadj (Sum.inl (consData coeff c).1) (Sum.inr (c, 2)) ∧
      Relation.ReflTransGen hadj (Sum.inl (consData coeff c).1) (Sum.inl (consData coeff c).2.1) := by
    intro c
    have e0 : hadj (Sum.inl (consData coeff c).1) (Sum.inr (c, 0)) := ⟨(c, 0), Or.inl ⟨rfl, rfl⟩⟩
    have e1 : hadj (Sum.inr (c, 0)) (Sum.inr (c, 1)) := ⟨(c, 1), Or.inl ⟨rfl, rfl⟩⟩
    have e2 : hadj (Sum.inr (c, 1)) (Sum.inr (c, 2)) := ⟨(c, 2), Or.inl ⟨rfl, rfl⟩⟩
    have e3 : hadj (Sum.inr (c, 2)) (Sum.inl (consData coeff c).2.1) := ⟨(c, 3), Or.inl ⟨rfl, rfl⟩⟩
    have r0 := Relation.ReflTransGen.single e0
    have r1 := Relation.ReflTransGen.tail r0 e1
    have r2 := Relation.ReflTransGen.tail r1 e2
    have r3 := Relation.ReflTransGen.tail r2 e3
    exact ⟨r0, r1, r2, r3⟩
  let root : HostNode n := Sum.inl (bInp ⟨0, hn⟩)
  let j0 : Fin (96 * (n + 1)) := ⟨0, by omega⟩
  have hacc_step : ∀ (j : Fin (96 * (n + 1))) (i : Fin n),
      Relation.ReflTransGen hadj (Sum.inl (bAcc j i.castSucc)) (Sum.inl (bCls j i 0 0)) ∧
      Relation.ReflTransGen hadj (Sum.inl (bInp i)) (Sum.inl (bCls j i 0 0)) ∧
      Relation.ReflTransGen hadj (Sum.inl (bAcc j i.succ)) (Sum.inl (bCls j i 0 0)) := by
    intro j i
    exact ⟨(hcons_conn (Sum.inr (Sum.inl (j, i, 0, 0)))).2.2.2,
      (hcons_conn (Sum.inr (Sum.inr (Sum.inl (j, i, 0, 0))))).2.2.2,
      (hcons_conn (Sum.inr (Sum.inr (Sum.inr (j, i, 0, 0, 0))))).2.2.2⟩
  have hacc_zero_to_t : ∀ (j : Fin (96 * (n + 1))) (t : Nat) (ht : t ≤ n),
      Relation.ReflTransGen hadj (Sum.inl (bAcc j ⟨0, by omega⟩)) (Sum.inl (bAcc j ⟨t, by omega⟩)) := by
    intro j t
    induction t with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hs := hacc_step j ⟨t, by omega⟩
      have h1 := hs.1
      have h2 := rtg_symm hadj_sym hs.2.2
      exact Relation.ReflTransGen.trans hprev (Relation.ReflTransGen.trans h1 h2)
  have hroot_acc : ∀ (j : Fin (96 * (n + 1))) (t : Fin (n + 1)),
      Relation.ReflTransGen hadj root (Sum.inl (bAcc j t)) := by
    intro j t
    have h0 := hacc_step j ⟨0, hn⟩
    have r0 : Relation.ReflTransGen hadj root (Sum.inl (bAcc j ⟨0, by omega⟩)) :=
      Relation.ReflTransGen.trans h0.2.1 (rtg_symm hadj_sym h0.1)
    have rt := hacc_zero_to_t j t.val (by omega)
    exact Relation.ReflTransGen.trans r0 rt
  have hroot_base : ∀ b : BaseNode n, Relation.ReflTransGen hadj root (Sum.inl b) := by
    rintro (i | ⟨j, t⟩ | j | ⟨j, i, a, d⟩)
    · have ha := hroot_acc j0 i.castSucc
      have hs := hacc_step j0 i
      exact Relation.ReflTransGen.trans ha
        (Relation.ReflTransGen.trans hs.1 (rtg_symm hadj_sym hs.2.1))
    · exact hroot_acc j t
    · have ha := hroot_acc j (Fin.last n)
      have hn' := (hcons_conn (Sum.inl (j, 0, 0))).2.2.2
      exact Relation.ReflTransGen.trans ha hn'
    · have ha := hroot_acc j i.castSucc
      have hc := (hcons_conn (Sum.inr (Sum.inl (j, i, a, d)))).2.2.2
      exact Relation.ReflTransGen.trans ha hc
  have hroot_all : ∀ x : HostNode n, Relation.ReflTransGen hadj root x := by
    rintro (b | ⟨c, k⟩)
    · exact hroot_base b
    · have hb := hroot_base (consData coeff c).1
      have hc := hcons_conn c
      fin_cases k
      · exact Relation.ReflTransGen.trans hb hc.1
      · exact Relation.ReflTransGen.trans hb hc.2.1
      · exact Relation.ReflTransGen.trans hb hc.2.2.1
  have hadj_map : ∀ x y : HostNode n, hadj x y → adj0 src dst (eV' x) (eV' y) := by
    rintro x y ⟨e, h1 | h1⟩
    · refine ⟨eE' e, Or.inl ⟨?_, ?_⟩⟩ <;> simp [src, dst, h1]
    · refine ⟨eE' e, Or.inr ⟨?_, ?_⟩⟩ <;> simp [src, dst, h1]
  have hrt_map : ∀ x y : HostNode n,
      Relation.ReflTransGen hadj x y → Relation.ReflTransGen (adj0 src dst) (eV' x) (eV' y) := by
    intro x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hadj_map _ _ hstep)
  have hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen (adj0 src dst) 0 x := by
    intro x
    have h1 := rtg_symm hadj_sym (hroot_all (eV'.symm 0))
    have h2 := Relation.ReflTransGen.trans h1 (hroot_all (eV'.symm x))
    have h3 := hrt_map _ _ h2
    simpa using h3
  have hcons_forbid : ∀ (f : HostNode n → Fin 3),
      (∀ e : HostEdge n, f (hostSrc coeff e) ≠ f (hostDst coeff e)) →
      (∀ x : HostNode n, hostAllow coeff x (f x) = true) →
      ∀ c : Cons n, ¬ (f (Sum.inl (consData coeff c).1) = (consData coeff c).2.2.1 ∧
        f (Sum.inl (consData coeff c).2.1) = (consData coeff c).2.2.2) := by
    intro f hfE hfA c
    rw [← forbidAllow_iff]
    refine ⟨f (Sum.inr (c, 0)), f (Sum.inr (c, 1)), f (Sum.inr (c, 2)),
      hfA (Sum.inr (c, 0)), hfA (Sum.inr (c, 1)), hfA (Sum.inr (c, 2)),
      hfE (c, 0), hfE (c, 1), hfE (c, 2), hfE (c, 3)⟩
  refine ⟨h, m, src, dst, pos, neg, A, by omega, hconn, ?_, ?_⟩
  · intro f ⟨hfE, hfA⟩
    let fh : HostNode n → Fin 3 := fun x => f (eV' x)
    have hfhE : ∀ e : HostEdge n, fh (hostSrc coeff e) ≠ fh (hostDst coeff e) := by
      intro e; simpa [fh, src, dst] using hfE (eE' e)
    have hfhA : ∀ x : HostNode n, hostAllow coeff x (fh x) = true := by
      intro x; simpa [fh, A] using hfA (eV' x)
    have hforb := hcons_forbid fh hfhE hfhA
    let w : Fin n → Fin 3 := fun i => fh (Sum.inl (bInp i))
    have hacc_eq : ∀ (j : Fin (96 * (n + 1))) (t : Nat) (ht : t ≤ n),
        fh (Sum.inl (bAcc j ⟨t, by omega⟩)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), coeff j i * w i := by
      intro j t
      induction t with
      | zero =>
        intro _
        have ha0 := hfhA (Sum.inl (bAcc j ⟨0, by omega⟩))
        dsimp only [bAcc, hostAllow] at ha0
        simp only [↓reduceIte, decide_eq_true_eq] at ha0
        have ha0' : fh (Sum.inl (bAcc j ⟨0, by omega⟩)) = 0 := ha0
        have hemp : (Finset.univ.filter (fun i : Fin n => i.val < 0)) = ∅ := by
          ext i; simp
        rw [ha0', hemp, Finset.sum_empty]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let i : Fin n := ⟨t, by omega⟩
        let a : Fin 3 := fh (Sum.inl (bAcc j i.castSucc))
        let d : Fin 3 := w i
        let u := fh (Sum.inl (bCls j i a d))
        have hu0 : u ≠ 0 := by
          intro h0
          exact hforb (Sum.inr (Sum.inl (j, i, a, d))) ⟨rfl, h0⟩
        have hu1 : u ≠ 1 := by
          intro h1
          exact hforb (Sum.inr (Sum.inr (Sum.inl (j, i, a, d)))) ⟨rfl, h1⟩
        have hu2 : u = 2 := fin3_eq_two_of_ne u hu0 hu1
        have hne0 : fh (Sum.inl (bAcc j i.succ)) ≠ (a + coeff j i * d) + offFin3 0 := by
          intro h0
          exact hforb (Sum.inr (Sum.inr (Sum.inr (j, i, a, d, 0)))) ⟨h0, hu2⟩
        have hne1 : fh (Sum.inl (bAcc j i.succ)) ≠ (a + coeff j i * d) + offFin3 1 := by
          intro h1
          exact hforb (Sum.inr (Sum.inr (Sum.inr (j, i, a, d, 1)))) ⟨h1, hu2⟩
        have hstep : fh (Sum.inl (bAcc j i.succ)) = a + coeff j i * d :=
          fin3_eq_of_ne_offs _ _ hne0 hne1
        have hfilt : Finset.univ.filter (fun k : Fin n => k.val < t + 1) =
            insert i (Finset.univ.filter (fun k : Fin n => k.val < t)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i]
          constructor
          · intro hk
            by_cases he : k.val = t
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (by omega)
          · rintro (rfl | hk)
            · dsimp; omega
            · omega
        have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n => k.val < t) := by
          simp [i]
        rw [hfilt, Finset.sum_insert hnotmem]
        have hi_succ : (⟨t + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
        have hi_cast : (⟨t, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
        rw [hi_succ, hstep]
        dsimp only [a, d]
        rw [← hi_cast, hprev, add_comm]
    refine ⟨w, ?_⟩
    intro j _
    have hpos : fh (Sum.inl (bAcc j (Fin.last n))) = dot3 (coeff j) w := by
      have hlast : (Fin.last n : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext rfl
      rw [hlast, hacc_eq j n le_rfl]
      dsimp only [dot3]
      congr 1
      ext i; simp [i.isLt]
    have hneg0 : fh (Sum.inl (bNeg j)) ≠ -(dot3 (coeff j) w) + offFin3 0 := by
      intro h0
      exact hforb (Sum.inl (j, dot3 (coeff j) w, 0)) ⟨hpos, h0⟩
    have hneg1 : fh (Sum.inl (bNeg j)) ≠ -(dot3 (coeff j) w) + offFin3 1 := by
      intro h1
      exact hforb (Sum.inl (j, dot3 (coeff j) w, 1)) ⟨hpos, h1⟩
    have hneg : fh (Sum.inl (bNeg j)) = -(dot3 (coeff j) w) :=
      fin3_eq_of_ne_offs _ _ hneg0 hneg1
    exact ⟨hpos, hneg⟩
  · intro w
    let psum : Fin (96 * (n + 1)) → Fin (n + 1) → Fin 3 := fun j t =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t.val), coeff j i * w i
    let fBase : BaseNode n → Fin 3
      | Sum.inl i => w i
      | Sum.inr (Sum.inl (j, t)) => psum j t
      | Sum.inr (Sum.inr (Sum.inl j)) => -(dot3 (coeff j) w)
      | Sum.inr (Sum.inr (Sum.inr (j, i, a, d))) =>
          if psum j i.castSucc ≠ a then 0 else if w i ≠ d then 1 else 2
    have hok_cons : ∀ c : Cons n,
        ¬ (fBase (consData coeff c).1 = (consData coeff c).2.2.1 ∧
          fBase (consData coeff c).2.1 = (consData coeff c).2.2.2) := by
      rintro (⟨j, a, o⟩ | ⟨j, i, a, d⟩ | ⟨j, i, a, d⟩ | ⟨j, i, a, d, o⟩)
      · rintro ⟨h1, h2⟩
        dsimp only [consData, fBase, bAcc, bNeg] at h1 h2
        have hlast : psum j (Fin.last n) = dot3 (coeff j) w := by
          dsimp only [psum, dot3]
          congr 1; ext i; simp [i.isLt]
        rw [hlast] at h1
        rw [h1] at h2
        exact fin3_ne_add_off (-a) o h2
      · rintro ⟨h1, h2⟩
        dsimp only [consData, fBase, bAcc, bCls] at h1 h2
        rw [if_neg (not_not.mpr h1)] at h2
        split_ifs at h2 <;> exact absurd h2 (by decide)
      · rintro ⟨h1, h2⟩
        dsimp only [consData, fBase, bInp, bCls] at h1 h2
        split_ifs at h2 with ha hd
        · exact absurd h2 (by decide)
        · exact hd h1
        · exact absurd h2 (by decide)
      · rintro ⟨h1, h2⟩
        dsimp only [consData, fBase, bAcc, bCls] at h1 h2
        have ha : psum j i.castSucc = a := by
          by_contra hne
          rw [if_pos hne] at h2; exact absurd h2 (by decide)
        have hd : w i = d := by
          by_contra hne
          rw [if_neg (not_not.mpr ha), if_pos hne] at h2; exact absurd h2 (by decide)
        have hstep : psum j i.succ = psum j i.castSucc + coeff j i * w i := by
          dsimp only [psum]
          have hfilt : Finset.univ.filter (fun k : Fin n => k.val < i.succ.val) =
              insert i (Finset.univ.filter (fun k : Fin n => k.val < i.castSucc.val)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.val_succ, Fin.val_castSucc]
            constructor
            · intro hk
              by_cases he : k.val = i.val
              · exact Or.inl (Fin.ext he)
              · exact Or.inr (by omega)
            · rintro (rfl | hk) <;> omega
          have hnot : i ∉ Finset.univ.filter (fun k : Fin n => k.val < i.castSucc.val) := by
            simp
          rw [hfilt, Finset.sum_insert hnot, add_comm]
        rw [hstep, ha, hd] at h1
        exact fin3_ne_add_off (a + coeff j i * d) o h1
    have hex_path : ∀ c : Cons n,
        ∃ p : Fin 3 → Fin 3,
          (∀ k : Fin 3, forbidAllow (consData coeff c).2.2.1 (consData coeff c).2.2.2 k (p k) = true) ∧
          fBase (consData coeff c).1 ≠ p 0 ∧ p 0 ≠ p 1 ∧ p 1 ≠ p 2 ∧
          p 2 ≠ fBase (consData coeff c).2.1 := by
      intro c
      obtain ⟨p0, p1, p2, a0, a1, a2, e0, e1, e2, e3⟩ := (forbidAllow_iff _ _ _ _).mpr (hok_cons c)
      refine ⟨fun k => if k = 0 then p0 else if k = 1 then p1 else p2, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        fin_cases k
        · simpa using a0
        · simpa using a1
        · simpa using a2
      · simpa using e0
      · simpa using e1
      · simpa using e2
      · simpa using e3
    let fh : HostNode n → Fin 3
      | Sum.inl b => fBase b
      | Sum.inr (c, k) => Classical.choose (hex_path c) k
    let f : Fin (h + 1) → Fin 3 := fun x => fh (eV'.symm x)
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro e
      have he : ∀ eh : HostEdge n, fh (hostSrc coeff eh) ≠ fh (hostDst coeff eh) := by
        rintro ⟨c, k⟩
        have hspec := Classical.choose_spec (hex_path c)
        fin_cases k
        · exact hspec.2.1
        · exact hspec.2.2.1
        · exact hspec.2.2.2.1
        · exact hspec.2.2.2.2
      simpa [f, src, dst] using he (eE'.symm e)
    · intro x
      have hx : ∀ xh : HostNode n, hostAllow coeff xh (fh xh) = true := by
        rintro ((i | ⟨j, t⟩ | j | ⟨j, i, a, d⟩) | ⟨c, k⟩)
        · rfl
        · dsimp only [hostAllow, fh, fBase]
          by_cases ht : t.val = 0
          · simp only [ht, ↓reduceIte, decide_eq_true_eq]
            dsimp only [psum]
            have hemp : (Finset.univ.filter (fun i : Fin n => i.val < t.val)) = ∅ := by
              ext i; simp [ht]
            rw [hemp, Finset.sum_empty]
          · simp [ht]
        · rfl
        · rfl
        · exact (Classical.choose_spec (hex_path c)).1 k
      exact hx (eV'.symm x)
    · intro j _
      have hp1 : eV'.symm (pos j) = (Sum.inl (bAcc j (Fin.last n)) : HostNode n) :=
        eV'.symm_apply_apply (Sum.inl (bAcc j (Fin.last n)) : HostNode n)
      have hn1 : eV'.symm (neg j) = (Sum.inl (bNeg j) : HostNode n) :=
        eV'.symm_apply_apply (Sum.inl (bNeg j) : HostNode n)
      dsimp only [f]
      rw [hp1, hn1]
      dsimp only [fh, fBase, bAcc, bNeg]
      refine ⟨?_, rfl⟩
      dsimp only [psum, dot3]
      congr 1; ext i; simp [i.isLt]

-- =====================================================================
-- Section 4: Core theorem and Classical.propDecidable bridge
-- =====================================================================

private theorem main_core (n : Nat) (hn : 0 < n) :
    let W := Fin n → Fin 3
    let J := Fin (96 * (n + 1))
    ∃ coeff : J → Fin n → Fin 3,
      let val := fun (w : W) (j : J) => dot3 (coeff j) w
      ∀ lost : Finset J, lost.card ≤ 6 * (n + 1) →
      let stats := fun (h m : Nat) (src dst : Fin m → Fin (h + 1))
          (pos neg : J → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool) =>
        let V := Fin (h + 1)
        let valid := fun f : V → Fin 3 => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true
        let reads := fun (f : V → Fin 3) (w : W) => ∀ j, j ∉ lost →
          f (pos j) = val w j ∧ f (neg j) = -(val w j)
        let profile := fun g : V → Fin 3 => Finset.univ.filter (fun w : W =>
          ∃ f, valid f ∧ reads f w ∧ ∀ z, circ0 src dst z →
            (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)
        let profiles := (Finset.univ.filter valid).image profile
        let exact := (∀ x : V, Relation.ReflTransGen (adj0 src dst) 0 x) ∧
          (∀ f, valid f → ∃ w, reads f w) ∧ ∀ w, ∃ f, valid f ∧ reads f w
        (exact, (profiles.card, ∀ g, valid g → (profile g).card ≤ 2))
      (∃ h m src dst pos neg A, h + 1 ≤ 100000 * (n + 1) ^ 2 ∧ (stats h m src dst pos neg A).1) ∧
      ∀ h m src dst pos neg A, (stats h m src dst pos neg A).1 →
        (stats h m src dst pos neg A).2.2 ∧ 3 ^ n ≤ 2 * (stats h m src dst pos neg A).2.1 := by
  obtain ⟨coeff, hcoeff⟩ := exists_good_coeff n
  refine ⟨coeff, ?_⟩
  dsimp only
  intro lost hlost
  constructor
  · obtain ⟨h, m, src, dst, pos, neg, A, hbound, hconn, hsound, hcomp⟩ :=
      exists_small_host n hn coeff lost
    exact ⟨h, m, src, dst, pos, neg, A, hbound, hconn, hsound, hcomp⟩
  · intro h m src dst pos neg A ⟨hconn, hsound, hcomp⟩
    have hle2 : ∀ g : Fin (h + 1) → Fin 3,
        ((∀ e, g (src e) ≠ g (dst e)) ∧ ∀ x, A x (g x) = true) →
        (Finset.univ.filter (fun w : Fin n → Fin 3 =>
          ∃ f, ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
            (∀ j, j ∉ lost → f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)) ∧
            ∀ z, circ0 src dst z →
              (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)).card ≤ 2 :=
      fun g _ => profile_card_le_two coeff hcoeff lost hlost src dst pos neg A hconn hsound g
    refine ⟨hle2, ?_⟩
    let valid := fun f : Fin (h + 1) → Fin 3 => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true
    let reads := fun (f : Fin (h + 1) → Fin 3) (w : Fin n → Fin 3) => ∀ j, j ∉ lost →
      f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)
    let profile := fun g : Fin (h + 1) → Fin 3 => Finset.univ.filter (fun w : Fin n → Fin 3 =>
      ∃ f, valid f ∧ reads f w ∧ ∀ z, circ0 src dst z →
        (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)
    let profiles := (Finset.univ.filter valid).image profile
    have hcov : (Finset.univ : Finset (Fin n → Fin 3)) ⊆ profiles.biUnion id := by
      intro w _
      obtain ⟨f, hvf, hrf⟩ := hcomp w
      rw [Finset.mem_biUnion]
      refine ⟨profile f, ?_, ?_⟩
      · exact Finset.mem_image_of_mem profile (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hvf⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, f, hvf, hrf, fun _ _ => rfl⟩
    have hcard_W : (Finset.univ : Finset (Fin n → Fin 3)).card = 3 ^ n := by
      simp [Fintype.card_fun, Fintype.card_fin]
    calc 3 ^ n = (Finset.univ : Finset (Fin n → Fin 3)).card := hcard_W.symm
      _ ≤ (profiles.biUnion id).card := Finset.card_le_card hcov
      _ ≤ ∑ P ∈ profiles, P.card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ profiles, 2 := by
        apply Finset.sum_le_sum
        intro P hP
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hP
        exact hle2 g (Finset.mem_filter.mp hg).2
      _ = 2 * profiles.card := by simp [mul_comm]

theorem main_bridge :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, 0 < n →
    let W := Fin n → Fin 3
    let J := Fin (96*(n+1))
    ∃ coeff : J → Fin n → Fin 3,
      let val := fun (w : W) (j : J) => ∑ i : Fin n, coeff j i * w i
      ∀ lost : Finset J, lost.card ≤ 6*(n+1) →
      let stats := fun (h m : Nat) (src dst : Fin m → Fin (h+1))
          (pos neg : J → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool) =>
        let V := Fin (h+1)
        let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
        let valid := fun f : V → Fin 3 => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true
        let circ := fun (z : Fin m → Int) => ∀ v : V,
          (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0
        let step := fun (f : V → Fin 3) (e : Fin m) =>
          if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
        let reads := fun (f : V → Fin 3) (w : W) => ∀ j, j ∉ lost →
          f (pos j) = val w j ∧ f (neg j) = -(val w j)
        let profile := fun g : V → Fin 3 => Finset.univ.filter (fun w : W =>
          ∃ f, valid f ∧ reads f w ∧ ∀ z, circ z →
            (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
        let profiles := (Finset.univ.filter valid).image profile
        let exact := (∀ x : V, Relation.ReflTransGen adj 0 x) ∧
          (∀ f, valid f → ∃ w, reads f w) ∧ ∀ w, ∃ f, valid f ∧ reads f w
        (exact, (profiles.card, ∀ g, valid g → (profile g).card ≤ 2))
      (∃ h m src dst pos neg A, h+1 ≤ 100000*(n+1)^2 ∧ (stats h m src dst pos neg A).1) ∧
      ∀ h m src dst pos neg A, (stats h m src dst pos neg A).1 →
        (stats h m src dst pos neg A).2.2 ∧ 3^n ≤ 2*(stats h m src dst pos neg A).2.1 := by
  dsimp only
  intro n hn
  obtain ⟨coeff, hcore⟩ := main_core n hn
  dsimp only at hcore
  let W := Fin n → Fin 3
  let J := Fin (96 * (n + 1))
  refine ⟨coeff, ?_⟩
  intro lost hlost
  have hL := hcore lost hlost
  let valid0 := fun {h m : Nat} (src dst : Fin m → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool)
      (f : Fin (h + 1) → Fin 3) => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true
  let reads0 := fun {h : Nat} (pos neg : J → Fin (h + 1))
      (f : Fin (h + 1) → Fin 3) (w : W) => ∀ j, j ∉ lost →
        f (pos j) = dot3 (coeff j) w ∧ f (neg j) = -(dot3 (coeff j) w)
  let prof0 := fun {h m : Nat} (src dst : Fin m → Fin (h + 1))
      (pos neg : J → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool)
      (g : Fin (h + 1) → Fin 3) =>
    Finset.univ.filter (fun w : W =>
      ∃ f, valid0 src dst A f ∧ reads0 pos neg f w ∧ ∀ z, circ0 src dst z →
        (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e)
  let validSet0 := fun {h m : Nat} (src dst : Fin m → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool) =>
    Finset.univ.filter (valid0 src dst A)
  let profs0 := fun {h m : Nat} (src dst : Fin m → Fin (h + 1))
      (pos neg : J → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool) =>
    (validSet0 src dst A).image (prof0 src dst pos neg A)
  have hprof0_mem : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1))
      (pos neg : J → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool)
      (g : Fin (h + 1) → Fin 3) (w : W),
      w ∈ prof0 src dst pos neg A g ↔
        ∃ f, valid0 src dst A f ∧ reads0 pos neg f w ∧ ∀ z, circ0 src dst z →
          (∑ e : Fin m, z e * step0 src dst f e) = ∑ e : Fin m, z e * step0 src dst g e := by
    intro h m src dst pos neg A g w
    dsimp only [prof0]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hvs0_mem : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool)
      (f : Fin (h + 1) → Fin 3),
      f ∈ validSet0 src dst A ↔ valid0 src dst A f := by
    intro h m src dst A f
    dsimp only [validSet0]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hprofs0_mem : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1))
      (pos neg : J → Fin (h + 1)) (A : Fin (h + 1) → Fin 3 → Bool)
      (S : Finset W),
      S ∈ profs0 src dst pos neg A ↔
        ∃ g : Fin (h + 1) → Fin 3, valid0 src dst A g ∧ prof0 src dst pos neg A g = S := by
    intro h m src dst pos neg A S
    dsimp only [profs0]
    rw [Finset.mem_image]
    simp only [hvs0_mem]
  have hcirc_iff0 : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int),
      (∀ v : Fin (h + 1),
        (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (z e) 0) =
          ∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (z e) 0) ↔
      circ0 src dst z := by
    intro h m src dst z
    unfold circ0
    apply forall_congr'
    intro v
    have e1 : (∑ e : Fin m, @ite Int (src e = v) (Classical.propDecidable _) (z e) 0) =
        ∑ e : Fin m, if src e = v then z e else 0 := by
      apply Finset.sum_congr rfl; intro e _; by_cases hc : src e = v <;> simp [hc]
    have e2 : (∑ e : Fin m, @ite Int (dst e = v) (Classical.propDecidable _) (z e) 0) =
        ∑ e : Fin m, if dst e = v then z e else 0 := by
      apply Finset.sum_congr rfl; intro e _; by_cases hc : dst e = v <;> simp [hc]
    rw [e1, e2]
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hstep_eq : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) (e : Fin m),
      (if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1) = step0 src dst f e := by
    intro h m src dst f e
    by_cases hc : ((f (src e)).val + 1) % 3 = (f (dst e)).val <;> simp [step0, hc]
  have hcirc_iff : ∀ {h m : Nat} (src dst : Fin m → Fin (h + 1)) (z : Fin m → Int),
      (∀ v : Fin (h + 1),
        (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0) ↔
      circ0 src dst z := hcirc_iff0
  constructor
  · exact hL.1
  · intro h m src dst pos neg A hex
    have hres := hL.2 h m src dst pos neg A hex
    have hprof_eq : ∀ g : Fin (h + 1) → Fin 3,
        Finset.univ.filter (fun w : W =>
          ∃ f : Fin (h + 1) → Fin 3,
            ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
            (∀ j, j ∉ lost → f (pos j) = (∑ i : Fin n, coeff j i * w i) ∧
              f (neg j) = -(∑ i : Fin n, coeff j i * w i)) ∧
            ∀ z : Fin m → Int,
              (∀ v : Fin (h + 1),
                (∑ e : Fin m, if src e = v then z e else 0) =
                ∑ e : Fin m, if dst e = v then z e else 0) →
              (∑ e : Fin m, z e * if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1) =
              ∑ e : Fin m, z e * if ((g (src e)).val + 1) % 3 = (g (dst e)).val then (1 : Int) else -1) =
        prof0 src dst pos neg A g := by
      intro g
      ext w
      rw [Finset.mem_filter, hprof0_mem]
      simp only [Finset.mem_univ, true_and, valid0, reads0, dot3, hcirc_iff, hstep_eq]
    have hprofs_eq :
        ((Finset.univ.filter (fun f : Fin (h + 1) → Fin 3 =>
            (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true)).image
          (fun g => Finset.univ.filter (fun w : W =>
            ∃ f : Fin (h + 1) → Fin 3,
              ((∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true) ∧
              (∀ j, j ∉ lost → f (pos j) = (∑ i : Fin n, coeff j i * w i) ∧
                f (neg j) = -(∑ i : Fin n, coeff j i * w i)) ∧
              ∀ z : Fin m → Int,
                (∀ v : Fin (h + 1),
                  (∑ e : Fin m, if src e = v then z e else 0) =
                  ∑ e : Fin m, if dst e = v then z e else 0) →
                (∑ e : Fin m, z e * if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1) =
                ∑ e : Fin m, z e * if ((g (src e)).val + 1) % 3 = (g (dst e)).val then (1 : Int) else -1))) =
        profs0 src dst pos neg A := by
      ext S
      rw [Finset.mem_image, hprofs0_mem]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [Finset.mem_filter] at hg
        exact ⟨g, hg.2, (hprof_eq g).symm⟩
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩, hprof_eq g⟩
    constructor
    · intro g hg
      rw [hprof_eq g]
      exact hres.1 g hg
    · rw [hprofs_eq]
      exact hres.2

end

end PEqualNP.Outside.L_lib_1858_aux

open PEqualNP.Outside.L_lib_1858_aux in
theorem PEqualNP.Outside.L_lib_1858 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Fin 3
  let J := Fin (96*(n+1))
  ∃ coeff : J → Fin n → Fin 3,
    let val := fun (w : W) (j : J) => ∑ i : Fin n, coeff j i * w i
    ∀ lost : Finset J, lost.card ≤ 6*(n+1) →
    let stats := fun (h m : Nat) (src dst : Fin m → Fin (h+1))
        (pos neg : J → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool) =>
      let V := Fin (h+1)
      let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
      let valid := fun f : V → Fin 3 => (∀ e, f (src e) ≠ f (dst e)) ∧ ∀ x, A x (f x) = true
      let circ := fun (z : Fin m → Int) => ∀ v : V,
        (∑ e : Fin m, if src e = v then z e else 0) = ∑ e : Fin m, if dst e = v then z e else 0
      let step := fun (f : V → Fin 3) (e : Fin m) =>
        if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
      let reads := fun (f : V → Fin 3) (w : W) => ∀ j, j ∉ lost →
        f (pos j) = val w j ∧ f (neg j) = -(val w j)
      let profile := fun g : V → Fin 3 => Finset.univ.filter (fun w : W =>
        ∃ f, valid f ∧ reads f w ∧ ∀ z, circ z →
          (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
      let profiles := (Finset.univ.filter valid).image profile
      let exact := (∀ x : V, Relation.ReflTransGen adj 0 x) ∧
        (∀ f, valid f → ∃ w, reads f w) ∧ ∀ w, ∃ f, valid f ∧ reads f w
      (exact, (profiles.card, ∀ g, valid g → (profile g).card ≤ 2))
    (∃ h m src dst pos neg A, h+1 ≤ 100000*(n+1)^2 ∧ (stats h m src dst pos neg A).1) ∧
    ∀ h m src dst pos neg A, (stats h m src dst pos neg A).1 →
      (stats h m src dst pos neg A).2.2 ∧ 3^n ≤ 2*(stats h m src dst pos neg A).2.1 :=
  main_bridge
