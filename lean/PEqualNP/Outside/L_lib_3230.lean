import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3230

open scoped BigOperators
open Classical

/-! ### Section 1: Normalization of `Word` and `yes` -/

private abbrev Val (m : ℕ) := Fin m → Bool
private abbrev Tuple (d m : ℕ) := Fin d → Val m
private abbrev WordT (d m : ℕ) := Bool × Tuple d m

private def norm {d m : ℕ} (w : WordT d m) : Tuple d m :=
  fun i j => Bool.xor (w.2 i j) w.1

private def emb {d m : ℕ} (x : Tuple d m) : WordT d m := (false, x)

private lemma norm_emb {d m : ℕ} (x : Tuple d m) : norm (emb x) = x := by
  ext i j; simp [norm, emb]

private lemma yes_iff_norm_eq {d m : ℕ} (x y : WordT d m) (i : Fin d) :
    (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f) ↔
      norm x i = norm y i := by
  rcases x with ⟨bx, tx⟩
  rcases y with ⟨by_, ty⟩
  constructor
  · rintro ⟨f, hb, hj⟩
    ext j
    have hj' : tx i j ≠ Bool.xor (ty i j) f := hj j
    have hb' : bx ≠ Bool.xor by_ f := hb
    change Bool.xor (tx i j) bx = Bool.xor (ty i j) by_
    revert hb' hj'
    cases bx <;> cases by_ <;> cases f <;> cases (tx i j) <;> cases (ty i j) <;> decide
  · intro h
    cases bx <;> cases by_
    · refine ⟨true, by simp, fun j => ?_⟩
      have hj := congrFun h j; dsimp only [norm] at hj
      cases tx i j <;> cases ty i j <;> simp_all
    · refine ⟨false, by simp, fun j => ?_⟩
      have hj := congrFun h j; dsimp only [norm] at hj
      cases tx i j <;> cases ty i j <;> simp_all
    · refine ⟨false, by simp, fun j => ?_⟩
      have hj := congrFun h j; dsimp only [norm] at hj
      cases tx i j <;> cases ty i j <;> simp_all
    · refine ⟨true, by simp, fun j => ?_⟩
      have hj := congrFun h j; dsimp only [norm] at hj
      cases tx i j <;> cases ty i j <;> simp_all

/-! ### Section 2: Rational Bernoulli, Two-Term AM-GM, and Box-Tangent Inequality -/

private lemma bernoulli_rat {q : ℚ} (hq : -1 ≤ q) :
    ∀ n : ℕ, 1 + (n : ℚ) * q ≤ (1 + q) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 ≤ 1 + q := by linarith
    have hmul : (1 + (n : ℚ) * q) * (1 + q) ≤ (1 + q) ^ n * (1 + q) :=
      mul_le_mul_of_nonneg_right ih hpos
    have hsq : 0 ≤ (n : ℚ) * q ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg q)
    push_cast
    rw [pow_succ]
    linarith

private lemma weighted_am_gm_rat :
    ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ {u v : ℚ}, 0 ≤ u → 0 ≤ v →
      u ^ a * v ^ b ≤ (((a : ℚ) * u + (b : ℚ) * v) / ((a + b : ℕ) : ℚ)) ^ (a + b) := by
  have step1 : ∀ (a : ℕ), 1 ≤ a → ∀ {u v : ℚ}, 0 ≤ u → 0 ≤ v →
      u ^ a * v ≤ (((a : ℚ) * u + v) / ((a + 1 : ℕ) : ℚ)) ^ (a + 1) := by
    intro a ha u v hu hv
    by_cases hu0 : u = 0
    · subst hu0
      rw [zero_pow (by omega), zero_mul]
      positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      let q : ℚ := (v / u - 1) / ((a + 1 : ℕ) : ℚ)
      have ha1_pos : (0 : ℚ) < ((a + 1 : ℕ) : ℚ) := by positivity
      have hq_ge : -1 ≤ q := by
        dsimp only [q]
        rw [le_div_iff₀ ha1_pos]
        have hvu : 0 ≤ v / u := div_nonneg hv hu
        have ha_ge : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
        push_cast
        linarith
      have hbern := bernoulli_rat hq_ge (a + 1)
      have h1q : 1 + q = (((a : ℚ) * u + v) / ((a + 1 : ℕ) : ℚ)) / u := by
        dsimp only [q]
        field_simp [ne_of_gt hu_pos, ne_of_gt ha1_pos]
        push_cast; ring
      have hlhs : 1 + ((a + 1 : ℕ) : ℚ) * q = v / u := by
        dsimp only [q]
        field_simp [ne_of_gt ha1_pos]
        ring
      rw [h1q, hlhs, div_pow, div_le_div_iff₀ hu_pos (pow_pos hu_pos (a + 1))] at hbern
      have hpow : u ^ (a + 1) = u ^ a * u := pow_succ u a
      nlinarith
  intro a b ha hb
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    intro u v hu hv
    by_cases hb0 : b = 0
    · subst hb0
      simpa using step1 a ha hu hv
    · have hb1 : 1 ≤ b := by omega
      have h1 := ih a ha hb1 hu hv
      set mb : ℚ := ((a : ℚ) * u + (b : ℚ) * v) / ((a + b : ℕ) : ℚ)
      have hmb_nn : 0 ≤ mb := by dsimp only [mb]; positivity
      have h2 := step1 (a + b) (by omega) hmb_nn hv
      have hm_eq : (((a + b : ℕ) : ℚ) * mb + v) / (((a + b + 1 : ℕ) : ℚ)) =
          (((a : ℚ) * u + ((b + 1 : ℕ) : ℚ) * v) / ((a + (b + 1) : ℕ) : ℚ)) := by
        dsimp only [mb]
        have hab_pos : (((a + b : ℕ) : ℚ)) ≠ 0 := by positivity
        have hab1_pos : (((a + b + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
        have hcast : ((a + (b + 1) : ℕ) : ℚ) = ((a + b + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast]
        field_simp [hab_pos, hab1_pos]
        push_cast; ring
      rw [hm_eq] at h2
      calc u ^ a * v ^ (b + 1) = (u ^ a * v ^ b) * v := by rw [pow_succ, mul_assoc]
        _ ≤ mb ^ (a + b) * v := mul_le_mul_of_nonneg_right h1 hv
        _ ≤ _ := h2

private lemma box_weight_bound {d M L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (h2L : 2 * L ≤ M)
    (w : ℚ) (p : Fin d → ℚ)
    (hw0 : 0 ≤ w) (hwp : w ≤ ∏ i : Fin d, (p i / (L : ℚ)))
    (hp0 : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ (M : ℚ)) :
    let c : ℚ := (L : ℚ) / ((M - L : ℕ) : ℚ)
    let Y : ℚ := ∏ i : Fin d, (((M : ℚ) - p i) / ((M - L : ℕ) : ℚ))
    w * Y ≤ (1 - c) * w + c := by
  intro c Y
  have hML_pos : 1 ≤ M - L := by omega
  have hL_q : (0 : ℚ) < (L : ℚ) := by positivity
  have hML_q : (0 : ℚ) < ((M - L : ℕ) : ℚ) := by positivity
  have hc_pos : 0 < c := div_pos hL_q hML_q
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one hML_q]
    exact_mod_cast (show L ≤ M - L by omega)
  let X : ℚ := ∏ i : Fin d, (p i / (L : ℚ))
  have hX_nn : 0 ≤ X := Finset.prod_nonneg fun i _ => div_nonneg (hp0 i) (le_of_lt hL_q)
  have hY_nn : 0 ≤ Y := Finset.prod_nonneg fun i _ => div_nonneg (sub_nonneg.mpr (hpM i)) (le_of_lt hML_q)
  -- First show X * Y ≤ (1 - c) * X + c
  have hXY : X * Y ≤ (1 - c) * X + c := by
    have hcoord : ∀ i : Fin d, (p i / (L : ℚ)) ^ L * (((M : ℚ) - p i) / ((M - L : ℕ) : ℚ)) ^ (M - L) ≤ 1 := by
      intro i
      have ui_nn : 0 ≤ p i / (L : ℚ) := div_nonneg (hp0 i) (le_of_lt hL_q)
      have vi_nn : 0 ≤ ((M : ℚ) - p i) / ((M - L : ℕ) : ℚ) := div_nonneg (sub_nonneg.mpr (hpM i)) (le_of_lt hML_q)
      have ham := weighted_am_gm_rat L (M - L) hL hML_pos ui_nn vi_nn
      have hmean : ((L : ℚ) * (p i / (L : ℚ)) + ((M - L : ℕ) : ℚ) * (((M : ℚ) - p i) / ((M - L : ℕ) : ℚ))) /
          ((L + (M - L) : ℕ) : ℚ) = 1 := by
        have hadd : L + (M - L) = M := by omega
        rw [hadd]
        have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
        field_simp [ne_of_gt hL_q, ne_of_gt hML_q, hM_ne]
        ring
      rw [hmean, one_pow] at ham
      exact ham
    have hprod_le1 : X ^ L * Y ^ (M - L) ≤ 1 := by
      dsimp only [X, Y]
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      have haux : ∀ s0 : Finset (Fin d),
          ∏ i ∈ s0, (p i / (L : ℚ)) ^ L * (((M : ℚ) - p i) / ((M - L : ℕ) : ℚ)) ^ (M - L) ≤ 1 := by
        intro s0
        refine Finset.induction_on s0 (by simp) ?_
        intro i s' hi ih
        rw [Finset.prod_insert hi]
        have hnn : 0 ≤ (p i / (L : ℚ)) ^ L * (((M : ℚ) - p i) / ((M - L : ℕ) : ℚ)) ^ (M - L) :=
          mul_nonneg (pow_nonneg (div_nonneg (hp0 i) (le_of_lt hL_q)) _)
            (pow_nonneg (div_nonneg (sub_nonneg.mpr (hpM i)) (le_of_lt hML_q)) _)
        have hnn_s : 0 ≤ ∏ j ∈ s', (p j / (L : ℚ)) ^ L * (((M : ℚ) - p j) / ((M - L : ℕ) : ℚ)) ^ (M - L) :=
          Finset.prod_nonneg fun j _ => mul_nonneg (pow_nonneg (div_nonneg (hp0 j) (le_of_lt hL_q)) _)
            (pow_nonneg (div_nonneg (sub_nonneg.mpr (hpM j)) (le_of_lt hML_q)) _)
        exact mul_le_one₀ (hcoord i) hnn_s ih
      exact haux Finset.univ
    have hpow_le : (X * Y) ^ (M - L) ≤ ((1 - c) * X + c) ^ (M - L) := by
      rw [mul_pow]
      have hsplit : M - L = (M - 2 * L) + L := by omega
      have hX_split : X ^ (M - L) = X ^ (M - 2 * L) * X ^ L := by
        conv_lhs => rw [hsplit, pow_add]
      have hstepA : X ^ (M - L) * Y ^ (M - L) ≤ X ^ (M - 2 * L) := by
        rw [hX_split, mul_assoc]
        calc X ^ (M - 2 * L) * (X ^ L * Y ^ (M - L))
            ≤ X ^ (M - 2 * L) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (pow_nonneg hX_nn _)
          _ = X ^ (M - 2 * L) := mul_one _
      by_cases hM2L : M = 2 * L
      · have hc1 : c = 1 := by
          dsimp only [c]
          have : M - L = L := by omega
          rw [this, div_self (ne_of_gt hL_q)]
        have hz : M - 2 * L = 0 := by omega
        rw [hz, pow_zero] at hstepA
        rw [hc1]; simpa using hstepA
      · have hgt : 1 ≤ M - 2 * L := by omega
        have ham2 := weighted_am_gm_rat (M - 2 * L) L hgt hL hX_nn zero_le_one
        have hmean2 : (((M - 2 * L : ℕ) : ℚ) * X + (L : ℚ) * 1) / (((M - 2 * L) + L : ℕ) : ℚ) =
            (1 - c) * X + c := by
          have hsum_eq : (M - 2 * L) + L = M - L := by omega
          rw [hsum_eq]
          dsimp only [c]
          have hcast : ((M - 2 * L : ℕ) : ℚ) = ((M - L : ℕ) : ℚ) - (L : ℚ) := by
            have h1 : (M - 2 * L) + L = M - L := by omega
            have h2 : ((M - 2 * L : ℕ) : ℚ) + (L : ℚ) = ((M - L : ℕ) : ℚ) := by exact_mod_cast h1
            linarith
          rw [hcast]
          field_simp [ne_of_gt hML_q]
        rw [one_pow, mul_one, hmean2] at ham2
        have hsum_eq : (M - 2 * L) + L = M - L := by omega
        rw [hsum_eq] at ham2
        exact hstepA.trans ham2
    have h1c_nn : 0 ≤ (1 - c) * X + c := by
      have : 0 ≤ 1 - c := sub_nonneg.mpr hc_le1
      positivity
    by_contra hgt
    push_neg at hgt
    have hpow_gt : ((1 - c) * X + c) ^ (M - L) < (X * Y) ^ (M - L) :=
      pow_lt_pow_left₀ hgt h1c_nn (by omega)
    linarith
  -- Deduce w * Y ≤ (1 - c) * w + c from w ≤ X
  by_cases hYge : 1 - c ≤ Y
  · have h1 : w * (Y - (1 - c)) ≤ X * (Y - (1 - c)) :=
      mul_le_mul_of_nonneg_right hwp (sub_nonneg.mpr hYge)
    linarith
  · push_neg at hYge
    have h1 : w * (Y - (1 - c)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw0 (le_of_lt (sub_neg.mpr hYge))
    linarith

/-! ### Section 3: Upper Bound `p ≤ best` and Integrality at `p = best` -/

private lemma upper_bound_and_exact {d m s K : ℕ}
    (hd : 2 ≤ d) (hs : 0 < s) (hsm : s ≤ m) (hK : 0 < K)
    (p : ℚ)
    (send : Fin K → WordT d m → Fin (2 ^ (d * s)))
    (read : Fin K → Fin (2 ^ (d * s)) → WordT d m → Fin d → Bool)
    (hone : ∀ z x y i, (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f) →
      read z (send z x) y i = true)
    (hacc : ∀ x y, p * (K : ℚ) ≤
      ((Finset.univ.filter (fun z : Fin K => ∀ i : Fin d, read z (send z x) y i =
        decide (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f))).card : ℚ)) :
    let M : ℚ := (2 : ℚ) ^ m
    let L : ℚ := (2 : ℚ) ^ (m - s)
    let best : ℚ := ((M - L) / (M - 1)) ^ d
    p ≤ best ∧ (p = best → ∃ cnt : ℕ, best * (K : ℚ) = (cnt : ℚ)) := by
  intro M L best
  let Mn : ℕ := 2 ^ m
  let Ln : ℕ := 2 ^ (m - s)
  have hLn_pos : 1 ≤ Ln := Nat.one_le_pow _ 2 (by decide)
  have h2Ln_le : 2 * Ln ≤ Mn := by
    dsimp only [Mn, Ln]
    have : (m - s) + 1 ≤ m := by omega
    calc 2 * 2 ^ (m - s) = 2 ^ ((m - s) + 1) := by rw [pow_succ']
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) this
  have hMn_ge2 : 2 ≤ Mn := by omega
  have hM_eq : M = (Mn : ℚ) := by simp [M, Mn]
  have hL_eq : L = (Ln : ℚ) := by simp [L, Ln]
  have hVal_card : Fintype.card (Val m) = Mn := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hTuple_card : Fintype.card (Tuple d m) = Mn ^ d := by
    rw [Fintype.card_fun, hVal_card, Fintype.card_fin]
  -- Pairs of tuples differing in every coordinate
  let Diff : Finset (Tuple d m × Tuple d m) :=
    Finset.univ.filter (fun xy => ∀ i : Fin d, xy.1 i ≠ xy.2 i)
  have hDiff_card : Diff.card = Mn ^ d * (Mn - 1) ^ d := by
    have heq : Diff = Finset.univ.biUnion (fun x : Tuple d m =>
        (Fintype.piFinset (fun i : Fin d => (Finset.univ : Finset (Val m)).erase (x i))).image
          (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Fintype.mem_piFinset, Finset.mem_erase, ne_eq]
      constructor
      · intro h; exact ⟨x, y, fun i => ⟨Ne.symm (h i), trivial⟩, rfl⟩
      · rintro ⟨x', y', hy', hxy⟩
        have hx := (Prod.mk.inj hxy).1; have hy := (Prod.mk.inj hxy).2
        subst hx; subst hy
        exact fun i => Ne.symm (hy' i).1
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Tuple d m)) : Set (Tuple d m)) (fun x : Tuple d m =>
        (Fintype.piFinset (fun i : Fin d => (Finset.univ : Finset (Val m)).erase (x i))).image
          (fun y => (x, y))) := by
      intro x1 _ x2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨y1, _, rfl⟩ := hp1
      obtain ⟨y2, _, heq'⟩ := hp2
      exact hne (Prod.mk.inj heq').1.symm
    rw [heq, Finset.card_biUnion hdisj]
    have hinner : ∀ x : Tuple d m,
        ((Fintype.piFinset (fun i : Fin d => (Finset.univ : Finset (Val m)).erase (x i))).image
          (fun y => (x, y))).card = (Mn - 1) ^ d := by
      intro x
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.mk.inj h).2), Fintype.card_piFinset]
      have h1 : ∀ i : Fin d, ((Finset.univ : Finset (Val m)).erase (x i)).card = Mn - 1 := by
        intro i
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hVal_card]
      simp [h1]
    rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_const, Finset.card_univ, hTuple_card, smul_eq_mul]
  -- Bound for each seed z : Fin K
  let goodZ : Fin K → Tuple d m × Tuple d m → Prop := fun z xy =>
    ∀ i : Fin d, read z (send z (emb xy.1)) (emb xy.2) i =
      decide (∃ f : Bool, (emb xy.1).1 ≠ Bool.xor (emb xy.2).1 f ∧
        ∀ j, (emb xy.1).2 i j ≠ Bool.xor ((emb xy.2).2 i j) f)
  have hseed_bound : ∀ z : Fin K,
      ((Diff.filter (fun xy => goodZ z xy)).card : ℚ) ≤ (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
    intro z
    let F : Fin (2 ^ (d * s)) → Finset (Tuple d m) := fun u =>
      Finset.univ.filter (fun x => send z (emb x) = u)
    let P : Fin (2 ^ (d * s)) → Fin d → Finset (Val m) := fun u i =>
      (F u).image (fun x => x i)
    have hgood_sub : Diff.filter (fun xy => goodZ z xy) ⊆
        Finset.univ.biUnion (fun u : Fin (2 ^ (d * s)) =>
          (F u) ×ˢ Fintype.piFinset (fun i : Fin d => Finset.univ \ P u i)) := by
      intro ⟨x, y⟩ hxy
      obtain ⟨hdiff, hgz⟩ := Finset.mem_filter.mp hxy
      rw [Finset.mem_filter] at hdiff
      refine Finset.mem_biUnion.mpr ⟨send z (emb x), Finset.mem_univ _, ?_⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      obtain ⟨x', hx'F, hx'y⟩ := Finset.mem_image.mp hmem
      have hsend_eq : send z (emb x') = send z (emb x) := (Finset.mem_filter.mp hx'F).2
      have hyes_x' : ∃ f : Bool, (emb x').1 ≠ Bool.xor (emb y).1 f ∧
          ∀ j, (emb x').2 i j ≠ Bool.xor ((emb y).2 i j) f := by
        rw [yes_iff_norm_eq, norm_emb, norm_emb]; exact hx'y
      have htrue : read z (send z (emb x)) (emb y) i = true := by
        rw [← hsend_eq]; exact hone z (emb x') (emb y) i hyes_x'
      have hnyes : ¬ (∃ f : Bool, (emb x).1 ≠ Bool.xor (emb y).1 f ∧
          ∀ j, (emb x).2 i j ≠ Bool.xor ((emb y).2 i j) f) := by
        rw [yes_iff_norm_eq, norm_emb, norm_emb]; exact hdiff.2 i
      have hfalse : read z (send z (emb x)) (emb y) i = false := by
        have h1 := hgz i
        rw [decide_eq_false hnyes] at h1
        exact h1
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    have hcard_le_sum : ((Diff.filter (fun xy => goodZ z xy)).card : ℚ) ≤
        ∑ u : Fin (2 ^ (d * s)), ((F u).card : ℚ) * ∏ i : Fin d, ((Mn : ℚ) - ((P u i).card : ℚ)) := by
      have hnat : (Diff.filter (fun xy => goodZ z xy)).card ≤
          ∑ u : Fin (2 ^ (d * s)), (F u).card * ∏ i : Fin d, (Mn - (P u i).card) := by
        calc (Diff.filter (fun xy => goodZ z xy)).card
            ≤ (Finset.univ.biUnion (fun u : Fin (2 ^ (d * s)) =>
                (F u) ×ˢ Fintype.piFinset (fun i : Fin d => Finset.univ \ P u i))).card :=
              Finset.card_le_card hgood_sub
          _ ≤ ∑ u : Fin (2 ^ (d * s)), ((F u) ×ˢ Fintype.piFinset (fun i : Fin d => Finset.univ \ P u i)).card :=
              Finset.card_biUnion_le
          _ = ∑ u : Fin (2 ^ (d * s)), (F u).card * ∏ i : Fin d, (Mn - (P u i).card) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.card_product, Fintype.card_piFinset]
              congr 1
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hVal_card]
      have hcast : ∀ u : Fin (2 ^ (d * s)), ∀ i : Fin d, ((Mn - (P u i).card : ℕ) : ℚ) = (Mn : ℚ) - ((P u i).card : ℚ) := by
        intro u i
        have hle : (P u i).card ≤ Mn := by
          calc (P u i).card ≤ (Finset.univ : Finset (Val m)).card := Finset.card_le_univ _
            _ = Mn := hVal_card
        exact Nat.cast_sub hle
      calc ((Diff.filter (fun xy => goodZ z xy)).card : ℚ)
          ≤ ((∑ u : Fin (2 ^ (d * s)), (F u).card * ∏ i : Fin d, (Mn - (P u i).card) : ℕ) : ℚ) := by exact_mod_cast hnat
        _ = ∑ u : Fin (2 ^ (d * s)), ((F u).card : ℚ) * ∏ i : Fin d, ((Mn : ℚ) - ((P u i).card : ℚ)) := by
            push_cast
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            exact Finset.prod_congr rfl fun i _ => hcast u i
    -- Apply box_weight_bound to each u
    let c : ℚ := (Ln : ℚ) / ((Mn - Ln : ℕ) : ℚ)
    have hML_pos : (0 : ℚ) < ((Mn - Ln : ℕ) : ℚ) := by exact_mod_cast (show 0 < Mn - Ln by omega)
    have hLn_q_pos : (0 : ℚ) < (Ln : ℚ) := by positivity
    have hterm : ∀ u : Fin (2 ^ (d * s)),
        (((F u).card : ℚ) / (Ln : ℚ) ^ d) * (∏ i : Fin d, (((Mn : ℚ) - ((P u i).card : ℚ)) / ((Mn - Ln : ℕ) : ℚ))) ≤
          (1 - c) * (((F u).card : ℚ) / (Ln : ℚ) ^ d) + c := by
      intro u
      have hFu_sub : F u ⊆ Fintype.piFinset (P u) := by
        intro x hx; rw [Fintype.mem_piFinset]; intro i
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hFu_le : (F u).card ≤ ∏ i : Fin d, (P u i).card := by
        calc (F u).card ≤ (Fintype.piFinset (P u)).card := Finset.card_le_card hFu_sub
          _ = ∏ i : Fin d, (P u i).card := Fintype.card_piFinset _
      have hwp : ((F u).card : ℚ) / (Ln : ℚ) ^ d ≤ ∏ i : Fin d, (((P u i).card : ℚ) / (Ln : ℚ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hFu_le) (by positivity)
      have hpM : ∀ i, ((P u i).card : ℚ) ≤ (Mn : ℚ) := fun i => by
        have hle : (P u i).card ≤ Mn := by
          calc (P u i).card ≤ (Finset.univ : Finset (Val m)).card := Finset.card_le_univ _
            _ = Mn := hVal_card
        exact_mod_cast hle
      exact box_weight_bound (by omega) hLn_pos h2Ln_le _ _ (by positivity) hwp (fun _ => by positivity) hpM
    have hsum_F : ∑ u : Fin (2 ^ (d * s)), (F u).card = Mn ^ d := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Tuple d m)), send z (emb x) ∈ (Finset.univ : Finset (Fin (2 ^ (d * s)))) :=
        fun _ _ => Finset.mem_univ _
      have := Finset.card_eq_sum_card_fiberwise hmaps
      rw [Finset.card_univ, hTuple_card] at this
      exact this.symm
    have h2ds_Ln : (2 ^ (d * s) : ℚ) * (Ln : ℚ) ^ d = (Mn : ℚ) ^ d := by
      dsimp only [Mn, Ln]
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have : d * s + (m - s) * d = m * d := by
        have hs_le : s ≤ m := hsm
        zify [hs_le]; ring
      omega
    have hsum_W : ∑ u : Fin (2 ^ (d * s)), (((F u).card : ℚ) / (Ln : ℚ) ^ d) = (2 ^ (d * s) : ℚ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have h1 : (∑ u : Fin (2 ^ (d * s)), ((F u).card : ℚ)) = (Mn : ℚ) ^ d := by exact_mod_cast hsum_F
      rw [h1, ← div_eq_mul_inv, ← h2ds_Ln, mul_div_cancel_right₀ _ (by positivity)]
    have hnorm_sum : ∑ u : Fin (2 ^ (d * s)),
        (((F u).card : ℚ) / (Ln : ℚ) ^ d) * (∏ i : Fin d, (((Mn : ℚ) - ((P u i).card : ℚ)) / ((Mn - Ln : ℕ) : ℚ))) ≤
        (2 ^ (d * s) : ℚ) := by
      calc ∑ u : Fin (2 ^ (d * s)), (((F u).card : ℚ) / (Ln : ℚ) ^ d) * (∏ i : Fin d, (((Mn : ℚ) - ((P u i).card : ℚ)) / ((Mn - Ln : ℕ) : ℚ)))
          ≤ ∑ u : Fin (2 ^ (d * s)), ((1 - c) * (((F u).card : ℚ) / (Ln : ℚ) ^ d) + c) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = (1 - c) * (∑ u : Fin (2 ^ (d * s)), (((F u).card : ℚ) / (Ln : ℚ) ^ d)) + (2 ^ (d * s) : ℚ) * c := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
        _ = (2 ^ (d * s) : ℚ) := by rw [hsum_W]; ring
    have hscale : ∑ u : Fin (2 ^ (d * s)), ((F u).card : ℚ) * ∏ i : Fin d, ((Mn : ℚ) - ((P u i).card : ℚ)) ≤
        (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
      have hmul := mul_le_mul_of_nonneg_right hnorm_sum (show (0 : ℚ) ≤ (Ln : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d by positivity)
      have hrhs : (2 ^ (d * s) : ℚ) * ((Ln : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d) =
          (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
        rw [← mul_assoc, h2ds_Ln]
      have hlhs : (∑ u : Fin (2 ^ (d * s)), (((F u).card : ℚ) / (Ln : ℚ) ^ d) *
            (∏ i : Fin d, (((Mn : ℚ) - ((P u i).card : ℚ)) / ((Mn - Ln : ℕ) : ℚ)))) *
            ((Ln : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d) =
          ∑ u : Fin (2 ^ (d * s)), ((F u).card : ℚ) * ∏ i : Fin d, ((Mn : ℚ) - ((P u i).card : ℚ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        field_simp [ne_of_gt hLn_q_pos, ne_of_gt hML_pos]
      rwa [hlhs, hrhs] at hmul
    exact hcard_le_sum.trans hscale
  -- Double-count over z ∈ Fin K and xy ∈ Diff
  let scoreXY : Tuple d m × Tuple d m → ℕ := fun xy =>
    (Finset.univ.filter (fun z : Fin K => goodZ z xy)).card
  have hswap : (∑ xy ∈ Diff, scoreXY xy) = ∑ z : Fin K, (Diff.filter (fun xy => goodZ z xy)).card := by
    dsimp only [scoreXY]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : (∑ xy ∈ Diff, (scoreXY xy : ℚ)) ≤ (K : ℚ) * (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
    have h1 : (∑ xy ∈ Diff, (scoreXY xy : ℚ)) = ∑ z : Fin K, ((Diff.filter (fun xy => goodZ z xy)).card : ℚ) := by
      exact_mod_cast hswap
    rw [h1]
    calc ∑ z : Fin K, ((Diff.filter (fun xy => goodZ z xy)).card : ℚ)
        ≤ ∑ _z : Fin K, (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := Finset.sum_le_sum fun z _ => hseed_bound z
      _ = (K : ℚ) * (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hxy_ge : ∀ xy ∈ Diff, p * (K : ℚ) ≤ (scoreXY xy : ℚ) := by
    intro ⟨x, y⟩ _
    exact hacc (emb x) (emb y)
  have hDiff_pos : 0 < Diff.card := by
    rw [hDiff_card]; exact mul_pos (pow_pos (by omega) d) (pow_pos (by omega) d)
  have hbest_eq : best * (K : ℚ) * (Diff.card : ℚ) = (K : ℚ) * (Mn : ℚ) ^ d * ((Mn - Ln : ℕ) : ℚ) ^ d := by
    dsimp only [best]
    rw [hDiff_card, hM_eq, hL_eq]
    have hsub1 : (Mn : ℚ) - (Ln : ℚ) = ((Mn - Ln : ℕ) : ℚ) := (Nat.cast_sub (by omega : Ln ≤ Mn)).symm
    have hsub2 : (Mn : ℚ) - 1 = ((Mn - 1 : ℕ) : ℚ) := by
      have : (1 : ℚ) = ((1 : ℕ) : ℚ) := rfl
      rw [this, ← Nat.cast_sub (by omega : 1 ≤ Mn)]
    have hMn1_ne : ((Mn - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 1 ≤ Mn - 1 := by omega
      positivity
    push_cast
    rw [hsub1, hsub2, div_pow]
    field_simp [hMn1_ne]
  have hp_le_best : p ≤ best := by
    have hsum_ge : (Diff.card : ℚ) * (p * (K : ℚ)) ≤ ∑ xy ∈ Diff, (scoreXY xy : ℚ) := by
      calc (Diff.card : ℚ) * (p * (K : ℚ)) = ∑ _xy ∈ Diff, (p * (K : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ xy ∈ Diff, (scoreXY xy : ℚ) := Finset.sum_le_sum hxy_ge
    have htot : p * (K : ℚ) * (Diff.card : ℚ) ≤ best * (K : ℚ) * (Diff.card : ℚ) := by
      rw [hbest_eq]
      linarith
    have hKD_pos : (0 : ℚ) < (K : ℚ) * (Diff.card : ℚ) := by positivity
    nlinarith
  refine ⟨hp_le_best, fun hp_eq => ?_⟩
  subst hp_eq
  obtain ⟨xy0, hxy0⟩ := Finset.card_pos.mp hDiff_pos
  refine ⟨scoreXY xy0, ?_⟩
  by_contra hne
  have hlt : best * (K : ℚ) < (scoreXY xy0 : ℚ) := lt_of_le_of_ne (hxy_ge xy0 hxy0) hne
  have hsum_gt : best * (K : ℚ) * (Diff.card : ℚ) < ∑ xy ∈ Diff, (scoreXY xy : ℚ) := by
    have h1 : ∑ _xy ∈ Diff, (best * (K : ℚ)) < ∑ xy ∈ Diff, (scoreXY xy : ℚ) :=
      Finset.sum_lt_sum hxy_ge ⟨xy0, hxy0, hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  linarith

/-! ### Section 4: Divisibility `period ^ d ∣ K` -/

private lemma gcd_two_pow_sub_one : ∀ a b : ℕ, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  intro a b
  have aux : ∀ n a b : ℕ, a + b ≤ n → Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    | succ n ih =>
      intro a b hab
      by_cases ha0 : a = 0
      · subst ha0; simp
      · by_cases hb0 : b = 0
        · subst hb0; simp
        · by_cases hle : a ≤ b
          · by_cases heq : a = b
            · subst heq; simp
            · have hlt : a < b := by omega
              have hident : 2 ^ b - 1 = (2 ^ a - 1) * 2 ^ (b - a) + (2 ^ (b - a) - 1) := by
                have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
                have h2 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by decide)
                have hmul : (2 ^ a - 1) * 2 ^ (b - a) = 2 ^ b - 2 ^ (b - a) := by
                  rw [Nat.sub_mul, ← pow_add, Nat.add_sub_of_le hle, one_mul]
                have hle_pow : 2 ^ (b - a) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                omega
              have hgcd1 : Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ a - 1) (2 ^ (b - a) - 1) := by
                rw [hident, Nat.gcd_comm, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
              have hgcd2 : Nat.gcd a b = Nat.gcd a (b - a) := by
                have hb_eq : b = a * 1 + (b - a) := by omega
                conv_lhs => rw [hb_eq, Nat.gcd_comm, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
              rw [hgcd1, hgcd2]
              exact ih a (b - a) (by omega)
          · rw [Nat.gcd_comm, Nat.gcd_comm a b]
            have hle' : b ≤ a := by omega
            have hlt : b < a := by omega
            have hident : 2 ^ a - 1 = (2 ^ b - 1) * 2 ^ (a - b) + (2 ^ (a - b) - 1) := by
              have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
              have h2 : 1 ≤ 2 ^ (a - b) := Nat.one_le_pow (a - b) 2 (by decide)
              have hmul : (2 ^ b - 1) * 2 ^ (a - b) = 2 ^ a - 2 ^ (a - b) := by
                rw [Nat.sub_mul, ← pow_add, Nat.add_sub_of_le hle', one_mul]
              have hle_pow : 2 ^ (a - b) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              omega
            have hgcd1 : Nat.gcd (2 ^ b - 1) (2 ^ a - 1) = Nat.gcd (2 ^ b - 1) (2 ^ (a - b) - 1) := by
              rw [hident, Nat.gcd_comm, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
            have hgcd2 : Nat.gcd b a = Nat.gcd b (a - b) := by
              have ha_eq : a = b * 1 + (a - b) := by omega
              conv_lhs => rw [ha_eq, Nat.gcd_comm, Nat.gcd_mul_left_add_left, Nat.gcd_comm]
            rw [hgcd1, hgcd2]
            exact ih b (a - b) (by omega)
  exact aux (a + b) a b (le_refl _)

private lemma period_dvd_of_exact {d m s K cnt : ℕ}
    (hs : 0 < s) (hsm : s ≤ m)
    (heq : (((2 : ℚ) ^ m - (2 : ℚ) ^ (m - s)) / ((2 : ℚ) ^ m - 1)) ^ d * (K : ℚ) = (cnt : ℚ)) :
    ((2 ^ m - 1) / (2 ^ (Nat.gcd m s) - 1)) ^ d ∣ K := by
  let g := Nat.gcd m s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hs
  have h2g1_pos : 0 < 2 ^ g - 1 := by
    have : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg_pos
    omega
  let num1 := 2 ^ m - 2 ^ (m - s)
  let den1 := 2 ^ m - 1
  have hnum_fac : num1 = 2 ^ (m - s) * (2 ^ s - 1) := by
    dsimp only [num1]
    have hpow : 2 ^ (m - s) * 2 ^ s = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hsm]
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    rw [Nat.mul_sub_left_distrib, hpow, mul_one]
  have hcop2 : Nat.Coprime (2 ^ (m - s)) den1 := by
    have hodd : Nat.Coprime 2 den1 := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have hm_pos : 1 ≤ m := by omega
      have hpow2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have hge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      obtain ⟨a, ha⟩ := hdvd
      obtain ⟨b, hb⟩ := hpow2
      dsimp only [den1] at ha
      omega
    exact hodd.pow_left (m - s)
  have hgcd_eq : Nat.gcd num1 den1 = 2 ^ g - 1 := by
    rw [hnum_fac, hcop2.gcd_mul_left_cancel, Nat.gcd_comm, gcd_two_pow_sub_one]
  let qNum := num1 / (2 ^ g - 1)
  let period := den1 / (2 ^ g - 1)
  have hdvd_num : (2 ^ g - 1) ∣ num1 := hgcd_eq ▸ Nat.gcd_dvd_left num1 den1
  have hdvd_den : (2 ^ g - 1) ∣ den1 := hgcd_eq ▸ Nat.gcd_dvd_right num1 den1
  have hcop_qp : Nat.Coprime qNum period := by
    dsimp only [qNum, period]
    rw [← hgcd_eq]
    exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_eq]; exact h2g1_pos)
  have hnum_mul : qNum * (2 ^ g - 1) = num1 := Nat.div_mul_cancel hdvd_num
  have hden_mul : period * (2 ^ g - 1) = den1 := Nat.div_mul_cancel hdvd_den
  have hden1_pos : 0 < den1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [den1]; omega
  -- Rewrite rational equation into natural equation
  have hrat_num : (2 : ℚ) ^ m - (2 : ℚ) ^ (m - s) = (num1 : ℚ) := by
    dsimp only [num1]
    have hle : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (Nat.cast_sub (R := ℚ) hle).symm
  have hrat_den : (2 : ℚ) ^ m - 1 = (den1 : ℚ) := by
    dsimp only [den1]
    have hle : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h := Nat.cast_sub (R := ℚ) hle
    simpa using h.symm
  rw [hrat_num, hrat_den] at heq
  have hper_pos : 0 < period := by
    by_contra h0
    have h0' : period = 0 := Nat.eq_zero_of_not_pos h0
    have hmul0 : den1 = 0 := by rw [← hden_mul, h0', zero_mul]
    omega
  have hfrac : (num1 : ℚ) / (den1 : ℚ) = (qNum : ℚ) / (period : ℚ) := by
    have hp_ne : (period : ℚ) ≠ 0 := by positivity
    have hd_ne : (den1 : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hd_ne hp_ne]
    exact_mod_cast (by
      calc num1 * period = (qNum * (2 ^ g - 1)) * period := by rw [hnum_mul]
        _ = qNum * (period * (2 ^ g - 1)) := by ring
        _ = qNum * den1 := by rw [hden_mul])
  rw [hfrac, div_pow] at heq
  have hp_pow_ne : ((period : ℚ) ^ d) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff hp_pow_ne] at heq
  have hnat_eq : qNum ^ d * K = cnt * period ^ d := by exact_mod_cast heq
  have hdvd_prod : period ^ d ∣ qNum ^ d * K := ⟨cnt, by rw [hnat_eq, mul_comm]⟩
  exact (hcop_qp.pow d d).symm.dvd_of_dvd_mul_left hdvd_prod

/-! ### Section 5: Finite-Field Spread Construction `period ^ d ∣ K → feasible best` -/

private lemma exists_1d_scheme {m s : ℕ} (hs : 0 < s) (hsm : s ≤ m) :
    let g := Nat.gcd m s
    let period := (2 ^ m - 1) / (2 ^ g - 1)
    let c1 := period * (2 ^ m - 2 ^ (m - s)) / (2 ^ m - 1)
    0 < period ∧
    c1 * (2 ^ m - 1) = period * (2 ^ m - 2 ^ (m - s)) ∧
    ∃ send1 : Fin period → Val m → Fin (2 ^ s),
      ∀ a b : Val m, a ≠ b →
        (Finset.univ.filter (fun t : Fin period => send1 t a ≠ send1 t b)).card = c1 := by
  intro g period c1
  have hm_pos : 1 ≤ m := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hs
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right m s
  have h2g1_dvd : (2 ^ g - 1) ∣ (2 ^ m - 1) := by
    have := gcd_two_pow_sub_one m g
    rw [Nat.gcd_eq_right hg_dvd_m] at this
    exact this ▸ Nat.gcd_dvd_left _ _
  have h2g1_pos : 0 < 2 ^ g - 1 := by
    have : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide : 0 < 2) hg_pos
    omega
  have hper_mul : period * (2 ^ g - 1) = 2 ^ m - 1 := Nat.div_mul_cancel h2g1_dvd
  have h2m1_pos : 0 < 2 ^ m - 1 := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm_pos
    omega
  have hper_pos : 0 < period := by
    by_contra h0
    have h0' : period = 0 := Nat.eq_zero_of_not_pos h0
    have hmul0 : 2 ^ m - 1 = 0 := by rw [← hper_mul, h0', zero_mul]
    omega
  have hg_dvd_ms : g ∣ (m - s) := Nat.dvd_sub hg_dvd_m hg_dvd_s
  have h2g1_dvd_L1 : (2 ^ g - 1) ∣ (2 ^ (m - s) - 1) := by
    by_cases hms0 : m - s = 0
    · rw [hms0]; simp
    · have := gcd_two_pow_sub_one (m - s) g
      rw [Nat.gcd_eq_right hg_dvd_ms] at this
      exact this ▸ Nat.gcd_dvd_left _ _
  let col1 := (2 ^ (m - s) - 1) / (2 ^ g - 1)
  have hcol_mul : col1 * (2 ^ g - 1) = 2 ^ (m - s) - 1 := Nat.div_mul_cancel h2g1_dvd_L1
  have hcol_le_per : col1 ≤ period := by
    have hle : 2 ^ (m - s) - 1 ≤ 2 ^ m - 1 := by
      have : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.div_le_div_right hle
  have hc1_eq : c1 = period - col1 := by
    have hdiff_mul : (period - col1) * (2 ^ g - 1) = 2 ^ m - 2 ^ (m - s) := by
      rw [Nat.sub_mul, hper_mul, hcol_mul]
      have h1 : 1 ≤ 2 ^ (m - s) := Nat.one_le_pow _ 2 (by decide)
      have h2 : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    dsimp only [c1]
    have hprod : period * (2 ^ m - 2 ^ (m - s)) = (period - col1) * (2 ^ m - 1) := by
      calc period * (2 ^ m - 2 ^ (m - s))
          = period * ((period - col1) * (2 ^ g - 1)) := by rw [hdiff_mul]
        _ = (period - col1) * (period * (2 ^ g - 1)) := by ring
        _ = (period - col1) * (2 ^ m - 1) := by rw [hper_mul]
    rw [hprod, Nat.mul_div_cancel _ h2m1_pos]
  have hc1_mul : c1 * (2 ^ m - 1) = period * (2 ^ m - 2 ^ (m - s)) := by
    rw [hc1_eq]
    have hdiff_mul : (period - col1) * (2 ^ g - 1) = 2 ^ m - 2 ^ (m - s) := by
      rw [Nat.sub_mul, hper_mul, hcol_mul]
      have h1 : 1 ≤ 2 ^ (m - s) := Nat.one_le_pow _ 2 (by decide)
      have h2 : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc (period - col1) * (2 ^ m - 1)
        = (period - col1) * (period * (2 ^ g - 1)) := by rw [hper_mul]
      _ = period * ((period - col1) * (2 ^ g - 1)) := by ring
      _ = period * (2 ^ m - 2 ^ (m - s)) := by rw [hdiff_mul]
  refine ⟨hper_pos, hc1_mul, ?_⟩
  -- Finite field F = GaloisField 2 m
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  have hF_natcard : Nat.card F = 2 ^ m := GaloisField.card 2 m (by omega)
  haveI : Finite F := Nat.finite_of_card_ne_zero (by rw [hF_natcard]; positivity)
  letI : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, hF_natcard]
  have htwo_zero : (2 : F) = 0 := by
    have h1 : (2 : ZMod 2) = 0 := rfl
    have h2 : algebraMap (ZMod 2) F (2 : ZMod 2) = 2 := map_ofNat _ 2
    rw [← h2, h1, map_zero]
  have hadd_self : ∀ x : F, x + x = 0 := fun x => by
    calc x + x = 2 * x := (two_mul x).symm
      _ = 0 := by rw [htwo_zero, zero_mul]
  have hchar2_neg : ∀ x : F, -x = x := fun x =>
    neg_eq_iff_add_eq_zero.mpr (hadd_self x)
  have hfrob_pow : ∀ (k : ℕ) (x y : F), (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      have hsq : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
        calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 := by rw [htwo_zero, zero_mul, add_zero]
      exact hsq _ _
  -- Cyclic generator γ of Fˣ
  obtain ⟨γ, hγ_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hFx_card : Fintype.card Fˣ = 2 ^ m - 1 := by rw [Fintype.card_units, hF_card]
  have hγ_ord : orderOf γ = 2 ^ m - 1 := by
    rw [← hFx_card, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hγ_gen]
  have hγ_bij : Function.Bijective (fun idx : Fin (2 ^ m - 1) => γ ^ idx.val) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, hFx_card]⟩
    intro i j hij
    have aux : ∀ a b, a ≤ b → b < 2 ^ m - 1 → γ ^ a = γ ^ b → a = b := by
      intro a b hab hb he
      have h1 : γ ^ (b - a) = 1 := by
        apply mul_left_cancel (a := γ ^ a)
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one]; exact he.symm
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hγ_ord] at hdvd
      have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    rcases le_total i.val j.val with h | h
    · exact Fin.ext (aux i.val j.val h j.isLt hij)
    · exact Fin.ext (aux j.val i.val h i.isLt hij.symm).symm
  -- Subfield Kset = { x : F | x ^ (2 ^ g) = x }
  let Kset : Finset F := Finset.univ.filter (fun x : F => x ^ (2 ^ g) = x)
  have hK_zero : (0 : F) ∈ Kset := by
    simp [Kset, zero_pow (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) g))]
  have hK_one : (1 : F) ∈ Kset := by simp [Kset]
  have hK_add : ∀ x ∈ Kset, ∀ y ∈ Kset, x + y ∈ Kset := fun x hx y hy => by
    simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    rw [hfrob_pow, hx, hy]
  have hK_mul : ∀ x ∈ Kset, ∀ y ∈ Kset, x * y ∈ Kset := fun x hx y hy => by
    simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    rw [mul_pow, hx, hy]
  have hK_inv : ∀ x ∈ Kset, x⁻¹ ∈ Kset := fun x hx => by
    simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [inv_pow, hx]
  have hK_units_iff : ∀ idx : Fin (2 ^ m - 1),
      ((γ ^ idx.val : Fˣ) : F) ∈ Kset ↔ period ∣ idx.val := by
    intro idx
    simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpow_split : 2 ^ g = (2 ^ g - 1) + 1 := by omega
    have hu_ne : ((γ ^ idx.val : Fˣ) : F) ≠ 0 := Units.ne_zero _
    have hiff1 : ((γ ^ idx.val : Fˣ) : F) ^ (2 ^ g) = ((γ ^ idx.val : Fˣ) : F) ↔
        (γ ^ idx.val) ^ (2 ^ g - 1) = 1 := by
      conv_lhs => rw [hpow_split, pow_succ]
      constructor
      · intro h
        have h1 : ((γ ^ idx.val : Fˣ) : F) ^ (2 ^ g - 1) = 1 :=
          mul_right_cancel₀ hu_ne (by simpa using h)
        ext; simpa using h1
      · intro h
        rw [← Units.val_pow_eq_pow_val, h, Units.val_one, one_mul]
    rw [hiff1, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hγ_ord]
    let iv := idx.val
    change (2 ^ m - 1) ∣ iv * (2 ^ g - 1) ↔ period ∣ iv
    rw [← hper_mul]
    exact Nat.mul_dvd_mul_iff_right h2g1_pos
  have hK_card : Kset.card = 2 ^ g := by
    have hsplit : Kset = insert (0 : F) ((Finset.range (2 ^ g - 1)).image (fun k => ((γ ^ (k * period) : Fˣ) : F))) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      by_cases hx0 : x = 0
      · subst hx0; simp [hK_zero]
      · simp only [hx0, false_or]
        obtain ⟨idx, hidx⟩ := hγ_bij.2 (Units.mk0 x hx0)
        have hx_eq : x = ((γ ^ idx.val : Fˣ) : F) := by
          have := congrArg (fun u : Fˣ => (u : F)) hidx
          simpa using this.symm
        rw [hx_eq, hK_units_iff idx]
        constructor
        · rintro ⟨k, hk⟩
          have hk_lt : k < 2 ^ g - 1 := by
            let iv := idx.val
            have hilt : iv < 2 ^ m - 1 := idx.isLt
            have hk' : iv = period * k := hk
            rw [← hper_mul, hk', Nat.mul_comm period k, Nat.mul_comm period (2 ^ g - 1)] at hilt
            exact Nat.lt_of_mul_lt_mul_right hilt
          refine ⟨k, hk_lt, ?_⟩
          rw [Nat.mul_comm, ← hk]
        · rintro ⟨k, hk_lt, hval⟩
          have hlt_tot : k * period < 2 ^ m - 1 := by
            rw [← hper_mul, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hk_lt hper_pos
          have hu_eq : γ ^ (k * period) = γ ^ idx.val := Units.ext hval
          have hidx_eq : (⟨k * period, hlt_tot⟩ : Fin (2 ^ m - 1)) = idx := hγ_bij.1 hu_eq
          have hveq : k * period = idx.val := congrArg Fin.val hidx_eq
          exact ⟨k, by rw [← hveq, Nat.mul_comm]⟩
    have h0_not : (0 : F) ∉ (Finset.range (2 ^ g - 1)).image (fun k => ((γ ^ (k * period) : Fˣ) : F)) := by
      intro hm
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
      exact Units.ne_zero _ hk
    have hinj_k : Set.InjOn (fun k => ((γ ^ (k * period) : Fˣ) : F)) (Finset.range (2 ^ g - 1)) := by
      intro k1 hk1 k2 hk2 he
      rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
      have hlt1 : k1 * period < 2 ^ m - 1 := by rw [← hper_mul, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hk1 hper_pos
      have hlt2 : k2 * period < 2 ^ m - 1 := by rw [← hper_mul, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hk2 hper_pos
      have hf := hγ_bij.1 (show γ ^ (⟨k1 * period, hlt1⟩ : Fin (2 ^ m - 1)).val = γ ^ (⟨k2 * period, hlt2⟩ : Fin (2 ^ m - 1)).val from Units.ext he)
      have hv : k1 * period = k2 * period := congrArg Fin.val hf
      exact Nat.eq_of_mul_eq_mul_right hper_pos hv
    rw [hsplit, Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hinj_k, Finset.card_range]
    omega
  -- Inductively build Kset-subspace W of F of size 2 ^ (m - s)
  let r := (m - s) / g
  have hgr : g * r = m - s := Nat.mul_div_cancel' hg_dvd_ms
  have hex_W : ∀ t ≤ r, ∃ W : Finset F,
      (0 : F) ∈ W ∧
      (∀ a ∈ W, ∀ b ∈ W, a + b ∈ W) ∧
      (∀ c ∈ Kset, ∀ w ∈ W, c * w ∈ W) ∧
      W.card = 2 ^ (g * t) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨{0}, by simp, fun a ha b hb => ?_, fun c _ w hw => ?_, by simp⟩
      · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; simp
      · rw [Finset.mem_singleton.mp hw]; simp
    | succ t ih =>
      intro htr
      obtain ⟨Wt, hW0, hWadd, hWsmul, hWcard⟩ := ih (by omega)
      have hlt_F : Wt.card < (Finset.univ : Finset F).card := by
        rw [hWcard, Finset.card_univ, hF_card]
        have h1 : g * (t + 1) ≤ m - s := by rw [← hgr]; exact Nat.mul_le_mul_left g htr
        have h2 : g * t + g ≤ m - s := by simpa [Nat.mul_succ] using h1
        have : g * t < m := by omega
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) this
      have hnot_univ : ¬ (Finset.univ ⊆ Wt) := fun hsub => not_le_of_gt hlt_F (Finset.card_le_card hsub)
      rw [Finset.not_subset] at hnot_univ
      obtain ⟨v, _, hv_not⟩ := hnot_univ
      let Wnext := (Wt ×ˢ Kset).image (fun wk => wk.1 + wk.2 * v)
      have hinj : Set.InjOn (fun wk : F × F => wk.1 + wk.2 * v) ↑(Wt ×ˢ Kset) := by
        rintro ⟨w1, c1⟩ h1 ⟨w2, c2⟩ h2 heq
        rw [Finset.mem_coe, Finset.mem_product] at h1 h2
        obtain ⟨hw1, hc1⟩ := h1
        obtain ⟨hw2, hc2⟩ := h2
        by_cases hc : c1 = c2
        · subst hc
          exact Prod.ext (add_right_cancel heq) rfl
        · exfalso
          have hcdiff_ne : c1 + c2 ≠ 0 := by
            intro h0
            have : c1 = -c2 := eq_neg_of_add_eq_zero_left h0
            rw [hchar2_neg] at this
            exact hc this
          have hcv_eq : (c1 + c2) * v = w1 + w2 := by
            calc (c1 + c2) * v = c1 * v + c2 * v := add_mul c1 c2 v
              _ = c1 * v - c2 * v := by rw [sub_eq_add_neg, hchar2_neg]
              _ = w2 - w1 := by linear_combination heq
              _ = w1 + w2 := by rw [sub_eq_add_neg, hchar2_neg, add_comm]
          have hcinv_mem : (c1 + c2)⁻¹ ∈ Kset := hK_inv _ (hK_add _ hc1 _ hc2)
          have hv_eq : v = (c1 + c2)⁻¹ * (w1 + w2) := by
            rw [← hcv_eq, inv_mul_cancel_left₀ hcdiff_ne]
          rw [hv_eq] at hv_not
          exact hv_not (hWsmul _ hcinv_mem _ (hWadd _ hw1 _ hw2))
      refine ⟨Wnext, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨hW0, hK_zero⟩, by simp⟩
      · intro x hx y hy
        obtain ⟨⟨w1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨w2, c2⟩, h2, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hw1, hc1⟩ := Finset.mem_product.mp h1
        obtain ⟨hw2, hc2⟩ := Finset.mem_product.mp h2
        refine Finset.mem_image.mpr ⟨(w1 + w2, c1 + c2),
          Finset.mem_product.mpr ⟨hWadd _ hw1 _ hw2, hK_add _ hc1 _ hc2⟩, by ring⟩
      · intro c hc x hx
        obtain ⟨⟨w1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hw1, hc1⟩ := Finset.mem_product.mp h1
        refine Finset.mem_image.mpr ⟨(c * w1, c * c1),
          Finset.mem_product.mpr ⟨hWsmul _ hc _ hw1, hK_mul _ hc _ hc1⟩, by ring⟩
      · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hWcard, hK_card, ← pow_add]
        congr 1
  obtain ⟨W, hW0, hWadd, hWsmul, hWcard⟩ := hex_W r (le_refl r)
  rw [hgr] at hWcard
  -- Cosets of W partition F into 2 ^ s blocks
  let coset : F → Finset F := fun x => W.image (fun w => x + w)
  have hcoset_eq_iff : ∀ x y : F, coset x = coset y ↔ x + y ∈ W := by
    intro x y
    constructor
    · intro heq
      have hy_in : y ∈ coset y := Finset.mem_image.mpr ⟨0, hW0, add_zero y⟩
      rw [← heq] at hy_in
      obtain ⟨w, hw, hxwy⟩ := Finset.mem_image.mp hy_in
      have hxy_w : x + y = w := by
        rw [← hxwy, ← add_assoc, hadd_self x, zero_add]
      rwa [hxy_w]
    · intro hxy
      ext z
      simp only [coset, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(x + y) + w, hWadd _ hxy _ hw, ?_⟩
        calc y + ((x + y) + w) = (y + y) + x + w := by ring
          _ = 0 + x + w := by rw [hadd_self y]
          _ = x + w := by simp
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(x + y) + w, hWadd _ hxy _ hw, ?_⟩
        calc x + ((x + y) + w) = (x + x) + y + w := by ring
          _ = 0 + y + w := by rw [hadd_self x]
          _ = y + w := by simp
  let Cosets : Finset (Finset F) := Finset.univ.image coset
  have hCosets_card : Cosets.card = 2 ^ s := by
    have hdisj : Set.PairwiseDisjoint (Cosets : Set (Finset F)) id := by
      intro C1 hC1 C2 hC2 hne
      rw [Finset.mem_coe, Finset.mem_image] at hC1 hC2
      obtain ⟨x, _, rfl⟩ := hC1
      obtain ⟨y, _, rfl⟩ := hC2
      rw [Function.onFun, Function.id_def, Finset.disjoint_left]
      intro z hzx hzy
      obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hzx
      obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp hzy
      apply hne
      rw [hcoset_eq_iff]
      have hxy : x + y = w1 + w2 := by
        calc x + y = x + ((x + w1) + w2) := by
              have : y = (x + w1) + w2 := by
                calc y = y + (w2 + w2) := by rw [hadd_self w2, add_zero]
                  _ = (y + w2) + w2 := by ring
                  _ = (x + w1) + w2 := by rw [← heq]
              rw [this]
          _ = (x + x) + (w1 + w2) := by ring
          _ = w1 + w2 := by rw [hadd_self x, zero_add]
      rw [hxy]; exact hWadd _ hw1 _ hw2
    have hbiUnion : Cosets.biUnion id = Finset.univ := by
      ext z
      simp only [Cosets, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      exact ⟨coset z, ⟨z, rfl⟩, Finset.mem_image.mpr ⟨0, hW0, add_zero z⟩⟩
    have hmul : Cosets.card * 2 ^ (m - s) = 2 ^ m := by
      have h1 := congrArg Finset.card hbiUnion
      rw [Finset.card_biUnion hdisj, Finset.card_univ, hF_card] at h1
      have hcc : ∀ C ∈ Cosets, C.card = 2 ^ (m - s) := by
        intro C hC
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
        rw [Finset.card_image_of_injective _ (add_right_injective x), hWcard]
      dsimp only [id] at h1
      rw [Finset.sum_congr rfl hcc, Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hpow : 2 ^ s * 2 ^ (m - s) = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hsm]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) (hmul.trans hpow.symm)
  let cEquiv : Cosets ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCosets_card])
  let vEquiv : Val m ≃ F := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hF_card])
  let send1 : Fin period → Val m → Fin (2 ^ s) := fun t a =>
    let x : F := (((γ ^ t.val)⁻¹ : Fˣ) : F) * vEquiv a
    cEquiv ⟨coset x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  refine ⟨send1, fun a b hab => ?_⟩
  let u : F := vEquiv a + vEquiv b
  have hu_ne : u ≠ 0 := by
    intro h0
    have heq : vEquiv a = vEquiv b := by
      have : vEquiv a = -vEquiv b := eq_neg_of_add_eq_zero_left h0
      rwa [hchar2_neg] at this
    exact hab (vEquiv.injective heq)
  -- send1 t a = send1 t b ↔ ((γ ^ t.val)⁻¹ : F) * u ∈ W \ {0}
  let Wnz := W.erase 0
  have hWnz_card : Wnz.card = 2 ^ (m - s) - 1 := by
    rw [Finset.card_erase_of_mem hW0, hWcard]
  let collSet := Finset.univ.filter (fun t : Fin period => send1 t a = send1 t b)
  -- Bijection between collSet × Fin (2 ^ g - 1) and Wnz via (t, k) ↦ ((γ ^ (t + k * period))⁻¹)⁻¹? Wait:
  -- send1 t a = send1 t b ↔ (γ ^ t)⁻¹ * u ∈ Wnz ↔ ∃ w ∈ Wnz, w = (γ ^ t)⁻¹ * u.
  -- If (t, k) ∈ collSet × Fin (2 ^ g - 1), let κ = (γ ^ (k * period) : Fˣ) ∈ Kset, then
  -- κ * ((γ ^ t)⁻¹ * u) ∈ Wnz, and κ * (γ ^ t)⁻¹ = (γ ^ t * (γ ^ (k * period))⁻¹)⁻¹!
  -- Even simpler: map (t, k) : collSet × Fin (2 ^ g - 1) ↦ ((γ ^ (t.1.val + k.val * period))⁻¹ : Fˣ) * u !!
  let ψ : collSet × Fin (2 ^ g - 1) → F := fun tk =>
    ((((γ ^ (tk.1.1.val + tk.2.val * period))⁻¹ : Fˣ) : F)) * u
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨t1, ht1⟩, k1⟩ ⟨⟨t2, ht2⟩, k2⟩ heq
    dsimp only [ψ] at heq
    have hu_cancel := mul_right_cancel₀ hu_ne heq
    have hunit_eq : (γ ^ (t1.val + k1.val * period))⁻¹ = (γ ^ (t2.val + k2.val * period))⁻¹ :=
      Units.ext hu_cancel
    have hpow_eq : γ ^ (t1.val + k1.val * period) = γ ^ (t2.val + k2.val * period) := inv_inj.mp hunit_eq
    have hlt1 : t1.val + k1.val * period < 2 ^ m - 1 := by
      have h1 := t1.isLt; have h2 := k1.isLt
      have : (k1.val + 1) * period ≤ (2 ^ g - 1) * period := Nat.mul_le_mul_right period (by omega)
      rw [Nat.add_one_mul, Nat.mul_comm (2 ^ g - 1) period, hper_mul] at this
      omega
    have hlt2 : t2.val + k2.val * period < 2 ^ m - 1 := by
      have h1 := t2.isLt; have h2 := k2.isLt
      have : (k2.val + 1) * period ≤ (2 ^ g - 1) * period := Nat.mul_le_mul_right period (by omega)
      rw [Nat.add_one_mul, Nat.mul_comm (2 ^ g - 1) period, hper_mul] at this
      omega
    have hfin := hγ_bij.1 (show γ ^ (⟨t1.val + k1.val * period, hlt1⟩ : Fin (2 ^ m - 1)).val =
      γ ^ (⟨t2.val + k2.val * period, hlt2⟩ : Fin (2 ^ m - 1)).val from hpow_eq)
    have hval : t1.val + k1.val * period = t2.val + k2.val * period := congrArg Fin.val hfin
    have ht_eq : t1.val = t2.val := by
      have hm1 : (t1.val + k1.val * period) % period = t1.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t1.isLt]
      have hm2 : (t2.val + k2.val * period) % period = t2.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t2.isLt]
      rw [← hm1, ← hm2, hval]
    have hk_eq : k1.val = k2.val := by
      rw [ht_eq] at hval
      exact Nat.eq_of_mul_eq_mul_right hper_pos (Nat.add_left_cancel hval)
    exact Prod.ext (Subtype.ext (Fin.ext ht_eq)) (Fin.ext hk_eq)
  have hsend_iff : ∀ t : Fin period, send1 t a = send1 t b ↔ ((((γ ^ t.val)⁻¹ : Fˣ) : F)) * u ∈ W := by
    intro t
    dsimp only [send1]
    rw [cEquiv.injective.eq_iff, Subtype.mk.injEq, hcoset_eq_iff, ← mul_add]
  have hψ_img : Finset.univ.image ψ = Wnz := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Wnz, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨t, ht⟩, k⟩, rfl⟩
      have ht_in : ((((γ ^ t.val)⁻¹ : Fˣ) : F)) * u ∈ W :=
        (hsend_iff t).mp (Finset.mem_filter.mp ht).2
      refine ⟨mul_ne_zero (Units.ne_zero _) hu_ne, ?_⟩
      dsimp only [ψ]
      have hκ_mem : ((((γ ^ (k.val * period))⁻¹ : Fˣ) : F)) ∈ Kset := by
        have h1 : (((γ ^ (k.val * period) : Fˣ) : F)) ∈ Kset := by
          have hlt : k.val * period < 2 ^ m - 1 := by
            rw [← hper_mul, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left k.isLt hper_pos
          exact (hK_units_iff ⟨k.val * period, hlt⟩).mpr ⟨k.val, Nat.mul_comm _ _⟩
        simpa using hK_inv _ h1
      have hrew : ((((γ ^ (t.val + k.val * period))⁻¹ : Fˣ) : F)) * u =
          ((((γ ^ (k.val * period))⁻¹ : Fˣ) : F)) * (((((γ ^ t.val)⁻¹ : Fˣ) : F)) * u) := by
        rw [pow_add, mul_inv_rev, Units.val_mul]
        ring
      rw [hrew]
      exact hWsmul _ hκ_mem _ ht_in
    · rintro ⟨hw_ne, hw_in⟩
      -- Find idx < 2^m - 1 such that γ ^ idx = u * w⁻¹
      obtain ⟨idx, hidx⟩ := hγ_bij.2 (Units.mk0 u hu_ne * (Units.mk0 w hw_ne)⁻¹)
      have hγ_uw : (((γ ^ idx.val)⁻¹ : Fˣ) : F) * u = w := by
        have h1 := congrArg (fun z : Fˣ => (z : F)) hidx
        simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val] at h1
        have h2 : (((γ ^ idx.val)⁻¹ : Fˣ) : F) * (((γ ^ idx.val : Fˣ) : F)) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (((γ ^ idx.val)⁻¹ : Fˣ) : F) * u
            = (((γ ^ idx.val)⁻¹ : Fˣ) : F) * ((u * w⁻¹) * w) := by rw [inv_mul_cancel_right₀ hw_ne]
          _ = ((((γ ^ idx.val)⁻¹ : Fˣ) : F) * (((γ ^ idx.val : Fˣ) : F))) * w := by rw [← h1]; ring
          _ = w := by rw [h2, one_mul]
      let t_val := idx.val % period
      let k_val := idx.val / period
      have ht_lt : t_val < period := Nat.mod_lt _ hper_pos
      have hk_lt : k_val < 2 ^ g - 1 := by
        dsimp only [k_val]
        exact (Nat.div_lt_iff_lt_mul hper_pos).mpr (by rw [Nat.mul_comm, hper_mul]; exact idx.isLt)
      have hidx_split : idx.val = t_val + k_val * period := by
        dsimp only [t_val, k_val]
        calc idx.val = period * (idx.val / period) + idx.val % period := (Nat.div_add_mod idx.val period).symm
          _ = idx.val % period + (idx.val / period) * period := by rw [Nat.add_comm, Nat.mul_comm]
      have hκ_mem : (((γ ^ (k_val * period) : Fˣ) : F)) ∈ Kset := by
        have hlt : k_val * period < 2 ^ m - 1 := by
          rw [← hper_mul, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hk_lt hper_pos
        exact (hK_units_iff ⟨k_val * period, hlt⟩).mpr ⟨k_val, Nat.mul_comm _ _⟩
      have ht_inW : ((((γ ^ t_val)⁻¹ : Fˣ) : F)) * u ∈ W := by
        have heq_w : ((((γ ^ t_val)⁻¹ : Fˣ) : F)) * u = (((γ ^ (k_val * period) : Fˣ) : F)) * w := by
          rw [← hγ_uw, hidx_split, pow_add, mul_inv_rev, Units.val_mul]
          calc (((γ ^ t_val)⁻¹ : Fˣ) : F) * u
              = ((((γ ^ (k_val * period) : Fˣ) : F)) * (((γ ^ (k_val * period))⁻¹ : Fˣ) : F)) *
                  ((((γ ^ t_val)⁻¹ : Fˣ) : F) * u) := by
                    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
            _ = (((γ ^ (k_val * period) : Fˣ) : F)) *
                  (((((γ ^ (k_val * period))⁻¹ : Fˣ) : F) * (((γ ^ t_val)⁻¹ : Fˣ) : F)) * u) := by ring
        rw [heq_w]
        exact hWsmul _ hκ_mem _ hw_in
      have ht_coll : (⟨t_val, ht_lt⟩ : Fin period) ∈ collSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsend_iff _).mpr ht_inW⟩
      refine ⟨(⟨⟨t_val, ht_lt⟩, ht_coll⟩, ⟨k_val, hk_lt⟩), ?_⟩
      dsimp only [ψ]
      rw [← hidx_split, hγ_uw]
  have hcoll_mul : collSet.card * (2 ^ g - 1) = 2 ^ (m - s) - 1 := by
    have hc := congrArg Finset.card hψ_img
    rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, hWnz_card] at hc
    exact hc
  have hcoll_eq : collSet.card = col1 :=
    Nat.eq_of_mul_eq_mul_right h2g1_pos (hcoll_mul.trans hcol_mul.symm)
  have hneq_eq : Finset.univ.filter (fun t : Fin period => send1 t a ≠ send1 t b) =
      Finset.univ \ collSet := by
    ext t; simp [collSet]
  rw [hneq_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcoll_eq, hc1_eq]

private lemma feasible_of_period_dvd {d m s K : ℕ}
    (hd : 2 ≤ d) (hs : 0 < s) (hsm : s ≤ m) (hK : 0 < K)
    (hdvd : ((2 ^ m - 1) / (2 ^ (Nat.gcd m s) - 1)) ^ d ∣ K) :
    let M : ℚ := (2 : ℚ) ^ m
    let L : ℚ := (2 : ℚ) ^ (m - s)
    let best : ℚ := ((M - L) / (M - 1)) ^ d
    ∃ (send : Fin K → WordT d m → Fin (2 ^ (d * s)))
      (read : Fin K → Fin (2 ^ (d * s)) → WordT d m → Fin d → Bool),
      (∀ z x y i, (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f) →
        read z (send z x) y i = true) ∧
      ∀ x y, best * (K : ℚ) ≤
        ((Finset.univ.filter (fun z : Fin K => ∀ i : Fin d, read z (send z x) y i =
          decide (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f))).card : ℚ) := by
  intro M L best
  let period := (2 ^ m - 1) / (2 ^ (Nat.gcd m s) - 1)
  let c1 := period * (2 ^ m - 2 ^ (m - s)) / (2 ^ m - 1)
  obtain ⟨hper_pos, hc1_mul, send1, hsend1_diff⟩ := exists_1d_scheme (m := m) (s := s) hs hsm
  have hpd_pos : 0 < period ^ d := pow_pos hper_pos d
  let qMult := K / period ^ d
  have hK_eq : qMult * period ^ d = K := Nat.div_mul_cancel hdvd
  let seedEquiv : Fin (period ^ d) ≃ (Fin d → Fin period) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).symm
  let msgEquiv : (Fin d → Fin (2 ^ s)) ≃ Fin (2 ^ (d * s)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm])
  let seedOf : Fin K → Fin d → Fin period := fun z => seedEquiv ⟨z.val % period ^ d, Nat.mod_lt _ hpd_pos⟩
  let send : Fin K → WordT d m → Fin (2 ^ (d * s)) := fun z x =>
    msgEquiv (fun i => send1 (seedOf z i) (norm x i))
  let read : Fin K → Fin (2 ^ (d * s)) → WordT d m → Fin d → Bool := fun z msg y i =>
    decide ((msgEquiv.symm msg) i = send1 (seedOf z i) (norm y i))
  refine ⟨send, read, ?_, ?_⟩
  · intro z x y i hyes
    rw [yes_iff_norm_eq] at hyes
    dsimp only [read, send]
    rw [Equiv.symm_apply_apply, hyes]
    simp
  · intro x y
    let goodTuple : (Fin d → Fin period) → Prop := fun tup =>
      ∀ i : Fin d, decide (send1 (tup i) (norm x i) = send1 (tup i) (norm y i)) = decide (norm x i = norm y i)
    -- Count good tuples in Fin d → Fin period
    have htup_ge : c1 ^ d ≤ (Finset.univ.filter goodTuple).card := by
      have heq_pi : Finset.univ.filter goodTuple =
          Fintype.piFinset (fun i : Fin d => Finset.univ.filter (fun t : Fin period =>
            decide (send1 t (norm x i) = send1 t (norm y i)) = decide (norm x i = norm y i))) := by
        ext tup
        simp only [goodTuple, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      rw [heq_pi, Fintype.card_piFinset]
      have hc1_le_per : c1 ≤ period := by
        have h2m1_pos : 0 < 2 ^ m - 1 := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        have hle : 2 ^ m - 2 ^ (m - s) ≤ 2 ^ m - 1 := by
          have : 1 ≤ 2 ^ (m - s) := Nat.one_le_pow _ 2 (by decide)
          omega
        have hmul_le : c1 * (2 ^ m - 1) ≤ period * (2 ^ m - 1) := by
          rw [hc1_mul]; exact Nat.mul_le_mul_left period hle
        exact Nat.le_of_mul_le_mul_right hmul_le h2m1_pos
      have hcoord_ge : ∀ i : Fin d, c1 ≤ (Finset.univ.filter (fun t : Fin period =>
          decide (send1 t (norm x i) = send1 t (norm y i)) = decide (norm x i = norm y i))).card := by
        intro i
        by_cases hxy : norm x i = norm y i
        · have hall : Finset.univ.filter (fun t : Fin period =>
              decide (send1 t (norm x i) = send1 t (norm y i)) = decide (norm x i = norm y i)) = Finset.univ := by
            ext t; simp [hxy]
          rw [hall, Finset.card_univ, Fintype.card_fin]
          exact hc1_le_per
        · have hdiff : (Finset.univ.filter (fun t : Fin period =>
              decide (send1 t (norm x i) = send1 t (norm y i)) = decide (norm x i = norm y i))).card =
              (Finset.univ.filter (fun t : Fin period => send1 t (norm x i) ≠ send1 t (norm y i))).card := by
            congr 1; ext t; simp [hxy]
          rw [hdiff]
          exact le_of_eq (hsend1_diff (norm x i) (norm y i) hxy).symm
      have hprod_ge : ∀ s0 : Finset (Fin d), c1 ^ s0.card ≤ ∏ i ∈ s0,
          (Finset.univ.filter (fun t : Fin period =>
            decide (send1 t (norm x i) = send1 t (norm y i)) = decide (norm x i = norm y i))).card := by
        intro s0
        refine Finset.induction_on s0 (by simp) ?_
        intro i s' hi ih
        rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.prod_insert hi]
        exact Nat.mul_le_mul (hcoord_ge i) ih
      simpa using hprod_ge Finset.univ
    -- Lift from Fin (period^d) to Fin K via qMult blocks
    have hz_card : (Finset.univ.filter (fun z : Fin K => ∀ i : Fin d, read z (send z x) y i =
        decide (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f))).card =
        qMult * (Finset.univ.filter goodTuple).card := by
      have hcond_eq : ∀ z : Fin K,
          (∀ i : Fin d, read z (send z x) y i =
            decide (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f)) ↔
          goodTuple (seedOf z) := by
        intro z
        refine forall_congr' fun i => ?_
        dsimp only [read, send]
        rw [Equiv.symm_apply_apply]
        simp only [yes_iff_norm_eq]
      simp_rw [hcond_eq]
      -- Bijection Fin qMult × (Finset.univ.filter goodTuple) ≃ filtered Fin K
      let Sgood := Finset.univ.filter goodTuple
      let bijFn : Fin qMult × Sgood → Fin K := fun ⟨q0, ⟨tup, _⟩⟩ =>
        ⟨q0.val * period ^ d + (seedEquiv.symm tup).val, by
          have h1 := q0.isLt; have h2 := (seedEquiv.symm tup).isLt
          have : (q0.val + 1) * period ^ d ≤ qMult * period ^ d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_one_mul, hK_eq] at this
          omega⟩
      have hbij_inj : Function.Injective bijFn := by
        rintro ⟨q1, ⟨t1, ht1⟩⟩ ⟨q2, ⟨t2, ht2⟩⟩ he
        have hv : q1.val * period ^ d + (seedEquiv.symm t1).val =
            q2.val * period ^ d + (seedEquiv.symm t2).val := congrArg Fin.val he
        have hr : (seedEquiv.symm t1).val = (seedEquiv.symm t2).val := by
          have hm1 : (q1.val * period ^ d + (seedEquiv.symm t1).val) % period ^ d = (seedEquiv.symm t1).val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (seedEquiv.symm t1).isLt]
          have hm2 : (q2.val * period ^ d + (seedEquiv.symm t2).val) % period ^ d = (seedEquiv.symm t2).val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (seedEquiv.symm t2).isLt]
          rw [← hm1, ← hm2, hv]
        have hq : q1.val = q2.val := by
          rw [hr] at hv
          exact Nat.eq_of_mul_eq_mul_right hpd_pos (Nat.add_right_cancel hv)
        have ht_eq : t1 = t2 := seedEquiv.symm.injective (Fin.ext hr)
        subst ht_eq
        exact Prod.ext (Fin.ext hq) rfl
      have himg_eq : Finset.univ.image bijFn = Finset.univ.filter (fun z : Fin K => goodTuple (seedOf z)) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨⟨q0, ⟨tup, htup⟩⟩, rfl⟩
          have hmod : (bijFn (q0, ⟨tup, htup⟩)).val % period ^ d = (seedEquiv.symm tup).val := by
            dsimp only [bijFn]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (seedEquiv.symm tup).isLt]
          have hs_eq : seedOf (bijFn (q0, ⟨tup, htup⟩)) = tup := by
            dsimp only [seedOf]
            have hfin : (⟨(bijFn (q0, ⟨tup, htup⟩)).val % period ^ d, Nat.mod_lt _ hpd_pos⟩ : Fin (period ^ d)) = seedEquiv.symm tup :=
              Fin.ext hmod
            rw [hfin, Equiv.apply_symm_apply]
          rw [hs_eq]
          exact (Finset.mem_filter.mp htup).2
        · intro hz
          let q0_val := z.val / period ^ d
          have hq0_lt : q0_val < qMult :=
            (Nat.div_lt_iff_lt_mul hpd_pos).mpr (by rw [hK_eq]; exact z.isLt)
          refine ⟨(⟨q0_val, hq0_lt⟩, ⟨seedOf z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩), ?_⟩
          ext
          dsimp only [bijFn, seedOf]
          rw [Equiv.symm_apply_apply]
          calc q0_val * period ^ d + z.val % period ^ d
              = period ^ d * (z.val / period ^ d) + z.val % period ^ d := by dsimp only [q0_val]; rw [Nat.mul_comm]
            _ = z.val := Nat.div_add_mod z.val (period ^ d)
      rw [← himg_eq, Finset.card_image_of_injective _ hbij_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe]
    -- Conclude rational bound
    have hnat_ge : qMult * c1 ^ d ≤ (Finset.univ.filter (fun z : Fin K => ∀ i : Fin d, read z (send z x) y i =
        decide (∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f))).card := by
      rw [hz_card]; exact Nat.mul_le_mul_left qMult htup_ge
    have hbest_K : best * (K : ℚ) = ((qMult * c1 ^ d : ℕ) : ℚ) := by
      dsimp only [best, M, L]
      have hsub1 : (2 : ℚ) ^ m - (2 : ℚ) ^ (m - s) = ((2 ^ m - 2 ^ (m - s) : ℕ) : ℚ) := by
        have hle : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact_mod_cast (Nat.cast_sub (R := ℚ) hle).symm
      have hsub2 : (2 : ℚ) ^ m - 1 = ((2 ^ m - 1 : ℕ) : ℚ) := by
        have hle : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        have h := Nat.cast_sub (R := ℚ) hle
        simpa using h.symm
      have h2m1_pos : 0 < 2 ^ m - 1 := by
        have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hden_ne : ((2 ^ m - 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hc1_rat : ((2 ^ m - 2 ^ (m - s) : ℕ) : ℚ) / ((2 ^ m - 1 : ℕ) : ℚ) = (c1 : ℚ) / (period : ℚ) := by
        have hp_ne : (period : ℚ) ≠ 0 := by positivity
        rw [div_eq_div_iff hden_ne hp_ne]
        exact_mod_cast (by rw [mul_comm, ← hc1_mul, mul_comm])
      rw [hsub1, hsub2, hc1_rat, div_pow, ← hK_eq]
      have hp_pow_ne : ((period : ℚ) ^ d) ≠ 0 := by positivity
      push_cast
      field_simp [hp_pow_ne]
    rw [hbest_K]
    exact_mod_cast hnat_ge

end PEqualNP.Outside.L_lib_3230


theorem PEqualNP.Outside.L_lib_3230 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d m s K : Nat, 2 ≤ d → 0 < s → s ≤ m → 0 < K →
  let Word := Bool × (Fin d → Fin m → Bool)
  let yes := fun (x y : Word) (i : Fin d) => ∃ f : Bool,
    x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f
  let M := (2 : ℚ)^m
  let L := (2 : ℚ)^(m-s)
  let best := ((M-L)/(M-1))^d
  let period := (2^m-1) / (2^(Nat.gcd m s)-1)
  let feasible := fun (p : ℚ) =>
    ∃ (send : Fin K → Word → Fin (2^(d*s)))
        (read : Fin K → Fin (2^(d*s)) → Word → Fin d → Bool),
      (∀ z x y i, yes x y i → read z (send z x) y i = true) ∧
      ∀ x y, p * K ≤
        ((Finset.univ.filter (fun z => ∀ i, read z (send z x) y i = decide (yes x y i))).card : ℚ)
  (∀ p : ℚ, feasible p → p ≤ best) ∧ (feasible best ↔ period^d ∣ K) := by
  intro d m s K hd hs hsm hK Word yes M L best period feasible
  refine ⟨?_, ?_⟩
  · intro p hfeas
    obtain ⟨send, read, hone, hacc⟩ := hfeas
    refine (PEqualNP.Outside.L_lib_3230.upper_bound_and_exact hd hs hsm hK p send read hone ?_).1
    intro x y
    refine (hacc x y).trans_eq ?_
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun i => iff_of_eq (congrArg (fun b => read z (send z x) y i = b)
      (congrArg (@decide (yes x y i)) (Subsingleton.elim _ _)))
  · constructor
    · intro hfeas
      obtain ⟨send, read, hone, hacc⟩ := hfeas
      have hex := (PEqualNP.Outside.L_lib_3230.upper_bound_and_exact hd hs hsm hK best send read hone (fun x y => by
        refine (hacc x y).trans_eq ?_
        apply congrArg Nat.cast
        apply congrArg Finset.card
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact forall_congr' fun i => iff_of_eq (congrArg (fun b => read z (send z x) y i = b)
          (congrArg (@decide (yes x y i)) (Subsingleton.elim _ _))))).2 rfl
      obtain ⟨cnt, hcnt⟩ := hex
      exact PEqualNP.Outside.L_lib_3230.period_dvd_of_exact hs hsm hcnt
    · intro hdvd
      obtain ⟨send, read, hone, hacc⟩ := PEqualNP.Outside.L_lib_3230.feasible_of_period_dvd hd hs hsm hK hdvd
      refine ⟨send, read, hone, fun x y => ?_⟩
      refine (hacc x y).trans_eq ?_
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun i => iff_of_eq (congrArg (fun b => read z (send z x) y i = b)
        (congrArg (@decide (yes x y i)) (Subsingleton.elim _ _)))
