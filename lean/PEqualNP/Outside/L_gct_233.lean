import Mathlib

namespace PEqualNP.Outside.L_gct_233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma numeric_bounds :
    441 * Real.log 3 < 699 * Real.log 2 ∧
    559 * Real.log (1000 / 421 : ℝ) < 699 * Real.log 2 ∧
    1603 * Real.log 3 < 2541 * Real.log 2 ∧
    1603 * Real.log 1000 < 1541 * Real.log 2 +
      1000 * Real.log 579 + 603 * Real.log 421 := by
  have h1 : (3 : ℝ)^441 < 2^699 := by
    rw [show (441 : ℕ) = 147*3 by decide, show (699 : ℕ) = 233*3 by decide]
    simp only [pow_mul]
    norm_num
  have h2 : (1000 : ℝ)^559 < 421^559 * 2^699 := by
    rw [show (559 : ℕ) = 43*13 by decide, show (699 : ℕ) = 233*3 by decide]
    simp only [pow_mul]
    norm_num
  have h3 : (3 : ℝ)^1603 < 2^2541 := by
    rw [show (1603 : ℕ) = 229*7 by decide, show (2541 : ℕ) = 231*11 by decide]
    simp only [pow_mul]
    norm_num
  have h4 : (1000 : ℝ)^1603 < 2^1541 * 579^1000 * 421^603 := by
    rw [show (1603 : ℕ) = 229*7 by decide, show (1541 : ℕ) = 67*23 by decide,
      show (1000 : ℕ) = 250*4 by decide, show (603 : ℕ) = 201*3 by decide]
    simp only [pow_mul]
    norm_num
  have h1' := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 3) 441) h1
  have h2' := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 1000) 559) h2
  have h3' := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 3) 1603) h3
  have h4' := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 1000) 1603) h4
  rw [Real.log_pow, Real.log_pow] at h1' h3'
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at h2'
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at h4'
  refine ⟨by norm_num at h1'; exact h1', ?_, by norm_num at h3'; exact h3', ?_⟩
  · rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num at h2'
    linarith
  · norm_num at h4'
    exact h4'

lemma log_chord (m : ℝ) (hm₀ : (1/3 : ℝ) ≤ m) (hm₁ : m ≤ 421/1000) :
    0 ≤ Real.log (1-m) + (603/1000 : ℝ) * Real.log m +
      (1541/1000 : ℝ) * Real.log 2 := by
  obtain ⟨_, _, hA, hB⟩ := numeric_bounds
  have hA' : 0 ≤ Real.log (1-(1/3 : ℝ)) + (603/1000 : ℝ) * Real.log (1/3) +
      (1541/1000 : ℝ) * Real.log 2 := by
    norm_num [Real.log_div] at *
    linarith
  have hB' : 0 ≤ Real.log (1-(421/1000 : ℝ)) + (603/1000 : ℝ) * Real.log (421/1000) +
      (1541/1000 : ℝ) * Real.log 2 := by
    norm_num [Real.log_div] at *
    linarith
  let t : ℝ := (m - 1/3) / (421/1000 - 1/3)
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ (by norm_num)]; linarith
  have hmix : (1-t) * (1/3) + t * (421/1000) = m := by dsimp [t]; ring
  have hmix' : (1-t) * (1-(1/3)) + t * (1-(421/1000)) = 1-m := by
    linear_combination -hmix
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1/3 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (421/1000 : ℝ) ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 1-t) ht₀ (by ring : (1-t)+t=1)
  have hlog' := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1-(1/3 : ℝ)) ∈ Set.Ioi 0)
    (by norm_num : (1-(421/1000 : ℝ)) ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 1-t) ht₀ (by ring : (1-t)+t=1)
  simp only [smul_eq_mul, hmix] at hlog
  simp only [smul_eq_mul, hmix'] at hlog'
  have hpa := mul_nonneg (by linarith : 0 ≤ 1-t) hA'
  have hpb := mul_nonneg ht₀ hB'
  nlinarith


lemma weighted_log_choice (m n w : ℝ)
    (hm₀ : (1/3 : ℝ) ≤ m) (_hm₁ : m ≤ 1)
    (hn₀ : (1/3 : ℝ) ≤ n) (_hn₁ : n ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    -(w * Real.log m) ≤ (699/1000 : ℝ) * Real.log 2 ∨
    -((1-w) * Real.log n) ≤ (699/1000 : ℝ) * Real.log 2 ∨
    m ≤ (421/1000 : ℝ) ∧ n ≤ (421/1000 : ℝ) ∧
    -(w * Real.log (1-m) + (1-w) * Real.log (1-n)) ≤
      (699/1000 : ℝ) * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlR : 0 ≤ Real.log (1000/421 : ℝ) := Real.log_nonneg (by norm_num)
  have hmP : 0 < m := by linarith
  have hnP : 0 < n := by linarith
  have hmL : -Real.log m ≤ Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) hm₀
    norm_num [Real.log_div] at h
    linarith
  have hnL : -Real.log n ≤ Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) hn₀
    norm_num [Real.log_div] at h
    linarith
  obtain ⟨hnumA, hnumB, _, _⟩ := numeric_bounds
  by_cases hmW : -(w * Real.log m) ≤ (699/1000 : ℝ) * Real.log 2
  · exact Or.inl hmW
  by_cases hnW : -((1-w) * Real.log n) ≤ (699/1000 : ℝ) * Real.log 2
  · exact Or.inr (Or.inl hnW)
  right; right
  have hwA : (441/1000 : ℝ) < w := by
    by_contra h
    have h' : w ≤ (441/1000 : ℝ) := le_of_not_gt h
    have ha := mul_le_mul_of_nonneg_left hmL hw₀
    have hb := mul_le_mul_of_nonneg_right h' hl3
    linarith
  have hwB : w < (559/1000 : ℝ) := by
    by_contra h
    have h' : 1-w ≤ (441/1000 : ℝ) := by linarith
    have ha := mul_le_mul_of_nonneg_left hnL (by linarith : 0 ≤ 1-w)
    have hb := mul_le_mul_of_nonneg_right h' hl3
    linarith
  have mcap : m ≤ (421/1000 : ℝ) := by
    by_contra h
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 421/1000) (le_of_lt (lt_of_not_ge h))
    have h'' : -Real.log m ≤ Real.log (1000/421 : ℝ) := by
      norm_num [Real.log_div] at h' ⊢
      linarith
    have ha := mul_le_mul_of_nonneg_left h'' hw₀
    have hb := mul_le_mul_of_nonneg_right hwB.le hlR
    linarith
  have ncap : n ≤ (421/1000 : ℝ) := by
    by_contra h
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 421/1000) (le_of_lt (lt_of_not_ge h))
    have h'' : -Real.log n ≤ Real.log (1000/421 : ℝ) := by
      norm_num [Real.log_div] at h' ⊢
      linarith
    have ha := mul_le_mul_of_nonneg_left h'' (by linarith : 0 ≤ 1-w)
    have hb := mul_le_mul_of_nonneg_right (show 1-w ≤ (559/1000 : ℝ) by linarith) hlR
    linarith
  have hmc := mul_nonneg hw₀ (log_chord m hm₀ mcap)
  have hnc := mul_nonneg (show 0 ≤ 1-w by linarith) (log_chord n hn₀ ncap)
  refine ⟨mcap, ncap, ?_⟩
  push Not at hmW hnW
  nlinarith



lemma max_square_step (u a : ℝ) :
    (max (u+a) 0)^2 ≤ (max u 0)^2 + 2 * max u 0 * a + a^2 := by
  by_cases hu : 0 ≤ u
  · rw [max_eq_left hu]
    by_cases hua : 0 ≤ u+a
    · rw [max_eq_left hua]
      nlinarith
    · rw [max_eq_right (le_of_not_ge hua)]
      nlinarith [sq_nonneg (u+a)]
  · rw [max_eq_right (le_of_not_ge hu)]
    by_cases hua : 0 ≤ u+a
    · rw [max_eq_left hua]
      have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu)
        (show 0 ≤ u+2*a by linarith)
      nlinarith
    · rw [max_eq_right (le_of_not_ge hua)]
      nlinarith [sq_nonneg a]

lemma balance_step (u v a b : ℝ)
    (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) (hb₀ : -1 ≤ b) (hb₁ : b ≤ 1)
    (hcost : max u 0 * a + max v 0 * b ≤ 0) :
    (max (u+a) 0)^2 + (max (v+b) 0)^2 ≤
      (max u 0)^2 + (max v 0)^2 + 2 := by
  have hA := max_square_step u a
  have hB := max_square_step v b
  have haa : a^2 ≤ 1 := by nlinarith
  have hbb : b^2 ≤ 1 := by nlinarith
  nlinarith

lemma choose_balance (u v c : ℝ) (T : Set (ℝ × ℝ))
    (h : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∃ p ∈ T, w * p.1 + (1-w) * p.2 ≤ c) :
    ∃ p ∈ T, max u 0 * (p.1-c) + max v 0 * (p.2-c) ≤ 0 := by
  have hU : 0 ≤ max u 0 := le_max_right _ _
  have hV : 0 ≤ max v 0 := le_max_right _ _
  by_cases hz : max u 0 + max v 0 = 0
  · obtain ⟨p, hp, _⟩ := h 0 (by norm_num) (by norm_num)
    refine ⟨p, hp, ?_⟩
    have hu : max u 0 = 0 := by linarith
    have hv : max v 0 = 0 := by linarith
    simp [hu, hv]
  · have hp : 0 < max u 0 + max v 0 := by positivity
    let w := max u 0 / (max u 0 + max v 0)
    have hw₀ : 0 ≤ w := div_nonneg hU hp.le
    have hw₁ : w ≤ 1 := by dsimp [w]; rw [div_le_iff₀ hp]; linarith
    obtain ⟨p, hpt, hpc⟩ := h w hw₀ hw₁
    refine ⟨p, hpt, ?_⟩
    have hm := mul_le_mul_of_nonneg_right hpc hp.le
    dsimp [w] at hm
    field_simp at hm
    nlinarith



def StarOn {N : ℕ} (G : Finset (Fin N × Fin N)) (X Y : Finset (Fin N)) : Prop :=
  ∃ C D : Finset (Fin N), ∀ x ∈ X, ∀ y ∈ Y,
    (x,y) ∈ G ↔ (x ∈ C ∨ y ∈ D)

lemma StarOn.mono {N : ℕ} {G : Finset (Fin N × Fin N)}
    {X Y X' Y' : Finset (Fin N)} (h : StarOn G X Y) (hx : X' ⊆ X) (hy : Y' ⊆ Y) :
    StarOn G X' Y' := by
  obtain ⟨C,D,h⟩ := h
  exact ⟨C,D,fun x hxx y hyy => h x (hx hxx) y (hy hyy)⟩

lemma union_star_rep {N k : ℕ} (J : Fin k → Finset (Fin N × Fin N))
    (R : Finset (Fin k)) (A B X Y : Finset (Fin N))
    (h : ∀ r ∈ R, StarOn (J r) X Y) :
    ∃ C D : Finset (Fin N), ∀ x ∈ X, ∀ y ∈ Y,
      (x ∈ A ∨ y ∈ B ∨ ∃ r ∈ R, (x,y) ∈ J r) ↔ (x ∈ C ∨ y ∈ D) := by
  classical
  have hh : ∀ r, ∃ C D : Finset (Fin N), r ∈ R → ∀ x ∈ X, ∀ y ∈ Y,
      (x,y) ∈ J r ↔ (x ∈ C ∨ y ∈ D) := by
    intro r
    by_cases hr : r ∈ R
    · obtain ⟨C,D,hCD⟩ := h r hr
      exact ⟨C,D,fun _ => hCD⟩
    · exact ⟨∅,∅,fun hfalse => (hr hfalse).elim⟩
  choose C D hCD using hh
  refine ⟨A ∪ R.biUnion C, B ∪ R.biUnion D, ?_⟩
  intro x hx y hy
  simp only [Finset.mem_union, Finset.mem_biUnion]
  have hex : (∃ r ∈ R, (x,y) ∈ J r) ↔
      ((∃ r ∈ R, x ∈ C r) ∨ (∃ r ∈ R, y ∈ D r)) := by
    constructor
    · rintro ⟨r,hr,hJ⟩
      rcases (hCD r hr x hx y hy).mp hJ with hC | hD
      · exact Or.inl ⟨r,hr,hC⟩
      · exact Or.inr ⟨r,hr,hD⟩
    · rintro (⟨r,hr,hC⟩ | ⟨r,hr,hD⟩)
      · exact ⟨r,hr,(hCD r hr x hx y hy).mpr (Or.inl hC)⟩
      · exact ⟨r,hr,(hCD r hr x hx y hy).mpr (Or.inr hD)⟩
  rw [hex]
  aesop

lemma three_star_sets {N : ℕ} (F : Finset (Fin N × Fin N))
    (U V : Fin 2 → Finset (Fin N)) (X Y : Finset (Fin N))
    (hF : ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ F ↔
      ((x ∈ U 0 ∨ y ∈ V 0) ∧ (x ∈ U 1 ∨ y ∈ V 1))) :
    ∃ R : Fin 3 → Finset (Fin N),
      (∀ i, R i ⊆ X ∧ StarOn F (R i) Y) ∧
      X.card ≤ (R 0).card + (R 1).card + (R 2).card ∧
      ∃ Z : Finset (Fin N), Z ⊆ X ∧ X.card ≤ Z.card + (R 2).card ∧
        (∀ x ∈ Z, x ∈ U 1 → x ∈ U 0) := by
  classical
  let R : Fin 3 → Finset (Fin N) := ![
    X.filter (fun x => x ∈ U 0 ↔ x ∈ U 1),
    X.filter (fun x => x ∈ U 0), X.filter (fun x => x ∈ U 1)]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨Finset.filter_subset _ _, U 0, V 0 ∩ V 1, ?_⟩
      intro x hx y hy
      rw [hF x (Finset.mem_filter.mp hx).1 y hy]
      have he := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_inter]
      tauto
    · refine ⟨Finset.filter_subset _ _, U 1, V 1, ?_⟩
      intro x hx y hy
      rw [hF x (Finset.mem_filter.mp hx).1 y hy]
      have he := (Finset.mem_filter.mp hx).2
      tauto
    · refine ⟨Finset.filter_subset _ _, U 0, V 0, ?_⟩
      intro x hx y hy
      rw [hF x (Finset.mem_filter.mp hx).1 y hy]
      have he := (Finset.mem_filter.mp hx).2
      tauto
  · have hcover : X ⊆ R 0 ∪ R 1 ∪ R 2 := by
      intro x hx
      change x ∈ X.filter (fun x => x ∈ U 0 ↔ x ∈ U 1) ∪
        X.filter (fun x => x ∈ U 0) ∪ X.filter (fun x => x ∈ U 1)
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    exact (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  · let Z := X.filter (fun x => x ∈ U 1 → x ∈ U 0)
    refine ⟨Z, Finset.filter_subset _ _, ?_, ?_⟩
    · have hcover : X ⊆ Z ∪ R 2 := by
        intro x hx
        change x ∈ Z ∪ X.filter (fun x => x ∈ U 1)
        simp only [Z, Finset.mem_union, Finset.mem_filter]
        tauto
      exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2


lemma best_star_sets {N : ℕ} (F : Finset (Fin N × Fin N))
    (U V : Fin 2 → Finset (Fin N)) (X Y : Finset (Fin N)) (hX : 0 < X.card)
    (hF : ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ F ↔
      ((x ∈ U 0 ∨ y ∈ V 0) ∧ (x ∈ U 1 ∨ y ∈ V 1))) :
    ∃ R Z : Finset (Fin N), R ⊆ X ∧ Z ⊆ X ∧ StarOn F R Y ∧
      (1/3 : ℝ) ≤ (R.card : ℝ) / X.card ∧ (R.card : ℝ) / X.card ≤ 1 ∧
      1 - (R.card : ℝ) / X.card ≤ (Z.card : ℝ) / X.card ∧
      (∀ x ∈ Z, x ∈ U 1 → x ∈ U 0) := by
  obtain ⟨R,hR,hcover,Z,hZX,hcard,hZ⟩ := three_star_sets F U V X Y hF
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => (R i).card)
  have hh : X.card ≤ 3 * (R i).card := by
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    omega
  have hXp : (0 : ℝ) < X.card := by exact_mod_cast hX
  refine ⟨R i,Z,(hR i).1,hZX,(hR i).2,?_,?_,?_,hZ⟩
  · rw [le_div_iff₀ hXp]
    have hh' : (X.card : ℝ) ≤ 3 * (R i).card := by exact_mod_cast hh
    linarith
  · rw [div_le_iff₀ hXp]
    simpa using (show ((R i).card : ℝ) ≤ X.card by exact_mod_cast Finset.card_le_card (hR i).1)
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hXp]
    have hc : X.card ≤ Z.card + (R i).card := hcard.trans (Nat.add_le_add_left (hi 2) _)
    simp only [one_mul]
    exact_mod_cast hc

noncomputable def transpose {N : ℕ} (G : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  G.image Prod.swap

lemma mem_transpose {N : ℕ} (G : Finset (Fin N × Fin N)) (x y : Fin N) :
    (y,x) ∈ transpose G ↔ (x,y) ∈ G := by
  classical
  simp [transpose, Finset.mem_image, Prod.ext_iff]

lemma StarOn.transpose {N : ℕ} {G : Finset (Fin N × Fin N)}
    {X Y : Finset (Fin N)} (h : StarOn (transpose G) Y X) : StarOn G X Y := by
  obtain ⟨C,D,h⟩ := h
  refine ⟨D,C,fun x hx y hy => ?_⟩
  rw [← mem_transpose G x y]
  exact (h y hy x hx).trans or_comm


lemma ratio_positive {a b : ℝ} (ha : 0 < a) (h : (1/3 : ℝ) ≤ b/a) : 0 < b := by
  rw [le_div_iff₀ ha] at h
  linarith

lemma ratio_log_loss {a b : ℝ} (ha : 0 < a) (h : (1/3 : ℝ) ≤ b/a) (hle : b ≤ a) :
    0 ≤ Real.log a - Real.log b ∧ Real.log a - Real.log b ≤ Real.log 3 := by
  have hb := ratio_positive ha h
  have hL := Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) h
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hL
  norm_num [Real.log_div] at hL
  exact ⟨sub_nonneg.mpr (Real.log_le_log hb hle), by linarith⟩

set_option maxHeartbeats 1000000 in
lemma gate_restrict {N : ℕ} (F : Finset (Fin N × Fin N))
    (U V : Fin 2 → Finset (Fin N)) (X Y : Finset (Fin N))
    (hX : 0 < X.card) (hY : 0 < Y.card)
    (hF : ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ F ↔
      ((x ∈ U 0 ∨ y ∈ V 0) ∧ (x ∈ U 1 ∨ y ∈ V 1)))
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ∃ X' Y' : Finset (Fin N), X' ⊆ X ∧ Y' ⊆ Y ∧ StarOn F X' Y' ∧
      (1/3 : ℝ) ≤ (X'.card : ℝ) / X.card ∧
      (1/3 : ℝ) ≤ (Y'.card : ℝ) / Y.card ∧
      w * (Real.log X.card - Real.log X'.card) +
        (1-w) * (Real.log Y.card - Real.log Y'.card) ≤
          (699/1000 : ℝ) * Real.log 2 := by
  classical
  obtain ⟨R,Z,hRX,hZX,hRstar,hm₀,hm₁,hZm,hZ⟩ := best_star_sets F U V X Y hX hF
  have htrans : ∀ y ∈ Y, ∀ x ∈ X, (y,x) ∈ transpose F ↔
      ((y ∈ V 0 ∨ x ∈ U 0) ∧ (y ∈ V 1 ∨ x ∈ U 1)) := by
    intro y hy x hx
    rw [mem_transpose F x y, hF x hx y hy]
    tauto
  obtain ⟨C,W,hCY,hWY,hCstar,hn₀,hn₁,hWn,hW⟩ :=
    best_star_sets (transpose F) V U Y X hY htrans
  have hXp : (0 : ℝ) < X.card := by exact_mod_cast hX
  have hYp : (0 : ℝ) < Y.card := by exact_mod_cast hY
  have hRp := ratio_positive hXp hm₀
  have hCp := ratio_positive hYp hn₀
  obtain hm | hn | ⟨mcap,ncap,hjoint⟩ :=
    weighted_log_choice ((R.card : ℝ)/X.card) ((C.card : ℝ)/Y.card) w hm₀ hm₁ hn₀ hn₁ hw₀ hw₁
  · refine ⟨R,Y,hRX,Finset.Subset.refl _,hRstar,hm₀,?_,?_⟩
    · rw [div_self hYp.ne']; norm_num
    · rw [Real.log_div hRp.ne' hXp.ne'] at hm
      simp only [sub_self, mul_zero, add_zero]
      nlinarith [hm]
  · refine ⟨X,C,Finset.Subset.refl _,hCY,hCstar.transpose,?_,hn₀,?_⟩
    · rw [div_self hXp.ne']; norm_num
    · rw [Real.log_div hCp.ne' hYp.ne'] at hn
      simp only [sub_self, mul_zero, zero_add]
      nlinarith [hn]
  · have hZthird : (1/3 : ℝ) ≤ (Z.card : ℝ)/X.card := by linarith
    have hWthird : (1/3 : ℝ) ≤ (W.card : ℝ)/Y.card := by linarith
    have hZp := ratio_positive hXp hZthird
    have hWp := ratio_positive hYp hWthird
    refine ⟨Z,W,hZX,hWY,?_,hZthird,hWthird,?_⟩
    · refine ⟨U 1,V 1,?_⟩
      intro x hx y hy
      rw [hF x (hZX hx) y (hWY hy)]
      have hx' := hZ x hx
      have hy' := hW y hy
      tauto
    · have hLm := Real.log_le_log (by linarith : (0 : ℝ) < 1 - (R.card : ℝ)/X.card) hZm
      have hLn := Real.log_le_log (by linarith : (0 : ℝ) < 1 - (C.card : ℝ)/Y.card) hWn
      rw [Real.log_div hZp.ne' hXp.ne'] at hLm
      rw [Real.log_div hWp.ne' hYp.ne'] at hLn
      have hwLm := mul_le_mul_of_nonneg_left hLm hw₀
      have hwLn := mul_le_mul_of_nonneg_left hLn (show 0 ≤ 1-w by linarith)
      linarith


lemma log_cost_bound (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ Real.log 3) :
    -1 ≤ d - (699/1000 : ℝ) * Real.log 2 ∧
      d - (699/1000 : ℝ) * Real.log 2 ≤ 1 := by
  have hl2₀ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hl2₁ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 3^5) (by norm_num : (3 : ℝ)^5 < 2^8)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  constructor <;> linarith

lemma balanced_gate_restrict {N : ℕ} (F : Finset (Fin N × Fin N))
    (U V : Fin 2 → Finset (Fin N)) (X Y : Finset (Fin N))
    (hX : 0 < X.card) (hY : 0 < Y.card)
    (hF : ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ F ↔
      ((x ∈ U 0 ∨ y ∈ V 0) ∧ (x ∈ U 1 ∨ y ∈ V 1))) (u v : ℝ) :
    ∃ X' Y' : Finset (Fin N), X' ⊆ X ∧ Y' ⊆ Y ∧
      0 < X'.card ∧ 0 < Y'.card ∧ StarOn F X' Y' ∧
      (max (u + (Real.log X.card - Real.log X'.card) -
        (699/1000 : ℝ) * Real.log 2) 0)^2 +
      (max (v + (Real.log Y.card - Real.log Y'.card) -
        (699/1000 : ℝ) * Real.log 2) 0)^2 ≤ (max u 0)^2 + (max v 0)^2 + 2 := by
  classical
  let T : Set (ℝ × ℝ) := {p | ∃ X' Y' : Finset (Fin N),
    X' ⊆ X ∧ Y' ⊆ Y ∧ StarOn F X' Y' ∧
    (1/3 : ℝ) ≤ (X'.card : ℝ) / X.card ∧
    (1/3 : ℝ) ≤ (Y'.card : ℝ) / Y.card ∧
    p = (Real.log X.card - Real.log X'.card, Real.log Y.card - Real.log Y'.card)}
  have hT : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ∃ p ∈ T, w * p.1 + (1-w) * p.2 ≤ (699/1000 : ℝ) * Real.log 2 := by
    intro w hw₀ hw₁
    obtain ⟨X',Y',hx,hy,hs,hrx,hry,hc⟩ := gate_restrict F U V X Y hX hY hF w hw₀ hw₁
    exact ⟨_,⟨X',Y',hx,hy,hs,hrx,hry,rfl⟩,hc⟩
  obtain ⟨p,hp,hcost⟩ := choose_balance u v ((699/1000 : ℝ) * Real.log 2) T hT
  obtain ⟨X',Y',hx,hy,hs,hrx,hry,rfl⟩ := hp
  have hXp : (0 : ℝ) < X.card := by exact_mod_cast hX
  have hYp : (0 : ℝ) < Y.card := by exact_mod_cast hY
  have hX'p := ratio_positive hXp hrx
  have hY'p := ratio_positive hYp hry
  have hdx := ratio_log_loss hXp hrx (show (X'.card : ℝ) ≤ X.card by exact_mod_cast Finset.card_le_card hx)
  have hdy := ratio_log_loss hYp hry (show (Y'.card : ℝ) ≤ Y.card by exact_mod_cast Finset.card_le_card hy)
  obtain ⟨hdx₀,hdx₁⟩ := log_cost_bound _ hdx.1 hdx.2
  obtain ⟨hdy₀,hdy₁⟩ := log_cost_bound _ hdy.1 hdy.2
  refine ⟨X',Y',hx,hy,by exact_mod_cast hX'p,by exact_mod_cast hY'p,hs,?_⟩
  convert balance_step u v _ _ hdx₀ hdx₁ hdy₀ hdy₁ hcost using 1; ring_nf


set_option maxHeartbeats 1000000 in
lemma circuit_rectangle {N k : ℕ}
    (I : Fin (k + 1) → Finset (Fin N × Fin N))
    (A B : Fin (k + 1) → Fin 2 → Finset (Fin N))
    (S : Fin (k + 1) → Fin 2 → Finset (Fin (k + 1)))
    (hN : 1 ≤ N)
    (hS : ∀ t e, ∀ r ∈ S t e, r < t)
    (hI : ∀ t, t ≠ Fin.last k → ∀ p : Fin N × Fin N,
      p ∈ I t ↔ ∀ e, (p.1 ∈ A t e ∨ p.2 ∈ B t e ∨ ∃ r ∈ S t e, p ∈ I r)) :
    ∀ n : ℕ, n ≤ k → ∃ X Y : Finset (Fin N),
      0 < X.card ∧ 0 < Y.card ∧
      (∀ r : Fin (k+1), r.val < n → StarOn (I r) X Y) ∧
      (max (Real.log N - Real.log X.card - (699/1000 : ℝ) * Real.log 2 * n) 0)^2 +
      (max (Real.log N - Real.log Y.card - (699/1000 : ℝ) * Real.log 2 * n) 0)^2 ≤ 2 * n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Finset.univ,Finset.univ,?_,?_,?_,?_⟩
    · simpa using (show 0 < N by omega)
    · simpa using (show 0 < N by omega)
    · intro r hr
      omega
    · simp
  | succ n ih =>
    intro hn
    obtain ⟨X,Y,hX,hY,hprev,hpot⟩ := ih (by omega)
    let t : Fin (k+1) := ⟨n,by omega⟩
    have ht : t ≠ Fin.last k := by
      intro h
      have hh := congrArg Fin.val h
      simp [t] at hh
      omega
    have hrep : ∀ e : Fin 2, ∃ U V : Finset (Fin N), ∀ x ∈ X, ∀ y ∈ Y,
        (x ∈ A t e ∨ y ∈ B t e ∨ ∃ r ∈ S t e, (x,y) ∈ I r) ↔
          (x ∈ U ∨ y ∈ V) := by
      intro e
      apply union_star_rep I (S t e) (A t e) (B t e) X Y
      intro r hr
      apply hprev r
      have hh := hS t e r hr
      exact hh
    choose U V hUV using hrep
    have hF : ∀ x ∈ X, ∀ y ∈ Y, (x,y) ∈ I t ↔
        ((x ∈ U 0 ∨ y ∈ V 0) ∧ (x ∈ U 1 ∨ y ∈ V 1)) := by
      intro x hx y hy
      rw [hI t ht (x,y)]
      simp only [Fin.forall_fin_two]
      exact and_congr (hUV 0 x hx y hy) (hUV 1 x hx y hy)
    obtain ⟨X',Y',hx,hy,hX',hY',hstar,hstep⟩ := balanced_gate_restrict (I t) U V X Y hX hY hF
      (Real.log N - Real.log X.card - (699/1000 : ℝ) * Real.log 2 * n)
      (Real.log N - Real.log Y.card - (699/1000 : ℝ) * Real.log 2 * n)
    refine ⟨X',Y',hX',hY',?_,?_⟩
    · intro r hr
      by_cases hr' : r.val < n
      · exact (hprev r hr').mono hx hy
      · have he : r = t := Fin.ext (by dsimp [t]; omega)
        simpa [he] using hstar
    · have hp := hstep.trans (show _ ≤ 2 * (n : ℝ) + 2 by linarith [hpot])
      convert hp using 1 <;> push_cast <;> ring_nf


lemma finish_log_bound (N s a k : ℕ) (hN : 1 ≤ N) (hs : 1 ≤ s)
    (ha : 0 < a) (has : a < s)
    (hpot : (max (Real.log N - Real.log a -
      (699/1000 : ℝ) * Real.log 2 * k) 0)^2 ≤ 2 * k) :
    Real.logb 2 ((N : ℝ)/(s : ℝ)) <
      (699/1000 : ℝ) * k + (42/10 : ℝ) * Real.sqrt (k : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2lower : (1/2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hkp : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hroot := Real.sqrt_nonneg (k : ℝ)
  have hsquare := Real.sq_sqrt hkp
  have hmax := le_max_left
    (Real.log N - Real.log a - (699/1000 : ℝ) * Real.log 2 * k) (0 : ℝ)
  have hmax₀ := le_max_right
    (Real.log N - Real.log a - (699/1000 : ℝ) * Real.log 2 * k) (0 : ℝ)
  have hmaxbound : max (Real.log N - Real.log a -
      (699/1000 : ℝ) * Real.log 2 * k) 0 ≤ 2 * Real.sqrt (k : ℝ) := by
    apply (sq_le_sq₀ hmax₀ (by positivity)).mp
    nlinarith
  have hlogs := Real.log_lt_log (show (0 : ℝ) < a by exact_mod_cast ha)
    (show (a : ℝ) < s by exact_mod_cast has)
  change Real.log ((N : ℝ)/(s : ℝ)) / Real.log 2 < _
  rw [div_lt_iff₀ hl2, Real.log_div (by exact_mod_cast (show N ≠ 0 by omega))
    (by exact_mod_cast (show s ≠ 0 by omega))]
  have hrootbound : 2 * Real.sqrt (k : ℝ) ≤
      (42/10 : ℝ) * Real.sqrt (k : ℝ) * Real.log 2 := by
    nlinarith
  nlinarith


end PEqualNP.Outside.L_gct_233

theorem PEqualNP.Outside.L_gct_233 : (∀ (N k s : ℕ) (G : Finset (Fin N × Fin N)) (I : Fin (k + 1) → Finset (Fin N × Fin N)) (A B : Fin (k + 1) → Fin 2 → Finset (Fin N)) (S : Fin (k + 1) → Fin 2 → Finset (Fin (k + 1))), 1 ≤ N → 1 ≤ s → (∀ (t : Fin (k + 1)) (e : Fin 2), ∀ r ∈ S t e, r < t) → (∀ (t : Fin (k + 1)), t ≠ Fin.last k → ∀ p : Fin N × Fin N, p ∈ I t ↔ ∀ e : Fin 2, (p.1 ∈ A t e ∨ p.2 ∈ B t e ∨ ∃ r ∈ S t e, p ∈ I r)) → (∀ p : Fin N × Fin N, p ∈ I (Fin.last k) ↔ (p.1 ∈ A (Fin.last k) 0 ∨ p.2 ∈ B (Fin.last k) 0 ∨ ∃ r ∈ S (Fin.last k) 0, p ∈ I r)) → I (Fin.last k) = G → (∀ X Y : Finset (Fin N), s ≤ X.card → s ≤ Y.card → ¬ ∃ C D : Finset (Fin N), ∀ x ∈ X, ∀ y ∈ Y, ((x, y) ∈ G ↔ (x ∈ C ∨ y ∈ D))) → Real.logb 2 ((N : ℝ) / (s : ℝ)) < (699 / 1000 : ℝ) * (k : ℝ) + (42 / 10 : ℝ) * Real.sqrt (k : ℝ)) := by
  classical
  intro N k s G I A B S hN hs hS hI hLast hIG hG
  obtain ⟨X,Y,hX,hY,hprev,hpot⟩ :=
    PEqualNP.Outside.L_gct_233.circuit_rectangle I A B S hN hS hI k le_rfl
  have hstar : PEqualNP.Outside.L_gct_233.StarOn G X Y := by
    obtain ⟨C,D,hCD⟩ := PEqualNP.Outside.L_gct_233.union_star_rep I
      (S (Fin.last k) 0) (A (Fin.last k) 0) (B (Fin.last k) 0) X Y
      (fun r hr => hprev r (hS (Fin.last k) 0 r hr))
    refine ⟨C,D,?_⟩
    intro x hx y hy
    rw [← hIG, hLast (x,y)]
    exact hCD x hx y hy
  have hsmall : X.card < s ∨ Y.card < s := by
    by_contra hh
    push Not at hh
    obtain ⟨C,D,hCD⟩ := hstar
    exact hG X Y hh.1 hh.2 ⟨C,D,hCD⟩
  rcases hsmall with hx | hy
  · apply PEqualNP.Outside.L_gct_233.finish_log_bound N s X.card k hN hs hX hx
    nlinarith [sq_nonneg (max (Real.log N - Real.log Y.card -
      (699/1000 : ℝ) * Real.log 2 * k) 0)]
  · apply PEqualNP.Outside.L_gct_233.finish_log_bound N s Y.card k hN hs hY hy
    nlinarith [sq_nonneg (max (Real.log N - Real.log X.card -
      (699/1000 : ℝ) * Real.log 2 * k) 0)]
