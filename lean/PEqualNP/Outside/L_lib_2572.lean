import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2572

theorem core (α κ H c η t w s U V : ℝ)
    (hH : 0 ≤ H) (hc : 0 < c) (hcH : 2 * H * c ^ 2 ≤ κ)
    (hη1 : η ≤ 1) (hη2 : 2 * η ≤ α * c ^ 2) (hη3 : 4 * c * η ≤ κ)
    (ht : 1 ≤ t) (hT : 2 * H ≤ α * t ^ 2) (hs : s = t ^ 3)
    (hw : |w - α * s| ≤ H * t) (hU : |U| ≤ w) (hV : |V| ≤ s)
    (hV0 : V = 0 → 1 ≤ |U|)
    (hba : V ≠ 0 → κ ≤ |V| * |U + α * V|) :
    η * t ^ 2 ≤ |w * V + s * U| - U * V := by
  subst hs
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < t ^ 3 := pow_pos ht0 3
  have hw0 : 0 ≤ w := le_trans (abs_nonneg U) hU
  obtain ⟨hU1, hU2⟩ := abs_le.mp hU
  obtain ⟨hV1, hV2⟩ := abs_le.mp hV
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  have hX1 := le_abs_self (w * V + t ^ 3 * U)
  have hX2 := neg_abs_le (w * V + t ^ 3 * U)
  have hX3 := abs_nonneg (w * V + t ^ 3 * U)
  have ha : w * V ^ 2 ≤ t ^ 3 * (|w * V + t ^ 3 * U| - U * V) := by
    rcases le_total 0 (w * V + t ^ 3 * U) with h | h
    · rw [abs_of_nonneg h]
      linarith [mul_nonneg h (sub_nonneg.mpr hV2)]
    · rw [abs_of_nonpos h]
      linarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : (0:ℝ) ≤ t ^ 3 + V)]
  have hb : 2 * (U * V) ≤ |w * V + t ^ 3 * U| := by
    rcases le_total 0 U with hu | hu <;> rcases le_total 0 V with hv | hv
    · linarith [mul_nonneg hv (by linarith : (0:ℝ) ≤ w - U),
        mul_nonneg hu (by linarith : (0:ℝ) ≤ t ^ 3 - V)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hu hv]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hu hv]
    · linarith [mul_nonneg (neg_nonneg.mpr hv) (by linarith : (0:ℝ) ≤ w + U),
        mul_nonneg (neg_nonneg.mpr hu) (by linarith : (0:ℝ) ≤ t ^ 3 + V)]
  by_cases hV00 : V = 0
  · have hU1' := hV0 hV00
    subst hV00
    have e : |w * 0 + t ^ 3 * U| - U * 0 = t ^ 3 * |U| := by
      rw [mul_zero, zero_add, mul_zero, sub_zero, abs_mul, abs_of_pos hs0]
    rw [e]
    have k1 : t ^ 3 ≤ t ^ 3 * |U| := le_mul_of_one_le_right hs0.le hU1'
    have k2 : 0 ≤ t ^ 2 * (t - 1) := mul_nonneg (sq_nonneg t) (by linarith)
    have k3 : η * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hη1 (sq_nonneg t)
    linarith
  · rcases le_or_gt (c * t) |V| with hVc | hVc
    · have hct : 0 ≤ c * t := (mul_pos hc ht0).le
      have hV2' : (c * t) ^ 2 ≤ V ^ 2 := by
        rw [← sq_abs V]; exact pow_le_pow_left₀ hct hVc 2
      have k1 : w * (c * t) ^ 2 ≤ w * V ^ 2 := mul_le_mul_of_nonneg_left hV2' hw0
      have k2 : (α * t ^ 3 - H * t) * (c * t) ^ 2 ≤ w * (c * t) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have q1 : 2 * H * c ^ 2 ≤ α * t ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg c)
      have q2 : 2 * η * t ^ 2 ≤ α * c ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hη2 (sq_nonneg t)
      have q3 : 0 ≤ α * c ^ 2 * t ^ 2 - H * c ^ 2 - η * t ^ 2 := by linarith
      have q4 := mul_nonneg hs0.le q3
      have k3 : t ^ 3 * (η * t ^ 2) ≤ (α * t ^ 3 - H * t) * (c * t) ^ 2 := by linarith
      exact le_of_mul_le_mul_left (k3.trans (k2.trans (k1.trans ha))) hs0
    · have hb' := hba hV00
      have e : t ^ 3 * (U + α * V) = (w * V + t ^ 3 * U) + (α * t ^ 3 - w) * V := by ring
      have k1 : t ^ 3 * |U + α * V| ≤ |w * V + t ^ 3 * U| + |α * t ^ 3 - w| * |V| := by
        have h := abs_add_le (w * V + t ^ 3 * U) ((α * t ^ 3 - w) * V)
        rw [← e, abs_mul, abs_mul, abs_of_pos hs0] at h
        exact h
      have k2 : |α * t ^ 3 - w| * |V| ≤ H * t * |V| := by
        rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg V)
      have m1 := mul_le_mul_of_nonneg_left hb' hs0.le
      have m2 := mul_le_mul_of_nonneg_left k1 (abs_nonneg V)
      have m3 := mul_le_mul_of_nonneg_left k2 (abs_nonneg V)
      have k4 : |V| * |w * V + t ^ 3 * U| ≤ c * t * |w * V + t ^ 3 * U| :=
        mul_le_mul_of_nonneg_right hVc.le hX3
      have k5 : H * t * |V| ^ 2 ≤ H * t * (c * t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg V) hVc.le 2)
          (mul_nonneg hH ht0.le)
      have k10 : 2 * H * c ^ 2 * t ^ 3 ≤ κ * t ^ 3 := mul_le_mul_of_nonneg_right hcH hs0.le
      have k6 : t * (t ^ 2 * κ) ≤ t * (2 * c * |w * V + t ^ 3 * U|) := by linarith
      have k7 : t ^ 2 * κ ≤ 2 * c * |w * V + t ^ 3 * U| := le_of_mul_le_mul_left k6 ht0
      have k8 : 4 * c * η * t ^ 2 ≤ κ * t ^ 2 := mul_le_mul_of_nonneg_right hη3 (sq_nonneg t)
      have k11 := mul_le_mul_of_nonneg_left hb hc.le
      have k9 : (4 * c) * (η * t ^ 2) ≤ (4 * c) * (|w * V + t ^ 3 * U| - U * V) := by
        linarith
      exact le_of_mul_le_mul_left k9 (by linarith)

theorem main (α : ℝ) (hα : 0 < α) (κ : ℝ) (hκ : 0 < κ)
    (hba : ∀ (q : Nat) (p : ℤ), 0 < q → κ ≤ (q : ℝ)*|(q : ℝ)*α-(p : ℝ)|)
    (H : ℝ) (hH : 0 ≤ H) : ∃ η : ℝ, 0 < η ∧ ∃ S₀ : Nat, 1 ≤ S₀ ∧
   ∀ W S : Nat, 0 < W → S₀ ≤ S →
     |(W : ℝ)-α*(S : ℝ)| ≤ H*(S : ℝ)^(1/3 : ℝ) →
     ∀ i j : Nat, i ≤ W → j ≤ S →
       (2*i = W ∧ 2*j = S) ∨
       4*(min (i*j) ((W-i)*(S-j)) : ℝ)+η*(S : ℝ)^(2/3 : ℝ) ≤ (W : ℝ)*(S : ℝ) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = κ / (2 * H + κ) := ⟨_, rfl⟩
  have hHκ : 0 < 2 * H + κ := by linarith
  have hc : 0 < c := by rw [hcdef]; exact div_pos hκ hHκ
  have hc1 : c * (2 * H + κ) = κ := by rw [hcdef]; exact div_mul_cancel₀ κ hHκ.ne'
  have hcle : c ≤ 1 := by
    rcases le_or_gt c 1 with h | h
    · exact h
    · linarith [mul_pos (sub_pos.mpr h) hκ, mul_nonneg hc.le hH]
  have hcH : 2 * H * c ^ 2 ≤ κ := by
    linarith [mul_nonneg hH (mul_nonneg hc.le (sub_nonneg.mpr hcle)), mul_nonneg hc.le hκ.le]
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (min 1 (α * c ^ 2 / 2)) (κ / (4 * c)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    exact lt_min (lt_min one_pos (div_pos (mul_pos hα (pow_pos hc 2)) (by norm_num)))
      (div_pos hκ (mul_pos (by norm_num) hc))
  have hη1 : η ≤ 1 := by rw [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : 2 * η ≤ α * c ^ 2 := by
    have h : η ≤ α * c ^ 2 / 2 := by
      rw [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hη3 : 4 * c * η ≤ κ := by
    have h : η ≤ κ / (4 * c) := by rw [hηdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 2 * H / α + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * H / α := div_nonneg (by linarith) hα.le
    linarith
  have hM0 : 0 < M := by linarith
  have hMα : α * (M - 1) = 2 * H := by
    have h : M - 1 = 2 * H / α := by rw [hMdef]; ring
    rw [h, mul_comm]; exact div_mul_cancel₀ (2 * H) hα.ne'
  have hS₀ : 0 < ⌈M ^ 3⌉₊ := Nat.ceil_pos.mpr (pow_pos hM0 3)
  refine ⟨η, hη0, ⌈M ^ 3⌉₊, by omega, ?_⟩
  intro W S hW hS hWS i j hi hj
  have hS1' : 1 ≤ S := by omega
  have hS1 : (1:ℝ) ≤ S := by exact_mod_cast hS1'
  have hS0 : (0:ℝ) < S := by linarith
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (S:ℝ) ^ (1/3 : ℝ) := ⟨_, rfl⟩
  rw [← htdef] at hWS
  have ht0 : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos hS0 _
  have ht3 : t ^ 3 = (S:ℝ) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
  have ht2 : (S:ℝ) ^ (2/3 : ℝ) = t ^ 2 := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
  have hSM : M ^ 3 ≤ (S:ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hS)
  have htM : M ≤ t := by
    rcases le_or_gt M t with h | h
    · exact h
    · have hpos : 0 < M ^ 2 + M * t + t ^ 2 :=
        (add_pos_of_pos_of_nonneg (add_pos (pow_pos hM0 2) (mul_pos hM0 ht0)) (sq_nonneg t))
      linarith [mul_pos (sub_pos.mpr h) hpos]
  have ht1 : 1 ≤ t := le_trans hM1 htM
  have hT : 2 * H ≤ α * t ^ 2 := by
    have h1 : M - 1 ≤ t ^ 2 := by linarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)]
    linarith [mul_le_mul_of_nonneg_left h1 hα.le]
  by_cases hcen : 2 * i = W ∧ 2 * j = S
  · exact Or.inl hcen
  right
  rw [ht2]
  have hiW : (i:ℝ) ≤ W := by exact_mod_cast hi
  have hjS : (j:ℝ) ≤ S := by exact_mod_cast hj
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hU : |2 * (i:ℝ) - W| ≤ W := abs_le.mpr ⟨by linarith, by linarith⟩
  have hV : |2 * (j:ℝ) - S| ≤ S := abs_le.mpr ⟨by linarith, by linarith⟩
  have hV0 : 2 * (j:ℝ) - S = 0 → 1 ≤ |2 * (i:ℝ) - W| := by
    intro h
    have h2j : 2 * j = S := by
      have h' : ((2 * j : ℕ) : ℝ) = S := by push_cast; linarith
      exact_mod_cast h'
    have h2i : 2 * i ≠ W := fun h' => hcen ⟨h', h2j⟩
    rcases Nat.lt_or_gt_of_ne h2i with h3 | h3
    · have h3' : 2 * i + 1 ≤ W := by omega
      have h4 : ((2 * i + 1 : ℕ) : ℝ) ≤ W := by exact_mod_cast h3'
      push_cast at h4
      exact le_abs.mpr (Or.inr (by linarith))
    · have h3' : W + 1 ≤ 2 * i := by omega
      have h4 : ((W + 1 : ℕ) : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast h3'
      push_cast at h4
      exact le_abs.mpr (Or.inl (by linarith))
  have hba' : 2 * (j:ℝ) - S ≠ 0 →
      κ ≤ |2 * (j:ℝ) - S| * |2 * (i:ℝ) - W + α * (2 * (j:ℝ) - S)| := by
    intro h
    rcases lt_or_gt_of_ne h with h3 | h3
    · have hlt : 2 * j < S := by
        have h' : ((2 * j : ℕ) : ℝ) < S := by push_cast; linarith
        exact_mod_cast h'
      have h5 := hba (S - 2 * j) (2 * (i:ℤ) - W) (by omega)
      push_cast [Nat.cast_sub hlt.le] at h5
      rw [abs_of_neg h3]
      have e : 2 * (i:ℝ) - W + α * (2 * (j:ℝ) - S) = -(((S:ℝ) - 2 * j) * α - (2 * i - W)) := by
        ring
      rw [e, abs_neg]
      linarith
    · have hlt : S < 2 * j := by
        have h' : (S : ℝ) < ((2 * j : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h'
      have h5 := hba (2 * j - S) ((W:ℤ) - 2 * i) (by omega)
      push_cast [Nat.cast_sub hlt.le] at h5
      rw [abs_of_pos h3]
      have e : 2 * (i:ℝ) - W + α * (2 * (j:ℝ) - S) = (2 * (j:ℝ) - S) * α - (W - 2 * i) := by
        ring
      rw [e]
      linarith
  have key := core α κ H c η t W S (2 * (i:ℝ) - W) (2 * (j:ℝ) - S) hH hc hcH hη1 hη2 hη3
    ht1 hT ht3.symm hWS hU hV hV0 hba'
  rcases le_total 0 ((W:ℝ) * (2 * (j:ℝ) - S) + S * (2 * (i:ℝ) - W)) with hX | hX
  · rw [abs_of_nonneg hX] at key
    have hm := min_le_right ((i:ℝ) * j) (((W:ℝ) - i) * ((S:ℝ) - j))
    linarith
  · rw [abs_of_nonpos hX] at key
    have hm := min_le_left ((i:ℝ) * j) (((W:ℝ) - i) * ((S:ℝ) - j))
    linarith

end PEqualNP.Outside.L_lib_2572

theorem PEqualNP.Outside.L_lib_2572 : ∀ α : ℝ, 0 < α →
 (∃ κ : ℝ, 0 < κ ∧ ∀ (q : Nat) (p : ℤ), 0 < q →
   κ ≤ (q : ℝ)*|(q : ℝ)*α-(p : ℝ)|) →
 ∀ H : ℝ, 0 ≤ H → ∃ η : ℝ, 0 < η ∧ ∃ S₀ : Nat, 1 ≤ S₀ ∧
   ∀ W S : Nat, 0 < W → S₀ ≤ S →
     |(W : ℝ)-α*(S : ℝ)| ≤ H*(S : ℝ)^(1/3 : ℝ) →
     ∀ i j : Nat, i ≤ W → j ≤ S →
       (2*i = W ∧ 2*j = S) ∨
       4*(min (i*j) ((W-i)*(S-j)) : ℝ)+η*(S : ℝ)^(2/3 : ℝ) ≤ (W : ℝ)*(S : ℝ) := by
  intro α hα hbad H hH
  obtain ⟨κ, hκ, hba⟩ := hbad
  exact PEqualNP.Outside.L_lib_2572.main α hα κ hκ hba H hH
