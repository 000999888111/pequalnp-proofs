import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_1995_aux

/-! ## Nat-level layouts built by inserting tiles next to site `0`. -/

def St (r s τ : ℕ) : Prop :=
  (0 < τ ∧ τ < 2*r+1 ∧ τ % 2 = 1) ∨ (2*r+1 < τ ∧ τ % 2 = 0 ∧ τ < 2*(r+s+1))

def Good (r s : ℕ) (μ ρ : ℕ → ℕ) : Prop :=
  (∀ x, x < 2*(r+s+1) → μ x < 2*(r+s+1)) ∧
  (∀ x, x < 2*(r+s+1) → μ (μ x) = x) ∧
  (∀ x, x < 2*(r+s+1) → μ x ≠ x) ∧
  (∀ i j k l, i < j → j < k → k < l → l < 2*(r+s+1) → μ i = k → μ j ≠ l) ∧
  (∀ x, x < 2*(r+s+1) → ρ (μ x) = ρ x) ∧
  (∀ x y, x < 2*(r+s+1) → y < 2*(r+s+1) → ρ x = ρ y → y = x ∨ y = μ x) ∧
  ρ 0 = 0 ∧ ρ (2*r+1) = r+s ∧ (∀ x, x < 2*(r+s+1) → ρ x ≤ r+s) ∧
  (∀ t, 1 ≤ t → t ≤ r+s → ∃ τ, St r s τ ∧
     ((ρ τ + 1 = t ∧ ρ (τ+1) = t) ∨ (ρ τ = t ∧ ρ (τ+1) + 1 = t)))

def base (x : ℕ) : ℕ := 1 - x
def baseρ (_ : ℕ) : ℕ := 0

lemma good_base : Good 0 0 base baseρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [base]; omega
  · intro x hx; simp only [base]; omega
  · intro x hx; simp only [base]; omega
  · intro i j k l h1 h2 h3 h4; omega
  · intro x _; rfl
  · intro x y hx hy _; simp only [base]; omega
  · rfl
  · rfl
  · intro x _; simp [baseρ]
  · intro t h1 h2; omega

def insA (μ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then μ 0 + 2
  else if x = μ 0 + 2 then 2 else μ (x - 2) + 2

def insAρ (ρ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ≤ 1 then 0 else if x = 2 then 1 else ρ (x - 2) + 1

lemma insA_zero (μ : ℕ → ℕ) : insA μ 0 = 1 := by simp [insA]
lemma insA_one (μ : ℕ → ℕ) : insA μ 1 = 0 := by simp [insA]
lemma insA_two (μ : ℕ → ℕ) : insA μ 2 = μ 0 + 2 := by simp [insA]
lemma insA_m (μ : ℕ → ℕ) : insA μ (μ 0 + 2) = 2 := by
  unfold insA
  rw [if_neg (by omega : ¬(μ 0 + 2 = 0)), if_neg (by omega : ¬(μ 0 + 2 = 1))]
  by_cases h : μ 0 + 2 = 2
  · rw [if_pos h, h]
  · rw [if_neg h, if_pos rfl]
lemma insA_o (μ : ℕ → ℕ) (y : ℕ) (hy : 1 ≤ y) (hy' : y ≠ μ 0) :
    insA μ (y + 2) = μ y + 2 := by
  unfold insA
  rw [if_neg (by omega : ¬(y + 2 = 0)), if_neg (by omega : ¬(y + 2 = 1)),
    if_neg (by omega : ¬(y + 2 = 2)), if_neg (by omega : ¬(y + 2 = μ 0 + 2)), Nat.add_sub_cancel]

lemma insAρ_le (ρ : ℕ → ℕ) (x : ℕ) (hx : x ≤ 1) : insAρ ρ x = 0 := by
  simp [insAρ, hx]
lemma insAρ_two (ρ : ℕ → ℕ) : insAρ ρ 2 = 1 := by simp [insAρ]
lemma insAρ_o (ρ : ℕ → ℕ) (y : ℕ) (hy : 1 ≤ y) : insAρ ρ (y + 2) = ρ y + 1 := by
  unfold insAρ
  rw [if_neg (by omega : ¬(y + 2 ≤ 1)), if_neg (by omega : ¬(y + 2 = 2)), Nat.add_sub_cancel]

lemma good_insA {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) :
    Good (r+1) s (insA μ) (insAρ ρ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hm0 : μ 0 < 2*(r+s+1) := h1 0 (by omega)
  have hm0' : μ 0 ≠ 0 := h3 0 (by omega)
  have hmm : μ (μ 0) = 0 := h2 0 (by omega)
  have hrm : ρ (μ 0) = 0 := by rw [h5 0 (by omega), h7]
  have hne0 : ∀ y, y < 2*(r+s+1) → y ≠ μ 0 → μ y ≠ 0 := by
    intro y hy hy' h0; apply hy'; rw [← h2 y hy, h0]
  have hnem : ∀ y, y < 2*(r+s+1) → y ≠ 0 → μ y ≠ μ 0 := by
    intro y hy hy' h0; apply hy'; rw [← h2 y hy, h0, hmm]
  have cs : ∀ x, x < 2*(r+1+s+1) → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = μ 0 + 2 ∨
      ∃ y, x = y + 2 ∧ 1 ≤ y ∧ y < 2*(r+s+1) ∧ y ≠ μ 0 := by
    intro x hx
    by_cases h3' : x < 3
    · omega
    · by_cases hxm : x = μ 0 + 2
      · omega
      · right; right; right; right
        exact ⟨x - 2, by omega, by omega, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insA_zero]; omega
    · rw [insA_one]; omega
    · rw [insA_two]; omega
    · rw [insA_m]; omega
    · rw [insA_o μ y hy1 hy3]; have := h1 y hy2; omega
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insA_zero, insA_one]
    · rw [insA_one, insA_zero]
    · rw [insA_two, insA_m]
    · rw [insA_m, insA_two]
    · have hy4 := hne0 y hy2 hy3
      rw [insA_o μ y hy1 hy3, insA_o μ (μ y) (by omega) (hnem y hy2 (by omega)), h2 y hy2]
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insA_zero]; omega
    · rw [insA_one]; omega
    · rw [insA_two]; omega
    · rw [insA_m]; omega
    · rw [insA_o μ y hy1 hy3]; have := h3 y hy2; omega
  · intro i j k l hij hjk hkl hl hik hjl
    rcases cs i (by omega) with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insA_zero] at hik; omega
    · rw [insA_one] at hik; omega
    · rw [insA_two] at hik
      rcases cs j (by omega) with rfl | rfl | rfl | rfl | ⟨z, rfl, hz1, hz2, hz3⟩
      · omega
      · omega
      · omega
      · omega
      · rw [insA_o μ z hz1 hz3] at hjl
        exact h4 0 z (μ 0) (μ z) (by omega) (by omega) (by omega) (h1 z hz2) rfl rfl
    · rw [insA_m] at hik; omega
    · rw [insA_o μ y hy1 hy3] at hik
      rcases cs j (by omega) with rfl | rfl | rfl | rfl | ⟨z, rfl, hz1, hz2, hz3⟩
      · omega
      · omega
      · omega
      · rw [insA_m] at hjl; omega
      · rw [insA_o μ z hz1 hz3] at hjl
        exact h4 y z (μ y) (μ z) (by omega) (by omega) (by omega) (h1 z hz2) rfl rfl
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insA_zero, insAρ_le _ 1 le_rfl, insAρ_le _ 0 (by omega)]
    · rw [insA_one, insAρ_le _ 1 le_rfl, insAρ_le _ 0 (by omega)]
    · rw [insA_two, insAρ_o ρ (μ 0) (by omega), hrm, insAρ_two]
    · rw [insA_m, insAρ_o ρ (μ 0) (by omega), hrm, insAρ_two]
    · have hy4 := hne0 y hy2 hy3
      rw [insA_o μ y hy1 hy3, insAρ_o ρ (μ y) (by omega), insAρ_o ρ y hy1, h5 y hy2]
  · intro x y hx hy hxy
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨u, rfl, hu1, hu2, hu3⟩
    · rw [insAρ_le _ 0 (by omega)] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨v, rfl, hv1, hv2, hv3⟩
      · left; rfl
      · right; rw [insA_zero]
      · rw [insAρ_two] at hxy; omega
      · rw [insAρ_o ρ (μ 0) (by omega)] at hxy; omega
      · rw [insAρ_o ρ v hv1] at hxy; omega
    · rw [insAρ_le _ 1 le_rfl] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨v, rfl, hv1, hv2, hv3⟩
      · right; rw [insA_one]
      · left; rfl
      · rw [insAρ_two] at hxy; omega
      · rw [insAρ_o ρ (μ 0) (by omega)] at hxy; omega
      · rw [insAρ_o ρ v hv1] at hxy; omega
    · rw [insAρ_two] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨v, rfl, hv1, hv2, hv3⟩
      · rw [insAρ_le _ 0 (by omega)] at hxy; omega
      · rw [insAρ_le _ 1 le_rfl] at hxy; omega
      · left; rfl
      · right; rw [insA_two]
      · rw [insAρ_o ρ v hv1] at hxy
        exfalso
        rcases h6 0 v (by omega) hv2 (by rw [h7]; omega) with h | h
        · omega
        · exact hv3 h
    · rw [insAρ_o ρ (μ 0) (by omega), hrm] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨v, rfl, hv1, hv2, hv3⟩
      · rw [insAρ_le _ 0 (by omega)] at hxy; omega
      · rw [insAρ_le _ 1 le_rfl] at hxy; omega
      · right; rw [insA_m]
      · left; rfl
      · rw [insAρ_o ρ v hv1] at hxy
        exfalso
        rcases h6 0 v (by omega) hv2 (by rw [h7]; omega) with h | h
        · omega
        · exact hv3 h
    · rw [insAρ_o ρ u hu1] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨v, rfl, hv1, hv2, hv3⟩
      · rw [insAρ_le _ 0 (by omega)] at hxy; omega
      · rw [insAρ_le _ 1 le_rfl] at hxy; omega
      · rw [insAρ_two] at hxy
        exfalso
        rcases h6 0 u (by omega) hu2 (by rw [h7]; omega) with h | h
        · omega
        · exact hu3 h
      · rw [insAρ_o ρ (μ 0) (by omega), hrm] at hxy
        exfalso
        rcases h6 0 u (by omega) hu2 (by rw [h7]; omega) with h | h
        · omega
        · exact hu3 h
      · rw [insAρ_o ρ v hv1] at hxy
        rcases h6 u v hu2 hv2 (by omega) with h | h
        · left; rw [h]
        · right; rw [insA_o μ u hu1 hu3, h]
  · exact insAρ_le _ 0 (by omega)
  · show insAρ ρ (2*(r+1)+1) = r + 1 + s
    rw [show 2*(r+1)+1 = (2*r+1) + 2 by ring, insAρ_o ρ (2*r+1) (by omega), h8]; ring
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
    · rw [insAρ_le _ 0 (by omega)]; omega
    · rw [insAρ_le _ 1 le_rfl]; omega
    · rw [insAρ_two]; omega
    · rw [insAρ_o ρ (μ 0) (by omega), hrm]; omega
    · rw [insAρ_o ρ y hy1]; have := h9 y hy2; omega
  · intro t ht1 ht2
    by_cases ht : t = 1
    · subst ht
      refine ⟨1, ?_, ?_⟩
      · unfold St; omega
      · left
        show insAρ ρ 1 + 1 = 1 ∧ insAρ ρ 2 = 1
        rw [insAρ_le _ 1 le_rfl, insAρ_two]
        exact ⟨rfl, rfl⟩
    · obtain ⟨τ, hτ, hρ⟩ := h10 (t-1) (by omega) (by omega)
      have hτ1 : 1 ≤ τ := by unfold St at hτ; omega
      refine ⟨τ + 2, ?_, ?_⟩
      · unfold St at hτ ⊢; omega
      · rw [insAρ_o ρ τ hτ1, show τ + 2 + 1 = (τ + 1) + 2 by ring,
          insAρ_o ρ (τ+1) (by omega)]
        omega

def insC (N : ℕ) (μ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then N + 1 else if x = N + 1 then 0 else if x = N then μ 0
  else if x = μ 0 then N else μ x

def insCρ (N : ℕ) (ρ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = N + 1 then 0 else if x = N then 1 else ρ x + 1

lemma insC_zero (N : ℕ) (μ : ℕ → ℕ) : insC N μ 0 = N + 1 := by simp [insC]
lemma insC_top (N : ℕ) (μ : ℕ → ℕ) : insC N μ (N+1) = 0 := by simp [insC]
lemma insC_N (N : ℕ) (μ : ℕ → ℕ) (hN : N ≠ 0) : insC N μ N = μ 0 := by
  unfold insC; split_ifs <;> first | omega | rfl
lemma insC_m (N : ℕ) (μ : ℕ → ℕ) (h0 : μ 0 ≠ 0) (hlt : μ 0 < N) : insC N μ (μ 0) = N := by
  unfold insC; split_ifs <;> first | omega | rfl
lemma insC_o (N : ℕ) (μ : ℕ → ℕ) (x : ℕ) (hx0 : x ≠ 0) (hxN : x < N) (hxm : x ≠ μ 0) :
    insC N μ x = μ x := by
  unfold insC; split_ifs <;> first | omega | rfl

lemma insCρ_zero (N : ℕ) (ρ : ℕ → ℕ) : insCρ N ρ 0 = 0 := by simp [insCρ]
lemma insCρ_top (N : ℕ) (ρ : ℕ → ℕ) : insCρ N ρ (N+1) = 0 := by simp [insCρ]
lemma insCρ_N (N : ℕ) (ρ : ℕ → ℕ) (hN : N ≠ 0) : insCρ N ρ N = 1 := by
  unfold insCρ; split_ifs <;> first | omega | rfl
lemma insCρ_o (N : ℕ) (ρ : ℕ → ℕ) (x : ℕ) (hx0 : x ≠ 0) (hxN : x < N) :
    insCρ N ρ x = ρ x + 1 := by
  unfold insCρ; split_ifs <;> first | omega | rfl

lemma good_insC {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) :
    Good r (s+1) (insC (2*(r+s+1)) μ) (insCρ (2*(r+s+1)) ρ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hm0 : μ 0 < 2*(r+s+1) := h1 0 (by omega)
  have hm0' : μ 0 ≠ 0 := h3 0 (by omega)
  have hmm : μ (μ 0) = 0 := h2 0 (by omega)
  have hrm : ρ (μ 0) = 0 := by rw [h5 0 (by omega), h7]
  have hne0 : ∀ y, y < 2*(r+s+1) → y ≠ μ 0 → μ y ≠ 0 := by
    intro y hy hy' h0; apply hy'; rw [← h2 y hy, h0]
  have hnem : ∀ y, y < 2*(r+s+1) → y ≠ 0 → μ y ≠ μ 0 := by
    intro y hy hy' h0; apply hy'; rw [← h2 y hy, h0, hmm]
  have hNz : 2*(r+s+1) ≠ 0 := by omega
  have cs : ∀ x, x < 2*(r+(s+1)+1) → x = 0 ∨ x = 2*(r+s+1)+1 ∨ x = 2*(r+s+1) ∨ x = μ 0 ∨
      (x ≠ 0 ∧ x < 2*(r+s+1) ∧ x ≠ μ 0) := by
    intro x hx; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insC_zero]; omega
    · rw [insC_top]; omega
    · rw [insC_N _ _ hNz]; omega
    · rw [insC_m _ _ hm0' hm0]; omega
    · rw [insC_o _ _ x hx0 hxN hxm]; have := h1 x hxN; omega
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insC_zero, insC_top]
    · rw [insC_top, insC_zero]
    · rw [insC_N _ _ hNz, insC_m _ _ hm0' hm0]
    · rw [insC_m _ _ hm0' hm0, insC_N _ _ hNz]
    · rw [insC_o _ _ x hx0 hxN hxm,
        insC_o _ _ (μ x) (hne0 x hxN hxm) (h1 x hxN) (hnem x hxN hx0), h2 x hxN]
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insC_zero]; omega
    · rw [insC_top]; omega
    · rw [insC_N _ _ hNz]; omega
    · rw [insC_m _ _ hm0' hm0]; omega
    · rw [insC_o _ _ x hx0 hxN hxm]; exact h3 x hxN
  · intro i j k l hij hjk hkl hl hik hjl
    rcases cs i (by omega) with rfl | rfl | rfl | rfl | ⟨hi0, hiN, him⟩
    · rw [insC_zero] at hik; omega
    · rw [insC_top] at hik; omega
    · rw [insC_N _ _ hNz] at hik; omega
    · rw [insC_m _ _ hm0' hm0] at hik
      rcases cs j (by omega) with rfl | rfl | rfl | rfl | ⟨hj0, hjN, hjm⟩
      · omega
      · omega
      · omega
      · omega
      · rw [insC_o _ _ j hj0 hjN hjm] at hjl; have := h1 j hjN; omega
    · rw [insC_o _ _ i hi0 hiN him] at hik
      have hik' := h1 i hiN
      rcases cs j (by omega) with rfl | rfl | rfl | rfl | ⟨hj0, hjN, hjm⟩
      · omega
      · omega
      · omega
      · rw [insC_m _ _ hm0' hm0] at hjl
        exact h4 0 i (μ 0) (μ i) (by omega) (by omega) (by omega) (h1 i hiN) rfl rfl
      · rw [insC_o _ _ j hj0 hjN hjm] at hjl
        exact h4 i j (μ i) (μ j) (by omega) (by omega) (by omega) (h1 j hjN) rfl rfl
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insC_zero, insCρ_top, insCρ_zero]
    · rw [insC_top, insCρ_top, insCρ_zero]
    · rw [insC_N _ _ hNz, insCρ_o _ _ (μ 0) hm0' hm0, hrm, insCρ_N _ _ hNz]
    · rw [insC_m _ _ hm0' hm0, insCρ_o _ _ (μ 0) hm0' hm0, hrm, insCρ_N _ _ hNz]
    · rw [insC_o _ _ x hx0 hxN hxm, insCρ_o _ _ (μ x) (hne0 x hxN hxm) (h1 x hxN),
        insCρ_o _ _ x hx0 hxN, h5 x hxN]
  · intro x y hx hy hxy
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insCρ_zero] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨hy0, hyN, hym⟩
      · left; rfl
      · right; rw [insC_zero]
      · rw [insCρ_N _ _ hNz] at hxy; omega
      · rw [insCρ_o _ _ (μ 0) hm0' hm0] at hxy; omega
      · rw [insCρ_o _ _ y hy0 hyN] at hxy; omega
    · rw [insCρ_top] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨hy0, hyN, hym⟩
      · right; rw [insC_top]
      · left; rfl
      · rw [insCρ_N _ _ hNz] at hxy; omega
      · rw [insCρ_o _ _ (μ 0) hm0' hm0] at hxy; omega
      · rw [insCρ_o _ _ y hy0 hyN] at hxy; omega
    · rw [insCρ_N _ _ hNz] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨hy0, hyN, hym⟩
      · rw [insCρ_zero] at hxy; omega
      · rw [insCρ_top] at hxy; omega
      · left; rfl
      · right; rw [insC_N _ _ hNz]
      · rw [insCρ_o _ _ y hy0 hyN] at hxy
        exfalso
        rcases h6 0 y (by omega) hyN (by rw [h7]; omega) with h | h
        · exact hy0 h
        · exact hym h
    · rw [insCρ_o _ _ (μ 0) hm0' hm0, hrm] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨hy0, hyN, hym⟩
      · rw [insCρ_zero] at hxy; omega
      · rw [insCρ_top] at hxy; omega
      · right; rw [insC_m _ _ hm0' hm0]
      · left; rfl
      · rw [insCρ_o _ _ y hy0 hyN] at hxy
        exfalso
        rcases h6 0 y (by omega) hyN (by rw [h7]; omega) with h | h
        · exact hy0 h
        · exact hym h
    · rw [insCρ_o _ _ x hx0 hxN] at hxy
      rcases cs y hy with rfl | rfl | rfl | rfl | ⟨hy0, hyN, hym⟩
      · rw [insCρ_zero] at hxy; omega
      · rw [insCρ_top] at hxy; omega
      · rw [insCρ_N _ _ hNz] at hxy
        exfalso
        rcases h6 0 x (by omega) hxN (by rw [h7]; omega) with h | h
        · exact hx0 h
        · exact hxm h
      · rw [insCρ_o _ _ (μ 0) hm0' hm0, hrm] at hxy
        exfalso
        rcases h6 0 x (by omega) hxN (by rw [h7]; omega) with h | h
        · exact hx0 h
        · exact hxm h
      · rw [insCρ_o _ _ y hy0 hyN] at hxy
        rcases h6 x y hxN hyN (by omega) with h | h
        · left; exact h
        · right; rw [insC_o _ _ x hx0 hxN hxm]; exact h
  · exact insCρ_zero _ _
  · rw [insCρ_o _ _ (2*r+1) (by omega) (by omega), h8]; ring
  · intro x hx
    rcases cs x hx with rfl | rfl | rfl | rfl | ⟨hx0, hxN, hxm⟩
    · rw [insCρ_zero]; omega
    · rw [insCρ_top]; omega
    · rw [insCρ_N _ _ hNz]; omega
    · rw [insCρ_o _ _ (μ 0) hm0' hm0, hrm]; omega
    · rw [insCρ_o _ _ x hx0 hxN]; have := h9 x hxN; omega
  · intro t ht1 ht2
    by_cases ht : t = 1
    · subst ht
      refine ⟨2*(r+s+1), ?_, ?_⟩
      · unfold St; omega
      · right
        exact ⟨insCρ_N _ _ hNz, by rw [insCρ_top]⟩
    · obtain ⟨τ, hτ, hρ⟩ := h10 (t-1) (by omega) (by omega)
      unfold St at hτ
      refine ⟨τ, ?_, ?_⟩
      · unfold St; omega
      · rw [insCρ_o _ _ τ (by omega) (by omega), insCρ_o _ _ (τ+1) (by omega) (by omega)]
        omega

/-! ### Iterated insertions -/

def iterA : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, μ => μ
  | k+1, μ => insA (iterA k μ)

def iterAρ : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, ρ => ρ
  | k+1, ρ => insAρ (iterAρ k ρ)

def iterC : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, μ => μ
  | k+1, N, μ => insC (N + 2*k) (iterC k N μ)

def iterCρ : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, _, ρ => ρ
  | k+1, N, ρ => insCρ (N + 2*k) (iterCρ k N ρ)

lemma good_iterA {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) (k : ℕ) :
    Good (r+k) s (iterA k μ) (iterAρ k ρ) := by
  induction k with
  | zero => exact h
  | succ k ih => exact good_insA ih

lemma good_iterC {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) (k : ℕ) :
    Good r (s+k) (iterC k (2*(r+s+1)) μ) (iterCρ k (2*(r+s+1)) ρ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have e : 2*(r+s+1) + 2*k = 2*(r+(s+k)+1) := by ring
    show Good r (s+k+1) (insC (2*(r+s+1) + 2*k) (iterC k (2*(r+s+1)) μ))
      (insCρ (2*(r+s+1) + 2*k) (iterCρ k (2*(r+s+1)) ρ))
    rw [e]; exact good_insC ih

lemma good_iterA' {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) (k r' : ℕ) (hr : r' = r + k) :
    Good r' s (iterA k μ) (iterAρ k ρ) := by
  subst hr; exact good_iterA h k

lemma good_iterC' {r s : ℕ} {μ ρ : ℕ → ℕ} (h : Good r s μ ρ) (k s' N : ℕ) (hs : s' = s + k)
    (hN : N = 2*(r+s+1)) : Good r s' (iterC k N μ) (iterCρ k N ρ) := by
  subst hs hN; exact good_iterC h k

lemma iterA_zero (μ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) : iterA k μ 0 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact insA_zero _

lemma iterA_even (μ : ℕ → ℕ) (k : ℕ) : ∀ t, t < k → iterA k μ (2*t) = 2*t+1 := by
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht
    show insA (iterA k μ) (2*t) = 2*t+1
    by_cases h0 : t = 0
    · subst h0; exact insA_zero _
    · by_cases h1 : t = 1
      · subst h1
        rw [show 2*1 = 2 by rfl, insA_two, iterA_zero μ k (by omega)]
      · rw [show 2*t = 2*(t-1) + 2 by omega,
          insA_o (iterA k μ) (2*(t-1)) (by omega) (by rw [iterA_zero μ k (by omega)]; omega),
          ih (t-1) (by omega)]
        try omega

lemma iterA_top (μ : ℕ → ℕ) (k : ℕ) : iterA k μ (2*k) = μ 0 + 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show insA (iterA k μ) (2*(k+1)) = μ 0 + 2*(k+1)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact insA_two μ
    · rw [show 2*(k+1) = 2*k + 2 by ring,
        insA_o (iterA k μ) (2*k) (by omega) (by rw [iterA_zero μ k hk]; omega), ih]
      ring

lemma iterA_shift (μ : ℕ → ℕ) (k x : ℕ) (hx : 1 ≤ x) (hxm : x ≠ μ 0) :
    iterA k μ (x + 2*k) = μ x + 2*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show insA (iterA k μ) (x + 2*(k+1)) = μ x + 2*(k+1)
    have hne : x + 2*k ≠ iterA k μ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hxm
      · rw [iterA_zero μ k hk]; omega
    rw [show x + 2*(k+1) = (x + 2*k) + 2 by ring,
      insA_o (iterA k μ) (x + 2*k) (by omega) hne, ih]
    ring

lemma iterC_zero' (N : ℕ) (μ : ℕ → ℕ) (k : ℕ) : iterC (k+1) N μ 0 = N + 2*k + 1 :=
  insC_zero _ _

lemma iterC_low (N : ℕ) (μ : ℕ → ℕ) (k x : ℕ) (hx0 : x ≠ 0) (hxN : x < N) (hxm : x ≠ μ 0) :
    iterC k N μ x = μ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show insC (N + 2*k) (iterC k N μ) x = μ x
    have hne : x ≠ iterC k N μ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hxm
      · rw [show k = (k-1)+1 by omega, iterC_zero']; omega
    rw [insC_o (N + 2*k) (iterC k N μ) x hx0 (by omega) hne, ih]

lemma iterC_N (N : ℕ) (μ : ℕ → ℕ) (k : ℕ) (hN : N ≠ 0) (hk : 1 ≤ k) : iterC k N μ N = μ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    show insC (N + 2*k) (iterC k N μ) N = μ 0
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact insC_N N μ hN
    · have hne : N ≠ iterC k N μ 0 := by
        rw [show k = (k-1)+1 by omega, iterC_zero']; omega
      rw [insC_o (N + 2*k) (iterC k N μ) N hN (by omega) hne, ih hk']

lemma iterC_mid (N : ℕ) (μ : ℕ → ℕ) (k t : ℕ) (ht : t + 1 < k) :
    iterC k N μ (N + 2*t + 2) = N + 2*t + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    show insC (N + 2*k) (iterC k N μ) (N + 2*t + 2) = N + 2*t + 1
    by_cases htk : t + 1 = k
    · subst htk
      rw [show N + 2*t + 2 = N + 2*(t+1) by ring,
        insC_N (N + 2*(t+1)) (iterC (t+1) N μ) (by omega), iterC_zero']
    · have hne : N + 2*t + 2 ≠ iterC k N μ 0 := by
        rw [show k = (k-1)+1 by omega, iterC_zero']; omega
      rw [insC_o (N + 2*k) (iterC k N μ) (N + 2*t + 2) (by omega) (by omega) hne, ih (by omega)]

/-! ### The four families of layouts -/

def L1 (r s : ℕ) : ℕ → ℕ := iterA r (iterC s 2 base)
def L2 (r s : ℕ) : ℕ → ℕ := iterC s (2*(r+1)) (iterA r base)
def L3 (r s i j : ℕ) : ℕ → ℕ :=
  iterC (j-1) (2*(r+s-j+2)) (iterA i (iterC (s-j+1) (2*(r-i+1)) (iterA (r-i) base)))
def L4 (r s i j : ℕ) : ℕ → ℕ :=
  iterA (i-1) (iterC j (2*(r-i+s-j+2)) (iterA (r-i+1) (iterC (s-j) 2 base)))

lemma good_L1 (r s : ℕ) : ∃ ρ, Good r s (L1 r s) ρ :=
  ⟨_, good_iterA' (good_iterC' good_base s s 2 (by ring) (by ring)) r r (by ring)⟩

lemma good_L2 (r s : ℕ) : ∃ ρ, Good r s (L2 r s) ρ :=
  ⟨_, good_iterC' (good_iterA' good_base r r (by ring)) s s (2*(r+1)) (by ring) (by ring)⟩

lemma good_L3 (r s i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r) (hj1 : 1 ≤ j) (hj2 : j ≤ s) :
    ∃ ρ, Good r s (L3 r s i j) ρ :=
  ⟨_, good_iterC' (good_iterA' (good_iterC' (good_iterA' good_base (r-i) (r-i) (by omega))
    (s-j+1) (s-j+1) (2*(r-i+1)) (by omega) (by omega)) i r (by omega))
    (j-1) s (2*(r+s-j+2)) (by omega) (by omega)⟩

lemma good_L4 (r s i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r) (hj1 : 1 ≤ j) (hj2 : j ≤ s) :
    ∃ ρ, Good r s (L4 r s i j) ρ :=
  ⟨_, good_iterA' (good_iterC' (good_iterA' (good_iterC' good_base (s-j) (s-j) 2 (by omega)
    (by omega)) (r-i+1) (r-i+1) (by omega)) j s (2*(r-i+s-j+2)) (by omega) (by omega))
    (i-1) r (by omega)⟩

lemma L1_even (r s t : ℕ) (ht : t < r) : L1 r s (2*t) = 2*t+1 :=
  iterA_even _ r t ht

lemma L1_b (r s : ℕ) (hs : 0 < s) : L1 r s (2*r+2) = 2*r+1 := by
  unfold L1
  have hC0 : iterC s 2 base 0 = 2*s+1 := by
    obtain ⟨j, rfl⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
    rw [iterC_zero']; ring
  have hC2 : iterC s 2 base 2 = 1 := by
    rw [iterC_N 2 base s (by norm_num) hs]; rfl
  have := iterA_shift (iterC s 2 base) r 2 (by norm_num) (by rw [hC0]; omega)
  rw [show 2*r+2 = 2 + 2*r by ring, this, hC2]; ring

lemma L2_top (r s : ℕ) (hrs : 0 < r ∨ s = 0) : L2 r s (2*r) = 2*r+1 := by
  unfold L2
  have hA : iterA r base (2*r) = 2*r+1 := by
    rw [iterA_top]; simp [base]; ring
  rcases hrs with hr | hs
  · rw [iterC_low _ _ _ _ (by omega) (by omega) (by rw [iterA_zero base r hr]; omega), hA]
  · subst hs; exact hA

lemma L2_zero (r s : ℕ) (hrs : 0 < s ∨ r = 0) : L2 r s 0 = 2*(r+s+1) - 1 := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · have hr : r = 0 := by omega
    subst hs hr; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
    unfold L2; rw [iterC_zero']; omega

lemma L2_mid (r s t : ℕ) (ht : t + 1 < s) :
    L2 r s (2*(r+1) + 2*t + 2) = 2*(r+1) + 2*t + 1 :=
  iterC_mid _ _ s t ht

lemma L3_edge (r s i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r) (hj1 : 1 ≤ j) (hj2 : j ≤ s) :
    L3 r s i j (2*i) = 2*(r+s+1) - 2*j + 1 := by
  unfold L3
  have hM10 : iterC (s-j+1) (2*(r-i+1)) (iterA (r-i) base) 0 = 2*(r-i+1) + 2*(s-j) + 1 :=
    iterC_zero' _ _ _
  have hM2 := iterA_top (iterC (s-j+1) (2*(r-i+1)) (iterA (r-i) base)) i
  have hM0 := iterA_zero (iterC (s-j+1) (2*(r-i+1)) (iterA (r-i) base)) i hi1
  rw [iterC_low _ _ _ _ (by omega) (by omega) (by rw [hM0]; omega), hM2, hM10]
  omega

lemma L4_edge (r s i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r) (hj1 : 1 ≤ j) (hj2 : j ≤ s) :
    L4 r s i j (2*(r+s+1) - 2*j) = 2*i - 1 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
  unfold L4
  have hN10 : iterA (r-i+1) (iterC (s-(j'+1)) 2 base) 0 = 1 := iterA_zero _ _ (by omega)
  have hN2n : iterC (j'+1) (2*(r-i+s-(j'+1)+2)) (iterA (r-i+1) (iterC (s-(j'+1)) 2 base))
      (2*(r-i+s-(j'+1)+2)) = 1 := by
    rw [iterC_N _ _ _ (by omega) (by omega), hN10]
  have hN20 : iterC (j'+1) (2*(r-i+s-(j'+1)+2)) (iterA (r-i+1) (iterC (s-(j'+1)) 2 base)) 0
      = 2*(r-i+s-(j'+1)+2) + 2*j' + 1 := iterC_zero' _ _ _
  have hsh := iterA_shift (iterC (j'+1) (2*(r-i+s-(j'+1)+2))
    (iterA (r-i+1) (iterC (s-(j'+1)) 2 base))) (i-1) (2*(r-i+s-(j'+1)+2)) (by omega)
    (by rw [hN20]; omega)
  rw [show 2*(r+s+1) - 2*(j'+1) = 2*(r-i+s-(j'+1)+2) + 2*(i-1) by omega, hsh, hN2n]
  omega




/-! ### The explicit edge set -/

def Ach (r : ℕ) : Finset (ℕ × ℕ) := (Finset.range (r+1)).image (fun k => (2*k, 2*k+1))
def Cch (r s : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 2*(r+s+1)-1)
    ((Finset.range s).image (fun k => (2*(r+s+1) - 2*k - 3, 2*(r+s+1) - 2*k - 2)))
def Cr1 (r s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range r ×ˢ Finset.range s).image (fun p => (2*p.1+2, 2*(r+s+1) - 2*p.2 - 1))
def Cr2 (r s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range r ×ˢ Finset.range s).image (fun p => (2*p.1+1, 2*(r+s+1) - 2*p.2 - 2))
def E0 (r s : ℕ) : Finset (ℕ × ℕ) :=
  if r = 0 then Cch r s else if s = 0 then Ach r else Ach r ∪ Cch r s ∪ Cr1 r s ∪ Cr2 r s

lemma Ach_prop {r : ℕ} {p : ℕ × ℕ} (h : p ∈ Ach r) :
    p.1 % 2 = 0 ∧ p.2 = p.1 + 1 ∧ p.1 ≤ 2*r := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hk
  dsimp only; omega

lemma Cch_prop {r s : ℕ} {p : ℕ × ℕ} (h : p ∈ Cch r s) :
    (p.1 = 0 ∧ p.2 = 2*(r+s+1) - 1) ∨
    (p.1 % 2 = 1 ∧ p.2 = p.1 + 1 ∧ 2*r+1 ≤ p.1 ∧ p.2 < 2*(r+s+1)) := by
  rcases Finset.mem_insert.mp h with h | h
  · subst h; left; exact ⟨rfl, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hk
    right; dsimp only; omega

lemma Cr1_prop {r s : ℕ} {p : ℕ × ℕ} (h : p ∈ Cr1 r s) :
    p.1 % 2 = 0 ∧ 2 ≤ p.1 ∧ p.1 ≤ 2*r ∧ p.2 % 2 = 1 ∧ 2*r+3 ≤ p.2 ∧ p.2 < 2*(r+s+1) := by
  obtain ⟨⟨a, c⟩, hk, rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
  dsimp only at hk ⊢; omega

lemma Cr2_prop {r s : ℕ} {p : ℕ × ℕ} (h : p ∈ Cr2 r s) :
    p.1 % 2 = 1 ∧ p.1 + 1 ≤ 2*r ∧ p.2 % 2 = 0 ∧ 2*r+2 ≤ p.2 ∧ p.2 < 2*(r+s+1) := by
  obtain ⟨⟨a, c⟩, hk, rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
  dsimp only at hk ⊢; omega

lemma card_Ach (r : ℕ) : (Ach r).card = r + 1 := by
  unfold Ach
  rw [Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
    Finset.card_range]

lemma card_Cch (r s : ℕ) : (Cch r s).card = s + 1 := by
  unfold Cch
  have hnot : (0, 2*(r+s+1)-1) ∉ (Finset.range s).image
      (fun k => (2*(r+s+1) - 2*k - 3, 2*(r+s+1) - 2*k - 2)) := by
    intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hk
    simp only [Prod.mk.injEq] at he
    omega
  have hinj : Set.InjOn (fun k => (2*(r+s+1) - 2*k - 3, 2*(r+s+1) - 2*k - 2))
      (↑(Finset.range s) : Set ℕ) := by
    intro a ha c hc h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hc
    simp only [Prod.mk.injEq] at h
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, Finset.card_range]

lemma card_Cr1 (r s : ℕ) : (Cr1 r s).card = r * s := by
  unfold Cr1
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (2*p.1+2, 2*(r+s+1) - 2*p.2 - 1))
      (↑(Finset.range r ×ˢ Finset.range s) : Set (ℕ × ℕ)) := by
    rintro ⟨a, c⟩ ha ⟨a', c'⟩ hc h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha hc
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_Cr2 (r s : ℕ) : (Cr2 r s).card = r * s := by
  unfold Cr2
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (2*p.1+1, 2*(r+s+1) - 2*p.2 - 2))
      (↑(Finset.range r ×ˢ Finset.range s) : Set (ℕ × ℕ)) := by
    rintro ⟨a, c⟩ ha ⟨a', c'⟩ hc h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha hc
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_E0_pos (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (E0 r s).card = r+s+1 + (2*r*s+1) := by
  have e : E0 r s = Ach r ∪ Cch r s ∪ Cr1 r s ∪ Cr2 r s := by
    simp only [E0, if_neg hr.ne', if_neg hs.ne']
  have d1 : Disjoint (Ach r) (Cch r s) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := Ach_prop h1; have := Cch_prop h2; omega
  have d2 : Disjoint (Ach r ∪ Cch r s) (Cr1 r s) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := Cr1_prop h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := Ach_prop h1; omega
    · have := Cch_prop h1; omega
  have d3 : Disjoint (Ach r ∪ Cch r s ∪ Cr1 r s) (Cr2 r s) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := Cr2_prop h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · have := Ach_prop h1; omega
      · have := Cch_prop h1; omega
    · have := Cr1_prop h1; omega
  rw [e, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, card_Ach, card_Cch, card_Cr1, card_Cr2]
  ring

lemma card_E0_nonpos (r s : ℕ) (h : ¬(0 < r ∧ 0 < s)) : (E0 r s).card = r+s+1 + 0 := by
  unfold E0
  by_cases hr : r = 0
  · rw [if_pos hr, card_Cch]; omega
  · rw [if_neg hr, if_pos (by omega), card_Ach]; omega

/-! ### Membership in the edge set from arithmetic shape -/

def Target (r s X Y : ℕ) : Prop :=
  (X % 2 = 0 ∧ Y = X + 1 ∧ X ≤ 2*r ∧ (0 < r ∨ s = 0)) ∨
  (X = 0 ∧ Y = 2*(r+s+1) - 1 ∧ (0 < s ∨ r = 0)) ∨
  (X % 2 = 1 ∧ Y = X + 1 ∧ 2*r+1 ≤ X ∧ (0 < s ∨ r = 0)) ∨
  (X % 2 = 0 ∧ 2 ≤ X ∧ X ≤ 2*r ∧ Y % 2 = 1 ∧ 2*r+3 ≤ Y) ∨
  (X % 2 = 1 ∧ X + 1 ≤ 2*r ∧ Y % 2 = 0 ∧ 2*r+2 ≤ Y)

lemma mem_Ach (r X Y : ℕ) (h1 : X % 2 = 0) (h2 : Y = X + 1) (h3 : X ≤ 2*r) :
    (X, Y) ∈ Ach r := by
  simp only [Ach, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  exact ⟨X/2, by omega, by omega, by omega⟩

lemma mem_Cch0 (r s : ℕ) : (0, 2*(r+s+1)-1) ∈ Cch r s := Finset.mem_insert_self _ _

lemma mem_Cch (r s X Y : ℕ) (h1 : X % 2 = 1) (h2 : Y = X + 1) (h3 : 2*r+1 ≤ X)
    (h4 : Y < 2*(r+s+1)) : (X, Y) ∈ Cch r s := by
  simp only [Cch, Finset.mem_insert, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  right; exact ⟨(2*(r+s+1) - X - 3)/2, by omega, by omega, by omega⟩

lemma mem_Cr1 (r s X Y : ℕ) (h1 : X % 2 = 0) (h2 : 2 ≤ X) (h3 : X ≤ 2*r) (h4 : Y % 2 = 1)
    (h5 : 2*r+3 ≤ Y) (h6 : Y < 2*(r+s+1)) : (X, Y) ∈ Cr1 r s := by
  unfold Cr1
  rw [Finset.mem_image]
  refine ⟨(X/2 - 1, (2*(r+s+1) - Y - 1)/2), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; dsimp only; omega
  · simp only [Prod.mk.injEq]; omega

lemma mem_Cr2 (r s X Y : ℕ) (h1 : X % 2 = 1) (h2 : X + 1 ≤ 2*r) (h3 : Y % 2 = 0)
    (h4 : 2*r+2 ≤ Y) (h5 : Y < 2*(r+s+1)) : (X, Y) ∈ Cr2 r s := by
  unfold Cr2
  rw [Finset.mem_image]
  refine ⟨(X/2, (2*(r+s+1) - Y - 2)/2), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; dsimp only; omega
  · simp only [Prod.mk.injEq]; omega

lemma target_mem (r s X Y : ℕ) (hY : Y < 2*(r+s+1)) (h : Target r s X Y) :
    (X, Y) ∈ E0 r s := by
  unfold E0
  split_ifs with hr hs
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4⟩
    · rw [show X = 0 by omega, show Y = 2*(r+s+1)-1 by omega]; exact mem_Cch0 r s
    · rw [h1, h2]; exact mem_Cch0 r s
    · exact mem_Cch r s X Y h1 h2 h3 hY
    · omega
    · omega
  · rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4⟩
    · exact mem_Ach r X Y h1 h2 h3
    · omega
    · omega
    · omega
    · omega
  · simp only [Finset.mem_union]
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      ⟨h1, h2, h3, h4⟩
    · left; left; left; exact mem_Ach r X Y h1 h2 h3
    · left; left; right; rw [h1, h2]; exact mem_Cch0 r s
    · left; left; right; exact mem_Cch r s X Y h1 h2 h3 hY
    · left; right; exact mem_Cr1 r s X Y h1 h2 h3 h4 h5 hY
    · right; exact mem_Cr2 r s X Y h1 h2 h3 h4 hY

/-! ### Local counting consequences -/

lemma mem_filter_any {α : Type*} {p : α → Prop} (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p d s a

lemma mem_univ_any {α : Type*} (inst : Fintype α) (a : α) : a ∈ @Finset.univ α inst :=
  @Finset.mem_univ α inst a

lemma mem_inter_any {α : Type*} (d : DecidableEq α) (s t : Finset α) (a : α) :
    a ∈ (letI := d; s ∩ t) ↔ a ∈ s ∧ a ∈ t := by
  letI := d; exact Finset.mem_inter

def Lp (b v : ℕ) : Prop := (0 < v ∧ v < b ∧ v % 2 = 1) ∨ (b < v ∧ v % 2 = 0)

def TwoOf (p1 p2 p3 p4 : Prop) : Prop :=
  (p1 ∧ p2) ∨ (p1 ∧ p3) ∨ (p1 ∧ p4) ∨ (p2 ∧ p3) ∨ (p2 ∧ p4) ∨ (p3 ∧ p4)

lemma arith_target (r s X Y : ℕ) (hXY : X < Y) (hY : Y < 2*(r+s+1))
    (CP : X + 1 < Y → TwoOf (X < 2*r+1 ∧ 2*r+1 < Y) (X < 0)
      (Lp (2*r+1) X ∧ X + 1 < Y) (Lp (2*r+1) (Y-1) ∧ X < Y - 1))
    (CX : TwoOf (X = 0) (X ≤ 2*r+1 ∧ 2*r+1 ≤ Y) (1 ≤ X ∧ Lp (2*r+1) (X-1))
      (Lp (2*r+1) Y ∧ Y + 1 < 2*(r+s+1)))
    (CQ : (0 < X ∨ Y + 1 < 2*(r+s+1)) → TwoOf (0 < X) (2*r+1 < X ∨ Y < 2*r+1)
      (1 ≤ X ∧ Lp (2*r+1) (X-1)) (Lp (2*r+1) Y ∧ Y + 1 < 2*(r+s+1))) :
    Target r s X Y := by
  unfold TwoOf Lp at CP CX CQ
  unfold Target
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    clear CX
    by_cases hY1 : Y = 1
    · subst hY1
      left
      refine ⟨by omega, by omega, by omega, ?_⟩
      by_contra hc
      have hq := CQ (Or.inr (by omega))
      clear CP
      omega
    · by_cases hYn : Y + 1 < 2*(r+s+1)
      · exfalso
        have hq := CQ (Or.inr hYn)
        have hp := CP (by omega)
        clear CP CQ
        omega
      · right; left
        have hp := CP (by omega)
        clear CP CQ
        refine ⟨rfl, by omega, by omega⟩
  · clear CQ
    by_cases hY1 : Y = X + 1
    · subst hY1
      clear CP
      by_cases hR : 0 < X - 1 ∧ X - 1 < 2*r+1 ∧ (X-1) % 2 = 1
      · left; refine ⟨by omega, rfl, by omega, by omega⟩
      · by_cases hR2 : 2*r+1 < X - 1 ∧ (X-1) % 2 = 0
        · right; right; left; refine ⟨by omega, rfl, by omega, by omega⟩
        · right; right; left; refine ⟨by omega, rfl, by omega, by omega⟩
    · have hp := CP (by omega)
      clear CP
      by_cases hLX : (0 < X ∧ X < 2*r+1 ∧ X % 2 = 1) ∨ (2*r+1 < X ∧ X % 2 = 0)
      · right; right; right; right
        refine ⟨by omega, by omega, by omega, by omega⟩
      · right; right; right; left
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma card_le_ite {n : ℕ} (S : Finset (Fin n)) (a1 a2 : ℕ) (p1 p2 : Prop) [Decidable p1]
    [Decidable p2] (hS : ∀ z ∈ S, (z.val = a1 ∧ p1) ∨ (z.val = a2 ∧ p2)) :
    S.card ≤ (if p1 then 1 else 0) + (if p2 then 1 else 0) := by
  have hsub : S ⊆ S.filter (fun z => z.val = a1 ∧ p1) ∪ S.filter (fun z => z.val = a2 ∧ p2) := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hS z hz with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have c : ∀ (a : ℕ) (p : Prop) [Decidable p],
      (S.filter (fun z => z.val = a ∧ p)).card ≤ (if p then 1 else 0) := by
    intro a p _
    split_ifs with hp
    · apply Finset.card_le_one.mpr
      intro u hu v hv
      rw [Finset.mem_filter] at hu hv
      exact Fin.ext (hu.2.1.trans hv.2.1.symm)
    · rw [Finset.card_eq_zero.mpr]
      exact Finset.filter_eq_empty_iff.mpr (fun z _ h => hp h.2)
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (c a1 p1) (c a2 p2)

lemma two_of {n : ℕ} (S T : Finset (Fin n)) (a1 a2 a3 a4 : ℕ) (p1 p2 p3 p4 : Prop)
    (hS : ∀ z ∈ S, (z.val = a1 ∧ p1) ∨ (z.val = a2 ∧ p2))
    (hT : ∀ z ∈ T, (z.val = a3 ∧ p3) ∨ (z.val = a4 ∧ p4))
    (h : 2 ≤ S.card + T.card) : TwoOf p1 p2 p3 p4 := by
  classical
  have c1 := card_le_ite S a1 a2 p1 p2 hS
  have c2 := card_le_ite T a3 a4 p3 p4 hT
  unfold TwoOf
  split_ifs at c1 c2 <;> first | omega | tauto

lemma local_arith {n b : ℕ} (singles starts : Finset (Fin n))
    (hsing : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = b)
    (hst : ∀ x : Fin n, x ∈ starts ↔
      (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
    (mate : Fin n → Fin n)
    (h1 : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (h2 : ∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l)
    (h3 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
        2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
          y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
    (x : Fin n) (hx : x.val < (mate x).val) :
    (x.val + 1 < (mate x).val → TwoOf (x.val < b ∧ b < (mate x).val) (x.val < 0)
        (Lp b x.val ∧ x.val + 1 < (mate x).val)
        (Lp b ((mate x).val - 1) ∧ x.val < (mate x).val - 1)) ∧
    TwoOf (x.val = 0) (x.val ≤ b ∧ b ≤ (mate x).val) (1 ≤ x.val ∧ Lp b (x.val - 1))
      (Lp b (mate x).val ∧ (mate x).val + 1 < n) ∧
    ((0 < x.val ∨ (mate x).val + 1 < n) → TwoOf (0 < x.val) (b < x.val ∨ (mate x).val < b)
      (1 ≤ x.val ∧ Lp b (x.val - 1)) (Lp b (mate x).val ∧ (mate x).val + 1 < n)) := by
  have hz1 : ∀ z, mate (mate z) = z := fun z => (h1 z).1
  have inner : ∀ z : Fin n, x.val < z.val → z.val < (mate x).val →
      x.val < (mate z).val ∧ (mate z).val < (mate x).val := by
    intro z ha hb
    have hne1 : (mate z).val ≠ x.val := by
      intro h
      have e : mate z = x := Fin.ext h
      have : mate x = z := by rw [← e, hz1]
      rw [this] at hb; omega
    have hne2 : (mate z).val ≠ (mate x).val := by
      intro h
      have e : mate z = mate x := Fin.ext h
      have : z = x := by rw [← hz1 z, e, hz1]
      rw [this] at ha; omega
    rcases lt_trichotomy (mate z).val x.val with h | h | h
    · exact absurd rfl (h2 (mate z) x z (mate x) h ha hb (hz1 z))
    · exact absurd h hne1
    · rcases lt_trichotomy (mate z).val (mate x).val with h' | h' | h'
      · exact ⟨h, h'⟩
      · exact absurd h' hne2
      · exact absurd rfl (h2 x z (mate x) (mate z) ha hb h' rfl)
  have fwdX : ∀ z : Fin n, x.val ≤ z.val → z.val ≤ (mate x).val →
      x.val ≤ (mate z).val ∧ (mate z).val ≤ (mate x).val := by
    intro z ha hb
    rcases Nat.eq_or_lt_of_le ha with h | h
    · have : z = x := Fin.ext h.symm
      subst this; omega
    · rcases Nat.eq_or_lt_of_le hb with h' | h'
      · have : z = mate x := Fin.ext h'
        subst this; rw [hz1]; omega
      · have := inner z h h'; omega
  have fwdQ : ∀ z : Fin n, (z.val < x.val ∨ (mate x).val < z.val) →
      ((mate z).val < x.val ∨ (mate x).val < (mate z).val) := by
    intro z hz
    by_contra hc
    push_neg at hc
    have := fwdX (mate z) hc.1 hc.2
    rw [hz1] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hXY
    have hP := h3 (Finset.univ.filter (fun z : Fin n => x.val < z.val ∧ z.val < (mate x).val))
      ⟨⟨x.val+1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        show x.val < x.val + 1 ∧ x.val + 1 < (mate x).val from ⟨by omega, hXY⟩⟩⟩
      (by
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => inner z h.1 h.2, fun h => by have := inner (mate z) h.1 h.2; rwa [hz1] at this⟩)
    refine two_of _ _ b 0 x.val ((mate x).val - 1) _ _ _ _ ?_ ?_ hP
    · intro z hz
      simp only [Finset.mem_inter, hsing, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      omega
    · intro z hz
      rw [mem_filter_any, hst] at hz
      obtain ⟨hz1', y, hy1, hy2⟩ := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy2
      unfold Lp
      omega
  · have hX := h3 (Finset.univ.filter (fun z : Fin n => x.val ≤ z.val ∧ z.val ≤ (mate x).val))
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, hx.le⟩⟩⟩
      (by
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => fwdX z h.1 h.2, fun h => by have := fwdX (mate z) h.1 h.2; rwa [hz1] at this⟩)
    refine two_of _ _ 0 b (x.val - 1) (mate x).val _ _ _ _ ?_ ?_ hX
    · intro z hz
      simp only [Finset.mem_inter, hsing, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      omega
    · intro z hz
      rw [mem_filter_any, hst] at hz
      obtain ⟨hz1', y, hy1, hy2⟩ := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy2
      have := y.isLt
      unfold Lp
      omega
  · intro hcond
    have hne : (Finset.univ.filter
        (fun z : Fin n => z.val < x.val ∨ (mate x).val < z.val)).Nonempty := by
      rcases hcond with h | h
      · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show 0 < x.val ∨ (mate x).val < 0 from Or.inl h⟩⟩
      · exact ⟨⟨(mate x).val + 1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show (mate x).val + 1 < x.val ∨ (mate x).val < (mate x).val + 1 from Or.inr (by omega)⟩⟩
    have hQ := h3 (Finset.univ.filter (fun z : Fin n => z.val < x.val ∨ (mate x).val < z.val))
      hne
      (by
        intro z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => fwdQ z h, fun h => by have := fwdQ (mate z) h; rwa [hz1] at this⟩)
    refine two_of _ _ 0 b (x.val - 1) (mate x).val _ _ _ _ ?_ ?_ hQ
    · intro z hz
      simp only [Finset.mem_inter, hsing, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      omega
    · intro z hz
      rw [mem_filter_any, hst] at hz
      obtain ⟨hz1', y, hy1, hy2⟩ := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy2
      have := y.isLt
      unfold Lp
      omega

/-! ### Every edge of `E0` is used by an explicit layout -/

lemma cover_A (r s k : ℕ) (hk : k ≤ r) (hrs : 0 < r ∨ s = 0) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧ (X, μ X) = (2*k, 2*k+1) := by
  rcases Nat.lt_or_ge k r with hkr | hkr
  · obtain ⟨ρ, hg⟩ := good_L1 r s
    exact ⟨L1 r s, ρ, hg, 2*k, by omega, by rw [L1_even r s k hkr]; omega,
      by rw [L1_even r s k hkr]⟩
  · have hkr' : k = r := le_antisymm hk hkr
    subst hkr'
    obtain ⟨ρ, hg⟩ := good_L2 k s
    exact ⟨L2 k s, ρ, hg, 2*k, by omega, by rw [L2_top k s hrs]; omega, by rw [L2_top k s hrs]⟩

lemma cover_C0 (r s : ℕ) (hrs : 0 < s ∨ r = 0) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧ (X, μ X) = (0, 2*(r+s+1)-1) := by
  obtain ⟨ρ, hg⟩ := good_L2 r s
  exact ⟨L2 r s, ρ, hg, 0, by omega, by rw [L2_zero r s hrs]; omega, by rw [L2_zero r s hrs]⟩

lemma cover_C (r s k : ℕ) (hk : k < s) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧
      (X, μ X) = (2*(r+s+1) - 2*k - 3, 2*(r+s+1) - 2*k - 2) := by
  by_cases hks : k + 1 = s
  · obtain ⟨ρ, hg⟩ := good_L1 r s
    have h1 := L1_b r s (by omega)
    have h2 : L1 r s (2*r+1) = 2*r+2 := by
      have := hg.2.1 (2*r+2) (by omega); rw [h1] at this; exact this
    refine ⟨L1 r s, ρ, hg, 2*r+1, by omega, by rw [h2]; omega, ?_⟩
    rw [h2]; simp only [Prod.mk.injEq]; omega
  · obtain ⟨ρ, hg⟩ := good_L2 r s
    have h1 := L2_mid r s (s - k - 2) (by omega)
    rw [show 2*(r+1) + 2*(s-k-2) + 2 = 2*(r+s+1) - 2*k - 2 by omega,
      show 2*(r+1) + 2*(s-k-2) + 1 = 2*(r+s+1) - 2*k - 3 by omega] at h1
    have h2 : L2 r s (2*(r+s+1) - 2*k - 3) = 2*(r+s+1) - 2*k - 2 := by
      have := hg.2.1 (2*(r+s+1) - 2*k - 2) (by omega); rw [h1] at this; exact this
    exact ⟨L2 r s, ρ, hg, 2*(r+s+1) - 2*k - 3, by omega, by rw [h2]; omega, by rw [h2]⟩

lemma cover_X1 (r s a c : ℕ) (ha : a < r) (hc : c < s) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧
      (X, μ X) = (2*a+2, 2*(r+s+1) - 2*c - 1) := by
  obtain ⟨ρ, hg⟩ := good_L3 r s (a+1) (c+1) (by omega) (by omega) (by omega) (by omega)
  have h := L3_edge r s (a+1) (c+1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨L3 r s (a+1) (c+1), ρ, hg, 2*(a+1), by omega, by rw [h]; omega, ?_⟩
  rw [h]; simp only [Prod.mk.injEq]; omega

lemma cover_X2 (r s a c : ℕ) (ha : a < r) (hc : c < s) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧
      (X, μ X) = (2*a+1, 2*(r+s+1) - 2*c - 2) := by
  obtain ⟨ρ, hg⟩ := good_L4 r s (a+1) (c+1) (by omega) (by omega) (by omega) (by omega)
  have h := L4_edge r s (a+1) (c+1) (by omega) (by omega) (by omega) (by omega)
  have h2 : L4 r s (a+1) (c+1) (2*a+1) = 2*(r+s+1) - 2*c - 2 := by
    have := hg.2.1 (2*(r+s+1) - 2*(c+1)) (by omega)
    rw [h, show 2*(a+1) - 1 = 2*a+1 by omega] at this
    rw [this]; omega
  exact ⟨L4 r s (a+1) (c+1), ρ, hg, 2*a+1, by omega, by rw [h2]; omega, by rw [h2]⟩

lemma cover (r s : ℕ) (e : ℕ × ℕ) (he : e ∈ E0 r s) :
    ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧ (X, μ X) = e := by
  have hC : e ∈ Cch r s → (0 < s ∨ r = 0) →
      ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧ (X, μ X) = e := by
    intro h hrs
    rcases Finset.mem_insert.mp h with h | h
    · subst h; exact cover_C0 r s hrs
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      exact cover_C r s k (Finset.mem_range.mp hk)
  have hA : e ∈ Ach r → (0 < r ∨ s = 0) →
      ∃ μ ρ, Good r s μ ρ ∧ ∃ X, X < 2*(r+s+1) ∧ X < μ X ∧ (X, μ X) = e := by
    intro h hrs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact cover_A r s k (by have := Finset.mem_range.mp hk; omega) hrs
  unfold E0 at he
  split_ifs at he with hr hs
  · exact hC he (Or.inr hr)
  · exact hA he (Or.inr hs)
  · rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · exact hA he (Or.inl (by omega))
        · exact hC he (Or.inl (by omega))
      · obtain ⟨⟨a, c⟩, hk, rfl⟩ := Finset.mem_image.mp he
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
        exact cover_X1 r s a c hk.1 hk.2
    · obtain ⟨⟨a, c⟩, hk, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
      exact cover_X2 r s a c hk.1 hk.2

/-! ### From Nat-level layouts to the statement's layouts -/

lemma two_le_of {α : Type*} (S T : Finset α) (P Q : α → Prop) (hS : ∀ a, P a → a ∈ S)
    (hT : ∀ a, Q a → a ∈ T)
    (h : (∃ a b, P a ∧ P b ∧ a ≠ b) ∨ (∃ a b, P a ∧ Q b) ∨ (∃ a b, Q a ∧ Q b ∧ a ≠ b)) :
    2 ≤ S.card + T.card := by
  rcases h with ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, hb⟩ | ⟨a, b, ha, hb, hab⟩
  · have : 1 < S.card := Finset.one_lt_card.mpr ⟨a, hS a ha, b, hS b hb, hab⟩
    omega
  · have h1 : 0 < S.card := Finset.card_pos.mpr ⟨a, hS a ha⟩
    have h2 : 0 < T.card := Finset.card_pos.mpr ⟨b, hT b hb⟩
    omega
  · have : 1 < T.card := Finset.one_lt_card.mpr ⟨a, hT a ha, b, hT b hb, hab⟩
    omega

lemma fin_layout (r s : ℕ) (μ ρ : ℕ → ℕ) (hg : Good r s μ ρ)
    (mate : Fin (2*(r+s+1)) → Fin (2*(r+s+1))) (hmate : ∀ x, (mate x).val = μ x.val)
    (singles starts : Finset (Fin (2*(r+s+1))))
    (hsing : ∀ x : Fin (2*(r+s+1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2*r+1)
    (hst : ∀ x : Fin (2*(r+s+1)), x ∈ starts ↔
      (0 < x.val ∧ x.val < 2*r+1 ∧ x.val % 2 = 1) ∨ (2*r+1 < x.val ∧ x.val % 2 = 0)) :
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l : Fin (2*(r+s+1)), i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     ∀ D : Finset (Fin (2*(r+s+1))), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin (2*(r+s+1)),
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · apply Fin.ext; rw [hmate, hmate]; exact h2 x.val x.isLt
    · intro h; apply h3 x.val x.isLt; rw [← hmate, h]
  · intro i j k l hij hjk hkl hik hjl
    have hik' : μ i.val = k.val := by rw [← hmate, hik]
    have hjl' : μ j.val = l.val := by rw [← hmate, hjl]
    exact h4 i.val j.val k.val l.val hij hjk hkl l.isLt hik' hjl'
  · intro D hD hcl
    apply two_le_of _ _ (fun a => a ∈ D ∧ (a.val = 0 ∨ a.val = 2*r+1))
      (fun a => a ∈ starts ∧ ∃ y : Fin (2*(r+s+1)), y.val = a.val+1 ∧ ¬(a ∈ D ↔ y ∈ D))
    · intro a ha; rw [mem_inter_any, hsing]; exact ha
    · intro a ha; rw [mem_filter_any]; exact ha
    have hrank : ∀ x z : Fin (2*(r+s+1)), z ∈ D → ρ x.val = ρ z.val → x ∈ D := by
      intro x z hz hxz
      rcases h6 z.val x.val z.isLt x.isLt hxz.symm with h | h
      · rw [show x = z from Fin.ext h]; exact hz
      · rw [show x = mate z from Fin.ext (by rw [hmate]; exact h)]; exact (hcl z).mp hz
    have hR : (D.image (fun z => ρ z.val)).Nonempty := hD.image _
    obtain ⟨z0, hz0, hz0r⟩ := Finset.mem_image.mp (Finset.min'_mem _ hR)
    obtain ⟨z1, hz1, hz1r⟩ := Finset.mem_image.mp (Finset.max'_mem _ hR)
    have hlo : ∀ z ∈ D, (D.image (fun z => ρ z.val)).min' hR ≤ ρ z.val :=
      fun z hz => Finset.min'_le _ _ (Finset.mem_image_of_mem (fun z : Fin (2*(r+s+1)) => ρ z.val) hz)
    have hhi : ∀ z ∈ D, ρ z.val ≤ (D.image (fun z => ρ z.val)).max' hR :=
      fun z hz => Finset.le_max' _ _ (Finset.mem_image_of_mem (fun z : Fin (2*(r+s+1)) => ρ z.val) hz)
    generalize (D.image (fun z => ρ z.val)).min' hR = t0 at hz0r hlo
    generalize (D.image (fun z => ρ z.val)).max' hR = t1 at hz1r hhi
    have ht1m : t1 ≤ r + s := by rw [← hz1r]; exact h9 _ z1.isLt
    have ht01 : t0 ≤ t1 := by rw [← hz0r]; exact hhi z0 hz0
    have hstart : ∀ τ (hτ : τ + 1 < 2*(r+s+1)), St r s τ →
        (⟨τ, Nat.lt_of_succ_lt hτ⟩ : Fin (2*(r+s+1))) ∈ starts := by
      intro τ hτ hS
      rw [hst]; unfold St at hS; dsimp only; omega
    have hτlt : ∀ τ, St r s τ → τ + 1 < 2*(r+s+1) := by
      intro τ hS; unfold St at hS; omega
    -- witness at the low end
    have hA : (⟨0, by omega⟩ : Fin (2*(r+s+1))) ∈ D ∨
        ∃ τ, ∃ hτ : τ + 1 < 2*(r+s+1), St r s τ ∧
          ((ρ τ + 1 = t0 ∧ ρ (τ+1) = t0) ∨ (ρ τ = t0 ∧ ρ (τ+1) + 1 = t0)) ∧
          ¬((⟨τ, Nat.lt_of_succ_lt hτ⟩ : Fin (2*(r+s+1))) ∈ D ↔
            (⟨τ+1, hτ⟩ : Fin (2*(r+s+1))) ∈ D) := by
      by_cases h0 : t0 = 0
      · left
        exact hrank _ z0 hz0 (by rw [hz0r, h0]; exact h7)
      · right
        obtain ⟨τ, hS, hρ⟩ := h10 t0 (by omega) (by omega)
        refine ⟨τ, hτlt τ hS, hS, hρ, ?_⟩
        rcases hρ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have hin : (⟨τ+1, hτlt τ hS⟩ : Fin (2*(r+s+1))) ∈ D :=
            hrank _ z0 hz0 (by rw [hz0r]; exact e2)
          have hout : (⟨τ, Nat.lt_of_succ_lt (hτlt τ hS)⟩ : Fin (2*(r+s+1))) ∉ D := by
            intro h; have := hlo _ h; dsimp only at this; omega
          tauto
        · have hin : (⟨τ, Nat.lt_of_succ_lt (hτlt τ hS)⟩ : Fin (2*(r+s+1))) ∈ D :=
            hrank _ z0 hz0 (by rw [hz0r]; exact e1)
          have hout : (⟨τ+1, hτlt τ hS⟩ : Fin (2*(r+s+1))) ∉ D := by
            intro h; have := hlo _ h; dsimp only at this; omega
          tauto
    -- witness at the high end
    have hB : (⟨2*r+1, by omega⟩ : Fin (2*(r+s+1))) ∈ D ∨
        ∃ τ, ∃ hτ : τ + 1 < 2*(r+s+1), St r s τ ∧
          ((ρ τ + 1 = t1 + 1 ∧ ρ (τ+1) = t1 + 1) ∨ (ρ τ = t1 + 1 ∧ ρ (τ+1) + 1 = t1 + 1)) ∧
          ¬((⟨τ, Nat.lt_of_succ_lt hτ⟩ : Fin (2*(r+s+1))) ∈ D ↔
            (⟨τ+1, hτ⟩ : Fin (2*(r+s+1))) ∈ D) := by
      by_cases h0 : t1 = r + s
      · left
        exact hrank _ z1 hz1 (by rw [hz1r, h0]; exact h8)
      · right
        obtain ⟨τ, hS, hρ⟩ := h10 (t1+1) (by omega) (by omega)
        refine ⟨τ, hτlt τ hS, hS, hρ, ?_⟩
        rcases hρ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have hin : (⟨τ, Nat.lt_of_succ_lt (hτlt τ hS)⟩ : Fin (2*(r+s+1))) ∈ D :=
            hrank _ z1 hz1 (by rw [hz1r]; dsimp only; omega)
          have hout : (⟨τ+1, hτlt τ hS⟩ : Fin (2*(r+s+1))) ∉ D := by
            intro h; have := hhi _ h; dsimp only at this; omega
          tauto
        · have hin : (⟨τ+1, hτlt τ hS⟩ : Fin (2*(r+s+1))) ∈ D :=
            hrank _ z1 hz1 (by rw [hz1r]; dsimp only; omega)
          have hout : (⟨τ, Nat.lt_of_succ_lt (hτlt τ hS)⟩ : Fin (2*(r+s+1))) ∉ D := by
            intro h; have := hhi _ h; dsimp only at this; omega
          tauto
    rcases hA with hA | ⟨τ0, hτ0, hS0, hρ0, hn0⟩ <;>
      rcases hB with hB | ⟨τ1, hτ1, hS1, hρ1, hn1⟩
    · left
      exact ⟨_, _, ⟨hA, Or.inl rfl⟩, ⟨hB, Or.inr rfl⟩, Fin.ne_of_val_ne (by dsimp only; omega)⟩
    · right; left
      exact ⟨_, _, ⟨hA, Or.inl rfl⟩, ⟨hstart τ1 hτ1 hS1, ⟨τ1+1, hτ1⟩, rfl, hn1⟩⟩
    · right; left
      exact ⟨_, _, ⟨hB, Or.inr rfl⟩, ⟨hstart τ0 hτ0 hS0, ⟨τ0+1, hτ0⟩, rfl, hn0⟩⟩
    · right; right
      refine ⟨_, _, ⟨hstart τ0 hτ0 hS0, ⟨τ0+1, hτ0⟩, rfl, hn0⟩,
        ⟨hstart τ1 hτ1 hS1, ⟨τ1+1, hτ1⟩, rfl, hn1⟩, ?_⟩
      intro h
      have e : τ0 = τ1 := congrArg Fin.val h
      subst e
      omega

/-! ### Query complexity, generic part -/

def hist (W : ℕ × ℕ → ℕ) (ask : List ℕ → ℕ × ℕ) (t : ℕ) : List ℕ :=
  (List.range t).foldl (fun hist _ => W (ask hist) :: hist) []

lemma hist_succ (W : ℕ × ℕ → ℕ) (ask : List ℕ → ℕ × ℕ) (t : ℕ) :
    hist W ask (t+1) = W (ask (hist W ask t)) :: hist W ask t := by
  unfold hist
  rw [List.range_succ, List.foldl_append]
  rfl

lemma hist_length (W : ℕ × ℕ → ℕ) (ask : List ℕ → ℕ × ℕ) (t : ℕ) :
    (hist W ask t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ, List.length_cons, ih]

lemma generic {ι κ : Type*} (L : Finset ι) (F : ι → Finset κ) (g : ι → κ → ℕ × ℕ)
    (E : Finset (ℕ × ℕ)) (k : ℕ)
    (hsub : ∀ m ∈ L, ∀ x ∈ F m, g m x ∈ E)
    (hcov : ∀ e ∈ E, ∃ m ∈ L, ∃ x ∈ F m, g m x = e)
    (Z : (ℕ × ℕ → ℕ) → ℕ) (hZ : ∀ W, Z W = ∑ m ∈ L, ∏ x ∈ F m, W (g m x)) :
    ((∃ ask : List ℕ → ℕ × ℕ, ∀ W V : ℕ × ℕ → ℕ,
        (List.range k).foldl (fun hist _ => W (ask hist) :: hist) ([] : List ℕ) =
        (List.range k).foldl (fun hist _ => V (ask hist) :: hist) ([] : List ℕ) → Z W = Z V)
      ↔ E.card ≤ k) ∧
    (∀ W V : ℕ × ℕ → ℕ, (∀ e ∈ E, W e = V e) → Z W = Z V) ∧
    (∀ e ∈ E, ∀ d : ∀ a : ℕ × ℕ, Decidable (a = e),
      Z (fun _ => 1) > Z (fun a => @ite ℕ (a = e) (d a) 0 1)) := by
  have det : ∀ W V : ℕ × ℕ → ℕ, (∀ e ∈ E, W e = V e) → Z W = Z V := by
    intro W V hWV
    rw [hZ, hZ]
    exact Finset.sum_congr rfl (fun m hm => Finset.prod_congr rfl
      (fun x hx => hWV _ (hsub m hm x hx)))
  have strict : ∀ e ∈ E, ∀ V : ℕ × ℕ → ℕ, V e = 0 → (∀ a, a ≠ e → V a = 1) →
      Z V < Z (fun _ => 1) := by
    intro e he V hV0 hV1
    rw [hZ, hZ]
    obtain ⟨m0, hm0, x0, hx0, hg0⟩ := hcov e he
    apply Finset.sum_lt_sum
    · intro m _
      simp only [Finset.prod_const_one]
      apply Finset.prod_le_one
      intro x _
      by_cases h : g m x = e
      · rw [h, hV0]; omega
      · rw [hV1 _ h]
    · refine ⟨m0, hm0, ?_⟩
      simp only [Finset.prod_const_one]
      rw [Finset.prod_eq_zero hx0 (by rw [hg0, hV0])]
      omega
  have strict' : ∀ e ∈ E, ∀ d : ∀ a : ℕ × ℕ, Decidable (a = e),
      Z (fun _ => 1) > Z (fun a => @ite ℕ (a = e) (d a) 0 1) := by
    intro e he d
    apply strict e he
    · exact @if_pos (e = e) (d e) rfl ℕ 0 1
    · intro a ha; exact @if_neg (a = e) (d a) ha ℕ 0 1
  refine ⟨⟨?_, ?_⟩, det, strict'⟩
  · rintro ⟨ask, hask⟩
    by_contra hk
    push_neg at hk
    let A := (Finset.range k).image (fun t => ask (hist (fun _ => 1) ask t))
    have hA : A.card < E.card :=
      lt_of_le_of_lt (Finset.card_image_le.trans (by rw [Finset.card_range])) hk
    obtain ⟨e, heE, heA⟩ := Finset.exists_mem_notMem_of_card_lt_card hA
    let V : ℕ × ℕ → ℕ := fun a => if a = e then 0 else 1
    have hHV : ∀ t, t ≤ k → hist V ask t = hist (fun _ => 1) ask t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [hist_succ, hist_succ, ih (by omega)]
        have hne : ask (hist (fun _ => 1) ask t) ≠ e := by
          intro h; apply heA
          exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), h⟩
        simp only [V, if_neg hne]
    have h1 := hask V (fun _ => 1) (hHV k le_rfl)
    have h2 := strict e heE V (by simp [V]) (fun a ha => by simp [V, ha])
    omega
  · intro hk
    let l := E.toList
    refine ⟨fun h => l.getD h.length (0, 0), ?_⟩
    intro W V hWV
    apply det
    have key : ∀ t, hist W (fun h => l.getD h.length (0, 0)) t =
        hist V (fun h => l.getD h.length (0, 0)) t →
        ∀ u < t, W (l.getD u (0, 0)) = V (l.getD u (0, 0)) := by
      intro t
      induction t with
      | zero => intro _ u hu; omega
      | succ t ih =>
        intro h u hu
        rw [hist_succ, hist_succ] at h
        simp only [hist_length] at h
        obtain ⟨hh, ht⟩ := List.cons_eq_cons.mp h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu
        · exact ih ht u hu
        · subst hu; exact hh
    intro e he
    have hmem : e ∈ l := Finset.mem_toList.mpr he
    obtain ⟨u, hu, hue⟩ := List.getElem_of_mem hmem
    have hlen : l.length = E.card := Finset.length_toList E
    have := key k hWV u (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hue] at this

end PEqualNP.Outside.L_lib_1995_aux

open PEqualNP.Outside.L_lib_1995_aux in
theorem PEqualNP.Outside.L_lib_1995 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (r s k : Nat),
  let n := 2*(r+s+1)
  let b := 2*r+1
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := sites.filter (fun x =>
    (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
  let layouts := (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
  let edge := fun x y : Nat => (min x y, max x y)
  let Z := fun W : Nat × Nat → Nat =>
    ∑ mate ∈ layouts, ∏ x ∈ sites.filter (fun x => x < mate x), W (edge x.val (mate x).val)
  let need := r+s+1 + (if 0 < r ∧ 0 < s then 2*r*s+1 else 0)
  let determines := fun Q : Finset (Nat × Nat) => ∀ W V : Nat × Nat → Nat,
    (∀ e ∈ Q, W e = V e) → Z W = Z V
  ((∃ ask : List Nat → Nat × Nat,
      let run := fun W : Nat × Nat → Nat => (List.range k).foldl
        (fun hist _ => W (ask hist) :: hist) ([] : List Nat)
      ∀ W V, run W = run V → Z W = Z V) ↔ need ≤ k) ∧
    (∃ Q, Q.card = need ∧ determines Q ∧
      ∀ e ∈ Q, Z (fun _ => 1) > Z (fun a => if a = e then 0 else 1)) := by
  intro r s k n b sites singles starts layouts edge Z need determines
  have hsing : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = b := by
    intro x; simp only [singles, sites, Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : ∀ x : Fin n, x ∈ starts ↔
      (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0) := by
    intro x; simp only [starts, sites, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      ∀ m ∈ layouts, ∀ x ∈ sites.filter (fun x => x < m x), edge x.val (m x).val ∈ E0 r s := by
    intro m hm x hx
    rw [mem_filter_any] at hm hx
    obtain ⟨_, hA, hB, hC⟩ := hm
    have hlt : x.val < (m x).val := hx.2
    obtain ⟨c1, c2, c3⟩ := local_arith singles starts hsing hst m hA hB hC x hlt
    have ht := arith_target r s x.val (m x).val hlt (m x).isLt c1 c2 c3
    have hmem := target_mem r s _ _ (m x).isLt ht
    show (min x.val (m x).val, max x.val (m x).val) ∈ E0 r s
    rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hmem
  have hcov : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      ∀ e ∈ E0 r s, ∃ m ∈ layouts, ∃ x ∈ sites.filter (fun x => x < m x),
        edge x.val (m x).val = e := by
    intro e he
    obtain ⟨μ, ρ, hg, X, hX, hXμ, hXe⟩ := cover r s e he
    refine ⟨fun x => ⟨μ x.val, hg.1 x.val x.isLt⟩, ?_, ⟨X, hX⟩, ?_, ?_⟩
    · rw [mem_filter_any]
      exact ⟨mem_univ_any _ _, fin_layout r s μ ρ hg (fun x => ⟨μ x.val, hg.1 x.val x.isLt⟩) (fun x => rfl) singles starts hsing hst⟩
    · rw [mem_filter_any]; exact ⟨mem_univ_any _ _, hXμ⟩
    · show (min X (μ X), max X (μ X)) = e
      rw [min_eq_left hXμ.le, max_eq_right hXμ.le]; exact hXe
  have hcard : (E0 r s).card = need := by
    show (E0 r s).card = r+s+1 + (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      if 0 < r ∧ 0 < s then 2*r*s+1 else 0)
    split_ifs with h
    · exact card_E0_pos r s h.1 h.2
    · exact card_E0_nonpos r s h
  have G := generic layouts
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     fun m => sites.filter (fun x => x < m x))
    (fun m x => edge x.val (m x).val) (E0 r s) k hsub hcov Z (fun W => rfl)
  refine ⟨?_, E0 r s, hcard, G.2.1, ?_⟩
  · rw [← hcard]; exact G.1
  · intro e he
    exact G.2.2 e he (fun a => Classical.propDecidable (a = e))
