import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_674

namespace P671

open Finset

private def modeVal (z : Fin 3) : ℚ :=
  if z = 0 then 2 else -1

private lemma modeVal_neg (z : Fin 3) : modeVal (-z) = modeVal z := by
  fin_cases z <;> simp [modeVal]

private lemma modeVal_mul (u v : Fin 3) :
    modeVal u * modeVal v = modeVal (u + v) + modeVal (u - v) := by
  fin_cases u <;> fin_cases v <;> simp [modeVal] <;> norm_num

private lemma modeVal_sum_shift (z d : Fin 3) (hd : d ≠ 0) :
    modeVal z + modeVal (z + d) + modeVal (z + d + d) = 0 := by
  fin_cases z <;> fin_cases d <;> simp_all [modeVal] <;> norm_num

private def dot3 {t : ℕ} (s x : Fin t → Fin 3) : Fin 3 :=
  Finset.univ.sum (fun v => s v * x v)

private lemma dot3_eq_mod {t : ℕ} (s x : Fin t → Fin 3) :
    (dot3 s x).val = (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 := by
  unfold dot3
  induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih]
    have hmul : (s a * x a).val = ((s a).val * (x a).val) % 3 := Fin.val_mul (s a) (x a)
    rw [hmul]
    omega

private lemma dot3_zero {t : ℕ} (x : Fin t → Fin 3) : dot3 (0 : Fin t → Fin 3) x = 0 := by
  simp [dot3]

private lemma dot3_neg {t : ℕ} (s x : Fin t → Fin 3) : dot3 (-s) x = -dot3 s x := by
  simp [dot3, Finset.sum_neg_distrib]

private lemma dot3_add {t : ℕ} (s₁ s₂ x : Fin t → Fin 3) :
    dot3 (s₁ + s₂) x = dot3 s₁ x + dot3 s₂ x := by
  simp [dot3, add_mul, Finset.sum_add_distrib]

private lemma dot3_sub {t : ℕ} (s₁ s₂ x : Fin t → Fin 3) :
    dot3 (s₁ - s₂) x = dot3 s₁ x - dot3 s₂ x := by
  simp [dot3, sub_mul, Finset.sum_sub_distrib]

private def mode {t : ℕ} (s x : Fin t → Fin 3) : ℚ :=
  modeVal (dot3 s x)

private lemma mode_eq_ite {t : ℕ} (s x : Fin t → Fin 3)
    [d : Decidable ((Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0)] :
    mode s x = if (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 then (2 : ℚ) else -1 := by
  unfold mode modeVal
  have h1 : dot3 s x = 0 ↔ (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 := by
    rw [Fin.ext_iff, dot3_eq_mod]
    rfl
  by_cases h : (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0
  · have h' : dot3 s x = 0 := h1.mpr h
    simp [h, h']
  · have h' : dot3 s x ≠ 0 := fun hh => h (h1.mp hh)
    simp [h, h']

private lemma mode_neg {t : ℕ} (s : Fin t → Fin 3) : mode (-s) = mode s := by
  funext x
  simp [mode, dot3_neg, modeVal_neg]

private lemma mode_mul {t : ℕ} (s₁ s₂ : Fin t → Fin 3) :
    mode s₁ * mode s₂ = mode (s₁ + s₂) + mode (s₁ - s₂) := by
  funext x
  simp [mode, dot3_add, dot3_sub, modeVal_mul]

private lemma mode_zero_eval {t : ℕ} (x : Fin t → Fin 3) : mode (0 : Fin t → Fin 3) x = 2 := by
  simp [mode, dot3_zero, modeVal]

private lemma mode_at_zero {t : ℕ} (s : Fin t → Fin 3) : mode s (0 : Fin t → Fin 3) = 2 := by
  simp [mode, dot3, modeVal]

private def aCount {t : ℕ} (s : Fin t → Fin 3) : ℕ :=
  (Finset.univ.filter (fun v => s v = 1)).card

private def bCount {t : ℕ} (s : Fin t → Fin 3) : ℕ :=
  (Finset.univ.filter (fun v => s v = 2)).card

private def admissibleK (k : ℕ) {t : ℕ} (s : Fin t → Fin 3) : Prop :=
  (aCount s + 2 * bCount s) % 3 = 0 ∧ aCount s ≤ bCount s + 3 * k ∧ bCount s ≤ aCount s + 3 * k

private def suppSub {t : ℕ} (U : Finset (Fin t)) (s : Fin t → Fin 3) : Prop :=
  ∀ v, v ∉ U → s v = 0

private lemma fin3_neg_eq_one (z : Fin 3) : (-z = 1 ↔ z = 2) := by
  fin_cases z <;> decide

private lemma fin3_neg_eq_two (z : Fin 3) : (-z = 2 ↔ z = 1) := by
  fin_cases z <;> decide

private lemma fin3_eq_zero_of_ne {z : Fin 3} (h1 : z ≠ 1) (h2 : z ≠ 2) : z = 0 := by
  fin_cases z <;> simp_all

private lemma aCount_neg {t : ℕ} (s : Fin t → Fin 3) : aCount (-s) = bCount s := by
  unfold aCount bCount
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply, fin3_neg_eq_one]

private lemma bCount_neg {t : ℕ} (s : Fin t → Fin 3) : bCount (-s) = aCount s := by
  unfold aCount bCount
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply, fin3_neg_eq_two]

private lemma admissibleK_neg {k t : ℕ} (s : Fin t → Fin 3) :
    admissibleK k (-s) ↔ admissibleK k s := by
  unfold admissibleK
  rw [aCount_neg, bCount_neg]
  omega

private lemma admissibleK_mono {k₁ k₂ t : ℕ} (hk : k₁ ≤ k₂) {s : Fin t → Fin 3}
    (hs : admissibleK k₁ s) : admissibleK k₂ s := by
  unfold admissibleK at hs ⊢
  omega

private lemma suppSub_neg {t : ℕ} {U : Finset (Fin t)} {s : Fin t → Fin 3}
    (hs : suppSub U s) : suppSub U (-s) := by
  intro v hv
  simp [hs v hv]

private lemma suppSub_mono {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : U₁ ⊆ U₂) {s : Fin t → Fin 3}
    (hs : suppSub U₁ s) : suppSub U₂ s :=
  fun v hv => hs v (fun h1 => hv (hU h1))

private lemma suppSub_add {t : ℕ} {U₁ U₂ : Finset (Fin t)} {s₁ s₂ : Fin t → Fin 3}
    (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) : suppSub (U₁ ∪ U₂) (s₁ + s₂) := by
  intro v hv
  simp only [mem_union, not_or] at hv
  simp [h1 v hv.1, h2 v hv.2]

private lemma suppSub_sub {t : ℕ} {U₁ U₂ : Finset (Fin t)} {s₁ s₂ : Fin t → Fin 3}
    (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) : suppSub (U₁ ∪ U₂) (s₁ - s₂) := by
  intro v hv
  simp only [mem_union, not_or] at hv
  simp [h1 v hv.1, h2 v hv.2]

private lemma filter_eq_disjoint_add {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) (c : Fin 3) (hc : c ≠ 0) :
    (Finset.univ.filter (fun v => (s₁ + s₂) v = c)).card =
      (Finset.univ.filter (fun v => s₁ v = c)).card +
        (Finset.univ.filter (fun v => s₂ v = c)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun v => s₁ v = c))
      (Finset.univ.filter (fun v => s₂ v = c)) := by
    rw [disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter, mem_univ, true_and] at hv1 hv2
    have hu1 : v ∈ U₁ := by
      by_contra hn
      exact hc (hv1 ▸ h1 v hn)
    have hu2 : v ∈ U₂ := by
      by_contra hn
      exact hc (hv2 ▸ h2 v hn)
    exact Finset.disjoint_left.mp hU hu1 hu2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply]
  constructor
  · intro hv
    by_cases hv1 : v ∈ U₁
    · have hv2 : v ∉ U₂ := Finset.disjoint_left.mp hU hv1
      left
      simpa [h2 v hv2] using hv
    · right
      simpa [h1 v hv1] using hv
  · rintro (hv | hv)
    · have hv2 : v ∉ U₂ := by
        intro h2v
        have hu1 : v ∈ U₁ := by
          by_contra hn
          exact hc (hv ▸ h1 v hn)
        exact Finset.disjoint_left.mp hU hu1 h2v
      simp [hv, h2 v hv2]
    · have hv1 : v ∉ U₁ := by
        intro h1v
        have hu2 : v ∈ U₂ := by
          by_contra hn
          exact hc (hv ▸ h2 v hn)
        exact Finset.disjoint_left.mp hU h1v hu2
      simp [hv, h1 v hv1]

private lemma aCount_disjoint_add {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) :
    aCount (s₁ + s₂) = aCount s₁ + aCount s₂ :=
  filter_eq_disjoint_add hU h1 h2 1 (by decide)

private lemma bCount_disjoint_add {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) :
    bCount (s₁ + s₂) = bCount s₁ + bCount s₂ :=
  filter_eq_disjoint_add hU h1 h2 2 (by decide)

private lemma aCount_disjoint_sub {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) :
    aCount (s₁ - s₂) = aCount s₁ + bCount s₂ := by
  rw [sub_eq_add_neg, aCount_disjoint_add hU h1 (suppSub_neg h2), aCount_neg]

private lemma bCount_disjoint_sub {t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂) :
    bCount (s₁ - s₂) = bCount s₁ + aCount s₂ := by
  rw [sub_eq_add_neg, bCount_disjoint_add hU h1 (suppSub_neg h2), bCount_neg]

private lemma admissibleK_disjoint_add {k₁ k₂ t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂)
    (ha1 : admissibleK k₁ s₁) (ha2 : admissibleK k₂ s₂) :
    admissibleK (k₁ + k₂) (s₁ + s₂) := by
  unfold admissibleK at ha1 ha2 ⊢
  rw [aCount_disjoint_add hU h1 h2, bCount_disjoint_add hU h1 h2]
  omega

private lemma admissibleK_disjoint_sub {k₁ k₂ t : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {s₁ s₂ : Fin t → Fin 3} (h1 : suppSub U₁ s₁) (h2 : suppSub U₂ s₂)
    (ha1 : admissibleK k₁ s₁) (ha2 : admissibleK k₂ s₂) :
    admissibleK (k₁ + k₂) (s₁ - s₂) := by
  unfold admissibleK at ha1 ha2 ⊢
  rw [aCount_disjoint_sub hU h1 h2, bCount_disjoint_sub hU h1 h2]
  omega

private def probeValid {t : ℕ} (k : ℕ) (U : Finset (Fin t))
    (A : Finset (Fin t × Finset (Fin t))) : Prop :=
  (∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) ∧
  (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (insert u.1 u.2) (insert v.1 v.2)) ∧
  (∀ u ∈ A, insert u.1 u.2 ⊆ U) ∧
  (A.filter (fun u => u.2.card = 2)).card ≤ k

private def probe {t : ℕ} (A : Finset (Fin t × Finset (Fin t))) (x : Fin t → Fin 3) : ℚ :=
  if ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v then 1 else 0

private lemma probe_eq_ite {t : ℕ} (A : Finset (Fin t × Finset (Fin t))) (x : Fin t → Fin 3)
    [d : Decidable (∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v)] :
    probe A x = if ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v then 1 else 0 := by
  unfold probe
  split_ifs <;> rfl

private lemma probe_empty {t : ℕ} : probe (∅ : Finset (Fin t × Finset (Fin t))) = fun _ => 1 := by
  funext x
  unfold probe
  simp

private lemma probe_union {t : ℕ} (A₁ A₂ : Finset (Fin t × Finset (Fin t))) :
    probe A₁ * probe A₂ = probe (A₁ ∪ A₂) := by
  funext x
  simp only [Pi.mul_apply, probe]
  by_cases h1 : ∀ u ∈ A₁, ∀ v ∈ u.2, x u.1 ≠ x v
  · by_cases h2 : ∀ u ∈ A₂, ∀ v ∈ u.2, x u.1 ≠ x v
    · have h12 : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun u hu =>
        (mem_union.mp hu).elim (h1 u) (h2 u)
      split_ifs; simp_all
    · have hn : ¬ ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun h12 =>
        h2 (fun u hu => h12 u (mem_union_right _ hu))
      split_ifs; simp_all
  · have hn : ¬ ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun h12 =>
      h1 (fun u hu => h12 u (mem_union_left _ hu))
    split_ifs <;> simp_all

private def PBudget {t : ℕ} (k : ℕ) (U : Finset (Fin t)) : Submodule ℚ ((Fin t → Fin 3) → ℚ) :=
  Submodule.span ℚ {f | ∃ A, probeValid k U A ∧ f = probe A}

private def AdmSpan {t : ℕ} (k : ℕ) (U : Finset (Fin t)) : Submodule ℚ ((Fin t → Fin 3) → ℚ) :=
  Submodule.span ℚ {f | ∃ s, suppSub U s ∧ admissibleK k s ∧ f = mode s}

private lemma PBudget_mono {t k₁ k₂ : ℕ} {U₁ U₂ : Finset (Fin t)}
    (hk : k₁ ≤ k₂) (hU : U₁ ⊆ U₂) : PBudget k₁ U₁ ≤ PBudget k₂ U₂ := by
  apply Submodule.span_mono
  rintro f ⟨A, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact ⟨A, ⟨h1, h2, fun u hu => subset_trans (h3 u hu) hU, le_trans h4 hk⟩, rfl⟩

private lemma AdmSpan_mono {t k₁ k₂ : ℕ} {U₁ U₂ : Finset (Fin t)}
    (hk : k₁ ≤ k₂) (hU : U₁ ⊆ U₂) : AdmSpan k₁ U₁ ≤ AdmSpan k₂ U₂ := by
  apply Submodule.span_mono
  rintro f ⟨s, hs, hadm, rfl⟩
  exact ⟨s, suppSub_mono hU hs, admissibleK_mono hk hadm, rfl⟩

private lemma mul_mem_span {α : Type*} (S₁ S₂ : Set (α → ℚ))
    (T : Submodule ℚ (α → ℚ))
    (hgen : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ T)
    {f g : α → ℚ} (hf : f ∈ Submodule.span ℚ S₁) (hg : g ∈ Submodule.span ℚ S₂) :
    f * g ∈ T := by
  have h1 : ∀ a ∈ S₁, a * g ∈ T := by
    intro a ha
    induction hg using Submodule.span_induction with
    | mem b hb => exact hgen a ha b hb
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mul_add]
      exact T.add_mem hu hv
    | smul c u _ hu =>
      rw [mul_smul_comm]
      exact T.smul_mem c hu
  induction hf using Submodule.span_induction with
  | mem a ha => exact h1 a ha
  | zero => simp
  | add u v _ _ hu hv =>
    rw [add_mul]
    exact T.add_mem hu hv
  | smul c u _ hu =>
    rw [smul_mul_assoc]
    exact T.smul_mem c hu

private lemma mul_mem_AdmSpan {t k₁ k₂ : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {f g : (Fin t → Fin 3) → ℚ} (hf : f ∈ AdmSpan k₁ U₁) (hg : g ∈ AdmSpan k₂ U₂) :
    f * g ∈ AdmSpan (k₁ + k₂) (U₁ ∪ U₂) := by
  apply mul_mem_span _ _ _ _ hf hg
  rintro a ⟨s₁, hs1, ha1, rfl⟩ b ⟨s₂, hs2, ha2, rfl⟩
  rw [mode_mul]
  refine (AdmSpan (k₁ + k₂) (U₁ ∪ U₂)).add_mem ?_ ?_
  · exact Submodule.subset_span ⟨s₁ + s₂, suppSub_add hs1 hs2,
      admissibleK_disjoint_add hU hs1 hs2 ha1 ha2, rfl⟩
  · exact Submodule.subset_span ⟨s₁ - s₂, suppSub_sub hs1 hs2,
      admissibleK_disjoint_sub hU hs1 hs2 ha1 ha2, rfl⟩

private lemma mul_mem_PBudget {t k₁ k₂ : ℕ} {U₁ U₂ : Finset (Fin t)} (hU : Disjoint U₁ U₂)
    {f g : (Fin t → Fin 3) → ℚ} (hf : f ∈ PBudget k₁ U₁) (hg : g ∈ PBudget k₂ U₂) :
    f * g ∈ PBudget (k₁ + k₂) (U₁ ∪ U₂) := by
  apply mul_mem_span _ _ _ _ hf hg
  rintro a ⟨A₁, ⟨hv11, hv12, hv13, hv14⟩, rfl⟩ b ⟨A₂, ⟨hv21, hv22, hv23, hv24⟩, rfl⟩
  rw [probe_union]
  refine Submodule.subset_span ⟨A₁ ∪ A₂, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_union.mp hu with hu1 | hu2
    · exact hv11 u hu1
    · exact hv21 u hu2
  · intro u hu v hv huv
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
    · exact hv12 u hu1 v hv1 huv
    · exact Disjoint.mono (hv13 u hu1) (hv23 v hv2) hU
    · exact Disjoint.mono (hv23 u hu2) (hv13 v hv1) hU.symm
    · exact hv22 u hu2 v hv2 huv
  · intro u hu
    rcases mem_union.mp hu with hu1 | hu2
    · exact subset_trans (hv13 u hu1) subset_union_left
    · exact subset_trans (hv23 u hu2) subset_union_right
  · have hdisjA : Disjoint (A₁.filter (fun u => u.2.card = 2))
        (A₂.filter (fun u => u.2.card = 2)) := by
      rw [disjoint_left]
      intro u hu1 hu2
      rw [mem_filter] at hu1 hu2
      have hsub1 := hv13 u hu1.1
      have hsub2 := hv23 u hu2.1
      exact Finset.disjoint_left.mp hU (hsub1 (mem_insert_self u.1 u.2))
        (hsub2 (mem_insert_self u.1 u.2))
    rw [filter_union, card_union_of_disjoint hdisjA]
    exact Nat.add_le_add hv14 hv24

private def eDiff {t : ℕ} (a b : Fin t) (v : Fin t) : Fin 3 :=
  (if v = a then 1 else 0) - (if v = b then 1 else 0)

private def eTriple {t : ℕ} (a b c : Fin t) (v : Fin t) : Fin 3 :=
  (if v = a then 1 else 0) + (if v = b then 1 else 0) + (if v = c then 1 else 0)

private lemma dot3_eDiff {t : ℕ} (a b : Fin t) (x : Fin t → Fin 3) :
    dot3 (eDiff a b) x = x a - x b := by
  unfold dot3 eDiff
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    mem_univ, ite_true]

private lemma dot3_eTriple {t : ℕ} (a b c : Fin t) (x : Fin t → Fin 3) :
    dot3 (eTriple a b c) x = x a + x b + x c := by
  unfold dot3 eTriple
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    mem_univ, ite_true]

private lemma suppSub_eDiff {t : ℕ} (a b : Fin t) : suppSub {a, b} (eDiff a b) := by
  intro v hv
  simp only [mem_insert, mem_singleton, not_or] at hv
  simp [eDiff, hv.1, hv.2]

private lemma suppSub_eTriple {t : ℕ} (a b c : Fin t) : suppSub {a, b, c} (eTriple a b c) := by
  intro v hv
  simp only [mem_insert, mem_singleton, not_or] at hv
  simp [eTriple, hv.1, hv.2.1, hv.2.2]

private lemma aCount_eDiff {t : ℕ} {a b : Fin t} (hab : a ≠ b) : aCount (eDiff a b) = 1 := by
  unfold aCount eDiff
  have h : Finset.univ.filter (fun v => (if v = a then (1 : Fin 3) else 0) -
      (if v = b then 1 else 0) = 1) = {a} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hva : v = a
    · subst hva; simp [hab]
    · by_cases hvb : v = b
      · subst hvb; simp [hva]; decide
      · simp [hva, hvb]
  rw [h, card_singleton]

private lemma bCount_eDiff {t : ℕ} {a b : Fin t} (hab : a ≠ b) : bCount (eDiff a b) = 1 := by
  unfold bCount eDiff
  have h : Finset.univ.filter (fun v => (if v = a then (1 : Fin 3) else 0) -
      (if v = b then 1 else 0) = 2) = {b} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hva : v = a
    · subst hva; simp [hab]
    · by_cases hvb : v = b
      · subst hvb; simp [hva]; decide
      · simp [hva, hvb]
  rw [h, card_singleton]

private lemma admissibleK_eDiff {t : ℕ} {a b : Fin t} (hab : a ≠ b) :
    admissibleK 0 (eDiff a b) := by
  unfold admissibleK
  rw [aCount_eDiff hab, bCount_eDiff hab]
  decide

private lemma aCount_eTriple {t : ℕ} {a b c : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    aCount (eTriple a b c) = 3 := by
  unfold aCount eTriple
  have h : Finset.univ.filter (fun v => (if v = a then (1 : Fin 3) else 0) +
      (if v = b then 1 else 0) + (if v = c then 1 else 0) = 1) = {a, b, c} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hva : v = a
    · subst hva; simp [hab, hac]
    · by_cases hvb : v = b
      · subst hvb; simp [hva, hbc]
      · by_cases hvc : v = c
        · subst hvc; simp [hva, hvb]
        · simp [hva, hvb, hvc]
  rw [h, card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton]

private lemma bCount_eTriple {t : ℕ} {a b c : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bCount (eTriple a b c) = 0 := by
  unfold bCount eTriple
  have h : Finset.univ.filter (fun v => (if v = a then (1 : Fin 3) else 0) +
      (if v = b then 1 else 0) + (if v = c then 1 else 0) = 2) = ∅ := by
    ext v
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    by_cases hva : v = a
    · subst hva; simp [hab, hac]
    · by_cases hvb : v = b
      · subst hvb; simp [hva, hbc]
      · by_cases hvc : v = c
        · subst hvc; simp [hva, hvb]
        · simp [hva, hvb, hvc]
  rw [h, card_empty]

private lemma admissibleK_eTriple {t : ℕ} {a b c : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    admissibleK 1 (eTriple a b c) := by
  unfold admissibleK
  rw [aCount_eTriple hab hac hbc, bCount_eTriple hab hac hbc]
  decide

private lemma edge_probe_eq {t : ℕ} (a b : Fin t) :
    probe {(a, {b})} = (1 / 3 : ℚ) • mode (0 : Fin t → Fin 3) - (1 / 3 : ℚ) • mode (eDiff a b) := by
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mode, dot3_zero, dot3_eDiff]
  rw [probe_eq_ite]
  have hf : (∀ u ∈ ({(a, ({b} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ x a ≠ x b := by simp
  simp only [hf]
  by_cases h : x a = x b
  · simp [h, modeVal]
  · have hnz : x a - x b ≠ 0 := sub_ne_zero.mpr h
    simp [h, hnz, modeVal]; ring

private lemma path_val_identity (xa xb xc : Fin 3) :
    (if xa ≠ xb ∧ xa ≠ xc then (1 : ℚ) else 0) =
      (2 / 9 : ℚ) * 2 - (2 / 9 : ℚ) * modeVal (xa - xb) - (2 / 9 : ℚ) * modeVal (xa - xc) +
        (1 / 9 : ℚ) * modeVal (xb - xc) + (1 / 9 : ℚ) * modeVal (xa + xb + xc) := by
  fin_cases xa <;> fin_cases xb <;> fin_cases xc <;> simp [modeVal] <;> norm_num

private lemma triple_val_identity (xa xb xc : Fin 3) :
    modeVal (xa + xb + xc) =
      9 * (if xa ≠ xb ∧ xa ≠ xc then (1 : ℚ) else 0) -
        6 * (if xa ≠ xb then (1 : ℚ) else 0) -
        6 * (if xa ≠ xc then (1 : ℚ) else 0) +
        3 * (if xb ≠ xc then (1 : ℚ) else 0) + 2 := by
  fin_cases xa <;> fin_cases xb <;> fin_cases xc <;> simp [modeVal] <;> norm_num

private lemma path_probe_eq {t : ℕ} (a b c : Fin t) :
    probe {(a, {b, c})} =
      (2 / 9 : ℚ) • mode (0 : Fin t → Fin 3) -
        (2 / 9 : ℚ) • mode (eDiff a b) -
        (2 / 9 : ℚ) • mode (eDiff a c) +
        (1 / 9 : ℚ) • mode (eDiff b c) +
        (1 / 9 : ℚ) • mode (eTriple a b c) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mode, dot3_zero,
    dot3_eDiff, dot3_eTriple]
  rw [probe_eq_ite]
  have hf : (∀ u ∈ ({(a, ({b, c} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ (x a ≠ x b ∧ x a ≠ x c) := by simp
  simp only [hf]
  have hpath := path_val_identity (x a) (x b) (x c)
  have hm0 : modeVal (0 : Fin 3) = 2 := by simp [modeVal]
  rw [hm0]
  exact hpath

private lemma mode_eTriple_eq {t : ℕ} (a b c : Fin t) :
    mode (eTriple a b c) =
      (9 : ℚ) • probe {(a, {b, c})} -
        (6 : ℚ) • probe {(a, {b})} -
        (6 : ℚ) • probe {(a, {c})} +
        (3 : ℚ) • probe {(b, {c})} +
        (2 : ℚ) • probe (∅ : Finset (Fin t × Finset (Fin t))) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mode, dot3_eTriple]
  rw [probe_eq_ite, probe_eq_ite, probe_eq_ite, probe_eq_ite, probe_empty]
  have h1 : (∀ u ∈ ({(a, ({b, c} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ (x a ≠ x b ∧ x a ≠ x c) := by simp
  have h2 : (∀ u ∈ ({(a, ({b} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ x a ≠ x b := by simp
  have h3 : (∀ u ∈ ({(a, ({c} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ x a ≠ x c := by simp
  have h4 : (∀ u ∈ ({(b, ({c} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
      ∀ v ∈ u.2, x u.1 ≠ x v) ↔ x b ≠ x c := by simp
  have hid := triple_val_identity (x a) (x b) (x c)
  simp only [h1, h2, h3, h4]
  rw [hid]
  ring

private lemma singleton_probe_mem_AdmSpan {t : ℕ} (u : Fin t × Finset (Fin t))
    (hu : u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) :
    probe {u} ∈ AdmSpan (if u.2.card = 2 then 1 else 0) (insert u.1 u.2) := by
  rcases hu with ⟨hu1, hc1, hc2⟩
  have hcases : u.2.card = 1 ∨ u.2.card = 2 := by omega
  rcases hcases with h1 | h2
  · simp only [h1, OfNat.one_ne_ofNat, ite_false]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    have huv : u.1 ≠ v := by
      intro eqv
      apply hu1
      rw [hv, eqv]
      exact mem_singleton_self v
    have hpu : probe {u} = probe {(u.1, {v})} := by
      rcases u with ⟨u1, u2⟩
      dsimp only at hv ⊢
      rw [hv]
    rw [hpu, edge_probe_eq]
    refine (AdmSpan 0 (insert u.1 u.2)).sub_mem ?_ ?_
    · refine (AdmSpan 0 (insert u.1 u.2)).smul_mem _ ?_
      exact Submodule.subset_span ⟨0, fun _ _ => rfl, by simp [admissibleK, aCount, bCount], rfl⟩
    · refine (AdmSpan 0 (insert u.1 u.2)).smul_mem _ ?_
      refine Submodule.subset_span ⟨eDiff u.1 v, ?_, admissibleK_eDiff huv, rfl⟩
      apply suppSub_mono _ (suppSub_eDiff u.1 v)
      intro z hz
      rw [hv]
      simpa using hz
  · simp only [h2, ite_true]
    obtain ⟨v₁, v₂, hv12, hv⟩ := Finset.card_eq_two.mp h2
    have huv1 : u.1 ≠ v₁ := by
      intro eq1
      apply hu1
      rw [hv, eq1]
      exact mem_insert_self v₁ {v₂}
    have huv2 : u.1 ≠ v₂ := by
      intro eq2
      apply hu1
      rw [hv, eq2]
      exact mem_insert_of_mem (mem_singleton_self v₂)
    have hpu : probe {u} = probe {(u.1, {v₁, v₂})} := by
      rcases u with ⟨u1, u2⟩
      dsimp only at hv ⊢
      rw [hv]
    rw [hpu, path_probe_eq]
    have hm0 : mode (0 : Fin t → Fin 3) ∈ AdmSpan 1 (insert u.1 u.2) :=
      Submodule.subset_span ⟨0, fun _ _ => rfl, by simp [admissibleK, aCount, bCount], rfl⟩
    have hmab : mode (eDiff u.1 v₁) ∈ AdmSpan 1 (insert u.1 u.2) := by
      refine Submodule.subset_span ⟨eDiff u.1 v₁, ?_, admissibleK_mono (by omega) (admissibleK_eDiff huv1), rfl⟩
      apply suppSub_mono _ (suppSub_eDiff u.1 v₁)
      intro z hz
      rw [hv]
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    have hmac : mode (eDiff u.1 v₂) ∈ AdmSpan 1 (insert u.1 u.2) := by
      refine Submodule.subset_span ⟨eDiff u.1 v₂, ?_, admissibleK_mono (by omega) (admissibleK_eDiff huv2), rfl⟩
      apply suppSub_mono _ (suppSub_eDiff u.1 v₂)
      intro z hz
      rw [hv]
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    have hmbc : mode (eDiff v₁ v₂) ∈ AdmSpan 1 (insert u.1 u.2) := by
      refine Submodule.subset_span ⟨eDiff v₁ v₂, ?_, admissibleK_mono (by omega) (admissibleK_eDiff hv12), rfl⟩
      apply suppSub_mono _ (suppSub_eDiff v₁ v₂)
      intro z hz
      rw [hv]
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    have hmabc : mode (eTriple u.1 v₁ v₂) ∈ AdmSpan 1 (insert u.1 u.2) := by
      refine Submodule.subset_span ⟨eTriple u.1 v₁ v₂, ?_, admissibleK_eTriple huv1 huv2 hv12, rfl⟩
      apply suppSub_mono _ (suppSub_eTriple u.1 v₁ v₂)
      intro z hz
      rw [hv]
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    exact (AdmSpan 1 (insert u.1 u.2)).add_mem
      ((AdmSpan 1 (insert u.1 u.2)).add_mem
        ((AdmSpan 1 (insert u.1 u.2)).sub_mem
          ((AdmSpan 1 (insert u.1 u.2)).sub_mem
            ((AdmSpan 1 (insert u.1 u.2)).smul_mem _ hm0)
            ((AdmSpan 1 (insert u.1 u.2)).smul_mem _ hmab))
          ((AdmSpan 1 (insert u.1 u.2)).smul_mem _ hmac))
        ((AdmSpan 1 (insert u.1 u.2)).smul_mem _ hmbc))
      ((AdmSpan 1 (insert u.1 u.2)).smul_mem _ hmabc)

private lemma probe_mem_AdmSpan {t : ℕ} (A : Finset (Fin t × Finset (Fin t)))
    (h1 : ∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2)
    (h2 : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (insert u.1 u.2) (insert v.1 v.2)) :
    probe A ∈ AdmSpan (A.filter (fun u => u.2.card = 2)).card
      (A.biUnion (fun u => insert u.1 u.2)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [probe_empty]
    have hconst : (fun _ : Fin t → Fin 3 => (1 : ℚ)) = (1 / 2 : ℚ) • mode (0 : Fin t → Fin 3) := by
      funext x
      simp [mode_zero_eval]
    rw [hconst]
    exact (AdmSpan _ _).smul_mem _ (Submodule.subset_span ⟨0, fun _ _ => rfl,
      by simp [admissibleK, aCount, bCount], rfl⟩)
  | @insert u A hu ih =>
    have h1u : u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2 := h1 u (mem_insert_self u A)
    have h1A : ∀ v ∈ A, v.1 ∉ v.2 ∧ 1 ≤ v.2.card ∧ v.2.card ≤ 2 :=
      fun v hv => h1 v (mem_insert_of_mem hv)
    have h2A : ∀ v₁ ∈ A, ∀ v₂ ∈ A, v₁ ≠ v₂ → Disjoint (insert v₁.1 v₁.2) (insert v₂.1 v₂.2) :=
      fun v₁ hv1 v₂ hv2 hne => h2 v₁ (mem_insert_of_mem hv1) v₂ (mem_insert_of_mem hv2) hne
    have ihA := ih h1A h2A
    have hsing := singleton_probe_mem_AdmSpan u h1u
    have hdisj : Disjoint (insert u.1 u.2) (A.biUnion (fun v => insert v.1 v.2)) := by
      rw [Finset.disjoint_biUnion_right]
      intro v hv
      have hne : u ≠ v := fun eqv => hu (eqv ▸ hv)
      exact h2 u (mem_insert_self u A) v (mem_insert_of_mem hv) hne
    have hmul := mul_mem_AdmSpan hdisj hsing ihA
    have hprod : probe {u} * probe A = probe (insert u A) := by
      rw [probe_union, singleton_union]
    have hbi : insert u.1 u.2 ∪ A.biUnion (fun v => insert v.1 v.2) =
        (insert u A).biUnion (fun v => insert v.1 v.2) := by
      rw [biUnion_insert]
    have hcard : (if u.2.card = 2 then 1 else 0) + (A.filter (fun v => v.2.card = 2)).card =
        ((insert u A).filter (fun v => v.2.card = 2)).card := by
      rw [filter_insert]
      by_cases huc : u.2.card = 2
      · simp [huc, hu]; omega
      · simp [huc]
    rw [hprod, hbi, hcard] at hmul
    exact hmul

private lemma PBudget_le_AdmSpan {t r : ℕ} :
    PBudget r (Finset.univ : Finset (Fin t)) ≤ AdmSpan r (Finset.univ : Finset (Fin t)) := by
  rw [PBudget, Submodule.span_le]
  rintro f ⟨A, ⟨h1, h2, _, h4⟩, rfl⟩
  exact AdmSpan_mono h4 (subset_univ _) (probe_mem_AdmSpan A h1 h2)

private lemma mode_zero_mem_PBudget {t : ℕ} (U : Finset (Fin t)) :
    mode (0 : Fin t → Fin 3) ∈ PBudget 0 U := by
  have h : mode (0 : Fin t → Fin 3) = (2 : ℚ) • probe (∅ : Finset (Fin t × Finset (Fin t))) := by
    funext x
    simp [mode_zero_eval, probe_empty]
  rw [h]
  refine (PBudget 0 U).smul_mem _ (Submodule.subset_span ⟨∅, ?_, rfl⟩)
  refine ⟨by simp, by simp, by simp, by simp⟩

private lemma edge_probe_mem_PBudget {t : ℕ} {a b : Fin t} (hab : a ≠ b)
    {U : Finset (Fin t)} (ha : a ∈ U) (hb : b ∈ U) :
    probe {(a, {b})} ∈ PBudget 0 U := by
  refine Submodule.subset_span ⟨{(a, {b})}, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [mem_singleton.mp hu]
    simp [hab]
  · intro u hu v hv huv
    rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv
    exact absurd rfl huv
  · intro u hu
    rw [mem_singleton.mp hu]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · simp

private lemma mode_eDiff_mem_PBudget {t : ℕ} {a b : Fin t} (hab : a ≠ b)
    {U : Finset (Fin t)} (ha : a ∈ U) (hb : b ∈ U) :
    mode (eDiff a b) ∈ PBudget 0 U := by
  have h : mode (eDiff a b) = (2 : ℚ) • probe (∅ : Finset (Fin t × Finset (Fin t))) -
      (3 : ℚ) • probe {(a, {b})} := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mode, dot3_eDiff]
    rw [probe_empty, probe_eq_ite]
    have hf : (∀ u ∈ ({(a, ({b} : Finset (Fin t)))} : Finset (Fin t × Finset (Fin t))),
        ∀ v ∈ u.2, x u.1 ≠ x v) ↔ x a ≠ x b := by simp
    simp only [hf]
    by_cases he : x a = x b
    · simp [he, modeVal]
    · have hnz : x a - x b ≠ 0 := sub_ne_zero.mpr he
      simp [he, hnz, modeVal]; ring
  rw [h]
  refine (PBudget 0 U).sub_mem ?_ ((PBudget 0 U).smul_mem _ (edge_probe_mem_PBudget hab ha hb))
  refine (PBudget 0 U).smul_mem _ (Submodule.subset_span ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩)

private lemma path_probe_mem_PBudget {t : ℕ} {a b c : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {U : Finset (Fin t)} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    probe {(a, {b, c})} ∈ PBudget 1 U := by
  have hcard : ({b, c} : Finset (Fin t)).card = 2 := card_pair hbc
  refine Submodule.subset_span ⟨{(a, {b, c})}, ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_singleton.mp hu with rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [hab, hac]
    · dsimp only; omega
    · dsimp only; omega
  · intro u hu v hv huv
    rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv
    exact absurd rfl huv
  · intro u hu
    rw [mem_singleton.mp hu]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [filter_singleton]
    simp [hcard]

private lemma mode_eTriple_mem_PBudget {t : ℕ} {a b c : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {U : Finset (Fin t)} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    mode (eTriple a b c) ∈ PBudget 1 U := by
  rw [mode_eTriple_eq]
  have hp := path_probe_mem_PBudget hab hac hbc ha hb hc
  have he1 := PBudget_mono (by omega : 0 ≤ 1) Subset.rfl (edge_probe_mem_PBudget hab ha hb)
  have he2 := PBudget_mono (by omega : 0 ≤ 1) Subset.rfl (edge_probe_mem_PBudget hac ha hc)
  have he3 := PBudget_mono (by omega : 0 ≤ 1) Subset.rfl (edge_probe_mem_PBudget hbc hb hc)
  have h0 : probe (∅ : Finset (Fin t × Finset (Fin t))) ∈ PBudget 1 U :=
    Submodule.subset_span ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩
  exact (PBudget 1 U).add_mem
    ((PBudget 1 U).add_mem
      ((PBudget 1 U).sub_mem
        ((PBudget 1 U).sub_mem
          ((PBudget 1 U).smul_mem _ hp)
          ((PBudget 1 U).smul_mem _ he1))
        ((PBudget 1 U).smul_mem _ he2))
      ((PBudget 1 U).smul_mem _ he3))
    ((PBudget 1 U).smul_mem _ h0)

private def restrictFun {t : ℕ} (S : Finset (Fin t)) (s : Fin t → Fin 3) (v : Fin t) : Fin 3 :=
  if v ∈ S then s v else 0

private lemma suppSub_restrict {t : ℕ} (S : Finset (Fin t)) (s : Fin t → Fin 3) :
    suppSub S (restrictFun S s) := by
  intro v hv
  simp [restrictFun, hv]

private lemma filter_restrict_eq {t : ℕ} (S : Finset (Fin t)) (s : Fin t → Fin 3) (c : Fin 3) (hc : c ≠ 0) :
    Finset.univ.filter (fun v => restrictFun S s v = c) = S.filter (fun v => s v = c) := by
  ext v
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, restrictFun]
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv]; exact hc.symm

private def swapVal {t : ℕ} (s : Fin t → Fin 3) (x y : Fin t) (v : Fin t) : Fin 3 :=
  if v = x then 2 else if v = y then 1 else s v

private lemma aCount_swapVal {t : ℕ} {s : Fin t → Fin 3} {x y : Fin t}
    (hx : s x = 1) (hy : s y = 2) :
    aCount (swapVal s x y) = aCount s := by
  have hxy : x ≠ y := by intro eq; rw [eq, hy] at hx; exact absurd hx (by decide)
  unfold aCount swapVal
  have h1 : (Finset.univ.filter (fun v => (if v = x then (2 : Fin 3) else if v = y then 1 else s v) = 1)) =
      insert y ((Finset.univ.filter (fun v => s v = 1)).erase x) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hvx : v = x
    · subst hvx; simp [hxy]
    · by_cases hvy : v = y
      · subst hvy; simp [hvx]
      · simp [hvx, hvy]
  rw [h1, card_insert_of_notMem, card_erase_of_mem]
  · have hmem : x ∈ Finset.univ.filter (fun v => s v = 1) := by simp [hx]
    have hpos : 0 < (Finset.univ.filter (fun v => s v = 1)).card := card_pos.mpr ⟨x, hmem⟩
    omega
  · simp [hx]
  · simp [hy]

private lemma bCount_swapVal {t : ℕ} {s : Fin t → Fin 3} {x y : Fin t}
    (hx : s x = 1) (hy : s y = 2) :
    bCount (swapVal s x y) = bCount s := by
  have hxy : x ≠ y := by intro eq; rw [eq, hy] at hx; exact absurd hx (by decide)
  unfold bCount swapVal
  have h1 : (Finset.univ.filter (fun v => (if v = x then (2 : Fin 3) else if v = y then 1 else s v) = 2)) =
      insert x ((Finset.univ.filter (fun v => s v = 2)).erase y) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hvx : v = x
    · subst hvx; simp
    · by_cases hvy : v = y
      · subst hvy; simp [hvx]
      · simp [hvx, hvy]
  rw [h1, card_insert_of_notMem, card_erase_of_mem]
  · have hmem : y ∈ Finset.univ.filter (fun v => s v = 2) := by simp [hy]
    have hpos : 0 < (Finset.univ.filter (fun v => s v = 2)).card := card_pos.mpr ⟨y, hmem⟩
    omega
  · simp [hy]
  · simp [hx]

private lemma mode_balanced_mem_PBudget : ∀ (m : ℕ) {t : ℕ} (s : Fin t → Fin 3) (U : Finset (Fin t)),
    suppSub U s → aCount s = m → bCount s = m → mode s ∈ PBudget 0 U
  | 0, _, s, U, _, ha, hb => by
    have hs0 : s = 0 := by
      funext v
      have h1 : s v ≠ 1 := by
        intro h
        have hmem : v ∈ Finset.univ.filter (fun w => s w = 1) := by simp [h]
        have hpos : 0 < (Finset.univ.filter (fun w => s w = 1)).card := card_pos.mpr ⟨v, hmem⟩
        unfold aCount at ha
        omega
      have h2 : s v ≠ 2 := by
        intro h
        have hmem : v ∈ Finset.univ.filter (fun w => s w = 2) := by simp [h]
        have hpos : 0 < (Finset.univ.filter (fun w => s w = 2)).card := card_pos.mpr ⟨v, hmem⟩
        unfold bCount at hb
        omega
      exact fin3_eq_zero_of_ne h1 h2
    rw [hs0]
    exact mode_zero_mem_PBudget U
  | 1, _, s, U, hsupp, ha, hb => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ha
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hb
    have hsu : s u = 1 := by
      have hm : u ∈ Finset.univ.filter (fun w => s w = 1) := by rw [hu]; exact mem_singleton_self u
      exact (mem_filter.mp hm).2
    have hsv : s v = 2 := by
      have hm : v ∈ Finset.univ.filter (fun w => s w = 2) := by rw [hv]; exact mem_singleton_self v
      exact (mem_filter.mp hm).2
    have huv : u ≠ v := by
      intro heq
      rw [heq, hsv] at hsu
      exact absurd hsu (by decide)
    have huU : u ∈ U := by
      by_contra hn
      have hz := hsupp u hn
      rw [hsu] at hz
      exact absurd hz (by decide)
    have hvU : v ∈ U := by
      by_contra hn
      have hz := hsupp v hn
      rw [hsv] at hz
      exact absurd hz (by decide)
    have hs_eq : s = eDiff u v := by
      funext w
      by_cases hwu : w = u
      · rw [hwu, hsu]; simp [eDiff, huv]
      · by_cases hwv : w = v
        · rw [hwv, hsv]; simp [eDiff, huv.symm]; decide
        · have hw1 : s w ≠ 1 := by
            intro h1
            have hm : w ∈ Finset.univ.filter (fun z => s z = 1) := by simp [h1]
            rw [hu, mem_singleton] at hm
            exact hwu hm
          have hw2 : s w ≠ 2 := by
            intro h2
            have hm : w ∈ Finset.univ.filter (fun z => s z = 2) := by simp [h2]
            rw [hv, mem_singleton] at hm
            exact hwv hm
          rw [fin3_eq_zero_of_ne hw1 hw2]
          simp [eDiff, hwu, hwv]
    rw [hs_eq]
    exact mode_eDiff_mem_PBudget huv huU hvU
  | n + 2, t, s, U, hsupp, ha, hb => by
    have step_pair : ∀ (s' : Fin t → Fin 3), suppSub U s' → aCount s' = n + 2 → bCount s' = n + 2 →
        ∀ x y : Fin t, s' x = 1 → s' y = 2 →
        mode s' + mode (swapVal s' x y) ∈ PBudget 0 U := by
      intro s' hs' ha' hb' x y hx hy
      have hxy : x ≠ y := by intro eq; rw [eq, hy] at hx; exact absurd hx (by decide)
      have hxU : x ∈ U := by by_contra hn; exact absurd (hs' x hn) (by rw [hx]; decide)
      have hyU : y ∈ U := by by_contra hn; exact absurd (hs' y hn) (by rw [hy]; decide)
      let s'' := restrictFun (U \ {x, y}) s'
      have ha'' : aCount s'' = n + 1 := by
        unfold aCount at ha' ⊢
        rw [filter_restrict_eq _ _ 1 (by decide)]
        have hfilt : (U \ {x, y}).filter (fun v => s' v = 1) =
            (Finset.univ.filter (fun v => s' v = 1)).erase x := by
          ext v
          simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, mem_univ, true_and, mem_erase]
          constructor
          · rintro ⟨⟨_, hne⟩, hv1⟩
            push Not at hne
            exact ⟨hne.1, hv1⟩
          · rintro ⟨hvx, hv1⟩
            have hvU : v ∈ U := by by_contra hn; exact absurd (hs' v hn) (by rw [hv1]; decide)
            have hvy : v ≠ y := by intro eq; rw [eq, hy] at hv1; exact absurd hv1 (by decide)
            exact ⟨⟨hvU, by simp [hvx, hvy]⟩, hv1⟩
        rw [hfilt, card_erase_of_mem (by simp [hx]), ha']
        omega
      have hb'' : bCount s'' = n + 1 := by
        unfold bCount at hb' ⊢
        rw [filter_restrict_eq _ _ 2 (by decide)]
        have hfilt : (U \ {x, y}).filter (fun v => s' v = 2) =
            (Finset.univ.filter (fun v => s' v = 2)).erase y := by
          ext v
          simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton, mem_univ, true_and, mem_erase]
          constructor
          · rintro ⟨⟨_, hne⟩, hv2⟩
            push Not at hne
            exact ⟨hne.2, hv2⟩
          · rintro ⟨hvy, hv2⟩
            have hvU : v ∈ U := by by_contra hn; exact absurd (hs' v hn) (by rw [hv2]; decide)
            have hvx : v ≠ x := by intro eq; rw [eq, hx] at hv2; exact absurd hv2 (by decide)
            exact ⟨⟨hvU, by simp [hvx, hvy]⟩, hv2⟩
        rw [hfilt, card_erase_of_mem (by simp [hy]), hb']
        omega
      have ih'' := mode_balanced_mem_PBudget (n + 1) s'' (U \ {x, y}) (suppSub_restrict _ _) ha'' hb''
      have he := mode_eDiff_mem_PBudget hxy (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
      have hdisj : Disjoint (U \ {x, y}) {x, y} := disjoint_sdiff_self_left
      have hmul := mul_mem_PBudget hdisj ih'' he
      have hunion : (U \ {x, y}) ∪ {x, y} ⊆ U := by
        intro v hv
        rcases mem_union.mp hv with hv1 | hv2
        · exact (mem_sdiff.mp hv1).1
        · simp only [mem_insert, mem_singleton] at hv2
          rcases hv2 with rfl | rfl <;> assumption
      have hmulU := PBudget_mono le_rfl hunion hmul
      have hadd : s'' + eDiff x y = s' := by
        funext v
        simp only [Pi.add_apply, s'', restrictFun, eDiff]
        by_cases hvx : v = x
        · simp [hvx, hx, hxy]
        · by_cases hvy : v = y
          · simp [hvy, hy, hxy.symm]; decide
          · by_cases hvU : v ∈ U
            · simp [hvU, hvx, hvy]
            · simp [hvU, hvx, hvy, hs' v hvU]
      have hsub : s'' - eDiff x y = swapVal s' x y := by
        funext v
        simp only [Pi.sub_apply, s'', restrictFun, eDiff, swapVal]
        by_cases hvx : v = x
        · simp [hvx, hxy]; decide
        · by_cases hvy : v = y
          · simp [hvy, hxy.symm]
          · by_cases hvU : v ∈ U
            · simp [hvU, hvx, hvy]
            · simp [hvU, hvx, hvy, hs' v hvU]
      rw [mode_mul, hadd, hsub] at hmulU
      exact hmulU
    have ha_pos : (Finset.univ.filter (fun v => s v = 1)).Nonempty := by
      rw [← card_pos]
      unfold aCount at ha
      omega
    obtain ⟨u₁, hu₁⟩ := ha_pos
    have hsu1 : s u₁ = 1 := (mem_filter.mp hu₁).2
    have hb_two : 1 < (Finset.univ.filter (fun v => s v = 2)).card := by
      unfold bCount at hb
      omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hb_two
    have hsv1 : s v₁ = 2 := (mem_filter.mp hv₁).2
    have hsv2 : s v₂ = 2 := (mem_filter.mp hv₂).2
    let s₁ := swapVal s u₁ v₁
    let s₂ := swapVal s u₁ v₂
    have hu1v1 : u₁ ≠ v₁ := by intro eq; rw [eq, hsv1] at hsu1; exact absurd hsu1 (by decide)
    have hu1v2 : u₁ ≠ v₂ := by intro eq; rw [eq, hsv2] at hsu1; exact absurd hsu1 (by decide)
    have hm1 := step_pair s hsupp ha hb u₁ v₁ hsu1 hsv1
    have hm2 := step_pair s hsupp ha hb u₁ v₂ hsu1 hsv2
    have hs1_supp : suppSub U s₁ := by
      intro v hv
      have hu1v : v ≠ u₁ := by intro eq; rw [eq] at hv; exact absurd (hsupp u₁ hv) (by rw [hsu1]; decide)
      have hv1v : v ≠ v₁ := by intro eq; rw [eq] at hv; exact absurd (hsupp v₁ hv) (by rw [hsv1]; decide)
      simp [s₁, swapVal, hu1v, hv1v, hsupp v hv]
    have ha1 : aCount s₁ = n + 2 := (aCount_swapVal hsu1 hsv1).trans ha
    have hb1 : bCount s₁ = n + 2 := (bCount_swapVal hsu1 hsv1).trans hb
    have hs1_v1 : s₁ v₁ = 1 := by simp [s₁, swapVal, hu1v1.symm]
    have hs1_v2 : s₁ v₂ = 2 := by simp [s₁, swapVal, hu1v2.symm, hv12.symm, hsv2]
    have hm3 := step_pair s₁ hs1_supp ha1 hb1 v₁ v₂ hs1_v1 hs1_v2
    have hswap12 : swapVal s₁ v₁ v₂ = s₂ := by
      funext v
      simp only [s₁, s₂, swapVal]
      by_cases hvu1 : v = u₁
      · simp [hvu1, hu1v1, hu1v2]
      · by_cases hvv1 : v = v₁
        · simp [hvv1, hu1v1.symm, hv12, hsv1]
        · by_cases hvv2 : v = v₂
          · simp [hvv2, hu1v2.symm, hv12.symm]
          · simp [hvu1, hvv1, hvv2]
    rw [hswap12] at hm3
    have hcomb : mode s = (1 / 2 : ℚ) • ((mode s + mode s₁) + (mode s + mode s₂) - (mode s₁ + mode s₂)) := by
      funext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hcomb]
    exact (PBudget 0 U).smul_mem _ ((PBudget 0 U).sub_mem ((PBudget 0 U).add_mem hm1 hm2) hm3)

private def vecOf {t : ℕ} (S B : Finset (Fin t)) (v : Fin t) : Fin 3 :=
  if v ∈ B then 2 else if v ∈ S then 1 else 0

private def wFn {t : ℕ} (S B : Finset (Fin t)) : (Fin t → Fin 3) → ℚ :=
  mode (vecOf S B)

private lemma w_add_mem {t b : ℕ} {S A B : Finset (Fin t)}
    (hS : S.card = 2 * b + 3) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.card = b) (hB : B.card = b) (hAB : Disjoint A B) :
    wFn S A + wFn S B ∈ PBudget 1 S := by
  let T := S \ (A ∪ B)
  have hTcard : T.card = 3 := by
    have hsub : A ∪ B ⊆ S := union_subset hAS hBS
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hAB, hS, hA, hB]
    omega
  obtain ⟨t₁, t₂, t₃, ht12, ht13, ht23, hT⟩ := Finset.card_eq_three.mp hTcard
  let s_bal : Fin t → Fin 3 := fun v => if v ∈ A then 1 else if v ∈ B then 2 else 0
  have hbal_supp : suppSub (A ∪ B) s_bal := by
    intro v hv
    simp only [mem_union, not_or] at hv
    simp [s_bal, hv.1, hv.2]
  have h1ne2 : (1 : Fin 3) ≠ 2 := by decide
  have ha_bal : aCount s_bal = b := by
    unfold aCount
    have hf : Finset.univ.filter (fun v => s_bal v = 1) = A := by
      ext v
      simp only [mem_filter, mem_univ, true_and, s_bal]
      by_cases hvA : v ∈ A
      · simp [hvA]
      · by_cases hvB : v ∈ B
        · simp [hvA, hvB, h1ne2.symm]
        · simp [hvA, hvB]
    rw [hf, hA]
  have hb_bal : bCount s_bal = b := by
    unfold bCount
    have hf : Finset.univ.filter (fun v => s_bal v = 2) = B := by
      ext v
      simp only [mem_filter, mem_univ, true_and, s_bal]
      by_cases hvA : v ∈ A
      · simp [hvA, h1ne2]
        exact Finset.disjoint_left.mp hAB hvA
      · by_cases hvB : v ∈ B
        · simp [hvA, hvB]
        · simp [hvA, hvB]
    rw [hf, hB]
  have hbal_mem := mode_balanced_mem_PBudget b s_bal (A ∪ B) hbal_supp ha_bal hb_bal
  have ht1T : t₁ ∈ T := by rw [hT]; exact mem_insert_self t₁ {t₂, t₃}
  have ht2T : t₂ ∈ T := by rw [hT]; exact mem_insert_of_mem (mem_insert_self t₂ {t₃})
  have ht3T : t₃ ∈ T := by rw [hT]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self t₃))
  have htrip_mem := mode_eTriple_mem_PBudget ht12 ht13 ht23 ht1T ht2T ht3T
  have hdisj : Disjoint (A ∪ B) T := disjoint_sdiff_self_right
  have hmul := mul_mem_PBudget hdisj hbal_mem htrip_mem
  have hunion : (A ∪ B) ∪ T = S := union_sdiff_of_subset (union_subset hAS hBS)
  rw [hunion] at hmul
  have hadd_eq : s_bal + eTriple t₁ t₂ t₃ = vecOf S B := by
    funext v
    have hvT_iff : v ∈ T ↔ v = t₁ ∨ v = t₂ ∨ v = t₃ := by
      rw [hT]; simp [mem_insert, mem_singleton]
    simp only [Pi.add_apply, s_bal, eTriple, vecOf]
    by_cases hvS : v ∈ S
    · by_cases hvB : v ∈ B
      · have hvA : v ∉ A := Finset.disjoint_right.mp hAB hvB
        have hvT : v ∉ T := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hvB)
        rw [hvT_iff] at hvT
        push Not at hvT
        simp [hvA, hvB, hvT.1, hvT.2.1, hvT.2.2]
      · by_cases hvA : v ∈ A
        · have hvT : v ∉ T := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hvA)
          rw [hvT_iff] at hvT
          push Not at hvT
          simp [hvA, hvB, hvS, hvT.1, hvT.2.1, hvT.2.2]
        · have hvT : v ∈ T := mem_sdiff.mpr ⟨hvS, by simp [hvA, hvB]⟩
          rw [hvT_iff] at hvT
          rcases hvT with rfl | rfl | rfl
          · simp [hvA, hvB, hvS, ht12, ht13]
          · simp [hvA, hvB, hvS, ht12.symm, ht23]
          · simp [hvA, hvB, hvS, ht13.symm, ht23.symm]
    · have hvA : v ∉ A := fun h => hvS (hAS h)
      have hvB : v ∉ B := fun h => hvS (hBS h)
      have hvT : v ∉ T := fun h => hvS (mem_sdiff.mp h).1
      rw [hvT_iff] at hvT
      push Not at hvT
      simp [hvA, hvB, hvS, hvT.1, hvT.2.1, hvT.2.2]
  have hsub_eq : eTriple t₁ t₂ t₃ - s_bal = vecOf S A := by
    funext v
    have hvT_iff : v ∈ T ↔ v = t₁ ∨ v = t₂ ∨ v = t₃ := by
      rw [hT]; simp [mem_insert, mem_singleton]
    simp only [Pi.sub_apply, s_bal, eTriple, vecOf]
    by_cases hvS : v ∈ S
    · by_cases hvA : v ∈ A
      · have hvB : v ∉ B := Finset.disjoint_left.mp hAB hvA
        have hvT : v ∉ T := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hvA)
        rw [hvT_iff] at hvT
        push Not at hvT
        simp [hvA, hvT.1, hvT.2.1, hvT.2.2]; decide
      · by_cases hvB : v ∈ B
        · have hvT : v ∉ T := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hvB)
          rw [hvT_iff] at hvT
          push Not at hvT
          simp [hvA, hvB, hvS, hvT.1, hvT.2.1, hvT.2.2]; decide
        · have hvT : v ∈ T := mem_sdiff.mpr ⟨hvS, by simp [hvA, hvB]⟩
          rw [hvT_iff] at hvT
          rcases hvT with rfl | rfl | rfl
          · simp [hvA, hvB, hvS, ht12, ht13]
          · simp [hvA, hvB, hvS, ht12.symm, ht23]
          · simp [hvA, hvB, hvS, ht13.symm, ht23.symm]
    · have hvA : v ∉ A := fun h => hvS (hAS h)
      have hvB : v ∉ B := fun h => hvS (hBS h)
      have hvT : v ∉ T := fun h => hvS (mem_sdiff.mp h).1
      rw [hvT_iff] at hvT
      push Not at hvT
      simp [hvA, hvB, hvS, hvT.1, hvT.2.1, hvT.2.2]
  have hm_neg : mode (s_bal - eTriple t₁ t₂ t₃) = mode (eTriple t₁ t₂ t₃ - s_bal) := by
    rw [← neg_sub, mode_neg]
  rw [mode_mul, hadd_eq, hm_neg, hsub_eq] at hmul
  have hmul' : wFn S A + wFn S B ∈ PBudget (0 + 1) S := by
    change mode (vecOf S A) + mode (vecOf S B) ∈ PBudget (0 + 1) S
    rw [add_comm (mode (vecOf S A)) (mode (vecOf S B))]
    exact hmul
  exact PBudget_mono (by omega : 0 + 1 ≤ 1) Subset.rfl hmul'

private lemma w_swap_mem {t b : ℕ} {S A B : Finset (Fin t)}
    (hS : S.card = 2 * b + 3) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hA : A.card = b) (hB : B.card = b) (hdiff : (A \ B).card ≤ 1) :
    wFn S A - wFn S B ∈ PBudget 1 S := by
  have hunion_card : (A ∪ B).card ≤ b + 1 := by
    have heq : A ∪ B = B ∪ (A \ B) := by ext x; simp; tauto
    rw [heq]
    exact le_trans (card_union_le B (A \ B)) (by omega)
  have hrem_card : b ≤ (S \ (A ∪ B)).card := by
    rw [card_sdiff_of_subset (union_subset hAS hBS), hS]
    omega
  obtain ⟨D, hDS, hDc⟩ := Finset.exists_subset_card_eq hrem_card
  have hDS' : D ⊆ S := subset_trans hDS sdiff_subset
  have hDA : Disjoint A D := by
    rw [disjoint_left]
    intro x hxA hxD
    exact (mem_sdiff.mp (hDS hxD)).2 (mem_union_left _ hxA)
  have hDB : Disjoint B D := by
    rw [disjoint_left]
    intro x hxB hxD
    exact (mem_sdiff.mp (hDS hxD)).2 (mem_union_right _ hxB)
  have h1 := w_add_mem hS hAS hDS' hA hDc hDA
  have h2 := w_add_mem hS hBS hDS' hB hDc hDB
  have hsub : wFn S A - wFn S B = (wFn S A + wFn S D) - (wFn S B + wFn S D) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub]
  exact (PBudget 1 S).sub_mem h1 h2

private lemma w_diff_mem_aux : ∀ (d : ℕ) {t b : ℕ} {S A B : Finset (Fin t)},
    S.card = 2 * b + 3 → A ⊆ S → B ⊆ S → A.card = b → B.card = b →
    (A \ B).card = d → wFn S A - wFn S B ∈ PBudget 1 S
  | 0, _, _, S, A, B, _, _, _, hA, hB, hd => by
    have hAB_sdiff : A \ B = ∅ := card_eq_zero.mp hd
    have hAB_sub : A ⊆ B := sdiff_eq_empty_iff_subset.mp hAB_sdiff
    have hAB : A = B := eq_of_subset_of_card_le hAB_sub (by omega)
    rw [hAB, sub_self]
    exact (PBudget 1 S).zero_mem
  | d + 1, t, b, S, A, B, hS, hAS, hBS, hA, hB, hd => by
    have hneA : (A \ B).Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hneA
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxB : x ∉ B := (mem_sdiff.mp hx).2
    have hBA_card : (B \ A).card = d + 1 := by
      have h1 : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
      have h2 : (B \ A).card + (B ∩ A).card = B.card := card_sdiff_add_card_inter B A
      have hint : (A ∩ B).card = (B ∩ A).card := by rw [inter_comm]
      rw [← h1] at hA
      rw [← h2] at hB
      rw [hint, hd] at hA
      omega
    have hneB : (B \ A).Nonempty := card_pos.mp (by rw [hBA_card]; omega)
    obtain ⟨y, hy⟩ := hneB
    have hyB : y ∈ B := (mem_sdiff.mp hy).1
    have hyA : y ∉ A := (mem_sdiff.mp hy).2
    let A' := insert y (A.erase x)
    have hA'S : A' ⊆ S := insert_subset (hBS hyB) (subset_trans (erase_subset x A) hAS)
    have hy_erase : y ∉ A.erase x := fun h => hyA (erase_subset x A h)
    have hApos : 0 < A.card := card_pos.mpr ⟨x, hxA⟩
    have hA'c : A'.card = b := by
      rw [card_insert_of_notMem hy_erase, card_erase_of_mem hxA]
      omega
    have hAA' : (A \ A').card ≤ 1 := by
      have hsub : A \ A' ⊆ {x} := by
        intro z hz
        rw [mem_sdiff] at hz
        rw [mem_singleton]
        by_contra hzx
        apply hz.2
        exact mem_insert_of_mem (mem_erase.mpr ⟨hzx, hz.1⟩)
      exact le_trans (card_le_card hsub) (by simp)
    have hA'B : (A' \ B).card = d := by
      have hset : A' \ B = (A \ B).erase x := by
        ext z
        simp only [A', mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzA⟩, hzB⟩
          · exact absurd hyB hzB
          · exact ⟨hzx, hzA, hzB⟩
        · rintro ⟨hzx, hzA, hzB⟩
          exact ⟨Or.inr ⟨hzx, hzA⟩, hzB⟩
      rw [hset, card_erase_of_mem hx, hd]
      omega
    have h1 := w_swap_mem hS hAS hA'S hA hA'c hAA'
    have h2 := w_diff_mem_aux d hS hA'S hBS hA'c hB hA'B
    have hadd : wFn S A - wFn S B = (wFn S A - wFn S A') + (wFn S A' - wFn S B) := by
      funext z
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hadd]
    exact (PBudget 1 S).add_mem h1 h2

private lemma w_cycle_mem {t b : ℕ} {S : Finset (Fin t)} (hS : S.card = 2 * b + 3) :
    ∃ C : Finset (Fin t), C ⊆ S ∧ C.card = b ∧ wFn S C ∈ PBudget 1 S := by
  let n := 2 * b + 3
  have hn : 0 < n := by omega
  have hcard_eq : Fintype.card S = n := by rw [Fintype.card_coe, hS]
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard_eq).symm
  let idx (j i : ℕ) : Fin n := ⟨(j * (b + 1) + i) % n, Nat.mod_lt _ hn⟩
  let C (j : ℕ) : Finset (Fin t) := (Finset.range b).image (fun i => (e (idx j i)).val)
  have hCS : ∀ j, C j ⊆ S := by
    intro j x hx
    rw [mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (e (idx j i)).property
  have hCcard : ∀ j, (C j).card = b := by
    intro j
    rw [card_image_of_injOn, card_range]
    intro i₁ hi1 i₂ hi2 heq
    rw [mem_coe, mem_range] at hi1 hi2
    have heq' : e (idx j i₁) = e (idx j i₂) := Subtype.ext heq
    have hidx : idx j i₁ = idx j i₂ := e.injective heq'
    have hmod : (j * (b + 1) + i₁) % n = (j * (b + 1) + i₂) % n := congr_arg Fin.val hidx
    have hmodZ : ((j * (b + 1) + i₁ : ℕ) : ℤ) % (n : ℤ) = ((j * (b + 1) + i₂ : ℕ) : ℤ) % (n : ℤ) := by
      exact_mod_cast hmod
    have hdiv := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    have hsub : (i₁ : ℤ) - (i₂ : ℤ) = (n : ℤ) * q := by push_cast at hq; linarith
    have hq0 : q = 0 := by
      by_contra hqnz
      rcases lt_or_gt_of_ne hqnz with hql | hqg
      · have hle : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
        omega
      · have hge : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
        omega
    rw [hq0, mul_zero] at hsub
    omega
  have hCdisj : ∀ j, Disjoint (C j) (C (j + 1)) := by
    intro j
    rw [disjoint_left]
    intro x hx1 hx2
    rw [mem_image] at hx1 hx2
    obtain ⟨i₁, hi1, rfl⟩ := hx1
    obtain ⟨i₂, hi2, heq⟩ := hx2
    rw [mem_range] at hi1 hi2
    have heq' : e (idx (j + 1) i₂) = e (idx j i₁) := Subtype.ext heq
    have hidx : idx (j + 1) i₂ = idx j i₁ := e.injective heq'
    have hmod : ((j + 1) * (b + 1) + i₂) % n = (j * (b + 1) + i₁) % n := congr_arg Fin.val hidx
    have hmodZ : (((j + 1) * (b + 1) + i₂ : ℕ) : ℤ) % (n : ℤ) =
        ((j * (b + 1) + i₁ : ℕ) : ℤ) % (n : ℤ) := by exact_mod_cast hmod
    have hdiv := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
    have hsub : (b : ℤ) + 1 + (i₂ : ℤ) - (i₁ : ℤ) = (n : ℤ) * q := by
      push_cast at hq
      linarith
    have hpos : 2 ≤ (b : ℤ) + 1 + (i₂ : ℤ) - (i₁ : ℤ) := by omega
    have hlt : (b : ℤ) + 1 + (i₂ : ℤ) - (i₁ : ℤ) < (n : ℤ) := by omega
    have hq_pos : 0 < q := by nlinarith
    have hge : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
    omega
  have hCn : C n = C 0 := by
    ext x
    simp only [C, mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      congr 1
      apply e.congr_arg
      ext
      simp [idx, Nat.add_mod]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, ?_⟩
      congr 1
      apply e.congr_arg
      ext
      simp [idx, Nat.add_mod]
  have hsum_mem : (∑ j ∈ Finset.range n, ((-1 : ℚ) ^ j) • (wFn S (C j) + wFn S (C (j + 1)))) ∈
      PBudget 1 S := by
    apply (PBudget 1 S).sum_mem
    intro j _
    apply (PBudget 1 S).smul_mem
    exact w_add_mem hS (hCS j) (hCS (j + 1)) (hCcard j) (hCcard (j + 1)) (hCdisj j)
  have htele : ∑ j ∈ Finset.range n, ((-1 : ℚ) ^ j) • (wFn S (C j) + wFn S (C (j + 1))) =
      (2 : ℚ) • wFn S (C 0) := by
    have hterm : ∀ j, ((-1 : ℚ) ^ j) • (wFn S (C j) + wFn S (C (j + 1))) =
        ((-1 : ℚ) ^ j) • wFn S (C j) - ((-1 : ℚ) ^ (j + 1)) • wFn S (C (j + 1)) := by
      intro j
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => ((-1 : ℚ) ^ j) • wFn S (C j)) n]
    rw [hCn]
    have hpow : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow ⟨b + 1, by dsimp [n]; ring⟩
    rw [pow_zero, one_smul, hpow]
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [htele] at hsum_mem
  have hhalf : wFn S (C 0) = (1 / 2 : ℚ) • ((2 : ℚ) • wFn S (C 0)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨C 0, hCS 0, hCcard 0, ?_⟩
  rw [hhalf]
  exact (PBudget 1 S).smul_mem _ hsum_mem

private lemma fin3_cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z <;> simp

private lemma mode_k1_mem_PBudget {t b : ℕ} {s : Fin t → Fin 3} {U : Finset (Fin t)}
    (hsupp : suppSub U s) (ha : aCount s = b + 3) (hb_eq : bCount s = b) :
    mode s ∈ PBudget 1 U := by
  let S := Finset.univ.filter (fun v => s v ≠ 0)
  let B := Finset.univ.filter (fun v => s v = 2)
  have hSU : S ⊆ U := by
    intro v hv
    by_contra hn
    exact (mem_filter.mp hv).2 (hsupp v hn)
  have hBS : B ⊆ S := by
    intro v hv
    have hsv : s v = 2 := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ v, by rw [hsv]; decide⟩
  have hBcard : B.card = b := hb_eq
  have hScard : S.card = 2 * b + 3 := by
    have hA : S = (Finset.univ.filter (fun v => s v = 1)) ∪ B := by
      ext v
      simp only [S, B, mem_filter, mem_univ, true_and, mem_union]
      rcases fin3_cases (s v) with h | h | h <;> simp [h]
    have hdisj : Disjoint (Finset.univ.filter (fun v => s v = 1)) B := by
      rw [disjoint_left]
      intro v hv1 hv2
      have h1 : s v = 1 := (mem_filter.mp hv1).2
      have h2 : s v = 2 := (mem_filter.mp hv2).2
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hA, card_union_of_disjoint hdisj]
    unfold aCount at ha
    omega
  obtain ⟨C, hCS, hCcard, hCmem⟩ := w_cycle_mem hScard
  have hdiff := w_diff_mem_aux (B \ C).card hScard hBS hCS hBcard hCcard rfl
  have hwB : wFn S B = mode s := by
    unfold wFn
    congr 1
    funext v
    simp only [vecOf, B, S, mem_filter, mem_univ, true_and]
    rcases fin3_cases (s v) with h | h | h <;> simp [h]
  have hmemS : mode s ∈ PBudget 1 S := by
    rw [← hwB]
    have hadd : wFn S B = (wFn S B - wFn S C) + wFn S C := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hadd]
    exact (PBudget 1 S).add_mem hdiff hCmem
  exact PBudget_mono le_rfl hSU hmemS

private lemma admissible_mem_PBudget_aux : ∀ (k : ℕ) {t : ℕ} (s : Fin t → Fin 3) (U : Finset (Fin t)),
    suppSub U s → admissibleK k s → mode s ∈ PBudget k U := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hge : ∀ {t : ℕ} (s : Fin t → Fin 3) (U : Finset (Fin t)),
        suppSub U s → admissibleK k s → bCount s ≤ aCount s → mode s ∈ PBudget k U := by
      intro t s U hsupp hadm hle
      let d := (aCount s - bCount s) / 3
      have hd_eq : aCount s - bCount s = 3 * d := by
        unfold admissibleK at hadm
        omega
      have hdk : d ≤ k := by
        unfold admissibleK at hadm
        omega
      by_cases hdk_lt : d < k
      · have hadm_d : admissibleK d s := by
          unfold admissibleK
          omega
        exact PBudget_mono (le_of_lt hdk_lt) Subset.rfl (ih d hdk_lt s U hsupp hadm_d)
      · have hdk_eq : d = k := by omega
        rcases k with _ | _ | k'
        · have hab : aCount s = bCount s := by omega
          exact mode_balanced_mem_PBudget (bCount s) s U hsupp hab rfl
        · have ha_eq : aCount s = bCount s + 3 := by omega
          exact mode_k1_mem_PBudget hsupp ha_eq rfl
        · have ha_ge : 3 ≤ aCount s := by omega
          obtain ⟨T, hTA, hTc⟩ := Finset.exists_subset_card_eq ha_ge
          obtain ⟨t₁, t₂, t₃, ht12, ht13, ht23, hT⟩ := Finset.card_eq_three.mp hTc
          have hT1 : ∀ v ∈ T, s v = 1 := fun v hv => (mem_filter.mp (hTA hv)).2
          have hTU : T ⊆ U := by
            intro v hv
            by_contra hn
            exact absurd (hsupp v hn) (by rw [hT1 v hv]; decide)
          let s' := restrictFun (U \ T) s
          have hss' : suppSub (U \ T) s' := suppSub_restrict _ _
          have ha' : aCount s' = aCount s - 3 := by
            unfold aCount
            rw [filter_restrict_eq _ _ 1 (by decide)]
            have hf : (U \ T).filter (fun v => s v = 1) = (Finset.univ.filter (fun v => s v = 1)) \ T := by
              ext v
              simp only [mem_filter, mem_sdiff, mem_univ, true_and]
              constructor
              · rintro ⟨⟨_, hvT⟩, hv1⟩; exact ⟨hv1, hvT⟩
              · rintro ⟨hv1, hvT⟩
                have hvU : v ∈ U := by by_contra hn; exact absurd (hsupp v hn) (by rw [hv1]; decide)
                exact ⟨⟨hvU, hvT⟩, hv1⟩
            rw [hf, card_sdiff_of_subset hTA, hTc]
          have hb' : bCount s' = bCount s := by
            unfold bCount
            rw [filter_restrict_eq _ _ 2 (by decide)]
            congr 1
            ext v
            simp only [mem_filter, mem_sdiff, mem_univ, true_and]
            constructor
            · rintro ⟨_, hv2⟩; exact hv2
            · intro hv2
              have hvU : v ∈ U := by by_contra hn; exact absurd (hsupp v hn) (by rw [hv2]; decide)
              have hvT : v ∉ T := fun h => absurd (hT1 v h) (by rw [hv2]; decide)
              exact ⟨⟨hvU, hvT⟩, hv2⟩
          have hadm' : admissibleK (k' + 1) s' := by
            unfold admissibleK at hadm ⊢
            rw [ha', hb']
            omega
          have ih' := ih (k' + 1) (by omega) s' (U \ T) hss' hadm'
          have ht1T : t₁ ∈ T := by rw [hT]; simp
          have ht2T : t₂ ∈ T := by rw [hT]; simp
          have ht3T : t₃ ∈ T := by rw [hT]; simp
          have htrip := mode_eTriple_mem_PBudget ht12 ht13 ht23 ht1T ht2T ht3T
          have hdisj : Disjoint (U \ T) T := disjoint_sdiff_self_left
          have hmul := mul_mem_PBudget hdisj ih' htrip
          rw [sdiff_union_of_subset hTU] at hmul
          have hadd_eq : s' + eTriple t₁ t₂ t₃ = s := by
            funext v
            have hvT_iff : v ∈ T ↔ v = t₁ ∨ v = t₂ ∨ v = t₃ := by rw [hT]; simp [mem_insert, mem_singleton]
            simp only [Pi.add_apply, s', restrictFun, eTriple]
            by_cases hvT : v ∈ T
            · have hv1 := hT1 v hvT
              have hvU := hTU hvT
              rw [hvT_iff] at hvT
              rcases hvT with rfl | rfl | rfl
              · simp [hvU, ht1T, ht12, ht13, hv1]
              · simp [hvU, ht2T, ht12.symm, ht23, hv1]
              · simp [hvU, ht3T, ht13.symm, ht23.symm, hv1]
            · have hn := hvT_iff.not.mp hvT
              push Not at hn
              by_cases hvU : v ∈ U
              · simp [hvU, hvT, hn.1, hn.2.1, hn.2.2]
              · simp [hvU, hvT, hn.1, hn.2.1, hn.2.2, hsupp v hvU]
          let stilde := s' - eTriple t₁ t₂ t₃
          have hsupp_t : suppSub U stilde := by
            have h1 := suppSub_mono sdiff_subset hss'
            have h2 : suppSub U (eTriple t₁ t₂ t₃) := by
              apply suppSub_mono _ (suppSub_eTriple t₁ t₂ t₃)
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> exact hTU (by assumption)
            simpa [union_self] using suppSub_sub h1 h2
          have hdisjT : Disjoint (U \ T) {t₁, t₂, t₃} := by
            rw [← hT]
            exact disjoint_sdiff_self_left
          have ha_t : aCount stilde = aCount s - 3 := by
            dsimp [stilde]
            rw [aCount_disjoint_sub hdisjT hss' (suppSub_eTriple t₁ t₂ t₃),
              bCount_eTriple ht12 ht13 ht23, add_zero, ha']
          have hb_t : bCount stilde = bCount s + 3 := by
            dsimp [stilde]
            rw [bCount_disjoint_sub hdisjT hss' (suppSub_eTriple t₁ t₂ t₃),
              aCount_eTriple ht12 ht13 ht23, hb']
          have hadm_t : admissibleK (k' + 1) stilde := by
            unfold admissibleK at hadm ⊢
            rw [ha_t, hb_t]
            omega
          have iht := ih (k' + 1) (by omega) stilde U hsupp_t hadm_t
          rw [mode_mul, hadd_eq] at hmul
          have hsub : mode s = (mode s + mode stilde) - mode stilde := by
            funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
          rw [hsub]
          exact (PBudget (k' + 2) U).sub_mem hmul (PBudget_mono (by omega) Subset.rfl iht)
    intro t s U hsupp hadm
    by_cases hlt : aCount s < bCount s
    · rw [← mode_neg]
      apply hge (-s) U (suppSub_neg hsupp) ((admissibleK_neg s).mpr hadm)
      rw [aCount_neg, bCount_neg]
      omega
    · exact hge s U hsupp hadm (Nat.le_of_not_lt hlt)

private lemma AdmSpan_le_PBudget {t r : ℕ} :
    AdmSpan r (Finset.univ : Finset (Fin t)) ≤ PBudget r (Finset.univ : Finset (Fin t)) := by
  rw [AdmSpan, Submodule.span_le]
  rintro f ⟨s, hs, hadm, rfl⟩
  exact admissible_mem_PBudget_aux r s Finset.univ hs hadm

private lemma sum_mode_eq_zero {t : ℕ} {u : Fin t → Fin 3} (hu : u ≠ 0) :
    Finset.univ.sum (fun x : Fin t → Fin 3 => mode u x) = 0 := by
  have hex : ∃ v₀ : Fin t, u v₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨v₀, hv₀⟩ := hex
  let shift : (Fin t → Fin 3) → (Fin t → Fin 3) := fun x => Function.update x v₀ (x v₀ + 1)
  have hshift_inj : Function.Injective shift := by
    intro x y hxy
    funext v
    by_cases hv : v = v₀
    · have hvx := congr_fun hxy v₀
      simp only [shift, Function.update_self] at hvx
      have hsub : x v₀ = y v₀ := by
        have := congr_arg (fun z : Fin 3 => z - 1) hvx
        simpa using this
      rw [hv, hsub]
    · have hvx := congr_fun hxy v
      simpa [shift, Function.update_of_ne hv] using hvx
  have hshift_bij : Function.Bijective shift :=
    (Fintype.bijective_iff_injective_and_card shift).mpr ⟨hshift_inj, rfl⟩
  have hsum1 : Finset.univ.sum (fun x => mode u (shift x)) = Finset.univ.sum (fun x => mode u x) :=
    Fintype.sum_bijective shift hshift_bij _ _ (fun _ => rfl)
  have hsum2' : Finset.univ.sum (fun x => mode u (shift (shift x))) =
      Finset.univ.sum (fun x => mode u (shift x)) :=
    Fintype.sum_bijective shift hshift_bij (fun x => mode u (shift (shift x)))
      (fun x => mode u (shift x)) (fun _ => rfl)
  have hsum2 : Finset.univ.sum (fun x => mode u (shift (shift x))) =
      Finset.univ.sum (fun x => mode u x) := hsum2'.trans hsum1
  have hdot : ∀ x, dot3 u (shift x) = dot3 u x + u v₀ := by
    intro x
    unfold dot3
    have hsplit := Finset.add_sum_erase Finset.univ (fun v => u v * (shift x) v) (mem_univ v₀)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun v => u v * x v) (mem_univ v₀)
    rw [← hsplit, ← hsplit2]
    have hrest : (Finset.univ.erase v₀).sum (fun v => u v * (shift x) v) =
        (Finset.univ.erase v₀).sum (fun v => u v * x v) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [shift, Function.update_of_ne (mem_erase.mp hv).1]
    rw [hrest]
    simp only [shift, Function.update_self, mul_add, mul_one]
    abel
  have hzero_pt : ∀ x, mode u x + mode u (shift x) + mode u (shift (shift x)) = 0 := by
    intro x
    simp only [mode, hdot]
    exact modeVal_sum_shift (dot3 u x) (u v₀) hv₀
  have h3 : (3 : ℚ) * Finset.univ.sum (fun x => mode u x) =
      Finset.univ.sum (fun x => mode u x) + Finset.univ.sum (fun x => mode u (shift x)) +
        Finset.univ.sum (fun x => mode u (shift (shift x))) := by
    rw [hsum1, hsum2]; ring
  have hsum_zero : Finset.univ.sum (fun x => mode u x) + Finset.univ.sum (fun x => mode u (shift x)) +
      Finset.univ.sum (fun x => mode u (shift (shift x))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hzero_pt]
    simp
  linarith

private lemma sum_mode_mul_eq_zero {t : ℕ} {s s' : Fin t → Fin 3} (h1 : s' ≠ s) (h2 : s' ≠ -s) :
    Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * mode s' x) = 0 := by
  have hadd : s + s' ≠ 0 := by
    intro h
    apply h2
    exact eq_neg_of_add_eq_zero_right h
  have hsub : s - s' ≠ 0 := by
    intro h
    apply h1
    exact (sub_eq_zero.mp h).symm
  have hmul : ∀ x, mode s x * mode s' x = mode (s + s') x + mode (s - s') x := by
    intro x
    exact congr_fun (mode_mul s s') x
  simp_rw [hmul, Finset.sum_add_distrib, sum_mode_eq_zero hadd, sum_mode_eq_zero hsub, add_zero]

private lemma sum_mode_sq_pos {t : ℕ} (s : Fin t → Fin 3) :
    0 < Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * mode s x) := by
  have h0 : mode s (0 : Fin t → Fin 3) * mode s (0 : Fin t → Fin 3) = 4 := by
    rw [mode_at_zero]; norm_num
  have hle : mode s (0 : Fin t → Fin 3) * mode s (0 : Fin t → Fin 3) ≤
      Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * mode s x) := by
    apply Finset.single_le_sum (fun x _ => mul_self_nonneg (mode s x)) (mem_univ _)
  linarith

private lemma mode_mem_AdmSpan_imp {t r : ℕ} (s : Fin t → Fin 3)
    (hs : mode s ∈ AdmSpan r (Finset.univ : Finset (Fin t))) : admissibleK r s := by
  by_contra hn
  have hortho : ∀ g ∈ AdmSpan r (Finset.univ : Finset (Fin t)),
      Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * g x) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨s', _, hadm', rfl⟩
      have h1 : s' ≠ s := fun heq => hn (heq ▸ hadm')
      have h2 : s' ≠ -s := fun heq => hn ((admissibleK_neg s).mp (heq ▸ hadm'))
      exact sum_mode_mul_eq_zero h1 h2
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
    | smul c u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hu, mul_zero]
  have h0 := hortho (mode s) hs
  have hpos := sum_mode_sq_pos s
  linarith

private lemma card_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (h₁ h₂ : DecidablePred p) :
    (@Finset.filter α p h₁ s).card = (@Finset.filter α p h₂ s).card := by
  congr 1
  exact Finset.filter_congr_decidable s p h₁

private lemma disjoint_insert_congr {α : Type*} (d₁ d₂ : DecidableEq α)
    (a b : α) (sa sb : Finset α) :
    Disjoint (@insert α (Finset α) (@Finset.instInsert α d₁) a sa)
      (@insert α (Finset α) (@Finset.instInsert α d₁) b sb) ↔
    Disjoint (@insert α (Finset α) (@Finset.instInsert α d₂) a sa)
      (@insert α (Finset α) (@Finset.instInsert α d₂) b sb) := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

theorem zero_sum_eq {t r : ℕ} (s : Fin t → Fin 3) (hadm : admissibleK r s)
    (c1 c2 : (Fin t → Fin 3) → ℚ)
    (hsame : ∀ A, probeValid r (Finset.univ : Finset (Fin t)) A →
      Finset.univ.sum (fun x => probe A x * c1 x) = Finset.univ.sum (fun x => probe A x * c2 x)) :
    Finset.univ.sum (fun x => mode s x * c1 x) = Finset.univ.sum (fun x => mode s x * c2 x) ∧
      Finset.univ.sum c1 = Finset.univ.sum c2 := by
  have key : ∀ g ∈ PBudget r (Finset.univ : Finset (Fin t)),
      Finset.univ.sum (fun x => g x * c1 x) = Finset.univ.sum (fun x => g x * c2 x) := by
    intro g hg
    unfold PBudget at hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨A, hA, rfl⟩
      exact hsame A hA
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv]
    | smul c u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu]
  have hmem : mode s ∈ PBudget r (Finset.univ : Finset (Fin t)) :=
    AdmSpan_le_PBudget (Submodule.subset_span
      ⟨s, fun v hv => absurd (Finset.mem_univ v) hv, hadm, rfl⟩)
  refine ⟨key _ hmem, ?_⟩
  have hempty : probeValid r (Finset.univ : Finset (Fin t))
      (∅ : Finset (Fin t × Finset (Fin t))) := by
    refine ⟨fun u hu => absurd hu (Finset.notMem_empty u),
      fun u hu => absurd hu (Finset.notMem_empty u),
      fun u hu => absurd hu (Finset.notMem_empty u), ?_⟩
    simp
  have h := hsame ∅ hempty
  rw [probe_empty] at h
  simpa using h

theorem probe_orth {t r : ℕ} (s : Fin t → Fin 3) (hn : ¬ admissibleK r s)
    (A : Finset (Fin t × Finset (Fin t)))
    (hA : probeValid r (Finset.univ : Finset (Fin t)) A) :
    Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * probe A x) = 0 := by
  have hortho : ∀ g ∈ AdmSpan r (Finset.univ : Finset (Fin t)),
      Finset.univ.sum (fun x : Fin t → Fin 3 => mode s x * g x) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨s', _, hadm', rfl⟩
      have h1 : s' ≠ s := fun heq => hn (heq ▸ hadm')
      have h2 : s' ≠ -s := fun heq => hn ((admissibleK_neg s).mp (heq ▸ hadm'))
      exact sum_mode_mul_eq_zero h1 h2
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
    | smul c u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hu, mul_zero]
  exact hortho _ (PBudget_le_AdmSpan (Submodule.subset_span ⟨A, hA, rfl⟩))

theorem glue {t r : ℕ} (S : Finset (Fin t → Fin 3)) (hS : ∀ x, x ∈ S) (s : Fin t → Fin 3) :
    (admissibleK r s → ∀ c1 c2 : (Fin t → Fin 3) → ℕ,
      (∀ A, probeValid r (Finset.univ : Finset (Fin t)) A →
        S.sum (fun x => probe A x * (c1 x : ℚ)) = S.sum (fun x => probe A x * (c2 x : ℚ))) →
      S.sum (fun x => (mode s x + 1) / 3 * (c1 x : ℚ))
        = S.sum (fun x => (mode s x + 1) / 3 * (c2 x : ℚ))) ∧
    (¬ admissibleK r s → ∀ (K : ℚ) (c1 c2 : (Fin t → Fin 3) → ℕ),
      (∀ x, (c1 x : ℚ) - (c2 x : ℚ) = K * mode s x) →
      ∀ A, probeValid r (Finset.univ : Finset (Fin t)) A →
        S.sum (fun x => probe A x * (c1 x : ℚ)) = S.sum (fun x => probe A x * (c2 x : ℚ))) := by
  obtain rfl : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS
  constructor
  · intro hadm c1 c2 hsame
    obtain ⟨h1, h2⟩ := zero_sum_eq s hadm (fun x => (c1 x : ℚ)) (fun x => (c2 x : ℚ)) hsame
    have e : ∀ c : (Fin t → Fin 3) → ℕ,
        Finset.univ.sum (fun x => (mode s x + 1) / 3 * (c x : ℚ))
          = (Finset.univ.sum (fun x => mode s x * (c x : ℚ))
              + Finset.univ.sum (fun x => (c x : ℚ))) / 3 := by
      intro c
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    rw [e c1, e c2, h1, h2]
  · intro hn K c1 c2 hdiff A hA
    have h0 := probe_orth s hn A hA
    have : Finset.univ.sum (fun x => probe A x * (c1 x : ℚ))
        - Finset.univ.sum (fun x => probe A x * (c2 x : ℚ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have e : ∀ x, probe A x * (c1 x : ℚ) - probe A x * (c2 x : ℚ)
          = K * (mode s x * probe A x) := by
        intro x
        rw [← mul_sub, hdiff x]; ring
      simp only [e]
      rw [← Finset.mul_sum, h0, mul_zero]
    linarith

theorem filt_sum {α : Type} (S : Finset α) (p : α → Prop) (d : DecidablePred p) (c : α → ℕ)
    (f : α → ℚ) (hf : ∀ x, (p x → f x = 1) ∧ (¬ p x → f x = 0)) :
    (((@Finset.filter α p d S).sum c : ℕ) : ℚ) = S.sum (fun x => f x * (c x : ℚ)) := by
  rw [Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : p x
  · rw [if_pos h, (hf x).1 h, one_mul]
  · rw [if_neg h, (hf x).2 h, zero_mul]

theorem probe_ind {t : ℕ} (A : Finset (Fin t × Finset (Fin t))) (x : Fin t → Fin 3) :
    ((∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) → probe A x = 1) ∧
      (¬ (∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) → probe A x = 0) := by
  unfold probe
  constructor <;> intro h
  · rw [if_pos h]
  · rw [if_neg h]

theorem zero_ind {t : ℕ} (s x : Fin t → Fin 3) :
    ((Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 → (mode s x + 1) / 3 = 1) ∧
      (¬ (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 → (mode s x + 1) / 3 = 0) := by
  rw [mode_eq_ite s x]
  constructor <;> intro h
  · rw [if_pos h]; norm_num
  · rw [if_neg h]; norm_num

theorem mode_cases {t : ℕ} (s x : Fin t → Fin 3) :
    ((Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 → mode s x = 2) ∧
      (¬ (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0 → mode s x = -1) := by
  rw [mode_eq_ite s x]
  constructor <;> intro h
  · rw [if_pos h]
  · rw [if_neg h]

theorem adm_iff {t r : ℕ} (s : Fin t → Fin 3) (a b : ℕ) (ha : aCount s = a) (hb : bCount s = b)
    (hmod : (a + 2 * b) % 3 = 0) : admissibleK r s ↔ (a ≤ b + 3 * r ∧ b ≤ a + 3 * r) := by
  unfold admissibleK
  rw [ha, hb]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hmod, h.1, h.2⟩⟩

theorem aCount_eq {t : ℕ} (s : Fin t → Fin 3) (d : DecidablePred (fun v : Fin t => s v = 1)) :
    aCount s = (@Finset.filter (Fin t) (fun v => s v = 1) d Finset.univ).card := by
  unfold aCount
  exact card_filter_congr_dec Finset.univ (fun v => s v = 1) _ _

theorem bCount_eq {t : ℕ} (s : Fin t → Fin 3) (d : DecidablePred (fun v : Fin t => s v = 2)) :
    bCount s = (@Finset.filter (Fin t) (fun v => s v = 2) d Finset.univ).card := by
  unfold bCount
  exact card_filter_congr_dec Finset.univ (fun v => s v = 2) _ _

theorem valid_of {t r : ℕ} (A : Finset (Fin t × Finset (Fin t))) (d₁ : DecidableEq (Fin t))
    (d₂ : DecidablePred (fun u : Fin t × Finset (Fin t) => u.2.card = 2))
    (h1 : ∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2)
    (h2 : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      Disjoint (@insert (Fin t) (Finset (Fin t)) (@Finset.instInsert (Fin t) d₁) u.1 u.2)
        (@insert (Fin t) (Finset (Fin t)) (@Finset.instInsert (Fin t) d₁) v.1 v.2))
    (h3 : (@Finset.filter _ (fun u => u.2.card = 2) d₂ A).card ≤ r) :
    probeValid r (Finset.univ : Finset (Fin t)) A := by
  refine ⟨h1, ?_, fun u _ => Finset.subset_univ _, ?_⟩
  · intro u hu v hv huv
    exact (disjoint_insert_congr _ _ u.1 v.1 u.2 v.2).mp (h2 u hu v hv huv)
  · rw [← card_filter_congr_dec A (fun u => u.2.card = 2) _ _]
    exact h3

theorem valid_to {t r : ℕ} (A : Finset (Fin t × Finset (Fin t))) (d₁ : DecidableEq (Fin t))
    (d₂ : DecidablePred (fun u : Fin t × Finset (Fin t) => u.2.card = 2))
    (hA : probeValid r (Finset.univ : Finset (Fin t)) A) :
    (∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      Disjoint (@insert (Fin t) (Finset (Fin t)) (@Finset.instInsert (Fin t) d₁) u.1 u.2)
        (@insert (Fin t) (Finset (Fin t)) (@Finset.instInsert (Fin t) d₁) v.1 v.2)) ∧
    (@Finset.filter _ (fun u => u.2.card = 2) d₂ A).card ≤ r := by
  refine ⟨hA.1, ?_, ?_⟩
  · intro u hu v hv huv
    exact (disjoint_insert_congr _ _ u.1 v.1 u.2 v.2).mpr (hA.2.1 u hu v hv huv)
  · rw [card_filter_congr_dec A (fun u => u.2.card = 2) _ _]
    exact hA.2.2.2

theorem mem_filt {α : Type} (S : Finset α) (p : α → Prop) (d : DecidablePred p) (x : α) :
    x ∈ @Finset.filter α p d S ↔ x ∈ S ∧ p x := Finset.mem_filter

end P671

namespace P673

open BigOperators

abbrev C := Fin 3

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) : Nat := (solutions p).card

theorem mem_solutions {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ solutions p ↔ p a := by
  classical
  simp [solutions]

theorem count_congr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) : count p = count q := by
  let f : (solutions p : Type) ≃ (solutions q : Type) :=
    { toFun := fun a => ⟨e a.val, (mem_solutions _ _).mpr ((h a.val).mp ((mem_solutions _ _).mp a.property))⟩
      invFun := fun b => ⟨e.symm b.val, (mem_solutions _ _).mpr ((h _).mpr (by
        simpa only [Equiv.apply_symm_apply] using (mem_solutions _ _).mp b.property))⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr f

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    count (fun x : A × B => p x.1 ∧ q x.2) = count p * count q := by
  let S := solutions p
  let T := solutions q
  let U := solutions (fun x : A × B => p x.1 ∧ q x.2)
  let e : (U : Type) ≃ Prod (↥S) (↥T) :=
    { toFun := fun a => ⟨⟨a.val.1,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).1⟩,
                         ⟨a.val.2,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val,a.2.val),(mem_solutions _ _).mpr
        ⟨(mem_solutions _ _).mp a.1.property,(mem_solutions _ _).mp a.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [U, S, T, count, Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr e

theorem count_split {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    count (fun x : A × B => p x.1 x.2) = ∑ a : A, count (p a) := by
  classical
  let e : (solutions (fun x : A × B => p x.1 x.2) : Type) ≃
      Σ a : A, (solutions (p a) : Type) :=
    { toFun := fun x =>
        have h := (mem_solutions (fun x : A × B => p x.1 x.2) x.val).mp x.property
        ⟨x.val.1, x.val.2, (mem_solutions (p x.val.1) x.val.2).mpr h⟩
      invFun := fun x =>
        ⟨(x.1,x.2.val),(mem_solutions (fun x : A × B => p x.1 x.2) (x.1,x.2.val)).mpr
          ((mem_solutions (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem count_zero {A : Type} [Fintype A] {p : A → Prop} (h : ∀ a, ¬p a) : count p = 0 := by
  have eq : solutions p = ∅ := by
    ext a
    simp [mem_solutions, h a]
  simp [count, eq]

theorem count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  have eq : solutions p = Finset.univ.filter p := by
    ext a
    simp [mem_solutions]
  rw [count, eq]

abbrev GColors := C × C × C × C × C × C × C

def gridAt (y : GColors) (i : Fin 7) : C :=
  if i = 0 then y.1 else if i = 1 then y.2.1 else if i = 2 then y.2.2.1
  else if i = 3 then y.2.2.2.1 else if i = 4 then y.2.2.2.2.1
  else if i = 5 then y.2.2.2.2.2.1 else y.2.2.2.2.2.2

def toColors (y : Fin 7 → C) : GColors := (y 0,y 1,y 2,y 3,y 4,y 5,y 6)

theorem grid_roundtrip (y : Fin 7 → C) (i : Fin 7) : gridAt (toColors y) i = y i := by
  fin_cases i <;> rfl

def gridColor (a b c : C) (y : Fin 7 → C) (i j : C) : C :=
  if i = 0 then (if j = 0 then a else if j = 1 then b else c)
  else y ⟨3*(i.val-1)+j.val, by have := i.isLt; have := j.isLt; omega⟩

def gadget (a b c : C) (y : Fin 7 → C) : Prop :=
  (∀ i j k l : C, i ≠ k → j ≠ l → gridColor a b c y i j ≠ gridColor a b c y k l) ∧
  y 6 ≠ y 0 ∧ y 6 ≠ y 3

def rowCross (a b c d e f : C) : Prop :=
  a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e

instance (a b c d e f : C) : Decidable (rowCross a b c d e f) :=
  inferInstanceAs (Decidable (a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e))

def test' (a b c : C) (y : GColors) : Bool :=
  decide (rowCross a b c y.1 y.2.1 y.2.2.1 ∧
    rowCross a b c y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 ∧
    rowCross y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 ∧
    y.2.2.2.2.2.2 ≠ y.1 ∧ y.2.2.2.2.2.2 ≠ y.2.2.2.1)

theorem compare_rows (u v : C → C) :
    (∀ j l : C, j ≠ l → u j ≠ v l) ↔ rowCross (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 0 (by decide),
      h 1 2 (by decide),h 2 0 (by decide),h 2 1 (by decide)⟩
  · rintro ⟨a,b,c,d,e,f⟩ j l h
    have all : ∀ j : C, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
    rcases all j with rfl|rfl|rfl <;> rcases all l with rfl|rfl|rfl <;>
      first | exact (h rfl).elim | assumption

theorem compare_grid (f : C → C → C) :
    (∀ i j k l : C, i ≠ k → j ≠ l → f i j ≠ f k l) ↔
      (∀ j l : C, j ≠ l → f 0 j ≠ f 1 l) ∧
      (∀ j l : C, j ≠ l → f 0 j ≠ f 2 l) ∧
      (∀ j l : C, j ≠ l → f 1 j ≠ f 2 l) := by
  constructor
  · intro h
    exact ⟨fun j l => h 0 j 1 l (by decide), fun j l => h 0 j 2 l (by decide), fun j l => h 1 j 2 l (by decide)⟩
  · rintro ⟨a,b,c⟩ i j k l h p
    have all : ∀ j : C, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
    rcases all i with rfl|rfl|rfl <;> rcases all k with rfl|rfl|rfl <;>
      first | exact (h rfl).elim | exact a j l p | exact b j l p | exact c j l p
            | exact (a l j p.symm).symm | exact (b l j p.symm).symm | exact (c l j p.symm).symm

theorem cells (a b c : C) (y : Fin 7 → C) :
    gridColor a b c y 0 0 = a ∧ gridColor a b c y 0 1 = b ∧ gridColor a b c y 0 2 = c ∧
    gridColor a b c y 1 0 = y 0 ∧ gridColor a b c y 1 1 = y 1 ∧ gridColor a b c y 1 2 = y 2 ∧
    gridColor a b c y 2 0 = y 3 ∧ gridColor a b c y 2 1 = y 4 ∧ gridColor a b c y 2 2 = y 5 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem test_spec (a b c : C) (y : Fin 7 → C) :
    gadget a b c y ↔ test' a b c (toColors y) = true := by
  obtain ⟨a0,b0,c0,a1,b1,c1,a2,b2,c2⟩ := cells a b c y
  simp only [gadget, compare_grid, compare_rows, a0,b0,c0,a1,b1,c1,a2,b2,c2,
    test', toColors]
  constructor
  · intro h
    exact decide_eq_true ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  · intro h
    obtain ⟨a,b,c,rest⟩ := of_decide_eq_true h
    exact ⟨⟨a,b,c⟩,rest⟩

theorem gadget_fixed (a b c : C) :
    (Finset.univ.filter (fun y : GColors => test' a b c y = true)).card =
      if c = -(a+b) then 2 else 0 := by
  have f : ∀ x : C, x=0 ∨ x=1 ∨ x=2 := by decide +kernel
  rcases f a with rfl|rfl|rfl <;> rcases f b with rfl|rfl|rfl <;> rcases f c with rfl|rfl|rfl <;> decide +kernel

theorem gadget_count (a b c : C) :
    count (gadget a b c) = if c = -(a+b) then 2 else 0 := by
  let e : (Fin 7 → C) ≃ GColors :=
    ⟨toColors,gridAt,fun y => funext (grid_roundtrip y),fun _ => rfl⟩
  rw [count_congr e (q := fun y => test' a b c y = true) (fun y => test_spec a b c y), count_filter]
  exact gadget_fixed a b c

def charged {t : Nat} (s : Fin t → C) := Finset.univ.filter (fun v => s v ≠ 0)

theorem charged_card {t : Nat} (s : Fin t → C) :
    (charged s).card = (Finset.univ.filter (fun v => s v = 1)).card +
      (Finset.univ.filter (fun v => s v = 2)).card := by
  have one : ∀ c : C, c ≠ 0 ↔ c = 1 ∨ c = 2 := by decide +kernel
  have eq : charged s =
      (Finset.univ.filter (fun v => s v = 1)) ∪ (Finset.univ.filter (fun v => s v = 2)) := by
    ext v
    simp [charged, one]
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun v h₁ h₂ =>
    (by decide : (1:C) ≠ 2) (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2))

def partialSum {d : Nat} (w : Fin d → C) (j : Fin (d+1)) : C :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), w i

theorem partial_zero {d : Nat} (w : Fin d → C) : partialSum w 0 = 0 := by
  simp [partialSum]

theorem partial_last {d : Nat} (w : Fin d → C) :
    partialSum w (Fin.last d) = ∑ i, w i := by
  simp [partialSum]

theorem partial_succ {d : Nat} (w : Fin d → C) (i : Fin d) :
    partialSum w i.succ = partialSum w i.castSucc + w i := by
  classical
  have eq : Finset.univ.filter (fun j : Fin d => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin d => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_castSucc, Fin.val_succ]
    constructor
    · intro hj
      by_cases h : j.val = i.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    · intro hh
      rcases hh with rfl | hh <;> omega
  have ne : i ∉ Finset.univ.filter (fun j : Fin d => j.val < i.castSucc.val) := by simp
  unfold partialSum
  rw [eq, Finset.sum_insert ne, add_comm]

theorem val_sum {A : Type} (S : Finset A) (f : A → C) :
    (∑ i ∈ S, f i).val = (∑ i ∈ S, (f i).val) % 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Fin.val_add, ih]
    omega

theorem signed_sum {t d : Nat} (s x : Fin t → C) (e : Fin d ≃ (charged s : Type)) (o : C)
    (hs : (∑ i : Fin t, (s i).val) % 3 = 0) :
    (∑ i : Fin d, s (e i).val * (x (e i).val - o)) = 0 ↔
      (∑ i : Fin t, (s i).val * (x i).val) % 3 = 0 := by
  classical
  have sub : (∑ i : Fin d, s (e i).val * (x (e i).val - o)) =
      ∑ i : Fin t, s i * (x i - o) := by
    calc
      _ = ∑ j : (charged s : Type), s j.val * (x j.val - o) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ charged s, s j * (x j - o) := Finset.sum_coe_sort (charged s) (fun j => s j*(x j-o))
      _ = _ := by
        unfold charged
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : s i = 0 <;> simp [h]
  rw [sub]
  have sc : (∑ i : Fin t, s i) = 0 := by
    apply Fin.ext
    simpa only [val_sum, Fin.val_zero] using hs
  rw [show (∑ i : Fin t, s i * (x i - o)) = ∑ i : Fin t, s i * x i by
    rw [show (∑ i : Fin t, s i * (x i - o)) = (∑ i : Fin t, s i*x i)-(∑ i : Fin t, s i)*o by
      simp [Finset.sum_sub_distrib, mul_sub, Finset.sum_mul]]
    simp [sc]]
  rw [Fin.ext_iff]
  simp only [Fin.val_zero, val_sum, Fin.val_mul]
  have eq : (∑ i : Fin t, (s i).val * (x i).val % 3) % 3 =
      (∑ i : Fin t, (s i).val * (x i).val) % 3 := by
    let f (i : Fin t) := (s i).val * (x i).val
    change (∑ i ∈ Finset.univ, f i % 3) % 3 = (∑ i ∈ Finset.univ, f i) % 3
    generalize (Finset.univ : Finset (Fin t)) = U
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      omega
  rw [eq]

abbrev Priv (d : Nat) :=
  C × (Fin (d+1) → C) × (Fin d → C) × (C × C) × (C × C) × (Fin d → Bool → Fin 7 → C)

def zeroWord {t : Nat} (s x : Fin t → C) : Prop :=
  (∑ i, (s i).val * (x i).val) % 3 = 0

instance {t : Nat} (s x : Fin t → C) : Decidable (zeroWord s x) :=
  inferInstanceAs (Decidable ((∑ i, (s i).val * (x i).val) % 3 = 0))

def initial (o a : C) (y : C × C) : Prop :=
  y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ y.1 ≠ y.2

def final (b : Bool) (o a : C) (y : C × C) : Prop :=
  y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ (if b then o ≠ a else y.1 ≠ y.2)

instance (o a : C) (y : C × C) : Decidable (initial o a y) := inferInstanceAs
  (Decidable (y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ y.1 ≠ y.2))

instance (b : Bool) (o a : C) (y : C × C) : Decidable (final b o a y) :=
  inferInstanceAs (Decidable (y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧
    (if b then o ≠ a else y.1 ≠ y.2)))

theorem initial_count (o a : C) : count (initial o a) = if a=o then 2 else 0 := by
  rw [count_filter]
  have f : ∀ o a : C, (Finset.univ.filter (initial o a)).card = if a=o then 2 else 0 := by decide +kernel
  exact f o a

theorem final_count (b : Bool) (o a : C) :
    count (final b o a) = if b then (if a=o then 0 else 1) else (if a=o then 2 else 0) := by
  rw [count_filter]
  have f : ∀ b : Bool, ∀ o a : C, (Finset.univ.filter (final b o a)).card =
      if b then (if a=o then 0 else 1) else (if a=o then 2 else 0) := by decide +kernel
  exact f b o a

def portA {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) : C :=
  if s (e i).val = 1 then x (e i).val else o

def portB {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) : C :=
  if s (e i).val = 1 then o else x (e i).val

def blockGood {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d)
    (y : Bool → Fin 7 → C) : Prop :=
  gadget (acc i.castSucc) (portA s x e o i) (mid i) (y false) ∧
  gadget (mid i) (portB s x e o i) (acc i.succ) (y true)

def equation {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) : Prop :=
  mid i = -(acc i.castSucc+portA s x e o i) ∧ acc i.succ = -(mid i+portB s x e o i)

instance {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) :
    Decidable (equation s x e o acc mid i) := inferInstanceAs (Decidable
      (mid i = -(acc i.castSucc+portA s x e o i) ∧ acc i.succ = -(mid i+portB s x e o i)))

theorem count_pi {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (p : I → A → Prop) :
    count (fun f : I → A => ∀ i, p i (f i)) = ∏ i, count (p i) := by
  classical
  let e : (solutions (fun f : I → A => ∀ i, p i (f i)) : Type) ≃
      ∀ i : I, (solutions (p i) : Type) :=
    { toFun := fun f i => ⟨f.val i,(mem_solutions (p i) (f.val i)).mpr
          ((mem_solutions (fun f : I → A => ∀ i, p i (f i)) f.val).mp f.property i)⟩
      invFun := fun f => ⟨fun i => (f i).val,(mem_solutions (fun f : I → A => ∀ i, p i (f i)) _).mpr
        (fun i => (mem_solutions (p i) (f i).val).mp (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

theorem count_bool {A : Type} [Fintype A] (p r : A → Prop) :
    count (fun f : Bool → A => p (f false) ∧ r (f true)) = count p * count r := by
  let e : (Bool → A) ≃ A × A :=
    ⟨fun f => (f false, f true), fun z b => if b then z.2 else z.1,
      fun f => funext (fun b => by cases b <;> rfl), fun _ => rfl⟩
  exact (count_congr e (p := fun f => p (f false) ∧ r (f true))
    (q := fun z => p z.1 ∧ r z.2) (fun _ => Iff.rfl)).trans (count_prod p r)

theorem two_times_two (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 2 else 0) : Nat) * (if Q then 2 else 0) = if P ∧ Q then 4 else 0 := by
  by_cases a : P <;> by_cases b : Q <;> simp [a,b]

theorem block_count {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) :
    count (blockGood s x e o acc mid i) = if equation s x e o acc mid i then 4 else 0 := by
  classical
  calc
    _ = count (gadget (acc i.castSucc) (portA s x e o i) (mid i)) *
        count (gadget (mid i) (portB s x e o i) (acc i.succ)) := count_bool _ _
    _ = _ := by
      rw [gadget_count, gadget_count]
      exact two_times_two (mid i = -(acc i.castSucc+portA s x e o i))
        (acc i.succ = -(mid i+portB s x e o i))

theorem block_total {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) :
    count (fun y : Fin d → Bool → Fin 7 → C => ∀ i, blockGood s x e o acc mid i (y i)) =
      if ∀ i, equation s x e o acc mid i then 4^d else 0 := by
  classical
  calc
    _ = ∏ i, count (blockGood s x e o acc mid i) := count_pi _
    _ = _ := by
      simp only [block_count]
      by_cases h : ∀ i, equation s x e o acc mid i
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def legal {t d : Nat} (b : Bool) (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (y : Priv d) : Prop :=
  initial y.1 (y.2.1 0) y.2.2.2.1 ∧
  final b y.1 (y.2.1 (Fin.last d)) y.2.2.2.2.1 ∧
  ∀ i, blockGood s x e y.1 y.2.1 y.2.2.1 i (y.2.2.2.2.2 i)

def increment {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C)
    (i : Fin d) : C := s (e i).val * (x (e i).val-o)

theorem port_diff {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) :
    portA s x e o i - portB s x e o i = increment s x e o i := by
  have nonzero : s (e i).val ≠ 0 := (Finset.mem_filter.mp (e i).property).2
  have small : ∀ c : C, c ≠ 0 → c = 1 ∨ c = 2 := by decide +kernel
  have law : ∀ u v : C, u-v = 1*(u-v) ∧ v-u = 2*(u-v) := by decide +kernel
  rcases small _ nonzero with h | h
  · simp [portA, portB, increment, h]
  · simpa [portA, portB, increment, h, show (2:C) ≠ 1 by decide] using (law (x (e i).val) o).2

def canonicalAcc {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) :
    Fin (d+1) → C := fun j => o + partialSum (increment s x e o) j

def canonicalMid {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) :
    Fin d → C := fun i => -(canonicalAcc s x e o i.castSucc + portA s x e o i)

theorem solve_step (a u v : C) : -(-(a+u)+v) = a+(u-v) := by abel

theorem canonical_iff {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C)
    (acc : Fin (d+1) → C) (mid : Fin d → C) :
    acc 0 = o ∧ (∀ i, equation s x e o acc mid i) ↔
      acc = canonicalAcc s x e o ∧ mid = canonicalMid s x e o := by
  constructor
  · rintro ⟨h0,h⟩
    have eq : acc = canonicalAcc s x e o := by
      funext j
      induction j using Fin.induction with
      | zero => simpa [canonicalAcc, partial_zero] using h0
      | succ i ih =>
        have st := (h i).2
        rw [(h i).1, solve_step, port_diff, ih] at st
        simpa [canonicalAcc, partial_succ, add_assoc] using st
    refine ⟨eq, ?_⟩
    subst acc
    exact funext (fun i => (h i).1)
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp [canonicalAcc, partial_zero], fun i => ⟨rfl, ?_⟩⟩
    change canonicalAcc s x e o i.succ =
      -(-(canonicalAcc s x e o i.castSucc + _) + _)
    rw [solve_step, port_diff]
    simp [canonicalAcc, partial_succ, add_assoc]

theorem count_one {A : Type} [Fintype A] (a : A) (f : A → Nat) (zero : ∀ i, i ≠ a → f i = 0) :
    (∑ i, f i) = f a := by
  classical
  apply Finset.sum_eq_single
  · intro j _ hj
    exact zero j hj
  · simp

abbrev Rest (d : Nat) := (C × C) × (C × C) × (Fin d → Bool → Fin 7 → C)

def tailOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (y : Rest d) : Prop :=
  initial o (acc 0) y.1 ∧ final b o (acc (Fin.last d)) y.2.1 ∧
    ∀ i, blockGood s x e o acc mid i (y.2.2 i)

def accOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (acc : Fin (d+1) → C) (y : (Fin d → C) × Rest d) : Prop :=
  tailOK s x e b o acc y.1 y.2

def origOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (y : (Fin (d+1) → C) × (Fin d → C) × Rest d) : Prop :=
  accOK s x e b o y.1 y.2

theorem count_legal {t d : Nat} (s x : Fin t → C) (e : Fin d ≃ (charged s : Type))
    (hs : (∑ i : Fin t, (s i).val) % 3 = 0) (b : Bool) :
    count (legal b s x e) =
      if b then (if zeroWord s x then 0 else 6*4^d) else (if zeroWord s x then 12*4^d else 0) := by
  classical
  have local_count (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) :
      count (tailOK s x e b o acc mid) =
      (if acc 0=o then 2 else 0) *
        ((if b then (if acc (Fin.last d)=o then 0 else 1) else (if acc (Fin.last d)=o then 2 else 0)) *
          if ∀ i, equation s x e o acc mid i then 4^d else 0) := by
    calc
      _ = count (initial o (acc 0)) * count
          (fun y : (C × C) × (Fin d → Bool → Fin 7 → C) =>
            final b o (acc (Fin.last d)) y.1 ∧ ∀ i, blockGood s x e o acc mid i (y.2 i)) :=
        count_prod (initial o (acc 0)) _
      _ = count (initial o (acc 0)) * (count (final b o (acc (Fin.last d))) *
          count (fun y : Fin d → Bool → Fin 7 → C => ∀ i, blockGood s x e o acc mid i (y i))) :=
        congrArg (count (initial o (acc 0)) * ·)
          (count_prod (final b o (acc (Fin.last d))) (fun y : Fin d → Bool → Fin 7 → C =>
            ∀ i, blockGood s x e o acc mid i (y i)))
      _ = _ := by
        rw [initial_count, final_count]
        exact congrArg (fun k => (if acc 0=o then 2 else 0) * (_ * k)) (block_total s x e o acc mid)
  have eq (o : C) :
      count (origOK s x e b o) =
      if b then (if zeroWord s x then 0 else 2*4^d) else (if zeroWord s x then 4*4^d else 0) := by
    have mid_sum (acc : Fin (d+1) → C) :
        count (accOK s x e b o acc) = ∑ mid, count (tailOK s x e b o acc mid) :=
      count_split (tailOK s x e b o acc)
    have acc_sum : count (origOK s x e b o) = ∑ acc, count (accOK s x e b o acc) :=
      count_split (accOK s x e b o)
    rw [acc_sum]
    have vanish (acc : Fin (d+1) → C) (no : acc ≠ canonicalAcc s x e o) :
        count (accOK s x e b o acc) = 0 := by
      rw [mid_sum]
      apply Finset.sum_eq_zero
      intro mid _
      rw [local_count]
      by_cases a : acc 0 = o
      · have neq : ¬ ∀ i, equation s x e o acc mid i :=
          fun h => no ((canonical_iff s x e o acc mid).mp ⟨a,h⟩).1
        simp [neq]
      · simp [a]
    rw [count_one (canonicalAcc s x e o) _ vanish, mid_sum]
    rw [count_one (canonicalMid s x e o)]
    · rw [local_count]
      have hh := (canonical_iff s x e o (canonicalAcc s x e o) (canonicalMid s x e o)).mpr ⟨rfl,rfl⟩
      have last : canonicalAcc s x e o (Fin.last d) = o ↔ zeroWord s x := by
        unfold canonicalAcc zeroWord increment
        rw [partial_last, ← (signed_sum s x e o hs)]
        exact ⟨fun h => add_left_cancel (h.trans (add_zero o).symm), fun h => by rw [h,add_zero]⟩
      cases b <;> by_cases hz : zeroWord s x <;> simp [hh.1, hh.2, last, hz] <;> omega
    · intro mid no
      rw [local_count]
      have neq : ¬ ∀ i, equation s x e o (canonicalAcc s x e o) mid i := by
        intro h
        have h0 := ((canonical_iff s x e o (canonicalAcc s x e o) (canonicalMid s x e o)).mpr ⟨rfl,rfl⟩).1
        exact no ((canonical_iff s x e o _ _).mp ⟨h0,h⟩).2
      simp [neq]
  calc
    _ = ∑ o : C, count (origOK s x e b o) := count_split (origOK s x e b)
    _ = _ := by
      simp only [eq]
      cases b <;> by_cases h : zeroWord s x <;> simp [h] <;> omega

abbrev Tag (d : Nat) :=
  Unit ⊕ Fin (d+1) ⊕ Fin d ⊕ Bool ⊕ Bool ⊕ (Fin d × Bool × Fin 7)

def oTag {d : Nat} : Tag d := .inl ()
def aTag {d : Nat} (j : Fin (d+1)) : Tag d := .inr (.inl j)
def mTag {d : Nat} (j : Fin d) : Tag d := .inr (.inr (.inl j))
def initTag {d : Nat} (b : Bool) : Tag d := .inr (.inr (.inr (.inl b)))
def endTag {d : Nat} (b : Bool) : Tag d := .inr (.inr (.inr (.inr (.inl b))))
def gTag {d : Nat} (i : Fin d) (b : Bool) (j : Fin 7) : Tag d := .inr (.inr (.inr (.inr (.inr (i,b,j)))))

def assignTag {d : Nat} (y : Priv d) : Tag d → C
  | .inl _ => y.1
  | .inr (.inl j) => y.2.1 j
  | .inr (.inr (.inl j)) => y.2.2.1 j
  | .inr (.inr (.inr (.inl b))) => if b then y.2.2.2.1.2 else y.2.2.2.1.1
  | .inr (.inr (.inr (.inr (.inl b)))) => if b then y.2.2.2.2.1.2 else y.2.2.2.2.1.1
  | .inr (.inr (.inr (.inr (.inr (i,b,j))))) => y.2.2.2.2.2 i b j

def fromTag {d : Nat} (f : Tag d → C) : Priv d :=
  (f oTag, fun i => f (aTag i), fun i => f (mTag i),
    (f (initTag false),f (initTag true)), (f (endTag false),f (endTag true)), fun i b j => f (gTag i b j))

def tagColor {d : Nat} : Priv d ≃ (Tag d → C) where
  toFun := assignTag
  invFun := fromTag
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    funext j
    rcases j with u | (i | (i | (b | (b | ⟨i,b,j⟩))))
    · cases u; rfl
    · rfl
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl
    · rfl

abbrev Site (t d : Nat) := Fin t ⊕ Tag d

def oSite {t d : Nat} : Site t d := .inr oTag
def aSite {t d : Nat} (j : Fin (d+1)) : Site t d := .inr (aTag j)
def iniSite {t d : Nat} (b : Bool) : Site t d := .inr (initTag b)
def endSite {t d : Nat} (b : Bool) : Site t d := .inr (endTag b)

def plate {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) (j k : C) : Site t d :=
  if j = 0 then
    if k = 0 then (if b then .inr (mTag i) else aSite i.castSucc)
    else if k = 1 then
      (if (decide (s (e i).val = 1) : Bool) ≠ b then .inl (e i).val else oSite)
    else (if b then aSite i.succ else .inr (mTag i))
  else .inr (gTag i b ⟨3*(j.val-1)+k.val, by have := j.isLt; have := k.isLt; omega⟩)

def edge {A : Type} (u v x y : A) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem different_of_edge {A : Type} {a b u v : A} (h : edge a b u v) (ne : a ≠ b) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact ne | exact ne.symm

theorem reverse_edge {A : Type} {a b u v : A} (h : edge a b u v) : edge a b v u := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

def plateExtra {t d : Nat} (i : Fin d) (b : Bool) (j : Fin 7) : Site t d :=
  .inr (gTag i b j)

def apart {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (u v : Site t d) : Prop :=
  edge (iniSite false) (iniSite true) u v ∨
  (∃ i : Bool, edge (iniSite i) oSite u v ∨ edge (iniSite i) (aSite 0) u v) ∨
  (∃ i : Bool, edge (endSite i) oSite u v ∨ edge (endSite i) (aSite (Fin.last d)) u v) ∨
  (∃ (i : Fin d) (b : Bool) (a j k l : C), a ≠ k ∧ j ≠ l ∧
    edge (plate s e i b a j) (plate s e i b k l) u v) ∨
  (∃ (i : Fin d) (b : Bool), edge (plateExtra i b 6) (plateExtra i b 0) u v ∨
    edge (plateExtra i b 6) (plateExtra i b 3) u v)

def switchEdge {t d : Nat} (b : Bool) : Site t d → Site t d → Prop :=
  if b then edge oSite (aSite (Fin.last d)) else edge (endSite false) (endSite true)

def graph {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool) : SimpleGraph (Site t d) where
  Adj u v := u ≠ v ∧ (apart s e u v ∨ switchEdge b u v)
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with hp | hs
    · left
      unfold apart at *
      rcases hp with hp | hp | hp | hp | hp
      · exact Or.inl (reverse_edge hp)
      · obtain ⟨i,hi|hi⟩ := hp
        · exact Or.inr (Or.inl ⟨i, Or.inl (reverse_edge hi)⟩)
        · exact Or.inr (Or.inl ⟨i, Or.inr (reverse_edge hi)⟩)
      · obtain ⟨i,hi|hi⟩ := hp
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl (reverse_edge hi)⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr (reverse_edge hi)⟩))
      · obtain ⟨i,k,a,j,c,l,ac,jl,edge⟩ := hp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,k,a,j,c,l,ac,jl,reverse_edge edge⟩)))
      · obtain ⟨i,b,hi|hi⟩ := hp
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,Or.inl (reverse_edge hi)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,Or.inr (reverse_edge hi)⟩)))
    · right
      cases b <;> exact reverse_edge hs
  loopless := by constructor; intro u h; exact h.1 rfl

def role {t d : Nat} : Site t d → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 6

theorem plate_role {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) (x y : C) : role (plate s e i b x y) = 6 ↔ x ≠ 0 := by
  by_cases h : x=0
  · cases b <;> by_cases he : s (e i).val = 1 <;> by_cases y0 : y=0 <;> by_cases y1 : y=1 <;>
      simp [plate, h, he, y0, y1, role, aSite, oSite, aTag, mTag, oTag]
  · simp [plate, h, role, gTag]

theorem grid_ne {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) {x y z w : C} (xz : x ≠ z) :
    plate s e i b x y ≠ plate s e i b z w := by
  intro he
  have hr : x ≠ 0 ↔ z ≠ 0 :=
    ((plate_role s e i b x y).symm.trans (congrArg (fun v : Site t d => role v = 6) he ▸ Iff.rfl)).trans
      (plate_role s e i b z w)
  have xn : x ≠ 0 := by
    intro a
    have b : z=0 := by by_contra c; exact (hr.mpr c) a
    exact xz (a.trans b.symm)
  have zn := hr.mp xn
  simp [plate, xn, zn, gTag] at he
  have hv : 3*(x.val-1)+y.val = 3*(z.val-1)+w.val := he
  have xx := x.isLt
  have yy := y.isLt
  have zz := z.isLt
  have ww := w.isLt
  have xpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => xn (Fin.ext h))
  have zpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => zn (Fin.ext h))
  exact xz (Fin.ext (by omega))

theorem edge_place {A : Type} {a b u v : A} (h : edge a b u v) (f : A → Nat) :
    (f u = f a ∧ f v = f b) ∨ (f u = f b ∧ f v = f a) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem apart_role {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    {u v : Site t d} (h : apart s e u v) :
    role u = 6 ∨ role v = 6 ∨ role u = 4 ∨ role v = 4 ∨
      (role u = 5 ∧ (role v = 1 ∨ role v = 2)) ∨
      (role v = 5 ∧ (role u = 1 ∨ role u = 2)) := by
  rcases h with a | a | a | a | a
  · have w := edge_place a role
    change (role u=4 ∧ role v=4) ∨ (role u=4 ∧ role v=4) at w
    tauto
  · obtain ⟨i,a|a⟩ := a <;> have w := edge_place a role
    · change (role u=4 ∧ role v=1) ∨ (role u=1 ∧ role v=4) at w
      tauto
    · change (role u=4 ∧ role v=2) ∨ (role u=2 ∧ role v=4) at w
      tauto
  · obtain ⟨i,a|a⟩ := a <;> have w := edge_place a role
    · change (role u=5 ∧ role v=1) ∨ (role u=1 ∧ role v=5) at w
      tauto
    · change (role u=5 ∧ role v=2) ∨ (role u=2 ∧ role v=5) at w
      tauto
  · obtain ⟨i,b,j,x,k,y,jk,_,a⟩ := a
    have not0 : j ≠ 0 ∨ k ≠ 0 := by
      by_cases h : j=0
      · exact Or.inr (fun q => jk (h.trans q.symm))
      · exact Or.inl h
    have q := edge_place a role
    rcases not0 with h|h
    · have r := (plate_role s e i b j x).mpr h
      rw [r] at q
      tauto
    · have r := (plate_role s e i b k y).mpr h
      rw [r] at q
      tauto
  · obtain ⟨i,b,a|a⟩ := a <;> have w := edge_place a role <;>
      change (role u=6 ∧ role v=6) ∨ (role u=6 ∧ role v=6) at w <;> tauto

theorem switches {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (b : Bool) {u v : Site t d} (h : switchEdge b u v) :
    u ≠ v ∧ ¬ apart s e u v ∧ ¬ switchEdge (!b) u v := by
  cases b
  · change edge (endSite false) (endSite true) u v at h
    have ne : (endSite false : Site t d) ≠ endSite true := by simp [endSite,endTag]
    refine ⟨different_of_edge h ne, ?_, ?_⟩
    · intro a
      have r := edge_place h role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at r
      have q := apart_role s e a
      rcases r with r|r <;> simp [r.1,r.2] at q
    · intro a
      have r := edge_place h role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at r
      have q := edge_place (show edge oSite (aSite (Fin.last d)) u v from a) role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at q
      rcases r with r|r <;> simp [r.1,r.2] at q
  · change edge oSite (aSite (Fin.last d)) u v at h
    have ne : (oSite : Site t d) ≠ aSite (Fin.last d) := by simp [oSite,aSite,oTag,aTag]
    refine ⟨different_of_edge h ne, ?_, ?_⟩
    · intro a
      have r := edge_place h role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at r
      have q := apart_role s e a
      rcases r with r|r <;> simp [r.1,r.2] at q
    · intro a
      have r := edge_place h role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at r
      have q := edge_place (show edge (endSite false) (endSite true) u v from a) role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at q
      rcases r with r|r <;> simp [r.1,r.2] at q

theorem graph_swap {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (b : Bool) (u v : Site t d) :
    ((graph s e b).Adj u v ∧ ¬ (graph s e (!b)).Adj u v) ↔ switchEdge b u v := by
  constructor
  · rintro ⟨⟨ne, hp|hs⟩,no⟩
    · exact (no ⟨ne,Or.inl hp⟩).elim
    · exact hs
  · intro h
    obtain ⟨ne,nc,nw⟩ := switches s e b h
    exact ⟨⟨ne,Or.inr h⟩, fun h => h.2.elim nc nw⟩

def colors {t d : Nat} (x : Fin t → C) (y : Priv d) : Site t d → C :=
  Sum.elim x (assignTag y)

theorem plate_color {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (y : Priv d) (i : Fin d) (b : Bool) (a j : C) :
    colors x y (plate s e i b a j) =
      (if b then gridColor (y.2.2.1 i) (portB s x e y.1 i) (y.2.1 i.succ)
        (y.2.2.2.2.2 i true) a j
      else gridColor (y.2.1 i.castSucc) (portA s x e y.1 i) (y.2.2.1 i)
        (y.2.2.2.2.2 i false) a j) := by
  by_cases h : a=0
  · cases b <;> by_cases he : s (e i).val = 1 <;> by_cases j0 : j=0 <;> by_cases j1 : j=1 <;>
      simp [plate, gridColor, h, he, j0, j1, portA, portB] <;> rfl
  · cases b <;> simp [plate, gridColor, h] <;> rfl

def Proper {A : Type} (G : SimpleGraph A) (f : A → C) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

theorem color_edge {A : Type} {a b u v : A} {f : A → C}
    (h : edge a b u v) (c : f a ≠ f b) : f u ≠ f v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact c
  · exact c.symm

theorem legal_graph {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool) (y : Priv d) :
    Proper (graph s e b) (colors x y) ↔ legal b s x e y := by
  constructor
  · intro h
    have use {u v : Site t d} (ne : u ≠ v) (a : apart s e u v) : colors x y u ≠ colors x y v :=
      h u v ⟨ne,Or.inl a⟩
    have init0 (i : Bool) : colors x y (iniSite i) ≠ y.1 := by
      apply use (u := iniSite i) (v := oSite) (fun e => by have h := congrArg role e; change 4=1 at h; omega)
      exact Or.inr (Or.inl ⟨i,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩)
    have init1 (i : Bool) : colors x y (iniSite i) ≠ y.2.1 0 := by
      apply use (u := iniSite i) (v := aSite 0) (fun e => by have h := congrArg role e; change 4=2 at h; omega)
      exact Or.inr (Or.inl ⟨i,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)
    have end0 (i : Bool) : colors x y (endSite i) ≠ y.1 := by
      apply use (u := endSite i) (v := oSite) (fun e => by have h := congrArg role e; change 5=1 at h; omega)
      exact Or.inr (Or.inr (Or.inl ⟨i,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩))
    have end1 (i : Bool) : colors x y (endSite i) ≠ y.2.1 (Fin.last d) := by
      apply use (u := endSite i) (v := aSite (Fin.last d))
        (fun e => by have h := congrArg role e; change 5=2 at h; omega)
      exact Or.inr (Or.inr (Or.inl ⟨i,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
    have ini : colors x y (iniSite false) ≠ colors x y (iniSite true) :=
      use (by simp [iniSite,initTag]) (Or.inl (Or.inl ⟨rfl,rfl⟩))
    have last : if b then y.1 ≠ y.2.1 (Fin.last d) else y.2.2.2.2.1.1 ≠ y.2.2.2.2.1.2 := by
      cases b
      · have a : switchEdge false (endSite false : Site t d) (endSite true) := Or.inl ⟨rfl,rfl⟩
        exact h _ _ ⟨(switches s e false a).1,Or.inr a⟩
      · have a : switchEdge true (oSite : Site t d) (aSite (Fin.last d)) := Or.inl ⟨rfl,rfl⟩
        exact h _ _ ⟨(switches s e true a).1,Or.inr a⟩
    refine ⟨⟨init0 false,init1 false,init0 true,init1 true,ini⟩,
      ⟨end0 false,end1 false,end0 true,end1 true,last⟩,fun i => ?_⟩
    have interior (b : Bool) (a : Fin 7) (ae : a ≠ 6) (a03 : a = 0 ∨ a=3) :
        y.2.2.2.2.2 i b 6 ≠ y.2.2.2.2.2 i b a := by
      have ne : (plateExtra i b 6 : Site t d) ≠ plateExtra i b a := by
        intro he
        simp [plateExtra,gTag] at he
        exact ae he.symm
      apply use ne
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,?_⟩)))
      rcases a03 with rfl|rfl
      · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    have adjacent (b : Bool) (a j k l : C) (ne : a ≠ k) (jl : j ≠ l) :
        colors x y (plate s e i b a j) ≠ colors x y (plate s e i b k l) :=
      use (grid_ne s e i b ne)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,b,a,j,k,l,ne,jl,Or.inl ⟨rfl,rfl⟩⟩))))
    refine ⟨⟨?_,interior false 0 (by decide) (Or.inl rfl),interior false 3 (by decide) (Or.inr rfl)⟩,
      ⟨?_,interior true 0 (by decide) (Or.inl rfl),interior true 3 (by decide) (Or.inr rfl)⟩⟩
    · intro a j k l ac jl
      simpa only [plate_color, Bool.false_eq_true, ite_false] using adjacent false a j k l ac jl
    · intro a j k l ac jl
      simpa only [plate_color, ite_true] using adjacent true a j k l ac jl
  · rintro ⟨ini,last,blocks⟩ u v ⟨_,adj⟩
    rcases adj with a|a
    · rcases a with a|a|a|a|a
      · exact color_edge a ini.2.2.2.2
      · obtain ⟨i,h|h⟩ := a <;> cases i
        · exact color_edge h ini.1
        · exact color_edge h ini.2.2.1
        · exact color_edge h ini.2.1
        · exact color_edge h ini.2.2.2.1
      · obtain ⟨i,h|h⟩ := a <;> cases i
        · exact color_edge h last.1
        · exact color_edge h last.2.2.1
        · exact color_edge h last.2.1
        · exact color_edge h last.2.2.2.1
      · obtain ⟨i,b,a,j,k,l,h1,h2,h⟩ := a
        apply color_edge h
        cases b
        · simpa only [plate_color, Bool.false_eq_true, ite_false] using (blocks i).1.1 a j k l h1 h2
        · simpa only [plate_color, ite_true] using (blocks i).2.1 a j k l h1 h2
      · obtain ⟨i,b,h|h⟩ := a <;> cases b
        · exact color_edge h (blocks i).1.2.1
        · exact color_edge h (blocks i).2.2.1
        · exact color_edge h (blocks i).1.2.2
        · exact color_edge h (blocks i).2.2.2
    · cases b <;> exact color_edge a last.2.2.2.2

theorem card_tags (d : Nat) : Fintype.card (Tag d) = 16*d+6 := by
  simp only [Tag, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  omega

def code {d : Nat} (i : Fin 4) : Tag d :=
  if i=0 then endTag false else if i=1 then endTag true else if i=2 then oTag else aTag (Fin.last d)

theorem code_inj (d : Nat) : Function.Injective (code (d:=d)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [code,endTag,oTag,aTag]

theorem signs {t : Nat} (s : Fin t → C) :
    (∑ i, (s i).val) =
      (Finset.univ.filter (fun v => s v = 1)).card + 2*(Finset.univ.filter (fun v => s v = 2)).card := by
  have law : ∀ c : C, c.val = (if c=1 then 1 else 0)+2*(if c=2 then 1 else 0) := by decide +kernel
  simp only [law, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rfl

theorem realized {t : Nat} (s : Fin t → C) (hs : (∑ i, (s i).val) % 3 = 0)
    (d : Nat) (hd : (charged s).card = d) :
    ∃ G H : SimpleGraph (Fin t ⊕ Fin (16*d+6)),
      (∃ p : Fin 4 ↪ Fin (16*d+6), ∀ v w,
        ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge (Sum.inr (p 0)) (Sum.inr (p 1)) v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge (Sum.inr (p 2)) (Sum.inr (p 3)) v w)) ∧
      ∀ x : Fin t → C,
        count (fun y : Fin (16*d+6) → C => Proper G (Sum.elim x y)) =
          (if zeroWord s x then 12*4^d else 0) ∧
        count (fun y : Fin (16*d+6) → C => Proper H (Sum.elim x y)) =
          (if zeroWord s x then 0 else 6*4^d) := by
  classical
  let e : Fin d ≃ (charged s : Type) := Fintype.equivOfCardEq (by simp [hd])
  let tag : Tag d ≃ Fin (16*d+6) := Fintype.equivOfCardEq ((card_tags d).trans (Fintype.card_fin _).symm)
  let trans : Site t d ≃ Fin t ⊕ Fin (16*d+6) := Equiv.sumCongr (Equiv.refl _) tag
  let G (b : Bool) := SimpleGraph.comap trans.symm (graph s e b)
  let p : Fin 4 ↪ Fin (16*d+6) := ⟨fun i => tag (code i), tag.injective.comp (code_inj d)⟩
  have transport (a b : Site t d) (v w : Fin t ⊕ Fin (16*d+6)) :
      edge a b (trans.symm v) (trans.symm w) ↔ edge (trans a) (trans b) v w := by
    simp only [edge, Equiv.symm_apply_eq]
  have sw (b : Bool) (v w : Fin t ⊕ Fin (16*d+6)) :
      (G b).Adj v w ∧ ¬ (G (!b)).Adj v w ↔ switchEdge b (trans.symm v) (trans.symm w) :=
    graph_swap s e b _ _
  refine ⟨G false, G true, ⟨p,fun v w => ?_⟩, fun x => ?_⟩
  · constructor
    · exact (sw false v w).trans (transport (endSite false) (endSite true) v w)
    · exact (sw true v w).trans (transport oSite (aSite (Fin.last d)) v w)
  · have hh (b : Bool) : ∀ y : Priv d,
        legal b s x e y ↔ Proper (G b) (Sum.elim x ((Equiv.arrowCongr tag (Equiv.refl C)) (tagColor y))) := by
      intro y
      rw [← legal_graph]
      have eval (i : Site t d) :
          Sum.elim x ((Equiv.arrowCongr tag (Equiv.refl C)) (tagColor y)) (trans i) = colors x y i := by
        cases i <;> simp [trans, colors, Equiv.arrowCongr]; rfl
      constructor
      · intro h v w adj
        obtain ⟨u,rfl⟩ := trans.surjective v
        obtain ⟨v,rfl⟩ := trans.surjective w
        rw [eval,eval]
        apply h _ _
        simpa [G] using adj
      · intro h u v adj
        rw [← eval, ← eval]
        apply h _ _
        simpa [G] using adj
    let bb : Priv d ≃ (Fin (16*d+6) → C) := tagColor.trans (Equiv.arrowCongr tag (Equiv.refl C))
    have eq (b : Bool) : count (fun y : Fin (16*d+6) → C => Proper (G b) (Sum.elim x y)) =
        count (legal b s x e) := (count_congr bb (hh b)).symm
    exact ⟨(eq false).trans (count_legal s x e hs false), (eq true).trans (count_legal s x e hs true)⟩

theorem t673 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (t : ℕ) (s : Fin t → Fin 3),
  let V := Fin t
  let Word := V → Fin 3
  let a := (Finset.univ.filter (fun v => s v = 1)).card
  let b := (Finset.univ.filter (fun v => s v = 2)).card
  let zero := fun x : Word =>
    (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  (a + 2*b) % 3 = 0 →
    let d := a+b
    let h := 16*d+6
    ∃ G H : SimpleGraph (V ⊕ Fin h), swap h G H ∧ ∀ x,
      cnt h G x = (if zero x then 12*4^d else 0) ∧
      cnt h H x = (if zero x then 0 else 6*4^d) := by
  intro t s V Word a b zero cnt swap hs d h
  have ha : a = (Finset.univ.filter (fun v => s v = 1)).card := by
    apply congrArg Finset.card
    ext i
    exact (@Finset.mem_filter (Fin t) (fun v => s v=1) (fun _ => Classical.propDecidable _) _ i).trans
      (@Finset.mem_filter (Fin t) (fun v => s v=1) (fun _ => inferInstance) _ i).symm
  have hb : b = (Finset.univ.filter (fun v => s v = 2)).card := by
    apply congrArg Finset.card
    ext i
    exact (@Finset.mem_filter (Fin t) (fun v => s v=2) (fun _ => Classical.propDecidable _) _ i).trans
      (@Finset.mem_filter (Fin t) (fun v => s v=2) (fun _ => inferInstance) _ i).symm
  have eq : (charged s).card = d := by rw [charged_card, ← ha, ← hb]
  have sum : (∑ i, (s i).val) % 3 = 0 := by rwa [signs, ← ha, ← hb]
  obtain ⟨G,H,ex,vals⟩ := realized s sum d eq
  refine ⟨G,H,ex,fun x => ?_⟩
  have eqCnt (J : SimpleGraph (V ⊕ Fin h)) :
      cnt h J x = count (fun y : Fin h → C => Proper J (Sum.elim x y)) := by
    symm
    dsimp only [cnt]
    unfold count
    apply congrArg Finset.card
    ext y
    let p (z : Fin h → C) := Proper J (Sum.elim x z)
    refine (mem_solutions p y).trans ?_
    constructor
    · intro hy
      refine (@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) _ y).mpr ⟨?_,hy⟩
      exact @Finset.mem_univ _ (@Pi.instFintype (Fin h) (fun _ => Fin 3)
        (fun a b => Classical.propDecidable (a=b)) (Fin.fintype h) (fun _ => Fin.fintype 3)) y
    · intro hy
      exact ((@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) _ y).mp hy).2
  have prop : zeroWord s x ↔ zero x := Iff.rfl
  rcases Classical.em (zero x) with hx|hx
  · have hh := prop.mpr hx
    refine ⟨(eqCnt G).trans ?_,(eqCnt H).trans ?_⟩
    · rw [ite_eq_left hx]
      exact (vals x).1.trans (ite_eq_left hh)
    · rw [ite_eq_left hx]
      exact (vals x).2.trans (ite_eq_left hh)
  · have hh := fun h => hx (prop.mp h)
    refine ⟨(eqCnt G).trans ?_,(eqCnt H).trans ?_⟩
    · rw [ite_eq_right hx]
      exact (vals x).1.trans (ite_eq_right hh)
    · rw [ite_eq_right hx]
      exact (vals x).2.trans (ite_eq_right hh)

end P673

end PEqualNP.Outside.L_pcx_674

theorem PEqualNP.Outside.L_pcx_674 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (t : ℕ) (s : Fin t → Fin 3),
  let V := Fin t
  let Word := V → Fin 3
  let a := (Finset.univ.filter (fun v => s v = 1)).card
  let b := (Finset.univ.filter (fun v => s v = 2)).card
  let zero := fun x : Word =>
    (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  let target := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) =>
    (Finset.univ.filter zero).sum (cnt h G)
  (a + 2*b) % 3 = 0 → ∀ r : ℕ,
    let probes : Set (Word → Prop) := {p | ∃ A : Finset (V × Finset V),
      (∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        Disjoint (insert u.1 u.2) (insert v.1 v.2)) ∧
      (A.filter (fun u => u.2.card = 2)).card ≤ r ∧
      p = fun x => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v}
    let same := fun (g h : ℕ) (G : SimpleGraph (V ⊕ Fin g))
      (H : SimpleGraph (V ⊕ Fin h)) =>
      ∀ p ∈ probes, (Finset.univ.filter p).sum (cnt g G) =
        (Finset.univ.filter p).sum (cnt h H)
    let enough := a ≤ b+3*r ∧ b ≤ a+3*r
    let m := 16*(a+b)+6
    ((∀ g h G H, same g h G H → target g G = target h H) ↔ enough) ∧
    ((∀ G H, swap m G H → same m m G H →
      (0 < target m G ↔ 0 < target m H)) ↔ enough)) := by
  intro t s V Word a b zero cnt swap target hmod r probes same enough m
  have hS : ∀ x : Word, x ∈ (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))) := fun x => @Finset.mem_univ Word (@Pi.instFintype (Fin t)
    (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t)
    (fun _ => Fin.fintype 3)) x
  have hadm : PEqualNP.Outside.L_pcx_674.P671.admissibleK r s ↔ enough :=
    PEqualNP.Outside.L_pcx_674.P671.adm_iff s a b (PEqualNP.Outside.L_pcx_674.P671.aCount_eq s _) (PEqualNP.Outside.L_pcx_674.P671.bCount_eq s _) hmod
  have hprobe : ∀ A, PEqualNP.Outside.L_pcx_674.P671.probeValid r (Finset.univ : Finset (Fin t)) A →
      (fun x : Word => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) ∈ probes := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := PEqualNP.Outside.L_pcx_674.P671.valid_to A _ _ hA
    exact ⟨A, h1, h2, h3, rfl⟩
  have hprobe' : ∀ p ∈ probes, ∃ A, PEqualNP.Outside.L_pcx_674.P671.probeValid r (Finset.univ : Finset (Fin t)) A ∧
      p = (fun x : Word => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) := by
    rintro p ⟨A, h1, h2, h3, rfl⟩
    exact ⟨A, PEqualNP.Outside.L_pcx_674.P671.valid_of A _ _ h1 h2 h3, rfl⟩
  have htarget : ∀ (g : ℕ) (G : SimpleGraph (V ⊕ Fin g)),
      ((target g G : ℕ) : ℚ)
        = (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))).sum (fun x => (PEqualNP.Outside.L_pcx_674.P671.mode s x + 1) / 3 * (cnt g G x : ℚ)) :=
    fun g G => PEqualNP.Outside.L_pcx_674.P671.filt_sum (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))) zero _ (cnt g G) _ (fun x => PEqualNP.Outside.L_pcx_674.P671.zero_ind s x)
  have hpsum : ∀ (g : ℕ) (G : SimpleGraph (V ⊕ Fin g)) (A : Finset (V × Finset V))
      (d : DecidablePred (fun x : Word => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v)),
      (((@Finset.filter Word (fun x : Word => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) d (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3)))).sum
          (cnt g G) : ℕ) : ℚ)
        = (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))).sum (fun x => PEqualNP.Outside.L_pcx_674.P671.probe A x * (cnt g G x : ℚ)) :=
    fun g G A d => PEqualNP.Outside.L_pcx_674.P671.filt_sum (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))) _ d (cnt g G) _ (fun x => PEqualNP.Outside.L_pcx_674.P671.probe_ind A x)
  have main_fwd : enough → ∀ (g h : ℕ) (G : SimpleGraph (V ⊕ Fin g)) (H : SimpleGraph (V ⊕ Fin h)),
      same g h G H → target g G = target h H := by
    intro he g h G H hs
    have h3 := (PEqualNP.Outside.L_pcx_674.P671.glue (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))) hS s).1 (hadm.mpr he) (cnt g G) (cnt h H) (by
      intro A hA
      have h1 := hs _ (hprobe A hA)
      have h2 := congrArg (Nat.cast : ℕ → ℚ) h1
      rw [hpsum g G A _, hpsum h H A _] at h2
      exact h2)
    rw [← htarget g G, ← htarget h H] at h3
    exact_mod_cast h3
  have main_bwd : ¬ enough → ∃ G H : SimpleGraph (V ⊕ Fin m), swap m G H ∧ same m m G H ∧
      0 < target m G ∧ target m H = 0 := by
    intro hne
    obtain ⟨G, H, hsw, hval⟩ := PEqualNP.Outside.L_pcx_674.P673.t673 t s hmod
    refine ⟨G, H, hsw, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨A, hA, rfl⟩ := hprobe' p hp
      have h4 := (PEqualNP.Outside.L_pcx_674.P671.glue (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3))) hS s).2 (fun h => hne (hadm.mp h)) (6 * 4 ^ (a + b))
        (cnt m G) (cnt m H) (by
          intro x
          by_cases hz : zero x
          · have e1 : cnt m G x = 12 * 4 ^ (a + b) := ((hval x).1).trans (if_pos hz)
            have e2 : cnt m H x = 0 := ((hval x).2).trans (if_pos hz)
            rw [e1, e2, (PEqualNP.Outside.L_pcx_674.P671.mode_cases s x).1 hz]
            push_cast; ring
          · have e1 : cnt m G x = 0 := ((hval x).1).trans (if_neg hz)
            have e2 : cnt m H x = 6 * 4 ^ (a + b) := ((hval x).2).trans (if_neg hz)
            rw [e1, e2, (PEqualNP.Outside.L_pcx_674.P671.mode_cases s x).2 hz]
            push_cast; ring) A hA
      have h5 : ∀ d : DecidablePred (fun x : Word => ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v),
          (@Finset.filter Word _ d (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3)))).sum (cnt m G) = (@Finset.filter Word _ d (@Finset.univ Word (@Pi.instFintype (Fin t) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a = b)) (Fin.fintype t) (fun _ => Fin.fintype 3)))).sum (cnt m H) := by
        intro d
        have h6 := h4
        rw [← hpsum m G A d, ← hpsum m H A d] at h6
        exact_mod_cast h6
      exact h5 _
    · have hz0 : zero (fun _ => 0) := by
        show (Finset.univ.sum (fun v => (s v).val * ((0 : Fin 3)).val)) % 3 = 0
        simp
      have hle : cnt m G (fun _ => 0) ≤ target m G :=
        Finset.single_le_sum (f := cnt m G) (fun x _ => Nat.zero_le _)
          ((PEqualNP.Outside.L_pcx_674.P671.mem_filt _ _ _ _).mpr ⟨hS _, hz0⟩)
      have hv : cnt m G (fun _ => 0) = 12 * 4 ^ (a + b) :=
        ((hval (fun _ => 0)).1).trans (if_pos hz0)
      have hpos : 0 < 12 * 4 ^ (a + b) := by positivity
      rw [hv] at hle
      exact lt_of_lt_of_le hpos hle
    · apply Finset.sum_eq_zero
      intro x hx
      have hz : zero x := ((PEqualNP.Outside.L_pcx_674.P671.mem_filt _ _ _ _).mp hx).2
      exact ((hval x).2).trans (if_pos hz)
  refine ⟨⟨fun hall => ?_, main_fwd⟩, ⟨fun hall => ?_, fun he G H _ hs => by
    rw [main_fwd he m m G H hs]⟩⟩
  · by_contra hne
    obtain ⟨G, H, _, hs, hpos, hz⟩ := main_bwd hne
    have := hall m m G H hs
    omega
  · by_contra hne
    obtain ⟨G, H, hsw, hs, hpos, hz⟩ := main_bwd hne
    have h5 := (hall G H hsw hs).mp hpos
    rw [hz] at h5
    exact lt_irrefl 0 h5
