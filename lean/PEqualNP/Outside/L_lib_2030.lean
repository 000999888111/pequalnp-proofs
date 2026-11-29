import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2030_aux

open Classical

variable {k n : ℕ}

def tr (s : Fin n → Fin (k + 1)) (π : Equiv.Perm (Fin k)) : Fin n → Finset (Fin k) :=
  fun i => Finset.univ.filter (fun x => (π x).val < (s i).val)

def Stab (s : Fin n → Fin (k + 1)) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter (fun ρ => ∀ (h : Fin n) (p : Fin k), (ρ p).val < (s h).val ↔ p.val < (s h).val)

def Covers (σ : Equiv.Perm (Fin k)) (s : Fin n → Fin (k + 1)) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → σ j < σ i → ∃ h, (s h).val = j.val

noncomputable def cov (s : Fin n → Fin (k + 1)) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter (fun σ => Covers σ s)

def sOf (t : Fin n → Finset (Fin k)) : Fin n → Fin (k + 1) :=
  fun h => ⟨min (t h).card k, by omega⟩

theorem pinv_app (τ : Equiv.Perm (Fin k)) (x : Fin k) : τ⁻¹ (τ x) = x := τ.symm_apply_apply x

theorem papp_inv (τ : Equiv.Perm (Fin k)) (x : Fin k) : τ (τ⁻¹ x) = x := τ.apply_symm_apply x

theorem card_pref (π : Equiv.Perm (Fin k)) (l : Fin (k + 1)) :
    (Finset.univ.filter (fun x : Fin k => (π x).val < l.val)).card = l.val := by
  have h1 : (Finset.univ.filter (fun x : Fin k => (π x).val < l.val)).card =
      (Finset.univ.filter (fun p : Fin k => p.val < l.val)).card := by
    apply Finset.card_bij (fun x _ => π x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro a _ b _ h
      exact π.injective h
    · intro p hp
      refine ⟨π.symm p, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa using hp
  rw [h1]
  have h2 : (Finset.univ.filter (fun p : Fin k => p.val < l.val)).card = min k l.val := by
    simpa using (Fin.card_filter_val_lt (n := k) (m := l.val))
  rw [h2]
  have := l.isLt
  omega

theorem sOf_tr (s : Fin n → Fin (k + 1)) (π : Equiv.Perm (Fin k)) : sOf (tr s π) = s := by
  funext h
  apply Fin.ext
  show min (Finset.univ.filter (fun x : Fin k => (π x).val < (s h).val)).card k = (s h).val
  rw [card_pref π (s h)]
  have := (s h).isLt
  omega

theorem tr_mul (s : Fin n → Fin (k + 1)) (ρ π : Equiv.Perm (Fin k)) :
    tr s (ρ * π) = tr s π ↔ ρ ∈ Stab s := by
  simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro H h p
    have h1 := congrFun H h
    rw [Finset.ext_iff] at h1
    have hx := h1 (π.symm p)
    unfold tr at hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hx
    exact hx
  · intro H
    funext h
    ext x
    unfold tr
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
    exact H h (π x)

theorem card_fiber (s : Fin n → Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    (Finset.univ.filter (fun π' => tr s π' = tr s π)).card = (Stab s).card := by
  symm
  apply Finset.card_bij (fun ρ _ => ρ * π)
  · intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tr_mul s ρ π).2 hρ
  · intro a _ b _ h
    exact mul_right_cancel h
  · intro π' hπ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    refine ⟨π' * π⁻¹, ?_, by simp⟩
    rw [← tr_mul s (π' * π⁻¹) π]
    simpa using hπ'

theorem cover_step (s : Fin n → Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (hσ : Covers σ s)
    (r q : Fin k) (hrq : q.val = r.val + 1) (hno : ∀ h, (s h).val ≠ q.val) : σ r < σ q := by
  rcases lt_trichotomy (σ r) (σ q) with h | h | h
  · exact h
  · exfalso
    have e : r = q := σ.injective h
    rw [e] at hrq
    omega
  · obtain ⟨h', e⟩ := hσ r q hrq.symm h
    exact absurd e (hno h')

theorem cover_mono (s : Fin n → Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (hσ : Covers σ s) :
    ∀ (d : ℕ) (p q : Fin k), q.val = p.val + d + 1 →
      (∀ h, ¬ (p.val < (s h).val ∧ (s h).val ≤ q.val)) → σ p < σ q := by
  intro d
  induction d with
  | zero =>
    intro p q hpq hno
    exact cover_step s σ hσ p q (by omega) (fun h e => hno h ⟨by omega, by omega⟩)
  | succ d ih =>
    intro p q hpq hno
    obtain ⟨r, hrv⟩ : ∃ r : Fin k, r.val = p.val + d + 1 := ⟨⟨p.val + d + 1, by omega⟩, rfl⟩
    have h1 : σ p < σ r := ih p r hrv (fun h hh => hno h ⟨hh.1, by omega⟩)
    have h2 : σ r < σ q :=
      cover_step s σ hσ r q (by omega) (fun h e => hno h ⟨by omega, by omega⟩)
    exact lt_trans h1 h2

theorem cover_lt (s : Fin n → Fin (k + 1)) (σ : Equiv.Perm (Fin k)) (hσ : Covers σ s)
    (p q : Fin k) (hpq : p.val < q.val)
    (hno : ∀ h, ¬ (p.val < (s h).val ∧ (s h).val ≤ q.val)) : σ p < σ q :=
  cover_mono s σ hσ (q.val - p.val - 1) p q (by omega) hno

theorem exists_cover (s : Fin n → Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    ∃ σ, Covers σ s ∧ tr s σ⁻¹ = tr s π := by
  obtain ⟨σ, hσF, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => tr s σ⁻¹ = tr s π))
    (fun σ : Equiv.Perm (Fin k) => ∑ p : Fin k, p.val * (σ p).val)
    ⟨π⁻¹, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσF hmax
  refine ⟨σ, ?_, hσF⟩
  intro i j hij hdesc
  by_contra hno
  push Not at hno
  have hji : j ≠ i := by
    intro e
    rw [e] at hij
    omega
  have hτS : Equiv.swap i j ∈ Stab s := by
    simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h p
    have hh := hno h
    by_cases hpi : p = i
    · rw [hpi, Equiv.swap_apply_left]
      constructor <;> intro <;> omega
    · by_cases hpj : p = j
      · rw [hpj, Equiv.swap_apply_right]
        constructor <;> intro <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hpi hpj]
  have hσ'F : tr s (σ * Equiv.swap i j)⁻¹ = tr s π := by
    have e1 : (σ * Equiv.swap i j)⁻¹ = Equiv.swap i j * σ⁻¹ := by
      rw [mul_inv_rev, Equiv.swap_inv]
    rw [e1, (tr_mul s (Equiv.swap i j) σ⁻¹).2 hτS]
    exact hσF
  have hle := hmax _ hσ'F
  have hsum : ∑ p : Fin k, p.val * ((σ * Equiv.swap i j) p).val =
      ∑ q : Fin k, (Equiv.swap i j q).val * (σ q).val :=
    Fintype.sum_equiv (Equiv.swap i j) _ _ (fun p => by simp [Equiv.Perm.mul_apply])
  have hsplit : ∀ F : Fin k → ℕ,
      ∑ q, F q = F i + F j + ∑ q ∈ (Finset.univ.erase i).erase j, F q := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
    ring
  have hrest : ∑ q ∈ (Finset.univ.erase i).erase j, (Equiv.swap i j q).val * (σ q).val =
      ∑ q ∈ (Finset.univ.erase i).erase j, q.val * (σ q).val := by
    apply Finset.sum_congr rfl
    intro q hq
    have hqj : q ≠ j := Finset.ne_of_mem_erase hq
    have hqi : q ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
  have hgt : ∑ q : Fin k, q.val * (σ q).val <
      ∑ q : Fin k, q.val * ((σ * Equiv.swap i j) q).val := by
    rw [hsum, hsplit (fun q => (Equiv.swap i j q).val * (σ q).val),
      hsplit (fun q => q.val * (σ q).val), hrest]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hdesc' : (σ j).val < (σ i).val := hdesc
    have hj : j.val = i.val + 1 := hij.symm
    rw [hj]
    nlinarith
  exact absurd hle (not_le.2 hgt)

theorem cover_unique (s : Fin n → Fin (k + 1)) (σ σ' : Equiv.Perm (Fin k))
    (hσ : Covers σ s) (hσ' : Covers σ' s) (htr : tr s σ⁻¹ = tr s σ'⁻¹) : σ = σ' := by
  have key : ∀ (τ : Equiv.Perm (Fin k)), Covers τ s → ∀ p : Fin k,
      (Finset.univ.filter (fun q : Fin k =>
        (∀ h, (q.val < (s h).val ↔ p.val < (s h).val)) ∧ q < p)).card =
      ((Finset.univ.filter (fun x : Fin k =>
        ∀ h, (x ∈ tr s τ⁻¹ h ↔ p.val < (s h).val))).filter (fun x => x < τ p)).card := by
    intro τ hτ p
    apply Finset.card_bij (fun q _ => τ q)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨?_, ?_⟩
      · intro h
        simp only [tr, Finset.mem_filter, Finset.mem_univ, true_and, pinv_app]
        exact hq.1 h
      · exact cover_lt s τ hτ q p hq.2 (fun h hh => by have := (hq.1 h).1 hh.1; omega)
    · intro a _ b _ e
      exact τ.injective e
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨τ⁻¹ x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hblock : ∀ h, ((τ⁻¹ x).val < (s h).val ↔ p.val < (s h).val) := by
        intro h
        have := hx.1 h
        simpa [tr] using this
      refine ⟨hblock, ?_⟩
      rcases lt_trichotomy (τ⁻¹ x) p with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hxe : x = τ p := by rw [← heq]; simp
        rw [hxe] at hx
        exact lt_irrefl _ hx.2
      · exfalso
        have h3 := cover_lt s τ hτ p (τ⁻¹ x) hgt
          (fun h hh => by have := (hblock h).2 hh.1; omega)
        simp only [papp_inv] at h3
        exact absurd hx.2 (not_lt.2 h3.le)
  apply Equiv.ext
  intro p
  have c1 := key σ hσ p
  have c2 := key σ' hσ' p
  rw [htr] at c1
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin k), E = Finset.univ.filter (fun x : Fin k =>
      ∀ h, (x ∈ tr s σ'⁻¹ h ↔ p.val < (s h).val)) := ⟨_, rfl⟩
  rw [← hE] at c1 c2
  have hmem : ∀ τ : Equiv.Perm (Fin k), tr s τ⁻¹ = tr s σ'⁻¹ → τ p ∈ E := by
    intro τ hτ
    rw [hE]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    rw [← hτ]
    simp [tr]
  have m1 : σ p ∈ E := hmem σ htr
  have m2 : σ' p ∈ E := hmem σ' rfl
  have hcard : (E.filter (fun x => x < σ p)).card = (E.filter (fun x => x < σ' p)).card := by
    rw [← c1, ← c2]
  rcases lt_trichotomy (σ p) (σ' p) with hlt | heq | hgt
  · exfalso
    have hsub : E.filter (fun x => x < σ p) ⊆ E.filter (fun x => x < σ' p) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have hss : E.filter (fun x => x < σ p) ⊂ E.filter (fun x => x < σ' p) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨σ p, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨m1, hlt⟩
      · simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
    exact absurd hcard (ne_of_lt (Finset.card_lt_card hss))
  · exact heq
  · exfalso
    have hsub : E.filter (fun x => x < σ' p) ⊆ E.filter (fun x => x < σ p) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have hss : E.filter (fun x => x < σ' p) ⊂ E.filter (fun x => x < σ p) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨σ' p, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        exact ⟨m2, hgt⟩
      · simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
    exact absurd hcard.symm (ne_of_lt (Finset.card_lt_card hss))

theorem card_image_tr (s : Fin n → Fin (k + 1)) :
    (Finset.univ.image (tr s)).card = (cov s).card := by
  symm
  apply Finset.card_bij (fun σ _ => tr s σ⁻¹)
  · intro σ _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro a ha b hb e
    simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact cover_unique s a b ha hb e
  · intro t ht
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨σ, hσ, e⟩ := exists_cover s π
    refine ⟨σ, ?_, e⟩
    simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hσ

theorem cov_mul_stab (s : Fin n → Fin (k + 1)) :
    (cov s).card * (Stab s).card = k.factorial := by
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← h1]
  calc (cov s).card * (Stab s).card
      = (Finset.univ.image (tr s)).card * (Stab s).card := by rw [card_image_tr]
    _ = ∑ t ∈ Finset.univ.image (tr s), (Stab s).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ t ∈ Finset.univ.image (tr s),
          (Finset.univ.filter (fun x : Equiv.Perm (Fin k) => tr s x = t)).card := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 ht
        exact (card_fiber s π).symm
    _ = (Finset.univ : Finset (Equiv.Perm (Fin k))).card :=
        (Finset.card_eq_sum_card_image (tr s) Finset.univ).symm

theorem main_aux (w : (Fin n → Fin (k + 1)) → ℚ) (hw : ∀ s, 0 ≤ w s) (v : ℚ) :
    (∃ D : (Fin n → Finset (Fin k)) → Equiv.Perm (Fin k) → ℚ,
      (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) ∧
      ∀ π, v ≤ (Finset.univ : Finset (Fin n → Fin (k + 1))).sum (fun s => w s * D (tr s π) π)) ↔
    v * (Nat.factorial k : ℚ) ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).sum (fun σ =>
      (Finset.univ.filter (fun s : Fin n → Fin (k + 1) => Covers σ s)).sum w) := by
  have hfact : (0 : ℚ) < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have hstab_pos : ∀ s : Fin n → Fin (k + 1), 0 < (Stab s).card := by
    intro s
    apply Finset.card_pos.2
    exact ⟨1, by simp [Stab]⟩
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have htarget : (Finset.univ : Finset (Equiv.Perm (Fin k))).sum (fun σ =>
      (Finset.univ.filter (fun s : Fin n → Fin (k + 1) => Covers σ s)).sum w) =
      (Finset.univ : Finset (Fin n → Fin (k + 1))).sum (fun s => w s * ((cov s).card : ℚ)) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hcovsum : ∀ (D : (Fin n → Finset (Fin k)) → Equiv.Perm (Fin k) → ℚ),
      (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) →
      ∀ s, (Finset.univ : Finset (Equiv.Perm (Fin k))).sum (fun π => D (tr s π) π) ≤
        ((cov s).card : ℚ) := by
    intro D hD s
    rw [← Finset.sum_fiberwise_of_maps_to (g := tr s) (t := Finset.univ.image (tr s))
      (fun π _ => Finset.mem_image_of_mem _ (Finset.mem_univ π))]
    calc ∑ t ∈ Finset.univ.image (tr s),
          ∑ π ∈ Finset.univ.filter (fun π => tr s π = t), D (tr s π) π
        = ∑ t ∈ Finset.univ.image (tr s),
          ∑ π ∈ Finset.univ.filter (fun π => tr s π = t), D t π := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro π hπ
          rw [(Finset.mem_filter.1 hπ).2]
      _ ≤ ∑ t ∈ Finset.univ.image (tr s), ∑ π, D t π := by
          apply Finset.sum_le_sum
          intro t _
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro π _ _
          exact (hD t).1 π
      _ = ∑ t ∈ Finset.univ.image (tr s), (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro t _
          exact (hD t).2
      _ = ((cov s).card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_image_tr]
  constructor
  · rintro ⟨D, hD, hv⟩
    rw [htarget]
    calc v * (k.factorial : ℚ) = ∑ _π : Equiv.Perm (Fin k), v := by
          rw [Finset.sum_const, hperm, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ s, w s * D (tr s π) π :=
          Finset.sum_le_sum (fun π _ => hv π)
      _ = ∑ s, w s * ∑ π : Equiv.Perm (Fin k), D (tr s π) π := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
      _ ≤ ∑ s, w s * ((cov s).card : ℚ) := by
          apply Finset.sum_le_sum
          intro s _
          exact mul_le_mul_of_nonneg_left (hcovsum D hD s) (hw s)
  · intro hle
    rw [htarget] at hle
    let D : (Fin n → Finset (Fin k)) → Equiv.Perm (Fin k) → ℚ := fun t π =>
      if (∃ π0, tr (sOf t) π0 = t) then
        (if tr (sOf t) π = t then 1 / ((Stab (sOf t)).card : ℚ) else 0)
      else 1 / (k.factorial : ℚ)
    refine ⟨D, ?_, ?_⟩
    · intro t
      by_cases hreal : ∃ π0, tr (sOf t) π0 = t
      · obtain ⟨π0, hπ0⟩ := hreal
        have hpos : (0 : ℚ) < (Stab (sOf t)).card := by exact_mod_cast hstab_pos (sOf t)
        have hS : ((Stab (sOf t)).card : ℚ) ≠ 0 := ne_of_gt hpos
        refine ⟨fun π => ?_, ?_⟩
        · simp only [D, if_pos (⟨π0, hπ0⟩ : ∃ π0, tr (sOf t) π0 = t)]
          split_ifs <;> positivity
        · simp only [D, if_pos (⟨π0, hπ0⟩ : ∃ π0, tr (sOf t) π0 = t)]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter (fun π => tr (sOf t) π = t)) =
              Finset.univ.filter (fun π => tr (sOf t) π = tr (sOf t) π0) by rw [hπ0]]
          rw [card_fiber]
          field_simp
      · have hk0 : (k.factorial : ℚ) ≠ 0 := ne_of_gt hfact
        refine ⟨fun π => ?_, ?_⟩
        · simp only [D, if_neg hreal]
          positivity
        · simp only [D, if_neg hreal]
          rw [Finset.sum_const, hperm, nsmul_eq_mul]
          field_simp
    · intro π
      have hD : ∀ s, D (tr s π) π = 1 / ((Stab s).card : ℚ) := by
        intro s
        simp only [D, sOf_tr]
        rw [if_pos (⟨π, rfl⟩ : ∃ π0, tr s π0 = tr s π)]
        simp
      simp only [hD]
      have hkey : ∀ s, w s * (1 / ((Stab s).card : ℚ)) =
          w s * ((cov s).card : ℚ) / (k.factorial : ℚ) := by
        intro s
        have h := cov_mul_stab s
        have hSn := hstab_pos s
        have hCn : 0 < (cov s).card := by
          rcases Nat.eq_zero_or_pos (cov s).card with h0 | h0
          · rw [h0, zero_mul] at h
            exact absurd h.symm (Nat.factorial_ne_zero k)
          · exact h0
        have hS : ((Stab s).card : ℚ) ≠ 0 := by exact_mod_cast hSn.ne'
        have hC : ((cov s).card : ℚ) ≠ 0 := by exact_mod_cast hCn.ne'
        rw [← h]
        push_cast
        field_simp
      rw [Finset.sum_congr rfl (fun s _ => hkey s), ← Finset.sum_div, le_div_iff₀ hfact]
      exact hle

end PEqualNP.Outside.L_lib_2030_aux

theorem PEqualNP.Outside.L_lib_2030 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 1 ≤ k →
let V := Fin k
let Order := Equiv.Perm V
let A := Finset V
let Cut := Fin (k+1)
let pref := fun (π : Order) (l : Cut) => (Finset.univ : A).filter (fun x => (π x).val < l.val)
let Trace := Fin n → A
let Schedule := Fin n → Cut
let covers := fun (σ : Order) (s : Schedule) =>
  ∀ i j : V, i.val + 1 = j.val → σ j < σ i → ∃ h, (s h).val = j.val
∀ (w : Schedule → ℚ), (∀ s, 0 ≤ w s) → Finset.univ.sum w = 1 →
  let target := (Finset.univ : Finset Order).sum (fun σ =>
    (Finset.univ.filter (fun s : Schedule => covers σ s)).sum w)
  ∀ v : ℚ,
    (∃ D : Trace → Order → ℚ,
      (∀ t, (∀ π, 0 ≤ D t π) ∧ Finset.univ.sum (D t) = 1) ∧
      ∀ π, v ≤ (Finset.univ : Finset Schedule).sum
        (fun s => w s * D (fun i => pref π (s i)) π)) ↔
    v * (Nat.factorial k : ℚ) ≤ target) := by
  intro k n _hk
  dsimp only
  intro w hw _hsum v
  convert PEqualNP.Outside.L_lib_2030_aux.main_aux w hw v
  all_goals first
    | exact Iff.rfl
    | (ext x; simp [PEqualNP.Outside.L_lib_2030_aux.tr])
