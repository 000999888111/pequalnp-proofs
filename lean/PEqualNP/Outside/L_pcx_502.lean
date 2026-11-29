import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_502_aux

open Classical

private noncomputable def sigA {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  let I := Finset.univ.filter (fun i => (i, π i) ∈ A)
  (I, I.image (fun i => π i))

private lemma sigA_fst_mem {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ (sigA A π).1 ↔ (i, π i) ∈ A := by
  simp [sigA]

private lemma sigA_snd_eq {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    (sigA A π).2 = (sigA A π).1.image (fun i => π i) := rfl

private lemma cover_iff_card_le {n : Nat} (A : Finset (Fin n × Fin n)) (s : Nat) :
    (∃ U V : Fin s → Finset (Fin n × Fin n) → Prop,
      ∀ x y, (∃ π : Equiv.Perm (Fin n), ∀ i, (i, π i) ∈ (if (i, π i) ∈ A then x else y)) ↔
        ∃ j, U j x ∧ V j y) ↔
    (Finset.univ.image (sigA A)).card ≤ s := by
  let S := Finset.univ.image (sigA A)
  let Q := S.card
  constructor
  · rintro ⟨U, V, hUV⟩
    have hex : ∀ p ∈ S, ∃ j : Fin s,
        ∃ π : Equiv.Perm (Fin n), sigA A π = p ∧
          U j ((sigA A π).1.image (fun i => (i, π i))) ∧
          V j ((Finset.univ.filter (fun i => (i, π i) ∉ A)).image (fun i => (i, π i))) := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨π, _, rfl⟩
      let xπ := (sigA A π).1.image (fun i => (i, π i))
      let yπ := (Finset.univ.filter (fun i => (i, π i) ∉ A)).image (fun i => (i, π i))
      have hm : ∃ σ : Equiv.Perm (Fin n), ∀ i, (i, σ i) ∈ (if (i, σ i) ∈ A then xπ else yπ) := by
        refine ⟨π, fun i => ?_⟩
        by_cases hi : (i, π i) ∈ A
        · simp only [hi, ite_true]
          exact Finset.mem_image.2 ⟨i, (sigA_fst_mem A π i).2 hi, rfl⟩
        · simp only [hi, ite_false]
          exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩
      rcases (hUV xπ yπ).1 hm with ⟨j, hjU, hjV⟩
      exact ⟨j, π, rfl, hjU, hjV⟩
    choose f πf hπf hfU hfV using hex
    have hinj : Function.Injective (fun p : {p // p ∈ S} => f p.1 p.2) := by
      intro p₁ p₂ heq
      dsimp only at heq
      apply Subtype.ext
      let π₁ := πf p₁.1 p₁.2
      let π₂ := πf p₂.1 p₂.2
      let x₁ := (sigA A π₁).1.image (fun i => (i, π₁ i))
      let y₁ := (Finset.univ.filter (fun i => (i, π₁ i) ∉ A)).image (fun i => (i, π₁ i))
      let x₂ := (sigA A π₂).1.image (fun i => (i, π₂ i))
      let y₂ := (Finset.univ.filter (fun i => (i, π₂ i) ∉ A)).image (fun i => (i, π₂ i))
      have hm12 : ∃ σ : Equiv.Perm (Fin n), ∀ i, (i, σ i) ∈ (if (i, σ i) ∈ A then x₁ else y₂) :=
        (hUV x₁ y₂).2 ⟨f p₁.1 p₁.2, hfU p₁.1 p₁.2, by rw [heq]; exact hfV p₂.1 p₂.2⟩
      have hm21 : ∃ σ : Equiv.Perm (Fin n), ∀ i, (i, σ i) ∈ (if (i, σ i) ∈ A then x₂ else y₁) :=
        (hUV x₂ y₁).2 ⟨f p₂.1 p₂.2, hfU p₂.1 p₂.2, by rw [← heq]; exact hfV p₁.1 p₁.2⟩
      rcases hm12 with ⟨σ₁, hσ₁⟩
      rcases hm21 with ⟨σ₂, hσ₂⟩
      have hI21 : (sigA A π₂).1 ⊆ (sigA A π₁).1 := by
        intro i hi2
        have h1 := hσ₁ i
        by_cases hA : (i, σ₁ i) ∈ A
        · simp only [hA, ite_true] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          exact hki ▸ hk
        · simp only [hA, ite_false] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          rw [hki] at hk
          have hnotA := (Finset.mem_filter.1 hk).2
          exact absurd ((sigA_fst_mem A π₂ i).1 hi2) hnotA
      have hI12 : (sigA A π₁).1 ⊆ (sigA A π₂).1 := by
        intro i hi1
        have h2 := hσ₂ i
        by_cases hA : (i, σ₂ i) ∈ A
        · simp only [hA, ite_true] at h2
          rcases Finset.mem_image.1 h2 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          exact hki ▸ hk
        · simp only [hA, ite_false] at h2
          rcases Finset.mem_image.1 h2 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          rw [hki] at hk
          have hnotA := (Finset.mem_filter.1 hk).2
          exact absurd ((sigA_fst_mem A π₁ i).1 hi1) hnotA
      have hIeq : (sigA A π₁).1 = (sigA A π₂).1 := Finset.Subset.antisymm hI12 hI21
      have hσ₁_in : ∀ i ∈ (sigA A π₁).1, σ₁ i = π₁ i := by
        intro i hi1
        have h1 := hσ₁ i
        by_cases hA : (i, σ₁ i) ∈ A
        · simp only [hA, ite_true] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, _, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          have hval : π₁ k = σ₁ i := congrArg Prod.snd hkeq
          rw [← hval, hki]
        · simp only [hA, ite_false] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          rw [hki] at hk
          exact absurd ((sigA_fst_mem A π₂ i).1 (hIeq ▸ hi1)) (Finset.mem_filter.1 hk).2
      have hσ₁_out : ∀ i, i ∉ (sigA A π₂).1 → σ₁ i = π₂ i := by
        intro i hi2
        have h1 := hσ₁ i
        by_cases hA : (i, σ₁ i) ∈ A
        · simp only [hA, ite_true] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, hk, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          exact absurd (hIeq ▸ (hki ▸ hk)) hi2
        · simp only [hA, ite_false] at h1
          rcases Finset.mem_image.1 h1 with ⟨k, _, hkeq⟩
          have hki : k = i := congrArg Prod.fst hkeq
          have hval : π₂ k = σ₁ i := congrArg Prod.snd hkeq
          rw [← hval, hki]
      have hJ12 : (sigA A π₁).2 ⊆ (sigA A π₂).2 := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨i, hi1, rfl⟩
        let k := π₂⁻¹ (π₁ i)
        have hk2 : k ∈ (sigA A π₂).1 := by
          by_contra hnk
          have h1 := hσ₁_out k hnk
          have h2 := hσ₁_in i hi1
          have hpk : π₂ k = π₁ i := Equiv.apply_symm_apply π₂ (π₁ i)
          have hki : k = i := σ₁.injective (h1.trans (hpk.trans h2.symm))
          exact hnk (hki ▸ (hIeq ▸ hi1))
        exact Finset.mem_image.2 ⟨k, hk2, Equiv.apply_symm_apply π₂ (π₁ i)⟩
      have hJcard : (sigA A π₁).2.card = (sigA A π₂).2.card := by
        rw [sigA_snd_eq, sigA_snd_eq, Finset.card_image_of_injective _ π₁.injective,
          Finset.card_image_of_injective _ π₂.injective, hIeq]
      have hJeq : (sigA A π₁).2 = (sigA A π₂).2 := Finset.eq_of_subset_of_card_le hJ12 hJcard.ge
      have hsig : sigA A π₁ = sigA A π₂ := Prod.ext hIeq hJeq
      rw [← hπf p₁.1 p₁.2, ← hπf p₂.1 p₂.2, hsig]
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using hcard
  · intro hQs
    let e : Fin Q ≃ {p // p ∈ S} := S.equivFin.symm
    let Usig := fun p : Finset (Fin n) × Finset (Fin n) => fun x : Finset (Fin n × Fin n) =>
      ∃ π : Equiv.Perm (Fin n), sigA A π = p ∧ ∀ i ∈ p.1, (i, π i) ∈ x
    let Vsig := fun p : Finset (Fin n) × Finset (Fin n) => fun y : Finset (Fin n × Fin n) =>
      ∃ π : Equiv.Perm (Fin n), sigA A π = p ∧ ∀ i, i ∉ p.1 → (i, π i) ∈ y
    refine ⟨fun j x => ∃ h : j.1 < Q, Usig (e ⟨j.1, h⟩).1 x,
            fun j y => ∃ h : j.1 < Q, Vsig (e ⟨j.1, h⟩).1 y, ?_⟩
    intro x y
    constructor
    · rintro ⟨π, hπ⟩
      have hmem : sigA A π ∈ S := Finset.mem_image.2 ⟨π, Finset.mem_univ π, rfl⟩
      let idx := e.symm ⟨sigA A π, hmem⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hQs⟩, ⟨idx.2, ?_⟩, ⟨idx.2, ?_⟩⟩
      · have he : (e ⟨idx.1, idx.2⟩).1 = sigA A π := congrArg Subtype.val (e.apply_symm_apply ⟨sigA A π, hmem⟩)
        rw [he]
        refine ⟨π, rfl, fun i hi => ?_⟩
        have hA := (sigA_fst_mem A π i).1 hi
        have hpi := hπ i
        simp only [hA, ite_true] at hpi
        exact hpi
      · have he : (e ⟨idx.1, idx.2⟩).1 = sigA A π := congrArg Subtype.val (e.apply_symm_apply ⟨sigA A π, hmem⟩)
        rw [he]
        refine ⟨π, rfl, fun i hi => ?_⟩
        have hA : (i, π i) ∉ A := fun h => hi ((sigA_fst_mem A π i).2 h)
        have hpi := hπ i
        simp only [hA, ite_false] at hpi
        exact hpi
    · rintro ⟨j, ⟨hj, π₁, hπ₁, hx₁⟩, ⟨_, π₂, hπ₂, hy₂⟩⟩
      let p := (e ⟨j.1, hj⟩).1
      have hp₁ : sigA A π₁ = p := hπ₁
      have hp₂ : sigA A π₂ = p := hπ₂
      let f : Fin n → Fin n := fun i => if i ∈ p.1 then π₁ i else π₂ i
      have hfinj : Function.Injective f := by
        intro i₁ i₂ hfeq
        dsimp only [f] at hfeq
        by_cases h1 : i₁ ∈ p.1 <;> by_cases h2 : i₂ ∈ p.1
        · simp only [h1, h2, ite_true] at hfeq
          exact π₁.injective hfeq
        · simp only [h1, h2, ite_true, ite_false] at hfeq
          have hm1 : π₁ i₁ ∈ p.2 := by
            rw [← hp₁, sigA_snd_eq]
            exact Finset.mem_image.2 ⟨i₁, hp₁.symm ▸ h1, rfl⟩
          rw [hfeq, ← hp₂, sigA_snd_eq] at hm1
          rcases Finset.mem_image.1 hm1 with ⟨k, hk, hkeq⟩
          have hki : k = i₂ := π₂.injective hkeq
          exact absurd (hp₂ ▸ (hki ▸ hk)) h2
        · simp only [h1, h2, ite_true, ite_false] at hfeq
          have hm2 : π₁ i₂ ∈ p.2 := by
            rw [← hp₁, sigA_snd_eq]
            exact Finset.mem_image.2 ⟨i₂, hp₁.symm ▸ h2, rfl⟩
          rw [← hfeq, ← hp₂, sigA_snd_eq] at hm2
          rcases Finset.mem_image.1 hm2 with ⟨k, hk, hkeq⟩
          have hki : k = i₁ := π₂.injective hkeq
          exact absurd (hp₂ ▸ (hki ▸ hk)) h1
        · simp only [h1, h2, ite_false] at hfeq
          exact π₂.injective hfeq
      let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
      refine ⟨π, fun i => ?_⟩
      by_cases hi : i ∈ p.1
      · have hpi : π i = π₁ i := by simp [π, f, hi]
        rw [hpi]
        have hA : (i, π₁ i) ∈ A := (sigA_fst_mem A π₁ i).1 (hp₁.symm ▸ hi)
        simp only [hA, ite_true]
        exact hx₁ i hi
      · have hpi : π i = π₂ i := by simp [π, f, hi]
        rw [hpi]
        have hA : (i, π₂ i) ∉ A := fun h => hi (hp₂ ▸ (sigA_fst_mem A π₂ i).2 h)
        simp only [hA, ite_false]
        exact hy₂ i hi

private lemma fiber_card_le {n : Nat} (A : Finset (Fin n × Fin n)) (p : Finset (Fin n) × Finset (Fin n))
    (π₀ : Equiv.Perm (Fin n)) (hπ₀ : sigA A π₀ = p) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p)).card ≤
      p.1.card.factorial * (n - p.1.card).factorial := by
  let I := p.1
  have hmem : ∀ π : Equiv.Perm (Fin n), sigA A π = p →
      ∀ k : Fin n, k ∈ I ↔ (π₀⁻¹ * π) k ∈ I := by
    intro π hπ k
    constructor
    · intro hk
      have h1 : π k ∈ p.2 := by
        rw [← hπ, sigA_snd_eq]
        exact Finset.mem_image.2 ⟨k, hπ.symm ▸ hk, rfl⟩
      rw [← hπ₀, sigA_snd_eq] at h1
      rcases Finset.mem_image.1 h1 with ⟨k', hk', hkeq⟩
      have heq : (π₀⁻¹ * π) k = k' := by
        simp [Equiv.Perm.mul_apply, ← hkeq]
      rw [heq]
      have hI0 : (sigA A π₀).1 = I := congrArg Prod.fst hπ₀
      exact hI0 ▸ hk'
    · intro hk
      have h1 : π₀ ((π₀⁻¹ * π) k) ∈ p.2 := by
        rw [← hπ₀, sigA_snd_eq]
        exact Finset.mem_image.2 ⟨(π₀⁻¹ * π) k, hπ₀.symm ▸ hk, rfl⟩
      have h2 : π₀ ((π₀⁻¹ * π) k) = π k := by
        simp [Equiv.Perm.mul_apply]
      rw [h2, ← hπ, sigA_snd_eq] at h1
      rcases Finset.mem_image.1 h1 with ⟨k', hk', hkeq⟩
      have heq : k' = k := π.injective hkeq
      rw [← heq]
      have hI1 : (sigA A π).1 = I := congrArg Prod.fst hπ
      exact hI1 ▸ hk'
  let f : {π : Equiv.Perm (Fin n) // sigA A π = p} →
      Equiv.Perm {k : Fin n // k ∈ I} × Equiv.Perm {k : Fin n // k ∉ I} :=
    fun ⟨π, hπ⟩ =>
      ((π₀⁻¹ * π).subtypeEquiv (hmem π hπ),
       (π₀⁻¹ * π).subtypeEquiv (fun k => not_congr (hmem π hπ k)))
  have hfinj : Function.Injective f := by
    rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ hfeq
    apply Subtype.ext
    apply Equiv.ext
    intro k
    by_cases hk : k ∈ I
    · have h1 := congrArg (fun q => (q.1 ⟨k, hk⟩).1) hfeq
      simpa [f] using h1
    · have h2 := congrArg (fun q => (q.2 ⟨k, hk⟩).1) hfeq
      simpa [f] using h2
  have hle := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_subtype] at hle
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm] at hle
  have hc1 : Fintype.card {k : Fin n // k ∈ I} = I.card := Fintype.card_coe I
  have hc2 : Fintype.card {k : Fin n // k ∉ I} = n - I.card := by
    rw [Fintype.card_subtype]
    have hcomp : Finset.univ.filter (fun k : Fin n => k ∉ I) = Iᶜ := by
      ext k
      simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
  rw [hc1, hc2] at hle
  exact hle

private lemma sum_choose_le_card_mul_fact {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ π : Equiv.Perm (Fin n), n.choose (sigA A π).1.card ≤
      (Finset.univ.image (sigA A)).card * n.factorial := by
  let S := Finset.univ.image (sigA A)
  have hfib : ∑ π : Equiv.Perm (Fin n), n.choose (sigA A π).1.card =
      ∑ p ∈ S, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p),
        n.choose (sigA A π).1.card := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun π _ => Finset.mem_image.2 ⟨π, Finset.mem_univ π, rfl⟩) _
  rw [hfib]
  calc
    ∑ p ∈ S, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p),
        n.choose (sigA A π).1.card
      ≤ ∑ _p ∈ S, n.factorial := by
        apply Finset.sum_le_sum
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨π₀, _, hπ₀⟩
        have hconst : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p),
            n.choose (sigA A π).1.card =
            (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p)).card *
              n.choose p.1.card := by
          rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.1 hπ).2])]
          simp
        rw [hconst]
        have hle := fiber_card_le A p π₀ hπ₀
        have hk : p.1.card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ p.1
        calc
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => sigA A π = p)).card * n.choose p.1.card
            ≤ (p.1.card.factorial * (n - p.1.card).factorial) * n.choose p.1.card :=
              Nat.mul_le_mul_right _ hle
          _ = n.choose p.1.card * p.1.card.factorial * (n - p.1.card).factorial := by ring
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hk
    _ = S.card * n.factorial := by simp

private lemma perm_card_agree_on {n : Nat} (S : Finset (Fin n)) (π₀ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i ∈ S, π i = π₀ i)).card =
      (n - S.card).factorial := by
  let e₁ : {π : Equiv.Perm (Fin n) // ∀ i ∈ S, π i = π₀ i} ≃
      {τ : Equiv.Perm (Fin n) // ∀ i ∈ S, τ i = i} :=
    { toFun := fun ⟨π, h⟩ => ⟨π₀⁻¹ * π, fun i hi => by simp [Equiv.Perm.mul_apply, h i hi]⟩
      invFun := fun ⟨τ, h⟩ => ⟨π₀ * τ, fun i hi => by simp [Equiv.Perm.mul_apply, h i hi]⟩
      left_inv := fun ⟨π, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext (by simp) }
  have hfix : ∀ (τ : Equiv.Perm (Fin n)), (∀ i ∈ S, τ i = i) →
      ∀ k : Fin n, k ∉ S ↔ τ k ∉ S := by
    intro τ h k
    constructor
    · intro hk htk
      have heq : τ (τ k) = τ k := h (τ k) htk
      exact hk ((τ.injective heq).symm ▸ htk)
    · intro htk hk
      exact htk ((h k hk).symm ▸ hk)
  let extFun : Equiv.Perm {k : Fin n // k ∉ S} → Fin n → Fin n :=
    fun ρ k => if hk : k ∈ S then k else (ρ ⟨k, hk⟩).1
  have hext_inv : ∀ (ρ : Equiv.Perm {k : Fin n // k ∉ S}) (k : Fin n),
      extFun ρ⁻¹ (extFun ρ k) = k := by
    intro ρ k
    by_cases hk : k ∈ S
    · simp [extFun, hk]
    · have hmem : (ρ ⟨k, hk⟩).1 ∉ S := (ρ ⟨k, hk⟩).2
      simp only [extFun, hk, dite_false, hmem]
      exact congrArg Subtype.val (ρ.symm_apply_apply ⟨k, hk⟩)
  let extPerm : Equiv.Perm {k : Fin n // k ∉ S} → Equiv.Perm (Fin n) :=
    fun ρ =>
      { toFun := extFun ρ
        invFun := extFun ρ⁻¹
        left_inv := hext_inv ρ
        right_inv := fun k => by simpa using hext_inv ρ⁻¹ k }
  let e₂ : {τ : Equiv.Perm (Fin n) // ∀ i ∈ S, τ i = i} ≃ Equiv.Perm {k : Fin n // k ∉ S} :=
    { toFun := fun ⟨τ, h⟩ => τ.subtypeEquiv (hfix τ h)
      invFun := fun ρ => ⟨extPerm ρ, fun i hi => by simp [extPerm, extFun, hi]⟩
      left_inv := fun ⟨τ, h⟩ => by
        apply Subtype.ext
        ext k
        by_cases hk : k ∈ S
        · simp [extPerm, extFun, hk, h k hk]
        · simp [extPerm, extFun, hk]
      right_inv := fun ρ => by
        ext ⟨k, hk⟩
        simp [extPerm, extFun, hk] }
  have hc := Fintype.card_congr (e₁.trans e₂)
  rw [Fintype.card_subtype, Fintype.card_perm] at hc
  have hcomp : Fintype.card {k : Fin n // k ∉ S} = n - S.card := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun k : Fin n => k ∉ S) = Sᶜ := by
      ext k
      simp
    rw [hset, Finset.card_compl, Fintype.card_fin]
  rw [hcomp] at hc
  exact hc

private lemma perm_card_one {n : Nat} (i j : Fin n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j)).card = (n - 1).factorial := by
  have h := perm_card_agree_on ({i} : Finset (Fin n)) (Equiv.swap i j)
  have heq : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ k ∈ ({i} : Finset (Fin n)), π k = Equiv.swap i j k) := by
    ext π
    simp
  rw [heq, h, Finset.card_singleton]

private lemma perm_card_two {n : Nat} {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i₁ = j₁ ∧ π i₂ = j₂)).card =
      (n - 2).factorial := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₁ j₁
  let π₀ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i₂) j₂ * σ₁
  have h1 : π₀ i₁ = j₁ := by
    have hs1 : σ₁ i₁ = j₁ := Equiv.swap_apply_left i₁ j₁
    have hne : j₁ ≠ σ₁ i₂ := fun heq => hi (σ₁.injective (hs1.trans heq))
    simp only [π₀, Equiv.Perm.mul_apply, hs1]
    exact Equiv.swap_apply_of_ne_of_ne hne hj
  have h2 : π₀ i₂ = j₂ := by
    simp only [π₀, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left (σ₁ i₂) j₂
  have h := perm_card_agree_on ({i₁, i₂} : Finset (Fin n)) π₀
  have heq : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i₁ = j₁ ∧ π i₂ = j₂) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ k ∈ ({i₁, i₂} : Finset (Fin n)), π k = π₀ k) := by
    ext π
    simp [h1, h2]
  rw [heq, h, Finset.card_pair hi]

private def indA {n : Nat} (A : Finset (Fin n × Fin n)) (i j : Fin n) : ℤ :=
  if (i, j) ∈ A then 1 else 0

private lemma indA_sq {n : Nat} (A : Finset (Fin n × Fin n)) (i j : Fin n) :
    indA A i j * indA A i j = indA A i j := by
  unfold indA
  split_ifs <;> simp

private lemma sum_indA_eq_card {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, indA A i j = (A.card : ℤ) := by
  rw [← Finset.sum_product']
  simp only [indA, Finset.sum_boole, Finset.univ_product_univ]
  have h : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ A) = A := by
    ext p
    simp
  rw [h]

private lemma T_eq_sum_indA {n : Nat} (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    ((sigA A π).1.card : ℤ) = ∑ i : Fin n, indA A i (π i) := by
  simp only [sigA, indA, Finset.sum_boole]

private lemma sum_T_eq {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) = ((n - 1).factorial : ℤ) * (A.card : ℤ) := by
  simp_rw [T_eq_sum_indA]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n, ∑ π : Equiv.Perm (Fin n), indA A i (π i) =
      ((n - 1).factorial : ℤ) * ∑ j : Fin n, indA A i j := by
    intro i
    have hfib : ∑ π : Equiv.Perm (Fin n), indA A i (π i) =
        ∑ j : Fin n, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i = j),
          indA A i (π i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.1 hπ).2])]
    simp [perm_card_one i j]
  simp_rw [hinner]
  rw [← Finset.mul_sum, sum_indA_eq_card]

private lemma sq_sum_le_mul_sum_sq {n : Nat} (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℤ) * ∑ i : Fin n, (f i) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
      2 * ((n : ℤ) * ∑ i : Fin n, (f i) ^ 2 - (∑ i : Fin n, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin n, 2 * f i = 2 * ∑ i : Fin n, f i := (Finset.mul_sum Finset.univ f 2).symm
    rw [h2]
    ring
  linarith

private lemma sum_offdiag_perm {n : Nat} (A : Finset (Fin n × Fin n)) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) :
    ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) =
      ((n - 2).factorial : ℤ) *
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (π i₁, π i₂) ∈ P := by
    intro π _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi (π.injective h)⟩
  have hfib : ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) =
      ∑ p ∈ P, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π i₁, π i₂) = p),
        indA A i₁ (π i₁) * indA A i₂ (π i₂) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hfib]
  have hP : ∑ p ∈ P, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π i₁, π i₂) = p),
      indA A i₁ (π i₁) * indA A i₂ (π i₂) =
      ((n - 2).factorial : ℤ) * ∑ p ∈ P, indA A i₁ p.1 * indA A i₂ p.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π i₁, π i₂) = p) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π i₁ = p.1 ∧ π i₂ = p.2) := by
      ext π
      simp [Prod.ext_iff]
    rw [hfilt, Finset.sum_congr rfl (fun π hπ => by
      rcases (Finset.mem_filter.1 hπ).2 with ⟨h1, h2⟩
      rw [h1, h2])]
    simp [perm_card_two hi hne]
  rw [hP]
  congr 1
  have hPsum : ∑ p ∈ P, indA A i₁ p.1 * indA A i₂ p.2 =
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ := by
    have hsig : ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ =
        ∑ x ∈ Finset.univ.sigma (fun j₁ : Fin n => Finset.univ.erase j₁),
          indA A i₁ x.1 * indA A i₂ x.2 :=
      Finset.sum_sigma' Finset.univ (fun j₁ : Fin n => Finset.univ.erase j₁)
        (fun j₁ j₂ => indA A i₁ j₁ * indA A i₂ j₂)
    rw [hsig]
    refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩⟩
    · intro p₁ _ p₂ _ h
      cases p₁
      cases p₂
      cases h
      rfl
    · rintro ⟨j₁, j₂⟩ h
      rcases Finset.mem_sigma.1 h with ⟨_, hj2⟩
      have hne : j₂ ≠ j₁ := (Finset.mem_erase.1 hj2).1
      exact ⟨(j₁, j₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.symm⟩, rfl⟩
    · intro p _
      rfl
  exact hPsum

private lemma offdiag_quad_sum {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ =
      (A.card : ℤ) ^ 2 - (∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2) -
        (∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2) + (A.card : ℤ) := by
  let r : Fin n → ℤ := fun i => ∑ j : Fin n, indA A i j
  let c : Fin n → ℤ := fun j => ∑ i : Fin n, indA A i j
  let M : ℤ := (A.card : ℤ)
  have hrM : ∑ i : Fin n, r i = M := sum_indA_eq_card A
  have hcM : ∑ j : Fin n, c j = M := by
    rw [Finset.sum_comm]
    exact sum_indA_eq_card A
  have h1 : ∀ i₁ i₂ : Fin n,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ =
        r i₁ * r i₂ - ∑ j₁ : Fin n, indA A i₁ j₁ * indA A i₂ j₁ := by
    intro i₁ i₂
    have hstep : ∀ j₁ : Fin n,
        ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ =
          indA A i₁ j₁ * r i₂ - indA A i₁ j₁ * indA A i₂ j₁ := by
      intro j₁
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j₁), mul_sub]
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  simp_rw [h1]
  have h2 : ∀ i₁ : Fin n,
      ∑ i₂ ∈ Finset.univ.erase i₁, (r i₁ * r i₂ - ∑ j₁ : Fin n, indA A i₁ j₁ * indA A i₂ j₁) =
        r i₁ * M - (r i₁) ^ 2 - (∑ j₁ : Fin n, indA A i₁ j₁ * c j₁) + r i₁ := by
    intro i₁
    rw [Finset.sum_sub_distrib]
    have ha : ∑ i₂ ∈ Finset.univ.erase i₁, r i₁ * r i₂ = r i₁ * M - (r i₁) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i₁), hrM, mul_sub, sq]
    have hb : ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₁ : Fin n, indA A i₁ j₁ * indA A i₂ j₁ =
        (∑ j₁ : Fin n, indA A i₁ j₁ * c j₁) - r i₁ := by
      rw [Finset.sum_comm]
      have hbc : ∀ j₁ : Fin n,
          ∑ i₂ ∈ Finset.univ.erase i₁, indA A i₁ j₁ * indA A i₂ j₁ =
            indA A i₁ j₁ * c j₁ - indA A i₁ j₁ := by
        intro j₁
        rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i₁), mul_sub, indA_sq]
      simp_rw [hbc, Finset.sum_sub_distrib]
      rfl
    rw [ha, hb]
    ring
  simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm1 : ∑ i₁ : Fin n, r i₁ * M = M ^ 2 := by
    rw [← Finset.sum_mul, hrM, sq]
  have hterm3 : ∑ i₁ : Fin n, ∑ j₁ : Fin n, indA A i₁ j₁ * c j₁ = ∑ j₁ : Fin n, (c j₁) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [← Finset.sum_mul, sq]
  rw [hterm1, hterm3, hrM]

private lemma sum_T_sq_eq {n : Nat} (A : Finset (Fin n × Fin n)) :
    ∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2 =
      ((n - 1).factorial : ℤ) * (A.card : ℤ) +
        ((n - 2).factorial : ℤ) *
          ((A.card : ℤ) ^ 2 - (∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2) -
            (∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2) + (A.card : ℤ)) := by
  have hsq : ∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2 =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) := by
    have h1 : ∀ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2 =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, indA A i₁ (π i₁) * indA A i₂ (π i₂) := by
      intro π
      rw [T_eq_sum_indA, sq, Finset.sum_mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i₁ _
    rw [Finset.sum_comm]
  rw [hsq]
  have hsplit : ∀ i₁ : Fin n,
      ∑ i₂ : Fin n, ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) =
        (∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁)) +
          ∑ i₂ ∈ Finset.univ.erase i₁,
            ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) := by
    intro i₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact indA_sq A i₁ (π i₁)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : ∑ i₁ : Fin n, ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) =
      ((n - 1).factorial : ℤ) * (A.card : ℤ) := by
    rw [Finset.sum_comm]
    simp_rw [← T_eq_sum_indA]
    exact sum_T_eq A
  have hoff : ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ π : Equiv.Perm (Fin n), indA A i₁ (π i₁) * indA A i₂ (π i₂) =
      ((n - 2).factorial : ℤ) *
        ∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, indA A i₁ j₁ * indA A i₂ j₂ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₂ hi₂
    exact sum_offdiag_perm A (Finset.mem_erase.1 hi₂).1.symm
  rw [hdiag, hoff, offdiag_quad_sum]

private lemma n_mul_sum_T_sq_le {n : Nat} (hn : 2 ≤ n) (A : Finset (Fin n × Fin n)) :
    (n : ℤ) * ∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2 ≤
      ((n - 2).factorial : ℤ) *
        ((n : ℤ) ^ 2 * (A.card : ℤ) + ((n : ℤ) - 2) * (A.card : ℤ) ^ 2) := by
  rw [sum_T_sq_eq]
  have hr : (A.card : ℤ) ^ 2 ≤ (n : ℤ) * ∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2 := by
    rw [← sum_indA_eq_card A]
    exact sq_sum_le_mul_sum_sq (fun i => ∑ j : Fin n, indA A i j)
  have hc : (A.card : ℤ) ^ 2 ≤ (n : ℤ) * ∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2 := by
    have hM : ∑ j : Fin n, ∑ i : Fin n, indA A i j = (A.card : ℤ) := by
      rw [Finset.sum_comm]
      exact sum_indA_eq_card A
    rw [← hM]
    exact sq_sum_le_mul_sum_sq (fun j => ∑ i : Fin n, indA A i j)
  have hfact : ((n - 1).factorial : ℤ) = ((n : ℤ) - 1) * ((n - 2).factorial : ℤ) := by
    have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      cases n with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k' => simp [Nat.factorial_succ]
    have hcast : ((n - 1 : Nat) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hnat, Nat.cast_mul, hcast]
  have hfpos : (0 : ℤ) ≤ ((n - 2).factorial : ℤ) := Nat.cast_nonneg _
  have hinner : (n : ℤ) * ((A.card : ℤ) ^ 2 - (∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2) -
      (∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2) + (A.card : ℤ)) ≤
      ((n : ℤ) - 2) * (A.card : ℤ) ^ 2 + (n : ℤ) * (A.card : ℤ) := by
    nlinarith
  have hstep : (n : ℤ) * (((n - 1).factorial : ℤ) * (A.card : ℤ) +
      ((n - 2).factorial : ℤ) * ((A.card : ℤ) ^ 2 - (∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2) -
        (∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2) + (A.card : ℤ))) =
      ((n - 2).factorial : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) * (A.card : ℤ) +
        (n : ℤ) * ((A.card : ℤ) ^ 2 - (∑ i : Fin n, (∑ j : Fin n, indA A i j) ^ 2) -
          (∑ j : Fin n, (∑ i : Fin n, indA A i j) ^ 2) + (A.card : ℤ))) := by
    rw [hfact]
    ring
  rw [hstep]
  nlinarith

private lemma even_choose_step {m : Nat} (d : Nat) (hd : d ≤ m) :
    ((m : ℤ) + 1) * ((2 * m).choose m : ℤ) ≤
      ((m : ℤ) + 1) * ((2 * m).choose (m + d) : ℤ) +
        (d : ℤ) ^ 2 * ((2 * m).choose m : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d ≤ m := Nat.le_of_succ_le hd
    have hih := ih hd'
    have hrec : ((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1) =
        ((2 * m).choose (m + d) : ℤ) * ((m : ℤ) - d) := by
      have hnat := Nat.choose_succ_right_eq (2 * m) (m + d)
      have hsub : 2 * m - (m + d) = m - d := by omega
      rw [hsub] at hnat
      have hcast := congrArg (fun x : Nat => (x : ℤ)) hnat
      push_cast at hcast
      have hmd : ((m - d : Nat) : ℤ) = (m : ℤ) - d := by omega
      rw [hmd] at hcast
      linarith
    have hpos : (0 : ℤ) < (m : ℤ) + d + 1 := by omega
    have hmd_nn : (0 : ℤ) ≤ (m : ℤ) - d := by omega
    have hc_nn : (0 : ℤ) ≤ ((2 * m).choose m : ℤ) := Nat.cast_nonneg _
    have hc1_nn : (0 : ℤ) ≤ ((2 * m).choose (m + d + 1) : ℤ) := Nat.cast_nonneg _
    have hmul : ((m : ℤ) + 1) * ((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1) =
        ((m : ℤ) + 1) * ((2 * m).choose (m + d) : ℤ) * ((m : ℤ) - d) := by
      calc
        ((m : ℤ) + 1) * ((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1)
          = ((m : ℤ) + 1) * (((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1)) := by ring
        _ = ((m : ℤ) + 1) * (((2 * m).choose (m + d) : ℤ) * ((m : ℤ) - d)) := by rw [hrec]
        _ = ((m : ℤ) + 1) * ((2 * m).choose (m + d) : ℤ) * ((m : ℤ) - d) := by ring
    have hge : (((m : ℤ) + 1) - (d : ℤ) ^ 2) * ((2 * m).choose m : ℤ) * ((m : ℤ) - d) ≤
        ((m : ℤ) + 1) * ((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1) := by
      rw [hmul]
      nlinarith
    have hpoly : (((m : ℤ) + 1) - ((d : ℤ) + 1) ^ 2) * ((m : ℤ) + d + 1) ≤
        (((m : ℤ) + 1) - (d : ℤ) ^ 2) * ((m : ℤ) - d) := by
      have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have hcomb : (((m : ℤ) + 1) - ((d : ℤ) + 1) ^ 2) * ((2 * m).choose m : ℤ) * ((m : ℤ) + d + 1) ≤
        ((m : ℤ) + 1) * ((2 * m).choose (m + d + 1) : ℤ) * ((m : ℤ) + d + 1) := by
      nlinarith
    have hfin : (((m : ℤ) + 1) - ((d : ℤ) + 1) ^ 2) * ((2 * m).choose m : ℤ) ≤
        ((m : ℤ) + 1) * ((2 * m).choose (m + d + 1) : ℤ) := by
      nlinarith
    have hcast_d : ((d + 1 : Nat) : ℤ) = (d : ℤ) + 1 := by omega
    rw [hcast_d]
    have hidx : m + (d + 1) = m + d + 1 := by omega
    rw [hidx]
    linarith

private lemma even_choose_deficit {m T : Nat} (hT : T ≤ 2 * m) :
    ((m : ℤ) + 1) * ((2 * m).choose m : ℤ) ≤
      ((m : ℤ) + 1) * ((2 * m).choose T : ℤ) +
        ((T : ℤ) - m) ^ 2 * ((2 * m).choose m : ℤ) := by
  by_cases hle : m ≤ T
  · let d := T - m
    have hd : d ≤ m := by omega
    have h1 := even_choose_step d hd
    have hmd : m + d = T := by omega
    have hcast : (d : ℤ) = (T : ℤ) - m := by omega
    rw [hmd, hcast] at h1
    exact h1
  · let d := m - T
    have hd : d ≤ m := by omega
    have h1 := even_choose_step d hd
    have hsym : (2 * m).choose (m + d) = (2 * m).choose T := by
      have heq : 2 * m - T = m + d := by omega
      rw [← heq]
      exact Nat.choose_symm hT
    have hsq : (d : ℤ) ^ 2 = ((T : ℤ) - m) ^ 2 := by
      have hcast : (d : ℤ) = (m : ℤ) - T := by omega
      rw [hcast]
      ring
    rw [hsym, hsq] at h1
    exact h1

private lemma odd_choose_step {m : Nat} (d : Nat) (hd : d ≤ m) :
    ((m : ℤ) + 2) * ((2 * m + 1).choose m : ℤ) ≤
      ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d) : ℤ) +
        (d : ℤ) * ((d : ℤ) + 1) * ((2 * m + 1).choose m : ℤ) := by
  induction d with
  | zero =>
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have heq : 2 * m + 1 - m = m + 1 := by omega
      rw [← heq]
      exact Nat.choose_symm (by omega)
    simp [hsym]
  | succ d ih =>
    have hd' : d ≤ m := Nat.le_of_succ_le hd
    have hih := ih hd'
    have hrec : ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d) =
        ((2 * m + 1).choose (m + 1 + d) : ℤ) * ((m : ℤ) - d) := by
      have hnat := Nat.choose_succ_right_eq (2 * m + 1) (m + 1 + d)
      have hsub : 2 * m + 1 - (m + 1 + d) = m - d := by omega
      rw [hsub] at hnat
      have hcast := congrArg (fun x : Nat => (x : ℤ)) hnat
      push_cast at hcast
      have hmd : ((m - d : Nat) : ℤ) = (m : ℤ) - d := by omega
      rw [hmd] at hcast
      linarith
    have hpos : (0 : ℤ) < (m : ℤ) + 2 + d := by omega
    have hmd_nn : (0 : ℤ) ≤ (m : ℤ) - d := by omega
    have hc_nn : (0 : ℤ) ≤ ((2 * m + 1).choose m : ℤ) := Nat.cast_nonneg _
    have hmul : ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d) =
        ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d) : ℤ) * ((m : ℤ) - d) := by
      calc
        ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d)
          = ((m : ℤ) + 2) * (((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d)) := by ring
        _ = ((m : ℤ) + 2) * (((2 * m + 1).choose (m + 1 + d) : ℤ) * ((m : ℤ) - d)) := by rw [hrec]
        _ = ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d) : ℤ) * ((m : ℤ) - d) := by ring
    have hge : (((m : ℤ) + 2) - (d : ℤ) * ((d : ℤ) + 1)) * ((2 * m + 1).choose m : ℤ) * ((m : ℤ) - d) ≤
        ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d) := by
      rw [hmul]
      nlinarith
    have hpoly : (((m : ℤ) + 2) - ((d : ℤ) + 1) * ((d : ℤ) + 2)) * ((m : ℤ) + 2 + d) ≤
        (((m : ℤ) + 2) - (d : ℤ) * ((d : ℤ) + 1)) * ((m : ℤ) - d) := by
      have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
      have hdiff : (((m : ℤ) + 2) - (d : ℤ) * ((d : ℤ) + 1)) * ((m : ℤ) - d) -
          (((m : ℤ) + 2) - ((d : ℤ) + 1) * ((d : ℤ) + 2)) * ((m : ℤ) + 2 + d) =
          4 * (d : ℤ) + 6 * (d : ℤ) ^ 2 + 2 * (d : ℤ) ^ 3 := by ring
      nlinarith [sq_nonneg (d : ℤ), mul_nonneg hd0 (sq_nonneg (d : ℤ))]
    have hcomb : (((m : ℤ) + 2) - ((d : ℤ) + 1) * ((d : ℤ) + 2)) * ((2 * m + 1).choose m : ℤ) * ((m : ℤ) + 2 + d) ≤
        ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) * ((m : ℤ) + 2 + d) := by
      nlinarith
    have hfin : (((m : ℤ) + 2) - ((d : ℤ) + 1) * ((d : ℤ) + 2)) * ((2 * m + 1).choose m : ℤ) ≤
        ((m : ℤ) + 2) * ((2 * m + 1).choose (m + 1 + d + 1) : ℤ) := by
      nlinarith
    have hcast_d : ((d + 1 : Nat) : ℤ) = (d : ℤ) + 1 := by omega
    rw [hcast_d]
    have hidx : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
    rw [hidx]
    linarith

private lemma odd_choose_deficit {m T : Nat} (hT : T ≤ 2 * m + 1) :
    ((m : ℤ) + 2) * ((2 * m + 1).choose m : ℤ) ≤
      ((m : ℤ) + 2) * ((2 * m + 1).choose T : ℤ) +
        ((T : ℤ) - m) * ((T : ℤ) - m - 1) * ((2 * m + 1).choose m : ℤ) := by
  by_cases hle : m + 1 ≤ T
  · let d := T - (m + 1)
    have hd : d ≤ m := by omega
    have h1 := odd_choose_step d hd
    have hmd : m + 1 + d = T := by omega
    have hprod : (d : ℤ) * ((d : ℤ) + 1) = ((T : ℤ) - m) * ((T : ℤ) - m - 1) := by
      have hcast : (d : ℤ) = (T : ℤ) - m - 1 := by omega
      rw [hcast]
      ring
    rw [hmd, hprod] at h1
    exact h1
  · let d := m - T
    have hd : d ≤ m := by omega
    have h1 := odd_choose_step d hd
    have hsym : (2 * m + 1).choose (m + 1 + d) = (2 * m + 1).choose T := by
      have heq : 2 * m + 1 - T = m + 1 + d := by omega
      rw [← heq]
      exact Nat.choose_symm hT
    have hprod : (d : ℤ) * ((d : ℤ) + 1) = ((T : ℤ) - m) * ((T : ℤ) - m - 1) := by
      have hcast : (d : ℤ) = (m : ℤ) - T := by omega
      rw [hcast]
      ring
    rw [hsym, hprod] at h1
    exact h1

private lemma choose_le_two_Q_even {m : Nat} (hm : 1 ≤ m) (A : Finset (Fin (2 * m) × Fin (2 * m)))
    (hA : A.card = 2 * m * (2 * m) / 2 ∨ A.card = (2 * m * (2 * m) + 1) / 2) :
    (2 * m).choose m ≤ 2 * (Finset.univ.image (sigA A)).card := by
  let n := 2 * m
  let Q := (Finset.univ.image (sigA A)).card
  have hM : A.card = 2 * m * m := by
    have h1 : 2 * m * (2 * m) = 2 * (2 * m * m) := by ring
    rcases hA with hA | hA
    · rw [hA, h1]; omega
    · rw [hA, h1]; omega
  have hMz : (A.card : ℤ) = 2 * (m : ℤ) ^ 2 := by
    rw [hM]
    push_cast
    ring
  have hsum_choose_nat := sum_choose_le_card_mul_fact A
  have hsum_choose : ∑ π : Equiv.Perm (Fin n), (n.choose (sigA A π).1.card : ℤ) ≤
      (Q : ℤ) * (n.factorial : ℤ) := by
    exact_mod_cast hsum_choose_nat
  have hsum_def : ∑ π : Equiv.Perm (Fin n), ((m : ℤ) + 1) * (n.choose m : ℤ) ≤
      ∑ π : Equiv.Perm (Fin n),
        (((m : ℤ) + 1) * (n.choose (sigA A π).1.card : ℤ) +
          (((sigA A π).1.card : ℤ) - m) ^ 2 * (n.choose m : ℤ)) := by
    apply Finset.sum_le_sum
    intro π _
    have hTle : (sigA A π).1.card ≤ 2 * m := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (sigA A π).1
    exact even_choose_deficit hTle
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_def
  have hTsum := sum_T_eq A
  have hTsq := n_mul_sum_T_sq_le (show 2 ≤ n by omega) A
  have hfact1 : ((n - 1).factorial : ℤ) = ((n : ℤ) - 1) * ((n - 2).factorial : ℤ) := by
    have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hcast : ((n - 1 : Nat) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hnat, Nat.cast_mul, hcast]
  have hfact0 : (n.factorial : ℤ) = (n : ℤ) * ((n - 1).factorial : ℤ) := by
    have hnat : n.factorial = n * (n - 1).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    rw [hnat, Nat.cast_mul]
  have hvar : (2 * (m : ℤ) - 1) * ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2 ≤
      (n.factorial : ℤ) * (m : ℤ) ^ 2 := by
    have hexp : ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2 =
        (∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2) -
          2 * (m : ℤ) * (∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ)) +
          (n.factorial : ℤ) * (m : ℤ) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ π : Equiv.Perm (Fin n), 2 * ((sigA A π).1.card : ℤ) * (m : ℤ) =
          2 * (m : ℤ) * ∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro π _
        ring
      rw [hmid]
    have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by simp [n]
    have hvar2m : (2 * (m : ℤ)) * ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2 ≤
        ((n - 2).factorial : ℤ) * (4 * (m : ℤ) ^ 4) := by
      rw [hexp, mul_add, mul_sub, ← hn_eq, hTsum, hfact0, hfact1]
      rw [hn_eq, hMz] at hTsq ⊢
      nlinarith
    have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
    have h2m1_pos : (0 : ℤ) < 2 * (m : ℤ) - 1 := by omega
    have hscaled : (2 * (m : ℤ)) * ((2 * (m : ℤ) - 1) *
        ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2) ≤
        (2 * (m : ℤ)) * ((n.factorial : ℤ) * (m : ℤ) ^ 2) := by
      calc
        (2 * (m : ℤ)) * ((2 * (m : ℤ) - 1) *
            ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2)
          = (2 * (m : ℤ) - 1) * ((2 * (m : ℤ)) *
              ∑ π : Equiv.Perm (Fin n), (((sigA A π).1.card : ℤ) - m) ^ 2) := by ring
        _ ≤ (2 * (m : ℤ) - 1) * (((n - 2).factorial : ℤ) * (4 * (m : ℤ) ^ 4)) := by nlinarith
        _ = (2 * (m : ℤ)) * ((n.factorial : ℤ) * (m : ℤ) ^ 2) := by
          rw [hfact0, hfact1, hn_eq]
          ring
    nlinarith
  have hc_nn : (0 : ℤ) ≤ (n.choose m : ℤ) := Nat.cast_nonneg _
  have hfact_pos : (0 : ℤ) < (n.factorial : ℤ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have h2m1_pos : (0 : ℤ) < 2 * (m : ℤ) - 1 := by omega
  have hm1_pos : (0 : ℤ) < (m : ℤ) + 1 := by omega
  have hcomb : (2 * (m : ℤ) - 1) * ((n.factorial : ℤ) * (((m : ℤ) + 1) * (n.choose m : ℤ))) ≤
      (2 * (m : ℤ) - 1) * (((m : ℤ) + 1) * ((Q : ℤ) * (n.factorial : ℤ))) +
        ((n.factorial : ℤ) * (m : ℤ) ^ 2) * (n.choose m : ℤ) := by
    nlinarith
  have hcancel : (2 * (m : ℤ) - 1) * ((m : ℤ) + 1) * (n.choose m : ℤ) ≤
      (2 * (m : ℤ) - 1) * ((m : ℤ) + 1) * (Q : ℤ) + (m : ℤ) ^ 2 * (n.choose m : ℤ) := by
    nlinarith
  have hdiff : (2 * (m : ℤ) - 1) * ((m : ℤ) + 1) * (n.choose m : ℤ) ≤
      (2 * (m : ℤ) - 1) * ((m : ℤ) + 1) * (2 * (Q : ℤ)) := by
    have hm1 : (1 : ℤ) ≤ m := by omega
    nlinarith
  have hfinal : (n.choose m : ℤ) ≤ 2 * (Q : ℤ) := by nlinarith
  exact_mod_cast hfinal

private lemma choose_le_two_Q_odd {m : Nat} (hm : 1 ≤ m) (A : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)))
    (hA : A.card = (2 * m + 1) * (2 * m + 1) / 2 ∨ A.card = ((2 * m + 1) * (2 * m + 1) + 1) / 2) :
    (2 * m + 1).choose m ≤ 2 * (Finset.univ.image (sigA A)).card := by
  let n := 2 * m + 1
  let Q := (Finset.univ.image (sigA A)).card
  have hM : A.card = 2 * m * m + 2 * m ∨ A.card = 2 * m * m + 2 * m + 1 := by
    have h1 : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
    rcases hA with hA | hA
    · left; rw [hA, h1]; omega
    · right; rw [hA, h1]; omega
  have hMz : (A.card : ℤ) = 2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) ∨
      (A.card : ℤ) = 2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1 := by
    rcases hM with h1 | h2
    · left; rw [h1]; push_cast; ring
    · right; rw [h2]; push_cast; ring
  have hsum_choose_nat := sum_choose_le_card_mul_fact A
  have hsum_choose : ∑ π : Equiv.Perm (Fin n), (n.choose (sigA A π).1.card : ℤ) ≤
      (Q : ℤ) * (n.factorial : ℤ) := by
    exact_mod_cast hsum_choose_nat
  have hsum_def : ∑ π : Equiv.Perm (Fin n), ((m : ℤ) + 2) * (n.choose m : ℤ) ≤
      ∑ π : Equiv.Perm (Fin n),
        (((m : ℤ) + 2) * (n.choose (sigA A π).1.card : ℤ) +
          (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1) * (n.choose m : ℤ)) := by
    apply Finset.sum_le_sum
    intro π _
    have hTle : (sigA A π).1.card ≤ 2 * m + 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (sigA A π).1
    exact odd_choose_deficit hTle
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_def
  have hTsum := sum_T_eq A
  have hTsq := n_mul_sum_T_sq_le (show 2 ≤ n by omega) A
  have hfact1 : ((n - 1).factorial : ℤ) = ((n : ℤ) - 1) * ((n - 2).factorial : ℤ) := by
    have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    have hcast : ((n - 1 : Nat) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hnat, Nat.cast_mul, hcast]
  have hfact0 : (n.factorial : ℤ) = (n : ℤ) * ((n - 1).factorial : ℤ) := by
    have hnat : n.factorial = n * (n - 1).factorial := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    rw [hnat, Nat.cast_mul]
  have hn_eq : (n : ℤ) = 2 * (m : ℤ) + 1 := by simp [n]
  have hvar : 2 * ∑ π : Equiv.Perm (Fin n),
        (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1) ≤
      (n.factorial : ℤ) * ((m : ℤ) + 2) := by
    have hexp : ∑ π : Equiv.Perm (Fin n),
          (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1) =
        (∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ) ^ 2) -
          (n : ℤ) * (∑ π : Equiv.Perm (Fin n), ((sigA A π).1.card : ℤ)) +
          (n.factorial : ℤ) * ((m : ℤ) * ((m : ℤ) + 1)) := by
      have hterm : ∀ π : Equiv.Perm (Fin n),
          (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1) =
            ((sigA A π).1.card : ℤ) ^ 2 - (n : ℤ) * ((sigA A π).1.card : ℤ) +
              (m : ℤ) * ((m : ℤ) + 1) := by
        intro π
        rw [hn_eq]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hpoly_bound : 2 * ((n : ℤ) ^ 2 * (A.card : ℤ) + ((n : ℤ) - 2) * (A.card : ℤ) ^ 2 -
        (n : ℤ) ^ 2 * ((n : ℤ) - 1) * (A.card : ℤ) +
        (n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((m : ℤ) * ((m : ℤ) + 1))) ≤
        (n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((m : ℤ) + 2) := by
      have hm1 : (1 : ℤ) ≤ m := by omega
      rcases hMz with h1 | h2
      · rw [hn_eq, h1]
        have hdiff : (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * ((m : ℤ) + 2) -
            2 * ((2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ)) +
              (2 * (m : ℤ) + 1 - 2) * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ)) ^ 2 -
              (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ)) +
              (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * ((m : ℤ) * ((m : ℤ) + 1))) =
            12 * (m : ℤ) ^ 3 + 10 * (m : ℤ) ^ 2 := by ring
        nlinarith [sq_nonneg (m : ℤ)]
      · rw [hn_eq, h2]
        have hdiff : (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * ((m : ℤ) + 2) -
            2 * ((2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1) +
              (2 * (m : ℤ) + 1 - 2) * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1) ^ 2 -
              (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * (2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + 1) +
              (2 * (m : ℤ) + 1) ^ 2 * (2 * (m : ℤ) + 1 - 1) * ((m : ℤ) * ((m : ℤ) + 1))) =
            12 * (m : ℤ) ^ 3 + 10 * (m : ℤ) ^ 2 := by ring
        nlinarith [sq_nonneg (m : ℤ)]
    have hf2_nn : (0 : ℤ) ≤ ((n - 2).factorial : ℤ) := Nat.cast_nonneg _
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hscaled : (n : ℤ) * (2 * ∑ π : Equiv.Perm (Fin n),
          (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1)) ≤
        (n : ℤ) * ((n.factorial : ℤ) * ((m : ℤ) + 2)) := by
      have h1 : (n : ℤ) * ∑ π : Equiv.Perm (Fin n),
            (((sigA A π).1.card : ℤ) - m) * (((sigA A π).1.card : ℤ) - m - 1) ≤
          ((n - 2).factorial : ℤ) * ((n : ℤ) ^ 2 * (A.card : ℤ) + ((n : ℤ) - 2) * (A.card : ℤ) ^ 2 -
            (n : ℤ) ^ 2 * ((n : ℤ) - 1) * (A.card : ℤ) +
            (n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((m : ℤ) * ((m : ℤ) + 1))) := by
        rw [hexp, mul_add, mul_sub, hTsum, hfact0, hfact1]
        nlinarith
      have h2 : (n : ℤ) * ((n.factorial : ℤ) * ((m : ℤ) + 2)) =
          ((n - 2).factorial : ℤ) * ((n : ℤ) ^ 2 * ((n : ℤ) - 1) * ((m : ℤ) + 2)) := by
        rw [hfact0, hfact1]
        ring
      rw [h2]
      nlinarith
    nlinarith
  have hc_nn : (0 : ℤ) ≤ (n.choose m : ℤ) := Nat.cast_nonneg _
  have hfact_pos : (0 : ℤ) < (n.factorial : ℤ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hm2_pos : (0 : ℤ) < (m : ℤ) + 2 := by omega
  have hcomb : 2 * ((n.factorial : ℤ) * (((m : ℤ) + 2) * (n.choose m : ℤ))) ≤
      2 * (((m : ℤ) + 2) * ((Q : ℤ) * (n.factorial : ℤ))) +
        ((n.factorial : ℤ) * ((m : ℤ) + 2)) * (n.choose m : ℤ) := by
    nlinarith
  have hfm_pos : (0 : ℤ) < (n.factorial : ℤ) * ((m : ℤ) + 2) := mul_pos hfact_pos hm2_pos
  have hfinal : (n.choose m : ℤ) ≤ 2 * (Q : ℤ) := by nlinarith
  exact_mod_cast hfinal

private lemma choose_le_two_Q {n : Nat} (A : Finset (Fin n × Fin n))
    (hA : A.card = n * n / 2 ∨ A.card = (n * n + 1) / 2) :
    n.choose (n / 2) ≤ 2 * (Finset.univ.image (sigA A)).card := by
  by_cases hn2 : n < 2
  · interval_cases n <;> simp
  · by_cases heven : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]
      exact choose_le_two_Q_even hm A hA
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      exact choose_le_two_Q_odd hm A hA

end PEqualNP.Outside.L_pcx_502_aux

theorem PEqualNP.Outside.L_pcx_502 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (A : Finset (Fin n × Fin n)),
  let sig := fun π : Equiv.Perm (Fin n) =>
    let I := Finset.univ.filter (fun i => (i, π i) ∈ A)
    (I, I.image (fun i => π i))
  let Q := (Finset.univ.image sig).card
  let matchable := fun x y : Finset (Fin n × Fin n) =>
    ∃ π : Equiv.Perm (Fin n), ∀ i,
      (i, π i) ∈ (if (i, π i) ∈ A then x else y)
  let cover := fun s : Nat =>
    ∃ U V : Fin s → Finset (Fin n × Fin n) → Prop,
      ∀ x y, matchable x y ↔ ∃ j, U j x ∧ V j y
  (∀ s, cover s ↔ Q ≤ s) ∧
  ((A.card = n*n/2 ∨ A.card = (n*n+1)/2) → n.choose (n/2) ≤ 2*Q)) := by
  dsimp only
  intro n A
  have hQeq : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (Finset.univ.image (fun π : Equiv.Perm (Fin n) =>
        let I := Finset.univ.filter (fun i => (i, π i) ∈ A)
        (I, I.image (fun i => π i)))).card) =
      (Finset.univ.image (PEqualNP.Outside.L_pcx_502_aux.sigA A)).card := by
    congr 1
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨π, Prod.ext ?_ ?_⟩
      · ext i
        simp [PEqualNP.Outside.L_pcx_502_aux.sigA]
      · ext j
        simp [PEqualNP.Outside.L_pcx_502_aux.sigA]
    · rintro ⟨π, rfl⟩
      refine ⟨π, Prod.ext ?_ ?_⟩
      · ext i
        simp [PEqualNP.Outside.L_pcx_502_aux.sigA]
      · ext j
        simp [PEqualNP.Outside.L_pcx_502_aux.sigA]
  constructor
  · intro s
    have h := PEqualNP.Outside.L_pcx_502_aux.cover_iff_card_le A s
    have hm : ∀ (x y : Finset (Fin n × Fin n)),
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
          ∃ π : Equiv.Perm (Fin n), ∀ i, (i, π i) ∈ (if (i, π i) ∈ A then x else y)) ↔
        (∃ π : Equiv.Perm (Fin n), ∀ i, (i, π i) ∈ (if (i, π i) ∈ A then x else y)) := by
      intro x y
      constructor <;> (rintro ⟨π, hπ⟩; refine ⟨π, fun i => ?_⟩; have hi := hπ i; by_cases hA : (i, π i) ∈ A <;> simpa [hA] using hi)
    dsimp only at hQeq hm ⊢
    rw [hQeq]
    refine Iff.trans ?_ h
    constructor
    · rintro ⟨U, V, hUV⟩
      exact ⟨U, V, fun x y => (hm x y).symm.trans (hUV x y)⟩
    · rintro ⟨U, V, hUV⟩
      exact ⟨U, V, fun x y => (hm x y).trans (hUV x y)⟩
  · intro hA
    dsimp only at hQeq ⊢
    rw [hQeq]
    exact PEqualNP.Outside.L_pcx_502_aux.choose_le_two_Q A hA
