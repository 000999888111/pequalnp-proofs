import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_529_aux

open Classical

private def goodOf {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, τ i ≠ i ∧ τ (τ i) = i ∧
    ((i, σ i) ∈ P ↔ (τ i, σ (τ i)) ∈ P) ∧
    ((i, σ i) ∈ P ↔ (i, σ (τ i)) ∉ P)

private noncomputable def hitsOf {n : Nat} (P : Finset (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) : Nat :=
  (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card

private noncomputable def badCount {n : Nat} (P : Finset (Fin n × Fin n)) : Nat :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ goodOf P σ)).card

private def blockOf {n : Nat} (R C : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun x : Fin n × Fin n => x.1 ∈ R ↔ x.2 ∈ C)

private noncomputable def errCount {n : Nat} (P : Finset (Fin n × Fin n))
    (R C : Finset (Fin n)) : Nat :=
  (Finset.univ.filter (fun x : Fin n × Fin n => ¬ (x ∈ P ↔ (x.1 ∈ R ↔ x.2 ∈ C)))).card

private def nearOf (q e : Nat) (P : Finset (Fin (2 * q) × Fin (2 * q))) : Prop :=
  ∃ R C : Finset (Fin (2 * q)), R.card = q ∧ C.card = q ∧ errCount P R C ≤ e

private lemma card_perm_pres_finset {m : Nat} (A B : Finset (Fin m)) (hAB : A.card = B.card) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => ∀ k, p k ∈ B ↔ k ∈ A)).card =
      A.card.factorial * (m - A.card).factorial := by
  have hAc_card : (Finset.univ.filter (fun k : Fin m => k ∉ A)).card = m - A.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => k ∈ A)
    have hAeq : (Finset.univ.filter (fun k : Fin m => k ∈ A)).card = A.card := by
      congr 1; ext k; simp
    rw [hAeq, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hBc_card : (Finset.univ.filter (fun k : Fin m => k ∉ B)).card = m - B.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => k ∈ B)
    have hBeq : (Finset.univ.filter (fun k : Fin m => k ∈ B)).card = B.card := by
      congr 1; ext k; simp
    rw [hBeq, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hcard1 : Fintype.card {k : Fin m // k ∈ A} = Fintype.card {k : Fin m // k ∈ B} := by
    simp [Fintype.card_subtype, hAB]
  have hcard2 : Fintype.card {k : Fin m // k ∉ A} = Fintype.card {k : Fin m // k ∉ B} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hAc_card, hBc_card, hAB]
  let e1 : {k : Fin m // k ∈ A} ≃ {k : Fin m // k ∈ B} := Fintype.equivOfCardEq hcard1
  let e2 : {k : Fin m // k ∉ A} ≃ {k : Fin m // k ∉ B} := Fintype.equivOfCardEq hcard2
  let mkP : Equiv.Perm {k : Fin m // k ∈ A} × Equiv.Perm {k : Fin m // k ∉ A} →
      Equiv.Perm (Fin m) := fun q =>
    (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr (q.1.trans e1) (q.2.trans e2)).trans (Equiv.sumCompl (· ∈ B)))
  have hmkP_in : ∀ q (k : Fin m) (hk : k ∈ A), mkP q k = (e1 (q.1 ⟨k, hk⟩)).val := by
    intro q k hk
    dsimp [mkP]
    have h1 : (Equiv.sumCompl (· ∈ A)).symm k = Sum.inl ⟨k, hk⟩ := by
      apply (Equiv.sumCompl (· ∈ A)).injective
      simp [Equiv.sumCompl, hk]
    rw [h1]
    rfl
  have hmkP_out : ∀ q (k : Fin m) (hk : k ∉ A), mkP q k = (e2 (q.2 ⟨k, hk⟩)).val := by
    intro q k hk
    dsimp [mkP]
    have h1 : (Equiv.sumCompl (· ∈ A)).symm k = Sum.inr ⟨k, hk⟩ := by
      apply (Equiv.sumCompl (· ∈ A)).injective
      simp [Equiv.sumCompl, hk]
    rw [h1]
    rfl
  have hbij :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => ∀ k, p k ∈ B ↔ k ∈ A)).card =
      (Finset.univ : Finset (Equiv.Perm {k : Fin m // k ∈ A} ×
        Equiv.Perm {k : Fin m // k ∉ A})).card := by
    symm
    refine Finset.card_bij (fun q _ => mkP q) ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro k
      by_cases hk : k ∈ A
      · rw [hmkP_in q k hk]
        simp [hk, (e1 (q.1 ⟨k, hk⟩)).property]
      · rw [hmkP_out q k hk]
        simp [hk, (e2 (q.2 ⟨k, hk⟩)).property]
    · intro q1 _ q2 _ heq
      apply Prod.ext
      · apply Equiv.ext
        rintro ⟨k, hk⟩
        have h1 := congrFun (congrArg Equiv.toFun heq) k
        dsimp at h1
        rw [hmkP_in q1 k hk, hmkP_in q2 k hk] at h1
        exact e1.injective (Subtype.ext h1)
      · apply Equiv.ext
        rintro ⟨k, hk⟩
        have h1 := congrFun (congrArg Equiv.toFun heq) k
        dsimp at h1
        rw [hmkP_out q1 k hk, hmkP_out q2 k hk] at h1
        exact e2.injective (Subtype.ext h1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let f1 : {k : Fin m // k ∈ A} → {k : Fin m // k ∈ A} :=
        fun x => e1.symm ⟨p x.1, (hp x.1).mpr x.2⟩
      let f2 : {k : Fin m // k ∉ A} → {k : Fin m // k ∉ A} :=
        fun x => e2.symm ⟨p x.1, fun h => x.2 ((hp x.1).mp h)⟩
      have hf1 : Function.Injective f1 := by
        intro x1 x2 h
        have h1 := e1.symm.injective h
        have h2 : p x1.1 = p x2.1 := congrArg Subtype.val h1
        exact Subtype.ext (p.injective h2)
      have hf2 : Function.Injective f2 := by
        intro x1 x2 h
        have h1 := e2.symm.injective h
        have h2 : p x1.1 = p x2.1 := congrArg Subtype.val h1
        exact Subtype.ext (p.injective h2)
      let q1 : Equiv.Perm {k : Fin m // k ∈ A} :=
        Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1)
      let q2 : Equiv.Perm {k : Fin m // k ∉ A} :=
        Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2)
      refine ⟨(q1, q2), Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro k
      by_cases hk : k ∈ A
      · rw [hmkP_in (q1, q2) k hk]
        change (e1 (f1 ⟨k, hk⟩)).val = p k
        dsimp [f1]
        simp
      · rw [hmkP_out (q1, q2) k hk]
        change (e2 (f2 ⟨k, hk⟩)).val = p k
        dsimp [f2]
        simp
  rw [hbij]
  have hA' : (Finset.univ.filter (fun k : Fin m => k ∈ A)).card = A.card := by
    congr 1; ext k; simp
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_subtype,
    hAc_card, hA']

private lemma card_perm_fix1 {n : Nat} (i0 j0 : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = j0)).card = (n - 1).factorial := by
  have heq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i0 = j0) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ k, σ k ∈ ({j0} : Finset (Fin n)) ↔ k ∈ ({i0} : Finset (Fin n))) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h k
      constructor
      · intro hk; exact σ.injective (hk.trans h.symm)
      · rintro rfl; exact h
    · intro h; exact (h i0).mpr rfl
  rw [heq, card_perm_pres_finset {i0} {j0} (by simp)]
  simp

private lemma card_perm_fix2 {n : Nat} (i1 i2 j1 j2 : Fin n) (hi : i1 ≠ i2) (hj : j1 ≠ j2) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2)).card =
      (n - 2).factorial := by
  let A : Finset (Fin n) := {i1, i2}
  let B : Finset (Fin n) := {j1, j2}
  have hAcard : A.card = 2 := Finset.card_pair hi
  have hBcard : B.card = 2 := Finset.card_pair hj
  let S1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2)
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = j2 ∧ σ i2 = j1)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hj (h1.1.symm.trans h2.1)
  have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ k, σ k ∈ B ↔ k ∈ A) = S1 ∪ S2 := by
    ext σ
    simp only [S1, S2, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := (h i1).mpr (Or.inl rfl)
      have h2 := (h i2).mpr (Or.inr rfl)
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (σ.injective (h1a.trans h2a.symm)) hi
      · left; exact ⟨h1a, h2b⟩
      · right; exact ⟨h1b, h2a⟩
      · exact absurd (σ.injective (h1b.trans h2b.symm)) hi
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) k
      · constructor
        · rintro (hk | hk)
          · left; exact σ.injective (hk.trans h1.symm)
          · right; exact σ.injective (hk.trans h2.symm)
        · rintro (rfl | rfl)
          · left; exact h1
          · right; exact h2
      · constructor
        · rintro (hk | hk)
          · right; exact σ.injective (hk.trans h2.symm)
          · left; exact σ.injective (hk.trans h1.symm)
        · rintro (rfl | rfl)
          · right; exact h1
          · left; exact h2
  have heq_card : S1.card = S2.card := by
    refine Finset.card_bij (fun σ _ => σ * Equiv.swap i1 i2) ?_ ?_ ?_
    · intro σ hσ
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hσ.2], by simp [hσ.1]⟩
    · intro σ1 _ σ2 _ h
      exact mul_right_cancel h
    · intro σ hσ
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨σ * Equiv.swap i1 i2, ⟨by simp [hσ.2], by simp [hσ.1]⟩, ?_⟩
      simp [mul_assoc]
  have htot := card_perm_pres_finset A B (hAcard.trans hBcard.symm)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard, ← heq_card] at htot
  have h2f : Nat.factorial 2 = 2 := by decide
  rw [h2f] at htot
  change S1.card = (n - 2).factorial
  omega

private lemma card_even_of_fpf_invol {n : Nat} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (hmem : ∀ i ∈ S, τ i ∈ S) (hne : ∀ i ∈ S, τ i ≠ i) (hinv : ∀ i ∈ S, τ (τ i) = i) :
    S.card % 2 = 0 := by
  let Slt := S.filter (fun i => i < τ i)
  let Sgt := S.filter (fun i => τ i < i)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl i)
  have hunion : S = Slt ∪ Sgt := by
    ext i
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      rcases lt_or_gt_of_ne (hne i hi) with h | h
      · right; exact ⟨hi, h⟩
      · left; exact ⟨hi, h⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hbij : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
    · intro i hi
      simp only [Slt, Sgt, Finset.mem_filter] at hi ⊢
      exact ⟨hmem i hi.1, by rw [hinv i hi.1]; exact hi.2⟩
    · intro i1 _ i2 _ h; exact τ.injective h
    · intro i hi
      simp only [Slt, Sgt, Finset.mem_filter] at hi ⊢
      refine ⟨τ i, ⟨hmem i hi.1, by rw [hinv i hi.1]; exact hi.2⟩, hinv i hi.1⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hbij]
  omega

private lemma hitsOf_even_of_good {n : Nat} (P : Finset (Fin n × Fin n))
    (σ : Equiv.Perm (Fin n)) (hg : goodOf P σ) :
    hitsOf P σ % 2 = 0 := by
  rcases hg with ⟨τ, hτ⟩
  refine card_even_of_fpf_invol (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)) τ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hτ i).2.2.1.mp hi
  · intro i _; exact (hτ i).1
  · intro i _; exact (hτ i).2.1

private lemma row_dist_bound {n : Nat} (P : Finset (Fin n × Fin n))
    (i1 i2 : Fin n) (hne : i1 ≠ i2) :
    let d := (Finset.univ.filter (fun j : Fin n => ¬ ((i1, j) ∈ P ↔ (i2, j) ∈ P))).card
    d * (n - d) * (n - 2).factorial ≤ badCount P := by
  intro d
  let Δ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => ¬ ((i1, j) ∈ P ↔ (i2, j) ∈ P))
  let Δc : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (i1, j) ∈ P ↔ (i2, j) ∈ P)
  have hΔc_card : Δc.card = n - d := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n => (i1, j) ∈ P ↔ (i2, j) ∈ P)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change Δc.card + d = n at h
    omega
  let T : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ i1 ∈ Δ) ↔ (σ i2 ∉ Δ))
  let swap12 : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun σ => σ * Equiv.swap i1 i2
  have hT_card : T.card = 2 * d * (n - d) * (n - 2).factorial := by
    let Pairs : Finset (Fin n × Fin n) := (Δ ×ˢ Δc) ∪ (Δc ×ˢ Δ)
    have hdisjP : Disjoint (Δ ×ˢ Δc) (Δc ×ˢ Δ) := by
      rw [Finset.disjoint_left]
      rintro ⟨j1, j2⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.1 h2.1
    have hPairs_card : Pairs.card = 2 * d * (n - d) := by
      rw [Finset.card_union_of_disjoint hdisjP, Finset.card_product, Finset.card_product, hΔc_card]
      change d * (n - d) + (n - d) * d = 2 * d * (n - d)
      ring
    have hmaps : ∀ σ ∈ T, (σ i1, σ i2) ∈ Pairs := by
      intro σ hσ
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      by_cases h1 : σ i1 ∈ Δ
      · left
        have h2 : σ i2 ∉ Δ := hσ.mp h1
        refine ⟨h1, ?_⟩
        simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h2 ⊢
        exact h2
      · right
        have h2 : σ i2 ∈ Δ := by
          by_contra h2n
          exact h1 (hσ.mpr h2n)
        refine ⟨?_, h2⟩
        simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 ⊢
        exact h1
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    have hterm : ∀ p ∈ Pairs,
        (T.filter (fun σ => (σ i1, σ i2) = p)).card = (n - 2).factorial := by
      rintro ⟨j1, j2⟩ hp
      have hjne : j1 ≠ j2 := by
        intro heq; subst heq
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hp
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h1 h2
        · simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
      have hfilt_eq : T.filter (fun σ => (σ i1, σ i2) = (j1, j2)) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2) := by
        ext σ
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · exact fun h => h.2
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1, h2⟩
          rw [h1, h2]
          rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hp
          rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
            simp [ha, hb]
          · simp only [Δ, Δc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
            simp [ha, hb]
      rw [hfilt_eq, card_perm_fix2 i1 i2 j1 j2 hne hjne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hPairs_card]
  have hparity : ∀ σ ∈ T, hitsOf P (swap12 σ) % 2 ≠ hitsOf P σ % 2 := by
    intro σ hσ
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hsplit : ∀ π : Equiv.Perm (Fin n),
        hitsOf P π =
          (if (i1, π i1) ∈ P then 1 else 0) + (if (i2, π i2) ∈ P then 1 else 0) +
          ∑ i ∈ (Finset.univ.erase i1).erase i2, if (i, π i) ∈ P then 1 else 0 := by
      intro π
      dsimp [hitsOf]
      rw [Finset.card_filter]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
      have hi2m : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩
      rw [← Finset.add_sum_erase _ _ hi2m]
      omega
    have hrest :
        (∑ i ∈ (Finset.univ.erase i1).erase i2, if (i, swap12 σ i) ∈ P then 1 else 0) =
        ∑ i ∈ (Finset.univ.erase i1).erase i2, if (i, σ i) ∈ P then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      have hsw : swap12 σ i = σ i := by
        dsimp [swap12]
        rw [Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]
      rw [hsw]
    rw [hsplit (swap12 σ), hsplit σ, hrest]
    have hs1 : swap12 σ i1 = σ i2 := by simp [swap12]
    have hs2 : swap12 σ i2 = σ i1 := by simp [swap12]
    rw [hs1, hs2]
    by_cases h1 : σ i1 ∈ Δ
    · have h2 : σ i2 ∉ Δ := hσ.mp h1
      simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
      by_cases p11 : (i1, σ i1) ∈ P <;> by_cases p21 : (i2, σ i1) ∈ P <;>
        by_cases p12 : (i1, σ i2) ∈ P <;> by_cases p22 : (i2, σ i2) ∈ P <;>
        simp [p11, p21, p12, p22] at h1 h2 ⊢ <;> omega
    · have h2 : σ i2 ∈ Δ := by
        by_contra h2n; exact h1 (hσ.mpr h2n)
      simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
      by_cases p11 : (i1, σ i1) ∈ P <;> by_cases p21 : (i2, σ i1) ∈ P <;>
        by_cases p12 : (i1, σ i2) ∈ P <;> by_cases p22 : (i2, σ i2) ∈ P <;>
        simp [p11, p21, p12, p22] at h1 h2 ⊢ <;> omega
  have hgood_le_bad : (T.filter (goodOf P)).card ≤ (T.filter (fun σ => ¬ goodOf P σ)).card := by
    refine Finset.card_le_card_of_injOn swap12 ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have hs1 : swap12 σ i1 = σ i2 := by simp [swap12]
        have hs2 : swap12 σ i2 = σ i1 := by simp [swap12]
        rw [hs1, hs2]
        tauto
      · intro hgood_sw
        have he1 := hitsOf_even_of_good P σ hσ.2
        have he2 := hitsOf_even_of_good P (swap12 σ) hgood_sw
        exact hparity σ hσ.1 (he2.trans he1.symm)
    · intro σ1 _ σ2 _ h
      exact mul_right_cancel h
  have hpart := Finset.card_filter_add_card_filter_not (s := T) (p := goodOf P)
  have hbad_le : (T.filter (fun σ => ¬ goodOf P σ)).card ≤ badCount P := by
    dsimp [badCount]
    refine Finset.card_le_card ?_
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ.2
  rw [hT_card] at hpart
  have h2le : 2 * (d * (n - d) * (n - 2).factorial) ≤ 2 * badCount P := by
    have heq : 2 * d * (n - d) * (n - 2).factorial = 2 * (d * (n - d) * (n - 2).factorial) := by ring
    omega
  omega

private noncomputable def transposeP {n : Nat} (P : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  P.image Prod.swap

private lemma mem_transposeP {n : Nat} (P : Finset (Fin n × Fin n)) (i j : Fin n) :
    (i, j) ∈ transposeP P ↔ (j, i) ∈ P := by
  simp only [transposeP, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
  · intro h; exact ⟨j, i, h, rfl, rfl⟩

private lemma goodOf_transpose {n : Nat} (P : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n)) :
    goodOf (transposeP P) σ⁻¹ ↔ goodOf P σ := by
  have hfwd : ∀ (Q : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)),
      goodOf Q π → goodOf (transposeP Q) π⁻¹ := by
    intro Q π ⟨τ, hτ⟩
    refine ⟨π * τ * π⁻¹, ?_⟩
    intro j
    let i := π⁻¹ j
    have hij : π i = j := by simp [i]
    have hτi := hτ i
    have hττi := hτ (τ i)
    have hmul : (π * τ * π⁻¹) j = π (τ i) := by simp [i]
    have hmul2 : (π * τ * π⁻¹) ((π * τ * π⁻¹) j) = j := by
      rw [hmul]
      change π (τ (π⁻¹ (π (τ i)))) = j
      simp [hτi.2.1, hij]
    refine ⟨?_, hmul2, ?_, ?_⟩
    · rw [hmul]
      intro heq
      exact hτi.1 (π.injective (heq.trans hij.symm))
    · rw [hmul, mem_transposeP, mem_transposeP]
      have h1 : π⁻¹ (π (τ i)) = τ i := by simp
      have h0 : π⁻¹ (π i) = i := by simp
      rw [h1, ← hij, h0]
      exact hτi.2.2.1
    · rw [hmul, mem_transposeP, mem_transposeP]
      have h1 : π⁻¹ (π (τ i)) = τ i := by simp
      have h0 : π⁻¹ (π i) = i := by simp
      rw [h1, ← hij, h0]
      have h2 := hτi.2.2.1
      have h3 := hττi.2.2.2
      rw [hτi.2.1] at h3
      by_cases a : (i, π i) ∈ Q <;> by_cases b : (τ i, π (τ i)) ∈ Q <;> by_cases c : (τ i, π i) ∈ Q <;>
        simp_all
  constructor
  · intro h
    have h1 := hfwd (transposeP P) σ⁻¹ h
    have hinv : (σ⁻¹)⁻¹ = σ := inv_inv σ
    have htr : transposeP (transposeP P) = P := by
      ext ⟨i, j⟩; rw [mem_transposeP, mem_transposeP]
    rwa [hinv, htr] at h1
  · exact hfwd P σ

private lemma badCount_transpose {n : Nat} (P : Finset (Fin n × Fin n)) :
    badCount (transposeP P) = badCount P := by
  dsimp [badCount]
  refine Finset.card_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro h
    exact hσ ((goodOf_transpose P σ⁻¹).mpr (by simpa using h))
  · intro σ1 _ σ2 _ h; exact inv_inj.mp h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨σ⁻¹, ?_, inv_inv σ⟩
    intro h
    exact hσ ((goodOf_transpose P σ).mp h)

private lemma col_dist_bound {n : Nat} (P : Finset (Fin n × Fin n))
    (j1 j2 : Fin n) (hne : j1 ≠ j2) :
    let d := (Finset.univ.filter (fun i : Fin n => ¬ ((i, j1) ∈ P ↔ (i, j2) ∈ P))).card
    d * (n - d) * (n - 2).factorial ≤ badCount P := by
  intro d
  have h := row_dist_bound (transposeP P) j1 j2 hne
  rw [badCount_transpose] at h
  have hd_eq : (Finset.univ.filter (fun i : Fin n => ¬ ((j1, i) ∈ transposeP P ↔ (j2, i) ∈ transposeP P))).card = d := by
    congr 1; ext i; simp [mem_transposeP]
  rwa [hd_eq] at h

private lemma prop_xor_case1 {a b c d e : Prop}
    (h1 : ¬ (a ↔ (b ↔ c))) (h2 : d ↔ (e ↔ c)) : ¬ ((a ↔ b) ↔ (d ↔ e)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;> simp_all

private lemma prop_xor_case2 {a b c d e : Prop}
    (h1 : a ↔ (b ↔ c)) (h2 : ¬ (d ↔ (e ↔ c))) : ¬ ((a ↔ b) ↔ (d ↔ e)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;> simp_all

private lemma prop_xor_case3 {a b c d e : Prop}
    (h1 : a ↔ (b ↔ c)) (h2 : d ↔ (e ↔ c)) : (a ↔ b) ↔ (d ↔ e) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;> simp_all

private lemma prop_iff_same {a b c d : Prop} (h : b ↔ d) :
    (¬ (a ↔ c)) ↔ ¬ ((a ↔ b) ↔ (c ↔ d)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

private lemma prop_iff_diff {a b c d : Prop} (h : ¬ (b ↔ d)) :
    (a ↔ c) ↔ ¬ ((a ↔ b) ↔ (c ↔ d)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

private lemma prop_col_same {a b r c1 c2 : Prop} (h2 : b ↔ (r ↔ c2)) (hs : c1 ↔ c2) :
    (¬ (a ↔ b)) ↔ ¬ (a ↔ (r ↔ c1)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hr : r <;> by_cases hc1 : c1 <;> by_cases hc2 : c2 <;> simp_all

private lemma prop_col_diff {a b r c1 c2 : Prop} (h2 : b ↔ (r ↔ c2)) (hd : ¬ (c1 ↔ c2)) :
    (a ↔ b) ↔ ¬ (a ↔ (r ↔ c1)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hr : r <;> by_cases hc1 : c1 <;> by_cases hc2 : c2 <;> simp_all

private lemma prop_opp_good {r1 r2 c1 c2 : Prop}
    (hr : r1 ↔ ¬ r2) (hc : c1 ↔ ¬ c2) :
    ((r1 ↔ c1) ↔ (r2 ↔ c2)) ∧ ((r1 ↔ c1) ↔ ¬ (r1 ↔ c2)) := by
  by_cases r1 <;> by_cases r2 <;> by_cases c1 <;> by_cases c2 <;> simp_all

private lemma prop_c1_flip {p r c0 c1 : Prop}
    (hx : ¬ (p ↔ (r ↔ c1))) (hj : ¬ (p ↔ (r ↔ c0))) (hc : c1 ↔ ¬ c0) : False := by
  by_cases p <;> by_cases r <;> by_cases c0 <;> by_cases c1 <;> simp_all

private lemma prop_c1_same {p r c0 c1 : Prop}
    (hx : ¬ (p ↔ (r ↔ c1))) (hj : p ↔ (r ↔ c0)) (hc : c1 ↔ c0) : False := by
  by_cases p <;> by_cases r <;> by_cases c0 <;> by_cases c1 <;> simp_all

private lemma prop_iff_not_of_not_iff {a b : Prop} (h : ¬ (a ↔ b)) : a ↔ ¬ b := by
  by_cases a <;> by_cases b <;> simp_all

private lemma prop_iff_of_not_xor {a b : Prop} (h : ¬ (a ↔ ¬ b)) : a ↔ b := by
  by_cases a <;> by_cases b <;> simp_all

private lemma prop_iff_of_not_iff_not {a b c : Prop} (h1 : ¬ (a ↔ b)) (h2 : b ↔ ¬ c) : a ↔ c := by
  by_cases a <;> by_cases b <;> by_cases c <;> simp_all

private lemma prop_col_of_opp {r c1 c2 c3 : Prop}
    (h2 : (r ↔ c1) ↔ ¬ (r ↔ c2)) (ho : c1 ↔ ¬ c3) : c2 ↔ c3 := by
  by_cases r <;> by_cases c1 <;> by_cases c2 <;> by_cases c3 <;> simp_all

private lemma prop_contra_hit {r c1 c2 : Prop}
    (h2 : (r ↔ c1) ↔ ¬ ¬ (r ↔ c2)) (ho : c1 ↔ ¬ c2) : False := by
  by_cases r <;> by_cases c1 <;> by_cases c2 <;> simp_all

private lemma structure_of_small_dists {n : Nat} (hn : 6 ≤ n) (P : Finset (Fin n × Fin n))
    (hrow : ∀ i1 i2 : Fin n, i1 ≠ i2 →
      let d := (Finset.univ.filter (fun j : Fin n => ¬ ((i1, j) ∈ P ↔ (i2, j) ∈ P))).card
      d ≤ 1 ∨ n - 1 ≤ d)
    (hcol : ∀ j1 j2 : Fin n, j1 ≠ j2 →
      let d := (Finset.univ.filter (fun i : Fin n => ¬ ((i, j1) ∈ P ↔ (i, j2) ∈ P))).card
      d ≤ 1 ∨ n - 1 ≤ d) :
    ∃ R C : Finset (Fin n), errCount P R C ≤ 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let C0 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => (i0, j) ∈ P)
  let d0 : Fin n → Nat := fun i =>
    (Finset.univ.filter (fun j : Fin n => ¬ ((i, j) ∈ P ↔ (i0, j) ∈ P))).card
  have hd0_small : ∀ i : Fin n, d0 i ≤ 1 ∨ n - 1 ≤ d0 i := by
    intro i
    by_cases hi : i = i0
    · left; subst hi; simp [d0]
    · exact hrow i i0 hi
  let R0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => d0 i ≤ 1)
  let errRow : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun j : Fin n => ¬ ((i, j) ∈ P ↔ (i ∈ R0 ↔ j ∈ C0)))
  have herrRow_le1 : ∀ i : Fin n, (errRow i).card ≤ 1 := by
    intro i
    by_cases h1 : d0 i ≤ 1
    · have heq : errRow i = Finset.univ.filter (fun j : Fin n => ¬ ((i, j) ∈ P ↔ (i0, j) ∈ P)) := by
        ext j; simp [errRow, R0, C0, h1]
      rw [heq]; exact h1
    · have hge : n - 1 ≤ d0 i := (hd0_small i).resolve_left h1
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun j : Fin n => ¬ ((i, j) ∈ P ↔ (i0, j) ∈ P))
      rw [Finset.card_univ, Fintype.card_fin] at hcomp
      have heq : errRow i = Finset.univ.filter (fun j : Fin n => ¬ ¬ ((i, j) ∈ P ↔ (i0, j) ∈ P)) := by
        ext j
        simp only [errRow, R0, C0, Finset.mem_filter, Finset.mem_univ, true_and, h1, false_iff]
        by_cases hA : (i, j) ∈ P <;> by_cases hB : (i0, j) ∈ P <;> simp [hA, hB]
      rw [heq]
      change (Finset.univ.filter (fun j : Fin n => ¬ ¬ ((i, j) ∈ P ↔ (i0, j) ∈ P))).card ≤ 1
      dsimp [d0] at hge
      omega
  have herrRow_i0 : errRow i0 = ∅ := by
    ext j
    have hi0R : i0 ∈ R0 := by simp [R0, d0]
    simp [errRow, C0, hi0R]
  have herrCount_eq : ∀ R C : Finset (Fin n),
      errCount P R C = ∑ i : Fin n,
        (Finset.univ.filter (fun j : Fin n => ¬ ((i, j) ∈ P ↔ (i ∈ R ↔ j ∈ C)))).card := by
    intro R C
    dsimp [errCount]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_filter]
  let DefRows : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (errRow i).Nonempty)
  by_cases hDef_emp : DefRows = ∅
  · refine ⟨R0, C0, ?_⟩
    rw [herrCount_eq]
    have h0 : ∀ i : Fin n, (errRow i).card = 0 := by
      intro i
      by_contra hnz
      have hne : (errRow i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
      have hm : i ∈ DefRows := by simp [DefRows, hne]
      rw [hDef_emp] at hm
      exact Finset.notMem_empty i hm
    have hsum0 : ∑ i : Fin n, (errRow i).card = 0 := Finset.sum_eq_zero (fun i _ => h0 i)
    change ∑ i : Fin n, (errRow i).card ≤ 1
    omega
  · rcases Finset.nonempty_iff_ne_empty.mpr hDef_emp with ⟨i1, hi1⟩
    simp only [DefRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    rcases hi1 with ⟨jStar, hjStar⟩
    have hsame_col : ∀ i : Fin n, ∀ j ∈ errRow i, j = jStar := by
      intro i j hj
      by_contra hne_j
      have hne_i : i ≠ i1 := by
        intro heq; subst heq
        have h2 : ({j, jStar} : Finset (Fin n)) ⊆ errRow i := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair hne_j] at hle
        have := herrRow_le1 i
        omega
      have herr_i : errRow i = {j} := by
        have hle := herrRow_le1 i
        have h1 : 1 ≤ (errRow i).card := Finset.card_pos.mpr ⟨j, hj⟩
        have hcard1 : (errRow i).card = 1 := by omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
        rw [ha] at hj ⊢
        rw [Finset.mem_singleton] at hj
        rw [hj]
      have herr_i1 : errRow i1 = {jStar} := by
        have hle := herrRow_le1 i1
        have h1 : 1 ≤ (errRow i1).card := Finset.card_pos.mpr ⟨jStar, hjStar⟩
        have hcard1 : (errRow i1).card = 1 := by omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
        rw [ha] at hjStar ⊢
        rw [Finset.mem_singleton] at hjStar
        rw [hjStar]
      have hnorm_diff : ∀ x : Fin n,
          ¬ (((i, x) ∈ P ↔ i ∈ R0) ↔ ((i1, x) ∈ P ↔ i1 ∈ R0)) ↔ (x = j ∨ x = jStar) := by
        intro x
        have hx1 : ¬ ((i, x) ∈ P ↔ (i ∈ R0 ↔ x ∈ C0)) ↔ x = j := by
          have : x ∈ errRow i ↔ x = j := by rw [herr_i, Finset.mem_singleton]
          simpa [errRow] using this
        have hx2 : ¬ ((i1, x) ∈ P ↔ (i1 ∈ R0 ↔ x ∈ C0)) ↔ x = jStar := by
          have : x ∈ errRow i1 ↔ x = jStar := by rw [herr_i1, Finset.mem_singleton]
          simpa [errRow] using this
        by_cases hxj : x = j
        · subst hxj
          have hne' : x ≠ jStar := hne_j
          have a1 : ¬ ((i, x) ∈ P ↔ (i ∈ R0 ↔ x ∈ C0)) := hx1.mpr rfl
          have a2 : (i1, x) ∈ P ↔ (i1 ∈ R0 ↔ x ∈ C0) := by
            by_contra hc; exact hne' (hx2.mp hc)
          simp only [true_or, iff_true]
          exact prop_xor_case1 a1 a2
        · by_cases hxs : x = jStar
          · subst hxs
            have a1 : (i, x) ∈ P ↔ (i ∈ R0 ↔ x ∈ C0) := by
              by_contra hc; exact hxj (hx1.mp hc)
            have a2 : ¬ ((i1, x) ∈ P ↔ (i1 ∈ R0 ↔ x ∈ C0)) := hx2.mpr rfl
            simp only [or_true, iff_true]
            exact prop_xor_case2 a1 a2
          · have a1 : (i, x) ∈ P ↔ (i ∈ R0 ↔ x ∈ C0) := by
              by_contra hc; exact hxj (hx1.mp hc)
            have a2 : (i1, x) ∈ P ↔ (i1 ∈ R0 ↔ x ∈ C0) := by
              by_contra hc; exact hxs (hx2.mp hc)
            simp only [hxj, hxs, or_self, iff_false, not_not]
            exact prop_xor_case3 a1 a2
      have hdist_r := hrow i i1 hne_i
      by_cases hsameR : i ∈ R0 ↔ i1 ∈ R0
      · have hfilt : Finset.univ.filter (fun x : Fin n => ¬ ((i, x) ∈ P ↔ (i1, x) ∈ P)) = {j, jStar} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [← hnorm_diff x]
          exact prop_iff_same hsameR
        rw [hfilt, Finset.card_pair hne_j] at hdist_r
        omega
      · have hfilt : Finset.univ.filter (fun x : Fin n => ((i, x) ∈ P ↔ (i1, x) ∈ P)) = {j, jStar} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rw [← hnorm_diff x]
          exact prop_iff_diff hsameR
        have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun x : Fin n => (i, x) ∈ P ↔ (i1, x) ∈ P)
        rw [hfilt, Finset.card_pair hne_j, Finset.card_univ, Fintype.card_fin] at hcomp
        dsimp only at hdist_r
        omega
    have hDef_card_cases : DefRows.card = 1 ∨ DefRows.card = n - 1 := by
      have hex_j2 : ∃ j2 : Fin n, j2 ≠ jStar := by
        by_cases h0 : jStar = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      rcases hex_j2 with ⟨j2, hj2_ne⟩
      have hj2_clean : ∀ i : Fin n, (i, j2) ∈ P ↔ (i ∈ R0 ↔ j2 ∈ C0) := by
        intro i
        by_contra hc
        have hm : j2 ∈ errRow i := by simp [errRow, hc]
        exact hj2_ne (hsame_col i j2 hm)
      have hjStar_iff : ∀ i : Fin n, i ∈ DefRows ↔ ¬ ((i, jStar) ∈ P ↔ (i ∈ R0 ↔ jStar ∈ C0)) := by
        intro i
        simp only [DefRows, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          have hjeq := hsame_col i j hj
          subst hjeq
          simpa [errRow] using hj
        · intro hc
          exact ⟨jStar, by simp [errRow, hc]⟩
      have hcol_d := hcol jStar j2 hj2_ne.symm
      have hi0_notDef : i0 ∉ DefRows := by
        simp [DefRows, herrRow_i0]
      have hDef_pos : 1 ≤ DefRows.card := Finset.card_pos.mpr ⟨i1, by simp [DefRows]; exact ⟨jStar, hjStar⟩⟩
      have hDef_le : DefRows.card ≤ n - 1 := by
        have hsub : DefRows ⊆ Finset.univ.erase i0 := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨fun heq => hi0_notDef (heq ▸ hi), Finset.mem_univ i⟩
        calc DefRows.card ≤ (Finset.univ.erase i0).card := Finset.card_le_card hsub
          _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      by_cases hsameC : jStar ∈ C0 ↔ j2 ∈ C0
      · have hfilt : Finset.univ.filter (fun i : Fin n => ¬ ((i, jStar) ∈ P ↔ (i, j2) ∈ P)) = DefRows := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjStar_iff i]
          exact prop_col_same (hj2_clean i) hsameC
        rw [hfilt] at hcol_d
        omega
      · have hfilt : Finset.univ.filter (fun i : Fin n => (i, jStar) ∈ P ↔ (i, j2) ∈ P) = DefRows := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hjStar_iff i]
          exact prop_col_diff (hj2_clean i) hsameC
        have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n => (i, jStar) ∈ P ↔ (i, j2) ∈ P)
        rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcomp
        dsimp only at hcol_d
        omega
    rcases hDef_card_cases with hcard1 | hcard_nm1
    · refine ⟨R0, C0, ?_⟩
      rw [herrCount_eq]
      have hle_ind : ∀ i : Fin n, (errRow i).card ≤ if i ∈ DefRows then 1 else 0 := by
        intro i
        by_cases hi : i ∈ DefRows
        · simp only [hi, ↓reduceIte]; exact herrRow_le1 i
        · simp only [hi, ↓reduceIte]
          simp only [DefRows, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.not_nonempty_iff_eq_empty] at hi
          simp [hi]
      calc ∑ i : Fin n, (errRow i).card
          ≤ ∑ i : Fin n, if i ∈ DefRows then 1 else 0 := Finset.sum_le_sum (fun i _ => hle_ind i)
        _ = DefRows.card := by rw [← Finset.card_filter]; congr 1; ext i; simp
        _ = 1 := hcard1
    · let C1 : Finset (Fin n) := if jStar ∈ C0 then C0.erase jStar else insert jStar C0
      have hC1_iff : ∀ j : Fin n, j ∈ C1 ↔ (if j = jStar then j ∉ C0 else j ∈ C0) := by
        intro j
        by_cases hj : j = jStar
        · subst hj
          dsimp [C1]
          by_cases h : j ∈ C0 <;> simp [h]
        · dsimp [C1]
          by_cases h : jStar ∈ C0 <;> simp [h, hj]
      have hDef_eq : DefRows = Finset.univ.erase i0 := by
        have hsub : DefRows ⊆ Finset.univ.erase i0 := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
          intro heq; subst heq
          simp [DefRows, herrRow_i0] at hi
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin, hcard_nm1]
      refine ⟨R0, C1, ?_⟩
      have hsub_single :
          Finset.univ.filter (fun x : Fin n × Fin n => ¬ (x ∈ P ↔ (x.1 ∈ R0 ↔ x.2 ∈ C1))) ⊆ {(i0, jStar)} := by
        rintro ⟨i, j⟩ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq] at hx ⊢
        by_cases hj : j = jStar
        · subst hj
          refine ⟨?_, rfl⟩
          by_contra hi0
          have hiDef : i ∈ DefRows := by rw [hDef_eq]; exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
          simp only [DefRows, Finset.mem_filter, Finset.mem_univ, true_and] at hiDef
          rcases hiDef with ⟨j', hj'⟩
          have hjeq := hsame_col i j' hj'
          subst hjeq
          simp only [errRow, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          have hC1s := hC1_iff j'
          simp only [↓reduceIte] at hC1s
          exact prop_c1_flip hx hj' hC1s
        · exfalso
          have hC1j := hC1_iff j
          simp only [hj, ↓reduceIte] at hC1j
          have hno : j ∉ errRow i := fun hm => hj (hsame_col i j hm)
          simp only [errRow, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hno
          exact prop_c1_same hx hno hC1j
      calc errCount P R0 C1 ≤ ({(i0, jStar)} : Finset (Fin n × Fin n)).card := Finset.card_le_card hsub_single
        _ = 1 := by simp

private lemma balanced_of_err_le1_and_good {q : Nat} (P : Finset (Fin (2 * q) × Fin (2 * q)))
    (R C : Finset (Fin (2 * q))) (herr : errCount P R C ≤ 1)
    (σ : Equiv.Perm (Fin (2 * q))) (hg : goodOf P σ) :
    R.card = q ∧ C.card = q := by
  have hR_of : ∀ (Q : Finset (Fin (2 * q) × Fin (2 * q))) (R' C' : Finset (Fin (2 * q))),
      errCount Q R' C' ≤ 1 → ∀ π : Equiv.Perm (Fin (2 * q)), goodOf Q π → R'.card = q := by
    intro Q R' C' herr' π ⟨τ, hτ⟩
    have hflipR : ∀ i : Fin (2 * q), i ∈ R' ↔ τ i ∉ R' := by
      intro i
      by_contra hsame
      have hiff : i ∈ R' ↔ τ i ∈ R' := by tauto
      let v := τ i
      let j1 := π i
      let j2 := π v
      have hne_j : j1 ≠ j2 := fun h => (hτ i).1 (π.injective h).symm
      have hdis1 : ¬ ((i, j1) ∈ Q ↔ (v, j1) ∈ Q) := by
        have h1 := (hτ i).2.2.1
        have h2 := (hτ v).2.2.2
        rw [(hτ i).2.1] at h2
        tauto
      have hdis2 : ¬ ((i, j2) ∈ Q ↔ (v, j2) ∈ Q) := by
        have h1 := (hτ i).2.2.1
        have h2 := (hτ i).2.2.2
        tauto
      have hex1 : ∃ x ∈ Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
          ¬ (x ∈ Q ↔ (x.1 ∈ R' ↔ x.2 ∈ C'))), x.2 = j1 := by
        by_cases he : (i, j1) ∈ Q ↔ (i ∈ R' ↔ j1 ∈ C')
        · refine ⟨(v, j1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · exact ⟨(i, j1), by simp [he], rfl⟩
      have hex2 : ∃ x ∈ Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
          ¬ (x ∈ Q ↔ (x.1 ∈ R' ↔ x.2 ∈ C'))), x.2 = j2 := by
        by_cases he : (i, j2) ∈ Q ↔ (i ∈ R' ↔ j2 ∈ C')
        · refine ⟨(v, j2), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · exact ⟨(i, j2), by simp [he], rfl⟩
      rcases hex1 with ⟨x1, hx1, hx1j⟩
      rcases hex2 with ⟨x2, hx2, hx2j⟩
      have hxne : x1 ≠ x2 := fun h => hne_j (hx1j.symm.trans ((congrArg Prod.snd h).trans hx2j))
      have hsub : ({x1, x2} : Finset (Fin (2 * q) × Fin (2 * q))) ⊆
          Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) => ¬ (x ∈ Q ↔ (x.1 ∈ R' ↔ x.2 ∈ C'))) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2le := Finset.card_le_card hsub
      rw [Finset.card_pair hxne] at h2le
      dsimp [errCount] at herr'
      omega
    have hbij : R'.card = (Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R')).card := by
      refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hflipR i).mp hi
      · intro i1 _ i2 _ h; exact τ.injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨τ i, ?_, (hτ i).2.1⟩
        have h := hflipR (τ i)
        rw [(hτ i).2.1] at h
        exact h.mpr hi
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
      (p := fun i : Fin (2 * q) => i ∈ R')
    have hReq : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R')).card = R'.card := by
      congr 1; ext i; simp
    rw [hReq, ← hbij, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  refine ⟨hR_of P R C herr σ hg, ?_⟩
  have herrT : errCount (transposeP P) C R ≤ 1 := by
    have heq : errCount (transposeP P) C R = errCount P R C := by
      dsimp [errCount]
      refine Finset.card_bij (fun x _ => Prod.swap x) ?_ ?_ ?_
      · rintro ⟨j, i⟩ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_transposeP] at hx ⊢
        tauto
      · intro x1 _ x2 _ h; exact Prod.swap_injective h
      · rintro ⟨i, j⟩ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨(j, i), by simp [mem_transposeP]; tauto, rfl⟩
    rw [heq]; exact herr
  exact hR_of (transposeP P) C R herrT σ⁻¹ ((goodOf_transpose P σ).mpr hg)

private lemma exists_equiv_avoid {n : Nat} (S T : Finset (Fin n)) (hcard : S.card = T.card)
    (a b : Fin n) (hav : a ∈ S → b ∈ T → 2 ≤ S.card) :
    ∃ e : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T},
      ∀ x : {x : Fin n // x ∈ S}, x.1 = a → (e x).1 ≠ b := by
  have hct : Fintype.card {x : Fin n // x ∈ S} = Fintype.card {y : Fin n // y ∈ T} := by
    simp [Fintype.card_subtype, hcard]
  let e0 : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} := Fintype.equivOfCardEq hct
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ T
    · by_cases hit : (e0 ⟨a, ha⟩).1 = b
      · have h2 : 1 < S.card := by have := hav ha hb; omega
        have her_pos : 0 < (S.erase a).card := by
          rw [Finset.card_erase_of_mem ha]; omega
        rcases Finset.card_pos.mp her_pos with ⟨a', ha'm⟩
        rcases Finset.mem_erase.mp ha'm with ⟨ha'ne, ha'⟩
        let e1 : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} :=
          (Equiv.swap (⟨a, ha⟩ : {x // x ∈ S}) ⟨a', ha'⟩).trans e0
        refine ⟨e1, ?_⟩
        intro x hxa
        have hxeq : x = ⟨a, ha⟩ := Subtype.ext hxa
        subst hxeq
        dsimp [e1]
        rw [Equiv.swap_apply_left]
        intro hbad
        have heq := e0.injective (Subtype.ext (hbad.trans hit.symm))
        exact ha'ne (congrArg Subtype.val heq)
      · refine ⟨e0, ?_⟩
        intro x hxa
        have hxeq : x = ⟨a, ha⟩ := Subtype.ext hxa
        subst hxeq
        exact hit
    · refine ⟨e0, ?_⟩
      intro x _ heq
      exact hb (heq ▸ (e0 x).2)
  · refine ⟨e0, ?_⟩
    intro x hxa
    exact absurd (hxa ▸ x.2) ha

private lemma exists_opp_pairing {q : Nat} (R C : Finset (Fin (2 * q)))
    (hR : R.card = q) (hC : C.card = q) (σ : Equiv.Perm (Fin (2 * q)))
    (a b : Fin (2 * q))
    (hav : (a ∈ R ↔ b ∉ R) → (σ a ∈ C ↔ σ b ∉ C) →
      2 ≤ (Finset.univ.filter (fun i : Fin (2 * q) => (i ∈ R ↔ a ∈ R) ∧ (σ i ∈ C ↔ σ a ∈ C))).card) :
    ∃ τ : Equiv.Perm (Fin (2 * q)),
      τ a ≠ b ∧
      ∀ i : Fin (2 * q), τ i ≠ i ∧ τ (τ i) = i ∧ (i ∈ R ↔ τ i ∉ R) ∧ (σ i ∈ C ↔ σ (τ i) ∉ C) := by
  let Q11 := Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R ∧ σ i ∈ C)
  let Q00 := Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R ∧ σ i ∉ C)
  let Q10 := Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R ∧ σ i ∉ C)
  let Q01 := Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R ∧ σ i ∈ C)
  have hQ_R : Q11.card + Q10.card = q := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun i : Fin (2 * q) => σ i ∈ C)
    have h1 : R.filter (fun i => σ i ∈ C) = Q11 := by ext i; simp [Q11]
    have h2 : R.filter (fun i => σ i ∉ C) = Q10 := by ext i; simp [Q10]
    rw [h1, h2, hR] at h; exact h
  have hQ_C : Q11.card + Q01.card = q := by
    let Cpre := Finset.univ.filter (fun i : Fin (2 * q) => σ i ∈ C)
    have hCpre : Cpre.card = q := by
      have hbij : Cpre.card = C.card := by
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; simpa [Cpre] using hi
        · intro i1 _ i2 _ h; exact σ.injective h
        · intro j hj; exact ⟨σ.symm j, by simp [Cpre, hj], by simp⟩
      rw [hbij, hC]
    have h := Finset.card_filter_add_card_filter_not (s := Cpre) (p := fun i : Fin (2 * q) => i ∈ R)
    have h1 : Cpre.filter (fun i => i ∈ R) = Q11 := by ext i; simp [Cpre, Q11, and_comm]
    have h2 : Cpre.filter (fun i => i ∉ R) = Q01 := by ext i; simp [Cpre, Q01, and_comm]
    rw [h1, h2, hCpre] at h; exact h
  have hQ_Rc : Q01.card + Q00.card = q := by
    let Rc := Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R)
    have hRc : Rc.card = q := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
        (p := fun i : Fin (2 * q) => i ∈ R)
      have h1 : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R)).card = q := by
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R) = R := by ext i; simp
        rw [heq, hR]
      rw [h1, Finset.card_univ, Fintype.card_fin] at h
      dsimp [Rc]; omega
    have h := Finset.card_filter_add_card_filter_not (s := Rc) (p := fun i : Fin (2 * q) => σ i ∈ C)
    have h1 : Rc.filter (fun i => σ i ∈ C) = Q01 := by ext i; simp [Rc, Q01]
    have h2 : Rc.filter (fun i => σ i ∉ C) = Q00 := by ext i; simp [Rc, Q00]
    rw [h1, h2, hRc] at h; exact h
  have hcard1 : Q11.card = Q00.card := by omega
  have hcard2 : Q10.card = Q01.card := by omega
  have he1 : ∃ e1 : {x // x ∈ Q11} ≃ {y // y ∈ Q00},
      (∀ x : {x // x ∈ Q11}, x.1 = a → (e1 x).1 ≠ b) ∧
      (∀ y : {y // y ∈ Q00}, y.1 = a → (e1.symm y).1 ≠ b) := by
    by_cases ha : a ∈ Q11
    · rcases exists_equiv_avoid Q11 Q00 hcard1 a b (fun ha' hb' => by
        simp only [Q11, Q00, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
        have h := hav (by simp [ha'.1, hb'.1]) (by simp [ha'.2, hb'.2])
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => (i ∈ R ↔ a ∈ R) ∧ (σ i ∈ C ↔ σ a ∈ C)) = Q11 := by
          ext i; simp [Q11, ha'.1, ha'.2]
        rwa [heq] at h) with ⟨e1, he1a⟩
      refine ⟨e1, he1a, fun y hy => ?_⟩
      exfalso
      have ha1 := (Finset.mem_filter.mp ha).2.1
      have hy1 := (Finset.mem_filter.mp y.2).2.1
      rw [hy] at hy1
      exact hy1 ha1
    · rcases exists_equiv_avoid Q00 Q11 hcard1.symm a b (fun ha' hb' => by
        simp only [Q00, Q11, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
        have h := hav (by simp [ha'.1, hb'.1]) (by simp [ha'.2, hb'.2])
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => (i ∈ R ↔ a ∈ R) ∧ (σ i ∈ C ↔ σ a ∈ C)) = Q00 := by
          ext i; simp [Q00, ha'.1, ha'.2]
        rwa [heq] at h) with ⟨e1s, he1sa⟩
      exact ⟨e1s.symm, fun x hx => absurd (hx ▸ x.2) ha, he1sa⟩
  have he2 : ∃ e2 : {x // x ∈ Q10} ≃ {y // y ∈ Q01},
      (∀ x : {x // x ∈ Q10}, x.1 = a → (e2 x).1 ≠ b) ∧
      (∀ y : {y // y ∈ Q01}, y.1 = a → (e2.symm y).1 ≠ b) := by
    by_cases ha : a ∈ Q10
    · rcases exists_equiv_avoid Q10 Q01 hcard2 a b (fun ha' hb' => by
        simp only [Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
        have h := hav (by simp [ha'.1, hb'.1]) (by simp [ha'.2, hb'.2])
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => (i ∈ R ↔ a ∈ R) ∧ (σ i ∈ C ↔ σ a ∈ C)) = Q10 := by
          ext i; simp [Q10, ha'.1, ha'.2]
        rwa [heq] at h) with ⟨e2, he2a⟩
      refine ⟨e2, he2a, fun y hy => ?_⟩
      exfalso
      have ha1 := (Finset.mem_filter.mp ha).2.1
      have hy1 := (Finset.mem_filter.mp y.2).2.1
      rw [hy] at hy1
      exact hy1 ha1
    · rcases exists_equiv_avoid Q01 Q10 hcard2.symm a b (fun ha' hb' => by
        simp only [Q01, Q10, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
        have h := hav (by simp [ha'.1, hb'.1]) (by simp [ha'.2, hb'.2])
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => (i ∈ R ↔ a ∈ R) ∧ (σ i ∈ C ↔ σ a ∈ C)) = Q01 := by
          ext i; simp [Q01, ha'.1, ha'.2]
        rwa [heq] at h) with ⟨e2s, he2sa⟩
      exact ⟨e2s.symm, fun x hx => absurd (hx ▸ x.2) ha, he2sa⟩
  rcases he1 with ⟨e1, he1_f, he1_b⟩
  rcases he2 with ⟨e2, he2_f, he2_b⟩
  let f : Fin (2 * q) → Fin (2 * q) := fun i =>
    if h11 : i ∈ Q11 then (e1 ⟨i, h11⟩).1
    else if h00 : i ∈ Q00 then (e1.symm ⟨i, h00⟩).1
    else if h10 : i ∈ Q10 then (e2 ⟨i, h10⟩).1
    else (e2.symm ⟨i, by
      simp only [Q11, Q00, Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h00 h10 ⊢
      tauto⟩).1
  have hf11 : ∀ y : Fin (2 * q), ∀ hy : y ∈ Q11, f y = (e1 ⟨y, hy⟩).1 := fun y hy => by
    dsimp only [f]; simp only [hy, ↓reduceDIte]
  have hf00 : ∀ y : Fin (2 * q), y ∉ Q11 → ∀ hy : y ∈ Q00, f y = (e1.symm ⟨y, hy⟩).1 :=
    fun y hn11 hy => by dsimp only [f]; simp only [hn11, hy, ↓reduceDIte]
  have hf10 : ∀ y : Fin (2 * q), y ∉ Q11 → y ∉ Q00 → ∀ hy : y ∈ Q10, f y = (e2 ⟨y, hy⟩).1 :=
    fun y hn11 hn00 hy => by dsimp only [f]; simp only [hn11, hn00, hy, ↓reduceDIte]
  have hf01 : ∀ y : Fin (2 * q), y ∉ Q11 → y ∉ Q00 → y ∉ Q10 →
      ∀ hy : y ∈ Q01, f y = (e2.symm ⟨y, hy⟩).1 :=
    fun y hn11 hn00 hn10 hy => by dsimp only [f]; simp only [hn11, hn00, hn10, ↓reduceDIte]
  have hf_inv : ∀ i : Fin (2 * q), f (f i) = i := by
    intro i
    by_cases h11 : i ∈ Q11
    · have hfi : f i = (e1 ⟨i, h11⟩).1 := hf11 i h11
      have hm00 : f i ∈ Q00 := hfi ▸ (e1 ⟨i, h11⟩).2
      have hn11 : f i ∉ Q11 := by
        simp only [Q11, Q00, Finset.mem_filter, Finset.mem_univ, true_and] at hm00 ⊢; exact fun h => hm00.1 h.1
      rw [hf00 (f i) hn11 hm00]
      have heq : (⟨f i, hm00⟩ : {y // y ∈ Q00}) = e1 ⟨i, h11⟩ := Subtype.ext hfi
      rw [heq, Equiv.symm_apply_apply]
    · by_cases h00 : i ∈ Q00
      · have hfi : f i = (e1.symm ⟨i, h00⟩).1 := hf00 i h11 h00
        have hm11 : f i ∈ Q11 := hfi ▸ (e1.symm ⟨i, h00⟩).2
        rw [hf11 (f i) hm11]
        have heq : (⟨f i, hm11⟩ : {x // x ∈ Q11}) = e1.symm ⟨i, h00⟩ := Subtype.ext hfi
        rw [heq, Equiv.apply_symm_apply]
      · by_cases h10 : i ∈ Q10
        · have hfi : f i = (e2 ⟨i, h10⟩).1 := hf10 i h11 h00 h10
          have hm01 : f i ∈ Q01 := hfi ▸ (e2 ⟨i, h10⟩).2
          have hn11 : f i ∉ Q11 := by
            simp only [Q11, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at hm01 ⊢; exact fun h => hm01.1 h.1
          have hn00 : f i ∉ Q00 := by
            simp only [Q00, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at hm01 ⊢; exact fun h => h.2 hm01.2
          have hn10 : f i ∉ Q10 := by
            simp only [Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at hm01 ⊢; exact fun h => hm01.1 h.1
          rw [hf01 (f i) hn11 hn00 hn10 hm01]
          have heq : (⟨f i, hm01⟩ : {y // y ∈ Q01}) = e2 ⟨i, h10⟩ := Subtype.ext hfi
          rw [heq, Equiv.symm_apply_apply]
        · have hm01 : i ∈ Q01 := by
            simp only [Q11, Q00, Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h00 h10 ⊢
            by_cases hr : i ∈ R <;> by_cases hc : σ i ∈ C <;> simp_all
          have hfi : f i = (e2.symm ⟨i, hm01⟩).1 := hf01 i h11 h00 h10 hm01
          have hm10 : f i ∈ Q10 := hfi ▸ (e2.symm ⟨i, hm01⟩).2
          have hn11 : f i ∉ Q11 := by
            simp only [Q11, Q10, Finset.mem_filter, Finset.mem_univ, true_and] at hm10 ⊢; exact fun h => hm10.2 h.2
          have hn00 : f i ∉ Q00 := by
            simp only [Q00, Q10, Finset.mem_filter, Finset.mem_univ, true_and] at hm10 ⊢; exact fun h => h.1 hm10.1
          rw [hf10 (f i) hn11 hn00 hm10]
          have heq : (⟨f i, hm10⟩ : {x // x ∈ Q10}) = e2.symm ⟨i, hm01⟩ := Subtype.ext hfi
          rw [heq, Equiv.apply_symm_apply]
  let τ : Equiv.Perm (Fin (2 * q)) := ⟨f, f, hf_inv, hf_inv⟩
  refine ⟨τ, ?_, ?_⟩
  · change f a ≠ b
    dsimp only [f]
    split_ifs with h11 h00 h10
    · exact he1_f ⟨a, h11⟩ rfl
    · exact he1_b ⟨a, h00⟩ rfl
    · exact he2_f ⟨a, h10⟩ rfl
    · exact he2_b ⟨a, _⟩ rfl
  · intro i
    have hflip : (i ∈ R ↔ f i ∉ R) ∧ (σ i ∈ C ↔ σ (f i) ∉ C) := by
      by_cases h11 : i ∈ Q11
      · have hfi : f i = (e1 ⟨i, h11⟩).1 := by simp [f, h11]
        have hm00 : f i ∈ Q00 := hfi ▸ (e1 ⟨i, h11⟩).2
        simp only [Q11, Q00, Finset.mem_filter, Finset.mem_univ, true_and] at h11 hm00
        simp [h11.1, h11.2, hm00.1, hm00.2]
      · by_cases h00 : i ∈ Q00
        · have hfi : f i = (e1.symm ⟨i, h00⟩).1 := by simp [f, h11, h00]
          have hm11 : f i ∈ Q11 := hfi ▸ (e1.symm ⟨i, h00⟩).2
          simp only [Q11, Q00, Finset.mem_filter, Finset.mem_univ, true_and] at h00 hm11
          simp [h00.1, h00.2, hm11.1, hm11.2]
        · by_cases h10 : i ∈ Q10
          · have hfi : f i = (e2 ⟨i, h10⟩).1 := by simp [f, h11, h00, h10]
            have hm01 : f i ∈ Q01 := hfi ▸ (e2 ⟨i, h10⟩).2
            simp only [Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at h10 hm01
            simp [h10.1, h10.2, hm01.1, hm01.2]
          · have hm01 : i ∈ Q01 := by
              simp only [Q11, Q00, Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at h11 h00 h10 ⊢
              tauto
            have hfi : f i = (e2.symm ⟨i, hm01⟩).1 := by simp [f, h11, h00, h10]
            have hm10 : f i ∈ Q10 := hfi ▸ (e2.symm ⟨i, hm01⟩).2
            simp only [Q10, Q01, Finset.mem_filter, Finset.mem_univ, true_and] at hm01 hm10
            simp [hm01.1, hm01.2, hm10.1, hm10.2]
    refine ⟨?_, hf_inv i, hflip.1, hflip.2⟩
    intro heq
    have h1 := hflip.1
    change f i = i at heq
    rw [heq] at h1
    tauto

private lemma badCount_eq_zero_of_near0 {q : Nat} (hq : 1 ≤ q)
    (P : Finset (Fin (2 * q) × Fin (2 * q))) (h0 : nearOf q 0 P) :
    badCount P = 0 := by
  rcases h0 with ⟨R, C, hR, hC, herr⟩
  have hPeq : ∀ i j : Fin (2 * q), (i, j) ∈ P ↔ (i ∈ R ↔ j ∈ C) := by
    intro i j
    by_contra hc
    have hmem : (i, j) ∈ Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
        ¬ (x ∈ P ↔ (x.1 ∈ R ↔ x.2 ∈ C))) := by simp [hc]
    have hpos : 1 ≤ errCount P R C := Finset.card_pos.mpr ⟨(i, j), hmem⟩
    omega
  rw [badCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _
  rw [not_not]
  let a0 : Fin (2 * q) := ⟨0, by omega⟩
  rcases exists_opp_pairing R C hR hC σ a0 a0 (fun h _ => by tauto) with ⟨τ, _, hτ⟩
  refine ⟨τ, fun i => ?_⟩
  have hi := hτ i
  refine ⟨hi.1, hi.2.1, ?_, ?_⟩
  · rw [hPeq, hPeq]; tauto
  · rw [hPeq, hPeq]; tauto

private lemma card_Bad2_eq {q : Nat} (hq : 1 ≤ q)
    (R C : Finset (Fin (2 * q))) (hR : R.card = q) (hC : C.card = q)
    (iStar jStar : Fin (2 * q)) :
    let R_same := Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R ↔ iStar ∈ R)
    let C_same := Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C ↔ jStar ∈ C)
    let C_opp := Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C ↔ jStar ∉ C)
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) =>
      σ iStar ∈ C_opp ∧ ∀ i ∈ R_same.erase iStar, σ i ∈ C_same.erase jStar)).card =
    q.factorial ^ 2 := by
  intro R_same C_same C_opp
  have hR_same_card : R_same.card = q := by
    by_cases hi : iStar ∈ R
    · have : R_same = R := by ext i; simp [R_same, hi]
      rw [this, hR]
    · have : R_same = Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R) := by ext i; simp [R_same, hi]
      rw [this]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
        (p := fun i : Fin (2 * q) => i ∈ R)
      have h1 : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R)).card = q := by
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R) = R := by ext i; simp
        rw [heq, hR]
      rw [h1, Finset.card_univ, Fintype.card_fin] at h
      omega
  have hC_same_card : C_same.card = q := by
    by_cases hj : jStar ∈ C
    · have : C_same = C := by ext j; simp [C_same, hj]
      rw [this, hC]
    · have : C_same = Finset.univ.filter (fun j : Fin (2 * q) => j ∉ C) := by ext j; simp [C_same, hj]
      rw [this]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
        (p := fun j : Fin (2 * q) => j ∈ C)
      have h1 : (Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C)).card = q := by
        have heq : Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C) = C := by ext j; simp
        rw [heq, hC]
      rw [h1, Finset.card_univ, Fintype.card_fin] at h
      omega
  have hC_opp_card : C_opp.card = q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
      (p := fun j : Fin (2 * q) => j ∈ C ↔ jStar ∈ C)
    have hnot : Finset.univ.filter (fun j : Fin (2 * q) => ¬ (j ∈ C ↔ jStar ∈ C)) = C_opp := by
      ext j
      simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : j ∈ C <;> by_cases h2 : jStar ∈ C <;> simp [h1, h2]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at h
    change C_same.card + C_opp.card = 2 * q at h
    omega
  let A := R_same.erase iStar
  let B := C_same.erase jStar
  let Bad2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) =>
    σ iStar ∈ C_opp ∧ ∀ i ∈ A, σ i ∈ B)
  have hAcard : A.card = q - 1 := by
    rw [Finset.card_erase_of_mem (by simp [R_same]), hR_same_card]
  have hBcard : B.card = q - 1 := by
    rw [Finset.card_erase_of_mem (by simp [C_same]), hC_same_card]
  let AllAB := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) => ∀ k, σ k ∈ B ↔ k ∈ A)
  have hAllAB_card : AllAB.card = (q - 1).factorial * (q + 1).factorial := by
    have h := card_perm_pres_finset A B (hAcard.trans hBcard.symm)
    rw [hAcard] at h
    have hsub : 2 * q - (q - 1) = q + 1 := by omega
    rwa [hsub] at h
  let Targets : Finset (Fin (2 * q)) := insert jStar C_opp
  have hjS_notOpp : jStar ∉ C_opp := by simp [C_opp]
  have hTargets_card : Targets.card = q + 1 := by
    rw [Finset.card_insert_of_notMem hjS_notOpp, hC_opp_card]
  have hmaps_T : ∀ σ ∈ AllAB, σ iStar ∈ Targets := by
    intro σ hσ
    simp only [AllAB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hni : iStar ∉ A := Finset.notMem_erase iStar R_same
    have hnB : σ iStar ∉ B := fun h => hni ((hσ iStar).mp h)
    simp only [Targets, B, C_same, C_opp, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and] at hnB ⊢
    by_cases heq : σ iStar = jStar
    · left; exact heq
    · right
      by_cases h1 : σ iStar ∈ C <;> by_cases h2 : jStar ∈ C <;> simp_all
  have hfib_eq : ∀ y ∈ Targets,
      (AllAB.filter (fun σ => σ iStar = y)).card = (AllAB.filter (fun σ => σ iStar = jStar)).card := by
    intro y hy
    have hy_notB : y ∉ B := by
      simp only [Targets, B, C_same, C_opp, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy ⊢
      rcases hy with rfl | hopp
      · intro h; exact h.1 rfl
      · intro h; by_cases h1 : y ∈ C <;> by_cases h2 : jStar ∈ C <;> simp_all
    have hjS_notB : jStar ∉ B := Finset.notMem_erase jStar C_same
    refine Finset.card_bij (fun σ _ => Equiv.swap y jStar * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [AllAB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨?_, by simp [hσ.2]⟩
      intro k
      have hfix : ∀ z : Fin (2 * q), Equiv.swap y jStar z ∈ B ↔ z ∈ B := by
        intro z
        by_cases hzy : z = y
        · subst hzy; simp [hy_notB, hjS_notB]
        · by_cases hzj : z = jStar
          · subst hzj; simp [hy_notB, hjS_notB]
          · rw [Equiv.swap_apply_of_ne_of_ne hzy hzj]
      rw [Equiv.Perm.mul_apply, hfix, hσ.1 k]
    · intro σ1 _ σ2 _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [AllAB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨Equiv.swap y jStar * σ, ⟨?_, by simp [hσ.2]⟩, by simp [← mul_assoc]⟩
      intro k
      have hfix : ∀ z : Fin (2 * q), Equiv.swap y jStar z ∈ B ↔ z ∈ B := by
        intro z
        by_cases hzy : z = y
        · subst hzy; simp [hy_notB, hjS_notB]
        · by_cases hzj : z = jStar
          · subst hzj; simp [hy_notB, hjS_notB]
          · rw [Equiv.swap_apply_of_ne_of_ne hzy hzj]
      rw [Equiv.Perm.mul_apply, hfix, hσ.1 k]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps_T
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, hTargets_card, hAllAB_card] at hfib
  have h1_card : (AllAB.filter (fun σ => σ iStar = jStar)).card = (q - 1).factorial * q.factorial := by
    have hfac : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
    rw [hfac] at hfib
    have heq : (q - 1).factorial * ((q + 1) * q.factorial) =
        (q + 1) * ((q - 1).factorial * q.factorial) := by ring
    rw [heq] at hfib
    exact Nat.eq_of_mul_eq_mul_left (by omega) hfib.symm
  have hBad2_eq : Bad2 = AllAB.filter (fun σ => σ iStar ≠ jStar) := by
    ext σ
    simp only [Bad2, AllAB, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσiS_opp, hmap⟩
      have hbij : A.image σ = B := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hmap x hx
        · rw [Finset.card_image_of_injective _ σ.injective, hAcard, hBcard]
      refine ⟨fun k => ?_, ?_⟩
      · constructor
        · intro hkB
          rw [← hbij] at hkB
          rcases Finset.mem_image.mp hkB with ⟨x, hx, hxk⟩
          exact σ.injective hxk ▸ hx
        · intro hkA; exact hmap k hkA
      · intro h
        simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at hσiS_opp
        rw [h] at hσiS_opp
        by_cases hc : jStar ∈ C <;> simp_all
    · rintro ⟨hAB, hne⟩
      have hni : iStar ∉ A := Finset.notMem_erase iStar R_same
      have hnB : σ iStar ∉ B := fun h => hni ((hAB iStar).mp h)
      refine ⟨?_, fun i hi => (hAB i).mpr hi⟩
      simp only [B, C_same, C_opp, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hnB ⊢
      by_cases h1 : σ iStar ∈ C <;> by_cases h2 : jStar ∈ C <;> simp_all
  have hcomp := Finset.card_filter_add_card_filter_not (s := AllAB) (p := fun σ => σ iStar = jStar)
  rw [← hBad2_eq, hAllAB_card, h1_card] at hcomp
  have hfac1 : (q + 1).factorial = (q + 1) * q.factorial := Nat.factorial_succ q
  have hfac0 : q.factorial = q * (q - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp [Nat.factorial_succ]
  have hmul : (q - 1).factorial * (q + 1).factorial =
      (q - 1).factorial * q.factorial + q.factorial ^ 2 := by
    rw [hfac1]
    calc (q - 1).factorial * ((q + 1) * q.factorial)
        = (q - 1).factorial * q.factorial + (q * (q - 1).factorial) * q.factorial := by ring
      _ = (q - 1).factorial * q.factorial + q.factorial * q.factorial := by rw [← hfac0]
      _ = (q - 1).factorial * q.factorial + q.factorial ^ 2 := by ring
  change Bad2.card = q.factorial ^ 2
  omega

private lemma badCount_of_near1_not_near0 {q : Nat} (hq : 3 ≤ q)
    (P : Finset (Fin (2 * q) × Fin (2 * q))) (h1 : nearOf q 1 P) (hn0 : ¬ nearOf q 0 P) :
    badCount P = (2 * q - 1).factorial + q.factorial ^ 2 := by
  rcases h1 with ⟨R, C, hR, hC, herr1⟩
  have herr_eq1 : errCount P R C = 1 := by
    have hne0 : errCount P R C ≠ 0 := fun h0 => hn0 ⟨R, C, hR, hC, by omega⟩
    omega
  rcases Finset.card_eq_one.mp herr_eq1 with ⟨⟨iStar, jStar⟩, herr_sgl⟩
  have hP_iff : ∀ i j : Fin (2 * q),
      (i, j) ∈ P ↔ (if i = iStar ∧ j = jStar then ¬ (i ∈ R ↔ j ∈ C) else (i ∈ R ↔ j ∈ C)) := by
    intro i j
    have hm : (i, j) ∈ Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
        ¬ (x ∈ P ↔ (x.1 ∈ R ↔ x.2 ∈ C))) ↔ i = iStar ∧ j = jStar := by
      rw [herr_sgl, Finset.mem_singleton, Prod.mk.injEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    by_cases h : i = iStar ∧ j = jStar
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact prop_iff_not_of_not_iff (hm.mpr ⟨rfl, rfl⟩)
    · simp only [h, ↓reduceIte]
      by_contra hc
      exact h (hm.mp hc)
  let R_same := Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R ↔ iStar ∈ R)
  let C_same := Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C ↔ jStar ∈ C)
  let C_opp := Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C ↔ jStar ∉ C)
  have hR_same_card : R_same.card = q := by
    by_cases hi : iStar ∈ R
    · have : R_same = R := by ext i; simp [R_same, hi]
      rw [this, hR]
    · have : R_same = Finset.univ.filter (fun i : Fin (2 * q) => i ∉ R) := by ext i; simp [R_same, hi]
      rw [this]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
        (p := fun i : Fin (2 * q) => i ∈ R)
      have h1 : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R)).card = q := by
        have heq : Finset.univ.filter (fun i : Fin (2 * q) => i ∈ R) = R := by ext i; simp
        rw [heq, hR]
      rw [h1, Finset.card_univ, Fintype.card_fin] at h
      omega
  have hC_same_card : C_same.card = q := by
    by_cases hj : jStar ∈ C
    · have : C_same = C := by ext j; simp [C_same, hj]
      rw [this, hC]
    · have : C_same = Finset.univ.filter (fun j : Fin (2 * q) => j ∉ C) := by ext j; simp [C_same, hj]
      rw [this]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * q))))
        (p := fun j : Fin (2 * q) => j ∈ C)
      have h1 : (Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C)).card = q := by
        have heq : Finset.univ.filter (fun j : Fin (2 * q) => j ∈ C) = C := by ext j; simp
        rw [heq, hC]
      rw [h1, Finset.card_univ, Fintype.card_fin] at h
      omega
  let Bad1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) => σ iStar = jStar)
  let Bad2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) =>
    σ iStar ∈ C_opp ∧ ∀ i ∈ R_same.erase iStar, σ i ∈ C_same.erase jStar)
  have hdisjB : Disjoint Bad1 Bad2 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Bad1, Bad2, C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact iff_not_self h2.1
  have hBad_eq : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) => ¬ goodOf P σ) = Bad1 ∪ Bad2 := by
    ext σ
    simp only [Finset.mem_union, Bad1, Bad2, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hng
      by_cases hhit : σ iStar = jStar
      · left; exact hhit
      · right
        let i2 := σ.symm jStar
        have hσi2 : σ i2 = jStar := by simp [i2]
        have hfail : (iStar ∈ R ↔ i2 ∉ R) ∧ (σ iStar ∈ C ↔ σ i2 ∉ C) ∧
            (Finset.univ.filter (fun i : Fin (2 * q) =>
              (i ∈ R ↔ iStar ∈ R) ∧ (σ i ∈ C ↔ σ iStar ∈ C))).card < 2 := by
          by_contra hok
          apply hng
          have hav : (iStar ∈ R ↔ i2 ∉ R) → (σ iStar ∈ C ↔ σ i2 ∉ C) →
              2 ≤ (Finset.univ.filter (fun i : Fin (2 * q) =>
                (i ∈ R ↔ iStar ∈ R) ∧ (σ i ∈ C ↔ σ iStar ∈ C))).card := by
            intro h1 h2; by_contra hlt; exact hok ⟨h1, h2, by omega⟩
          rcases exists_opp_pairing R C hR hC σ iStar i2 hav with ⟨τ, hτ_av, hτ⟩
          refine ⟨τ, fun i => ?_⟩
          have hi := hτ i
          have hno1 : ¬ (i = iStar ∧ σ i = jStar) := fun ⟨ha, hb⟩ => hhit (ha ▸ hb)
          have hno2 : ¬ (τ i = iStar ∧ σ (τ i) = jStar) := fun ⟨ha, hb⟩ => hhit (ha ▸ hb)
          have hno3 : ¬ (i = iStar ∧ σ (τ i) = jStar) := by
            rintro ⟨rfl, hb⟩
            have hti : τ i = i2 := σ.injective (hb.trans hσi2.symm)
            exact hτ_av hti
          have hopp := prop_opp_good hi.2.2.1 hi.2.2.2
          refine ⟨hi.1, hi.2.1, ?_, ?_⟩
          · rw [hP_iff, hP_iff]; simp only [hno1, hno2, ↓reduceIte]; exact hopp.1
          · rw [hP_iff, hP_iff]; simp only [hno1, hno3, ↓reduceIte]; exact hopp.2
        have hσiS_opp : σ iStar ∈ C_opp := by
          simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hσi2] at hfail
          exact hfail.2.1
        refine ⟨hσiS_opp, ?_⟩
        intro i hi
        rw [Finset.mem_erase] at hi
        simp only [R_same, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hQ_sgl : Finset.univ.filter (fun x : Fin (2 * q) =>
            (x ∈ R ↔ iStar ∈ R) ∧ (σ x ∈ C ↔ σ iStar ∈ C)) = {iStar} := by
          have hm : iStar ∈ Finset.univ.filter (fun x : Fin (2 * q) =>
              (x ∈ R ↔ iStar ∈ R) ∧ (σ x ∈ C ↔ σ iStar ∈ C)) := by simp
          have h1 : (Finset.univ.filter (fun x : Fin (2 * q) =>
              (x ∈ R ↔ iStar ∈ R) ∧ (σ x ∈ C ↔ σ iStar ∈ C))).card = 1 := by
            have := Finset.card_pos.mpr ⟨iStar, hm⟩
            omega
          rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
          rw [ha] at hm ⊢
          rw [Finset.mem_singleton] at hm
          rw [hm]
        have hi_notQ : i ∉ Finset.univ.filter (fun x : Fin (2 * q) =>
            (x ∈ R ↔ iStar ∈ R) ∧ (σ x ∈ C ↔ σ iStar ∈ C)) := by
          rw [hQ_sgl, Finset.mem_singleton]; exact hi.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_notQ
        have hσi_ne_jS : σ i ≠ jStar := by
          intro h
          have hi_eq : i = i2 := σ.injective (h.trans hσi2.symm)
          rw [hi_eq] at hi
          exact iff_not_self (hi.2.trans hfail.1)
        rw [Finset.mem_erase]
        refine ⟨hσi_ne_jS, ?_⟩
        simp only [C_same, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at hσiS_opp
        exact prop_iff_of_not_iff_not (fun hc => hi_notQ ⟨hi.2, hc⟩) hσiS_opp
    · rintro (hhit | ⟨hσiS_opp, hmap⟩)
      · intro hg
        have hevP := hitsOf_even_of_good P σ hg
        have hev0 : hitsOf (blockOf R C) σ % 2 = 0 := by
          apply hitsOf_even_of_good (blockOf R C) σ
          have h0 : nearOf q 0 (blockOf R C) := by
            refine ⟨R, C, hR, hC, ?_⟩
            have : Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
                ¬ (x ∈ blockOf R C ↔ (x.1 ∈ R ↔ x.2 ∈ C))) = ∅ := by
              ext x; simp [blockOf]
            simp [errCount, this]
          have hb0 := badCount_eq_zero_of_near0 (by omega) (blockOf R C) h0
          rw [badCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
          exact not_not.mp (hb0 (Finset.mem_univ σ))
        have hdiff1 : hitsOf P σ % 2 ≠ hitsOf (blockOf R C) σ % 2 := by
          have hsp : ∀ Q : Finset (Fin (2 * q) × Fin (2 * q)),
              hitsOf Q σ = (if (iStar, σ iStar) ∈ Q then 1 else 0) +
                ∑ i ∈ Finset.univ.erase iStar, if (i, σ i) ∈ Q then 1 else 0 := by
            intro Q; dsimp [hitsOf]; rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar)]
          rw [hsp P, hsp (blockOf R C)]
          have hrest : (∑ i ∈ Finset.univ.erase iStar, if (i, σ i) ∈ P then 1 else 0) =
              ∑ i ∈ Finset.univ.erase iStar, if (i, σ i) ∈ blockOf R C then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hne : i ≠ iStar := (Finset.mem_erase.mp hi).1
            simp only [hP_iff, hne, false_and, ↓reduceIte, blockOf, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hrest, hhit]
          have hpStar : (iStar, jStar) ∈ P ↔ ¬ (iStar ∈ R ↔ jStar ∈ C) := by
            rw [hP_iff]; simp
          have hbStar : (iStar, jStar) ∈ blockOf R C ↔ (iStar ∈ R ↔ jStar ∈ C) := by
            simp [blockOf]
          by_cases hc : iStar ∈ R ↔ jStar ∈ C
          · have h1 : (iStar, jStar) ∉ P := fun h => hpStar.mp h hc
            have h2 : (iStar, jStar) ∈ blockOf R C := hbStar.mpr hc
            simp only [h1, h2, ↓reduceIte]; omega
          · have h1 : (iStar, jStar) ∈ P := hpStar.mpr hc
            have h2 : (iStar, jStar) ∉ blockOf R C := fun h => hc (hbStar.mp h)
            simp only [h1, h2, ↓reduceIte]; omega
        exact hdiff1 (hevP.trans hev0.symm)
      · rintro ⟨τ, hτ⟩
        have hflipR : ∀ i : Fin (2 * q), i ∈ R ↔ τ i ∉ R := by
          intro i
          by_contra hsame
          have hiff : i ∈ R ↔ τ i ∈ R := prop_iff_of_not_xor hsame
          let v := τ i
          let j1 := σ i
          let j2 := σ v
          have hne_j : j1 ≠ j2 := fun h => (hτ i).1 (σ.injective h).symm
          have hdis1 : ¬ ((i, j1) ∈ P ↔ (v, j1) ∈ P) := by
            have h1 := (hτ i).2.2.1; have h2 := (hτ v).2.2.2; rw [(hτ i).2.1] at h2
            intro heq
            exact iff_not_self (heq.symm.trans (h1.trans h2))
          have hdis2 : ¬ ((i, j2) ∈ P ↔ (v, j2) ∈ P) := by
            have h1 := (hτ i).2.2.1; have h2 := (hτ i).2.2.2
            intro heq
            exact iff_not_self (heq.trans (h1.symm.trans h2))
          have hex1 : j1 = jStar := by
            by_contra hne1
            rw [hP_iff, hP_iff] at hdis1
            simp only [hne1, and_false, ↓reduceIte] at hdis1
            exact hdis1 (iff_congr hiff Iff.rfl)
          have hex2 : j2 = jStar := by
            by_contra hne2
            rw [hP_iff, hP_iff] at hdis2
            simp only [hne2, and_false, ↓reduceIte] at hdis2
            exact hdis2 (iff_congr hiff Iff.rfl)
          exact hne_j (hex1.trans hex2.symm)
        let v := τ iStar
        have hσiS_ne_jS : σ iStar ≠ jStar := by
          intro h
          simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at hσiS_opp
          rw [h] at hσiS_opp
          exact iff_not_self hσiS_opp
        have hσv_eq_jS : σ v = jStar := by
          by_contra hv_ne_jS
          have h2 := (hτ iStar).2.2.2
          change (iStar, σ iStar) ∈ P ↔ (iStar, σ v) ∉ P at h2
          rw [hP_iff, hP_iff] at h2
          simp only [hσiS_ne_jS, hv_ne_jS, and_false, ↓reduceIte] at h2
          have hvR : iStar ∈ R ↔ v ∉ R := hflipR iStar
          have hσv_C : σ v ∈ C ↔ jStar ∈ C := by
            simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at hσiS_opp
            exact prop_col_of_opp h2 hσiS_opp
          have hσv_in : σ v ∈ C_same.erase jStar := by
            rw [Finset.mem_erase]
            refine ⟨hv_ne_jS, ?_⟩
            simp [C_same, hσv_C]
          have hRi : iStar ∈ R_same := by simp [R_same]
          have hCj : jStar ∈ C_same := by simp [C_same]
          have hbij_sub : (R_same.erase iStar).image σ = C_same.erase jStar := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro y hy
              rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
              exact hmap x hx
            · rw [Finset.card_image_of_injective _ σ.injective,
                Finset.card_erase_of_mem hRi,
                Finset.card_erase_of_mem hCj, hR_same_card, hC_same_card]
          rw [← hbij_sub] at hσv_in
          rcases Finset.mem_image.mp hσv_in with ⟨x, hx, hxv⟩
          have hxeqv : x = v := σ.injective hxv
          rw [hxeqv, Finset.mem_erase] at hx
          simp only [R_same, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact iff_not_self (hx.2.trans hvR)
        have h2 := (hτ iStar).2.2.2
        change (iStar, σ iStar) ∈ P ↔ (iStar, σ v) ∉ P at h2
        have hstar : (iStar, jStar) ∈ P ↔ ¬ (iStar ∈ R ↔ jStar ∈ C) := by
          rw [hP_iff]; simp
        have hother : (iStar, σ iStar) ∈ P ↔ (iStar ∈ R ↔ σ iStar ∈ C) := by
          rw [hP_iff]; simp [hσiS_ne_jS]
        rw [hσv_eq_jS, hother, hstar] at h2
        simp only [C_opp, Finset.mem_filter, Finset.mem_univ, true_and] at hσiS_opp
        exact prop_contra_hit h2 hσiS_opp
  rw [badCount, hBad_eq, Finset.card_union_of_disjoint hdisjB]
  have hB1 : Bad1.card = (2 * q - 1).factorial := card_perm_fix1 iStar jStar
  have hB2 : Bad2.card = q.factorial ^ 2 := card_Bad2_eq (by omega) R C hR hC iStar jStar
  rw [hB1, hB2]

private lemma six_mul_le_central_binom (q : Nat) (hq : 3 ≤ q) : 6 * q ≤ (2 * q).choose q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ k hk ih =>
      have h1 : (2 * (k + 1)).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
        have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
      have h2 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rw [hsub] at this
        exact this
      have h3 : (2 * k).choose k ≤ (2 * k + 1).choose k := by
        have hk1 : k = (k - 1) + 1 := by omega
        have heq : (2 * k + 1).choose k = (2 * k).choose (k - 1) + (2 * k).choose k := by
          calc (2 * k + 1).choose k
              = (2 * k + 1).choose ((k - 1) + 1) := by rw [← hk1]
            _ = (2 * k).choose (k - 1) + (2 * k).choose ((k - 1) + 1) := Nat.choose_succ_succ (2 * k) (k - 1)
            _ = (2 * k).choose (k - 1) + (2 * k).choose k := by rw [← hk1]
        omega
      omega

private lemma bad_near1_lt_cutoff (q : Nat) (hq : 3 ≤ q) :
    let n := 2 * q
    n * (n - 1) * ((n - 1).factorial + q.factorial ^ 2) < 2 * (n - 2) * n.factorial := by
  intro n
  have hn_pos : 1 ≤ n := by omega
  have hfac_n : n.factorial = n * (n - 1).factorial := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    congr 1; omega
  have hch : n.factorial = n.choose q * q.factorial ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show q ≤ n by omega)
    have hsub : n - q = q := by omega
    rw [hsub] at h
    calc n.factorial = n.choose q * q.factorial * q.factorial := h.symm
      _ = n.choose q * q.factorial ^ 2 := by ring
  have hcb : 6 * q ≤ n.choose q := six_mul_le_central_binom q hq
  have hqfac_pos : 0 < q.factorial ^ 2 := pow_pos (Nat.factorial_pos q) 2
  have hstep1 : n * (n - 1) < (n - 3) * n.choose q := by
    have h1 : n * (n - 1) < (n - 3) * (6 * q) := by
      zify [show 1 ≤ n by omega, show 3 ≤ n by omega]
      dsimp [n]
      nlinarith
    have h2 : (n - 3) * (6 * q) ≤ (n - 3) * n.choose q := Nat.mul_le_mul_left (n - 3) hcb
    omega
  have hstep2 : n * (n - 1) * q.factorial ^ 2 < (n - 3) * n.factorial := by
    rw [hch, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hstep1 hqfac_pos
  have hstep3 : n * (n - 1) * (n - 1).factorial = (n - 1) * n.factorial := by
    rw [hfac_n]; ring
  have hsplit : (n - 1) * n.factorial + (n - 3) * n.factorial = 2 * (n - 2) * n.factorial := by
    have h6 : 6 ≤ n := by omega
    have : (n - 1) + (n - 3) = 2 * (n - 2) := by omega
    rw [← Nat.add_mul, this]
  rw [Nat.mul_add, hstep3]
  omega

private lemma cutoff_of_not_near1 {q : Nat} (hq : 3 ≤ q)
    (P : Finset (Fin (2 * q) × Fin (2 * q))) (hn1 : ¬ nearOf q 1 P) :
    2 * (2 * q - 2) * (2 * q).factorial ≤ (2 * q) * (2 * q - 1) * badCount P := by
  let n := 2 * q
  have hn6 : 6 ≤ n := by omega
  have hfn1 : n.factorial = n * (n - 1).factorial := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    congr 1; omega
  have hfn2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    congr 1; omega
  have hfac_n : n.factorial = n * (n - 1) * (n - 2).factorial := by
    rw [hfn1, hfn2]; ring
  by_contra hlt
  have hB_lt : badCount P < 2 * (n - 2) * (n - 2).factorial := by
    have h1 : n * (n - 1) * badCount P < n * (n - 1) * (2 * (n - 2) * (n - 2).factorial) := by
      have h2 : 2 * (n - 2) * n.factorial = n * (n - 1) * (2 * (n - 2) * (n - 2).factorial) := by
        rw [hfac_n]; ring
      change ¬ 2 * (n - 2) * n.factorial ≤ n * (n - 1) * badCount P at hlt
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hrow : ∀ i1 i2 : Fin n, i1 ≠ i2 →
      let d := (Finset.univ.filter (fun j : Fin n => ¬ ((i1, j) ∈ P ↔ (i2, j) ∈ P))).card
      d ≤ 1 ∨ n - 1 ≤ d := by
    intro i1 i2 hne d
    by_contra hmid
    have hd2 : 2 ≤ d ∧ d ≤ n - 2 := by omega
    have hprod : 2 * (n - 2) ≤ d * (n - d) := by
      zify [show d ≤ n by omega, show 2 ≤ n by omega]
      have h1 : (2 : Int) ≤ d := by omega
      have h2 : (d : Int) ≤ (n : Int) - 2 := by omega
      nlinarith
    have hb := row_dist_bound P i1 i2 hne
    change d * (n - d) * (n - 2).factorial ≤ badCount P at hb
    have hle : 2 * (n - 2) * (n - 2).factorial ≤ d * (n - d) * (n - 2).factorial :=
      Nat.mul_le_mul_right _ hprod
    omega
  have hcol : ∀ j1 j2 : Fin n, j1 ≠ j2 →
      let d := (Finset.univ.filter (fun i : Fin n => ¬ ((i, j1) ∈ P ↔ (i, j2) ∈ P))).card
      d ≤ 1 ∨ n - 1 ≤ d := by
    intro j1 j2 hne d
    by_contra hmid
    have hd2 : 2 ≤ d ∧ d ≤ n - 2 := by omega
    have hprod : 2 * (n - 2) ≤ d * (n - d) := by
      zify [show d ≤ n by omega, show 2 ≤ n by omega]
      have h1 : (2 : Int) ≤ d := by omega
      have h2 : (d : Int) ≤ (n : Int) - 2 := by omega
      nlinarith
    have hb := col_dist_bound P j1 j2 hne
    change d * (n - d) * (n - 2).factorial ≤ badCount P at hb
    have hle : 2 * (n - 2) * (n - 2).factorial ≤ d * (n - d) * (n - 2).factorial :=
      Nat.mul_le_mul_right _ hprod
    omega
  rcases structure_of_small_dists hn6 P hrow hcol with ⟨R, C, herr⟩
  by_cases hbal : R.card = q ∧ C.card = q
  · exact hn1 ⟨R, C, hbal.1, hbal.2, herr⟩
  · have hall_bad : ∀ σ : Equiv.Perm (Fin n), ¬ goodOf P σ := fun σ hg =>
      hbal (balanced_of_err_le1_and_good P R C herr σ hg)
    have hB_eq : badCount P = n.factorial := by
      dsimp [badCount]
      have : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ goodOf P σ) = Finset.univ := by
        ext σ; simp [hall_bad σ]
      rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hle_n : 2 * (n - 2) ≤ n * (n - 1) := by
      zify [show 2 ≤ n by omega, show 1 ≤ n by omega]
      nlinarith
    have hge : 2 * (n - 2) * n.factorial ≤ n * (n - 1) * badCount P := by
      rw [hB_eq]
      exact Nat.mul_le_mul_right _ hle_n
    exact hlt hge

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ q : Nat, 3 ≤ q →
      let n := 2*q
      let V := Fin n
      ∀ P : Finset (V × V),
        let good := fun (σ : Equiv.Perm V) =>
          ∃ τ : Equiv.Perm V, ∀ i : V, τ i ≠ i ∧ τ (τ i) = i ∧
            ((i,σ i) ∈ P ↔ (τ i, σ (τ i)) ∈ P) ∧
            ((i,σ i) ∈ P ↔ (i, σ (τ i)) ∉ P)
        let B := (Finset.univ.filter (fun σ : Equiv.Perm V => ¬good σ)).card
        let near := fun (e : Nat) =>
          ∃ R C : Finset V, R.card = q ∧ C.card = q ∧
            (Finset.univ.filter (fun x : V × V =>
              ¬ ((x ∈ P) ↔ (x.1 ∈ R ↔ x.2 ∈ C)))).card ≤ e
        (B = 0 ↔ near 0) ∧
          (B = (n-1).factorial + q.factorial^2 ↔ near 1 ∧ ¬near 0) ∧
          (¬near 1 → 2*(n-2)*n.factorial ≤ n*(n-1)*B) := by
  intro q hq n V P good B near
  have hB_eq : B = badCount P := by
    dsimp only [B, badCount]
    congr 1; ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hnear_iff : ∀ e : Nat, near e ↔ nearOf q e P := by
    intro e
    dsimp only [near, nearOf, errCount]
    refine exists_congr (fun R => exists_congr (fun C => and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    have hcard : (@Finset.filter (V × V) (fun x : V × V => ¬ (x ∈ P ↔ (x.1 ∈ R ↔ x.2 ∈ C)))
        (fun _ => Classical.propDecidable _) Finset.univ).card =
        (Finset.univ.filter (fun x : Fin (2 * q) × Fin (2 * q) =>
          ¬ (x ∈ P ↔ (x.1 ∈ R ↔ x.2 ∈ C)))).card := by
      congr 1; ext x; simp
    rw [hcard]
  rw [hB_eq, hnear_iff 0, hnear_iff 1]
  have hcut : ¬ nearOf q 1 P → 2 * (n - 2) * n.factorial ≤ n * (n - 1) * badCount P :=
    cutoff_of_not_near1 hq P
  have hnear0_B : nearOf q 0 P → badCount P = 0 := badCount_eq_zero_of_near0 (by omega) P
  have hnear1_B : nearOf q 1 P ∧ ¬ nearOf q 0 P →
      badCount P = (n - 1).factorial + q.factorial ^ 2 := fun ⟨h1, hn0⟩ =>
    badCount_of_near1_not_near0 hq P h1 hn0
  refine ⟨?_, ?_, hcut⟩
  · constructor
    · intro hB0
      have h1 : nearOf q 1 P := by
        by_contra hn1
        have hc := hcut hn1
        rw [hB0, mul_zero] at hc
        have hpos : 0 < 2 * (n - 2) * n.factorial :=
          Nat.mul_pos (by dsimp [n]; omega) (Nat.factorial_pos n)
        omega
      by_contra hn0
      have hBeq := hnear1_B ⟨h1, hn0⟩
      have hpos : 0 < (n - 1).factorial + q.factorial ^ 2 := by
        have := Nat.factorial_pos (n - 1); omega
      omega
    · exact hnear0_B
  · constructor
    · intro hBeq
      have hn0 : ¬ nearOf q 0 P := by
        intro h0
        have hb0 := hnear0_B h0
        have hpos : 0 < (n - 1).factorial + q.factorial ^ 2 := by
          have := Nat.factorial_pos (n - 1); omega
        omega
      have h1 : nearOf q 1 P := by
        by_contra hn1
        have hc := hcut hn1
        rw [hBeq] at hc
        have hlt := bad_near1_lt_cutoff q hq
        dsimp only at hlt
        change 2 * (2 * q - 2) * (2 * q).factorial ≤
            2 * q * (2 * q - 1) * ((2 * q - 1).factorial + q.factorial ^ 2) at hc
        omega
      exact ⟨h1, hn0⟩
    · exact hnear1_B

end PEqualNP.Outside.L_pcx_529_aux

theorem PEqualNP.Outside.L_pcx_529 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat, 3 ≤ q →
  let n := 2*q
  let V := Fin n
  ∀ P : Finset (V × V),
    let good := fun (σ : Equiv.Perm V) =>
      ∃ τ : Equiv.Perm V, ∀ i : V, τ i ≠ i ∧ τ (τ i) = i ∧
        ((i,σ i) ∈ P ↔ (τ i, σ (τ i)) ∈ P) ∧
        ((i,σ i) ∈ P ↔ (i, σ (τ i)) ∉ P)
    let B := (Finset.univ.filter (fun σ : Equiv.Perm V => ¬good σ)).card
    let near := fun (e : Nat) =>
      ∃ R C : Finset V, R.card = q ∧ C.card = q ∧
        (Finset.univ.filter (fun x : V × V =>
          ¬ ((x ∈ P) ↔ (x.1 ∈ R ↔ x.2 ∈ C)))).card ≤ e
    (B = 0 ↔ near 0) ∧
      (B = (n-1).factorial + q.factorial^2 ↔ near 1 ∧ ¬near 0) ∧
      (¬near 1 → 2*(n-2)*n.factorial ≤ n*(n-1)*B) := by
  exact PEqualNP.Outside.L_pcx_529_aux.main
