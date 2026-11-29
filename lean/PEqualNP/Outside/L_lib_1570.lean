import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1570

def host {k l : ℕ} (h : ℕ) (F : Finset (Fin k) → Finset (Fin l) → ℕ) (n : ℕ) (clean : Bool) : Prop :=
  ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ) (D A I O : Finset (Fin n))
    (p : Fin k → Fin n) (q : Fin l → Fin n) (K : ℕ),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ j, q j ∉ A ∧ q j ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧
      (∀ i, w (p i) = 1) ∧ (∀ j, w (q j) = 1)) ∧
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
    ∀ X Y, F X Y = (Finset.univ.filter (fun C : Finset (Fin n) =>
      cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C))).card

def factors {k l : ℕ} (h : ℕ) (F : Finset (Fin k) → Finset (Fin l) → ℕ) : Prop :=
  ∃ (a : Fin (2 ^ h) → Finset (Fin k) → ℕ)
    (t : Fin (2 ^ h) → Finset (Fin l) → ℕ),
    ∀ X Y, F X Y = ∑ i, a i X * t i Y

lemma host_to_factors {k l : ℕ} (h : ℕ) (F : Finset (Fin k) → Finset (Fin l) → ℕ)
    (hh : ∃ n, host h F n false) : factors h F := by
  classical
  obtain ⟨n, G, w, D, A, I, O, p, q, K, hDh, _, _, hpA, hqA, hGsep, _, hKex, hKmin, hF⟩ := hh
  let L : Finset (Fin n) := A \ D
  let R : Finset (Fin n) := (Finset.univ \ A) \ D
  have hDL : Disjoint D L := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 hx1
  have hDR : Disjoint D R := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 hx1
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_sdiff.mp hx1).1
  have hpart : ∀ x : Fin n, x ∈ D ∨ x ∈ L ∨ x ∈ R := by
    intro x
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · by_cases hxA : x ∈ A
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxD⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxA⟩, hxD⟩))
  have hpL : ∀ i, p i ∈ L := fun i => Finset.mem_sdiff.mpr (hpA i)
  have hqR : ∀ j, q j ∈ R := fun j =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hqA j).1⟩, (hqA j).2⟩
  let covD (S : Finset (Fin n)) : Prop := ∀ e ∈ G, e.1 ∈ D → e.2 ∈ D → e.1 ∈ S ∨ e.2 ∈ S
  let covL (S CL : Finset (Fin n)) : Prop := ∀ e ∈ G, (e.1 ∈ L ∨ e.2 ∈ L) → e.1 ∈ S ∪ CL ∨ e.2 ∈ S ∪ CL
  let covR (S CR : Finset (Fin n)) : Prop := ∀ e ∈ G, (e.1 ∈ R ∨ e.2 ∈ R) → e.1 ∈ S ∪ CR ∨ e.2 ∈ S ∪ CR
  have hcov_iff : ∀ (S CL CR : Finset (Fin n)), S ⊆ D → CL ⊆ L → CR ⊆ R →
      ((∀ e ∈ G, e.1 ∈ S ∪ CL ∪ CR ∨ e.2 ∈ S ∪ CL ∪ CR) ↔ covD S ∧ covL S CL ∧ covR S CR) := by
    intro S CL CR hSD hCL hCR
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro e he h1 h2
        rcases h e he with hc | hc
        · left; simp only [Finset.mem_union] at hc
          rcases hc with (hS | hL) | hR
          · exact hS
          · exact absurd (hCL hL) (Finset.disjoint_left.mp hDL h1)
          · exact absurd (hCR hR) (Finset.disjoint_left.mp hDR h1)
        · right; simp only [Finset.mem_union] at hc
          rcases hc with (hS | hL) | hR
          · exact hS
          · exact absurd (hCL hL) (Finset.disjoint_left.mp hDL h2)
          · exact absurd (hCR hR) (Finset.disjoint_left.mp hDR h2)
      · intro e he hL
        have hnoR : e.1 ∉ R ∧ e.2 ∉ R := by
          rcases hL with h1 | h2
          · refine ⟨Finset.disjoint_left.mp hLR h1, fun h2R => ?_⟩
            have h1A := (Finset.mem_sdiff.mp h1).1
            have h1D := (Finset.mem_sdiff.mp h1).2
            have h2A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2R).1).2
            have h2D := (Finset.mem_sdiff.mp h2R).2
            exact h2A ((hGsep e he h1D h2D).mp h1A)
          · refine ⟨fun h1R => ?_, Finset.disjoint_left.mp hLR h2⟩
            have h2A := (Finset.mem_sdiff.mp h2).1
            have h2D := (Finset.mem_sdiff.mp h2).2
            have h1A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1R).1).2
            have h1D := (Finset.mem_sdiff.mp h1R).2
            exact h1A ((hGsep e he h1D h2D).mpr h2A)
        rcases h e he with hc | hc
        · simp only [Finset.mem_union] at hc
          rcases hc with (hS | hCLm) | hCRm
          · exact Or.inl (Finset.mem_union_left _ hS)
          · exact Or.inl (Finset.mem_union_right _ hCLm)
          · exact absurd (hCR hCRm) hnoR.1
        · simp only [Finset.mem_union] at hc
          rcases hc with (hS | hCLm) | hCRm
          · exact Or.inr (Finset.mem_union_left _ hS)
          · exact Or.inr (Finset.mem_union_right _ hCLm)
          · exact absurd (hCR hCRm) hnoR.2
      · intro e he hR
        have hnoL : e.1 ∉ L ∧ e.2 ∉ L := by
          rcases hR with h1 | h2
          · refine ⟨Finset.disjoint_right.mp hLR h1, fun h2L => ?_⟩
            have h1A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).2
            have h1D := (Finset.mem_sdiff.mp h1).2
            have h2A := (Finset.mem_sdiff.mp h2L).1
            have h2D := (Finset.mem_sdiff.mp h2L).2
            exact h1A ((hGsep e he h1D h2D).mpr h2A)
          · refine ⟨fun h1L => ?_, Finset.disjoint_right.mp hLR h2⟩
            have h2A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2
            have h2D := (Finset.mem_sdiff.mp h2).2
            have h1A := (Finset.mem_sdiff.mp h1L).1
            have h1D := (Finset.mem_sdiff.mp h1L).2
            exact h2A ((hGsep e he h1D h2D).mp h1A)
        rcases h e he with hc | hc
        · simp only [Finset.mem_union] at hc
          rcases hc with (hS | hCLm) | hCRm
          · exact Or.inl (Finset.mem_union_left _ hS)
          · exact absurd (hCL hCLm) hnoL.1
          · exact Or.inl (Finset.mem_union_right _ hCRm)
        · simp only [Finset.mem_union] at hc
          rcases hc with (hS | hCLm) | hCRm
          · exact Or.inr (Finset.mem_union_left _ hS)
          · exact absurd (hCL hCLm) hnoL.2
          · exact Or.inr (Finset.mem_union_right _ hCRm)
    · rintro ⟨hD, hL, hR⟩ e he
      rcases hpart e.1 with h1D | h1L | h1R
      · rcases hpart e.2 with h2D | h2L | h2R
        · rcases hD e he h1D h2D with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ h2))
        · rcases hL e he (Or.inr h2L) with h1 | h2
          · exact Or.inl (Finset.mem_union_left _ h1)
          · exact Or.inr (Finset.mem_union_left _ h2)
        · rcases hR e he (Or.inr h2R) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS | hCRm
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
            · exact Or.inl (Finset.mem_union_right _ hCRm)
          · rcases Finset.mem_union.mp h2 with hS | hCRm
            · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
            · exact Or.inr (Finset.mem_union_right _ hCRm)
      · rcases hL e he (Or.inl h1L) with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr (Finset.mem_union_left _ h2)
      · rcases hR e he (Or.inl h1R) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hS | hCRm
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
          · exact Or.inl (Finset.mem_union_right _ hCRm)
        · rcases Finset.mem_union.mp h2 with hS | hCRm
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
          · exact Or.inr (Finset.mem_union_right _ hCRm)
  let mL (S : Finset (Fin n)) : ℕ :=
    sInf { c : ℕ | ∃ CL ⊆ L, covL S CL ∧ CL.sum w = c }
  let mR (S : Finset (Fin n)) : ℕ :=
    sInf { c : ℕ | ∃ CR ⊆ R, covR S CR ∧ CR.sum w = c }
  have hmL_ne : ∀ S, ({ c : ℕ | ∃ CL ⊆ L, covL S CL ∧ CL.sum w = c }).Nonempty := fun S =>
    ⟨L.sum w, L, le_refl _, fun e _ h => h.elim (fun h1 => Or.inl (Finset.mem_union_right _ h1))
      (fun h2 => Or.inr (Finset.mem_union_right _ h2)), rfl⟩
  have hmR_ne : ∀ S, ({ c : ℕ | ∃ CR ⊆ R, covR S CR ∧ CR.sum w = c }).Nonempty := fun S =>
    ⟨R.sum w, R, le_refl _, fun e _ h => h.elim (fun h1 => Or.inl (Finset.mem_union_right _ h1))
      (fun h2 => Or.inr (Finset.mem_union_right _ h2)), rfl⟩
  have hmL_le : ∀ S CL, CL ⊆ L → covL S CL → mL S ≤ CL.sum w := fun S CL h1 h2 =>
    Nat.sInf_le ⟨CL, h1, h2, rfl⟩
  have hmR_le : ∀ S CR, CR ⊆ R → covR S CR → mR S ≤ CR.sum w := fun S CR h1 h2 =>
    Nat.sInf_le ⟨CR, h1, h2, rfl⟩
  have hsum_ge_K : ∀ S, S ⊆ D → covD S → K ≤ S.sum w + mL S + mR S := by
    intro S hSD hcovD
    obtain ⟨CL, hCL, hcovL, hCLw⟩ := Nat.sInf_mem (hmL_ne S)
    obtain ⟨CR, hCR, hcovR, hCRw⟩ := Nat.sInf_mem (hmR_ne S)
    have hcov : ∀ e ∈ G, e.1 ∈ S ∪ CL ∪ CR ∨ e.2 ∈ S ∪ CL ∪ CR :=
      (hcov_iff S CL CR hSD hCL hCR).mpr ⟨hcovD, hcovL, hcovR⟩
    have hK := hKmin (S ∪ CL ∪ CR) hcov
    have hdisj1 : Disjoint S CL := Disjoint.mono hSD hCL hDL
    have hdisj2 : Disjoint (S ∪ CL) CR := Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono hSD hCR hDR, Disjoint.mono hCL hCR hLR⟩
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hCLw, hCRw] at hK
    exact hK
  let goodS (S : Finset (Fin n)) : Prop :=
    covD S ∧ I ∩ D ⊆ S ∧ Disjoint S (O ∩ D) ∧ S.sum w + mL S + mR S = K
  let aS (S : Finset (Fin n)) (X : Finset (Fin k)) : ℕ :=
    if goodS S then
      (L.powerset.filter fun CL => covL S CL ∧ CL.sum w = mL S ∧ I ∩ L ⊆ CL ∧ Disjoint CL (O ∩ L) ∧
        ∀ i, i ∈ X ↔ p i ∈ CL).card
    else 0
  let tS (S : Finset (Fin n)) (Y : Finset (Fin l)) : ℕ :=
    if goodS S then
      (R.powerset.filter fun CR => covR S CR ∧ CR.sum w = mR S ∧ I ∩ R ⊆ CR ∧ Disjoint CR (O ∩ R) ∧
        ∀ j, j ∈ Y ↔ q j ∈ CR).card
    else 0
  have hF_sum : ∀ X Y, F X Y = ∑ S ∈ D.powerset, aS S X * tS S Y := by
    intro X Y
    rw [hF X Y]
    let big := Finset.univ.filter (fun C : Finset (Fin n) =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun C : Finset (Fin n) => C ∩ D)
      (s := big) (t := D.powerset) (fun C _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
    rw [hfib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSD : S ⊆ D := Finset.mem_powerset.mp hS
    by_cases hg : goodS S
    · simp only [aS, tS, hg, ite_true]
      let FL := L.powerset.filter fun CL => covL S CL ∧ CL.sum w = mL S ∧ I ∩ L ⊆ CL ∧ Disjoint CL (O ∩ L) ∧
        ∀ i, i ∈ X ↔ p i ∈ CL
      let FR := R.powerset.filter fun CR => covR S CR ∧ CR.sum w = mR S ∧ I ∩ R ⊆ CR ∧ Disjoint CR (O ∩ R) ∧
        ∀ j, j ∈ Y ↔ q j ∈ CR
      rw [← Finset.card_product]
      refine Finset.card_bij (fun C _ => (C ∩ L, C ∩ R)) ?_ ?_ ?_
      · intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hCbig, hCD⟩
        rcases (Finset.mem_filter.mp hCbig).2 with ⟨hcov, hCw, hIC, hCO, hCX, hCY⟩
        have hCeq : C = S ∪ (C ∩ L) ∪ (C ∩ R) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          rcases hpart x with hxD | hxL | hxR
          · rw [← hCD]; simp only [Finset.mem_inter, hxD, and_true]; tauto
          · have hxD : x ∉ D := (Finset.mem_sdiff.mp hxL).2
            have hxR : x ∉ R := Finset.disjoint_left.mp hLR hxL
            have hxS : x ∉ S := fun h => hxD (hSD h)
            simp [hxL, hxR, hxS]
          · have hxD : x ∉ D := (Finset.mem_sdiff.mp hxR).2
            have hxL : x ∉ L := Finset.disjoint_right.mp hLR hxR
            have hxS : x ∉ S := fun h => hxD (hSD h)
            simp [hxR, hxL, hxS]
        have hcov' := (hcov_iff S (C ∩ L) (C ∩ R) hSD Finset.inter_subset_right Finset.inter_subset_right).mp
          (hCeq ▸ hcov)
        have hdisj1 : Disjoint S (C ∩ L) := Disjoint.mono hSD Finset.inter_subset_right hDL
        have hdisj2 : Disjoint (S ∪ (C ∩ L)) (C ∩ R) := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono hSD Finset.inter_subset_right hDR,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hLR⟩
        have hsum_eq : S.sum w + (C ∩ L).sum w + (C ∩ R).sum w = K := by
          rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← hCeq, hCw]
        have h1 := hmL_le S (C ∩ L) Finset.inter_subset_right hcov'.2.1
        have h2 := hmR_le S (C ∩ R) Finset.inter_subset_right hcov'.2.2
        have hgK : S.sum w + mL S + mR S = K := hg.2.2.2
        have hCL_eq : (C ∩ L).sum w = mL S := by omega
        have hCR_eq : (C ∩ R).sum w = mR S := by omega
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hcov'.2.1, hCL_eq, Finset.inter_subset_inter_right hIC,
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hCO,
          fun i => by rw [Finset.mem_inter, and_iff_left (hpL i)]; exact hCX i⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hcov'.2.2, hCR_eq, Finset.inter_subset_inter_right hIC,
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hCO,
          fun j => by rw [Finset.mem_inter, and_iff_left (hqR j)]; exact hCY j⟩⟩
      · intro C1 h1 C2 h2 hEq
        have hCD1 := (Finset.mem_filter.mp h1).2
        have hCD2 := (Finset.mem_filter.mp h2).2
        have hCL := (Prod.mk.inj hEq).1
        have hCR := (Prod.mk.inj hEq).2
        ext x
        rcases hpart x with hxD | hxL | hxR
        · have := Finset.ext_iff.mp (hCD1.trans hCD2.symm) x; simpa [hxD] using this
        · have := Finset.ext_iff.mp hCL x; simpa [hxL] using this
        · have := Finset.ext_iff.mp hCR x; simpa [hxR] using this
      · rintro ⟨CL, CR⟩ hLRm
        rcases Finset.mem_product.mp hLRm with ⟨hCLm, hCRm⟩
        rcases Finset.mem_filter.mp hCLm with ⟨hCLsub, hcovL, hCLw, hIL, hOL, hCLX⟩
        rcases Finset.mem_filter.mp hCRm with ⟨hCRsub, hcovR, hCRw, hIR, hOR, hCRY⟩
        have hCL : CL ⊆ L := Finset.mem_powerset.mp hCLsub
        have hCR : CR ⊆ R := Finset.mem_powerset.mp hCRsub
        let C := S ∪ CL ∪ CR
        have hdisj1 : Disjoint S CL := Disjoint.mono hSD hCL hDL
        have hdisj2 : Disjoint (S ∪ CL) CR := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono hSD hCR hDR, Disjoint.mono hCL hCR hLR⟩
        refine ⟨C, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hcov_iff S CL CR hSD hCL hCR).mpr ⟨hg.1, hcovL, hcovR⟩,
            by rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hCLw, hCRw]; exact hg.2.2.2,
            ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro x hxI
            rcases hpart x with hxD | hxL | hxR
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hg.2.1 (Finset.mem_inter.mpr ⟨hxI, hxD⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hIL (Finset.mem_inter.mpr ⟨hxI, hxL⟩)))
            · exact Finset.mem_union_right _ (hIR (Finset.mem_inter.mpr ⟨hxI, hxR⟩))
          · rw [Finset.disjoint_left]
            intro x hxC hxO
            simp only [C, Finset.mem_union] at hxC
            rcases hxC with (hxS | hxCL) | hxCR
            · exact Finset.disjoint_left.mp hg.2.2.1 hxS (Finset.mem_inter.mpr ⟨hxO, hSD hxS⟩)
            · exact Finset.disjoint_left.mp hOL hxCL (Finset.mem_inter.mpr ⟨hxO, hCL hxCL⟩)
            · exact Finset.disjoint_left.mp hOR hxCR (Finset.mem_inter.mpr ⟨hxO, hCR hxCR⟩)
          · intro i
            rw [hCLX i]
            simp only [C, Finset.mem_union]
            constructor
            · intro h; exact Or.inl (Or.inr h)
            · rintro ((hS | hCLm) | hCRm)
              · exact absurd (hSD hS) (Finset.disjoint_right.mp hDL (hpL i))
              · exact hCLm
              · exact absurd (hCR hCRm) (Finset.disjoint_left.mp hLR (hpL i))
          · intro j
            rw [hCRY j]
            simp only [C, Finset.mem_union]
            constructor
            · intro h; exact Or.inr h
            · rintro ((hS | hCLm) | hCRm)
              · exact absurd (hSD hS) (Finset.disjoint_right.mp hDR (hqR j))
              · exact absurd (hCL hCLm) (Finset.disjoint_right.mp hLR (hqR j))
              · exact hCRm
          · ext x
            simp only [C, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hS | hCLm) | hCRm, hxD⟩
              · exact hS
              · exact absurd (hCL hCLm) (Finset.disjoint_left.mp hDL hxD)
              · exact absurd (hCR hCRm) (Finset.disjoint_left.mp hDR hxD)
            · intro hxS; exact ⟨Or.inl (Or.inl hxS), hSD hxS⟩
        · apply Prod.ext
          · ext x
            simp only [C, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hS | hCLm) | hCRm, hxL⟩
              · exact absurd (hSD hS) (Finset.disjoint_right.mp hDL hxL)
              · exact hCLm
              · exact absurd (hCR hCRm) (Finset.disjoint_left.mp hLR hxL)
            · intro hxCL; exact ⟨Or.inl (Or.inr hxCL), hCL hxCL⟩
          · ext x
            simp only [C, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hS | hCLm) | hCRm, hxR⟩
              · exact absurd (hSD hS) (Finset.disjoint_right.mp hDR hxR)
              · exact absurd (hCL hCLm) (Finset.disjoint_right.mp hLR hxR)
              · exact hCRm
            · intro hxCR; exact ⟨Or.inr hxCR, hCR hxCR⟩
    · simp only [aS, tS, hg, ite_false, mul_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hCbig hCD
      rcases (Finset.mem_filter.mp hCbig).2 with ⟨hcov, hCw, hIC, hCO, _, _⟩
      have hCeq : C = S ∪ (C ∩ L) ∪ (C ∩ R) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        rcases hpart x with hxD | hxL | hxR
        · rw [← hCD]; simp only [Finset.mem_inter, hxD, and_true]; tauto
        · have hxD : x ∉ D := (Finset.mem_sdiff.mp hxL).2
          have hxR : x ∉ R := Finset.disjoint_left.mp hLR hxL
          have hxS : x ∉ S := fun h => hxD (hSD h)
          simp [hxL, hxR, hxS]
        · have hxD : x ∉ D := (Finset.mem_sdiff.mp hxR).2
          have hxL : x ∉ L := Finset.disjoint_right.mp hLR hxR
          have hxS : x ∉ S := fun h => hxD (hSD h)
          simp [hxR, hxL, hxS]
      have hcov' := (hcov_iff S (C ∩ L) (C ∩ R) hSD Finset.inter_subset_right Finset.inter_subset_right).mp
        (hCeq ▸ hcov)
      have hdisj1 : Disjoint S (C ∩ L) := Disjoint.mono hSD Finset.inter_subset_right hDL
      have hdisj2 : Disjoint (S ∪ (C ∩ L)) (C ∩ R) := Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono hSD Finset.inter_subset_right hDR,
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hLR⟩
      have hsum_eq : S.sum w + (C ∩ L).sum w + (C ∩ R).sum w = K := by
        rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, ← hCeq, hCw]
      have h1 := hmL_le S (C ∩ L) Finset.inter_subset_right hcov'.2.1
      have h2 := hmR_le S (C ∩ R) Finset.inter_subset_right hcov'.2.2
      have hgeK := hsum_ge_K S hSD hcov'.1
      apply hg
      refine ⟨hcov'.1, ?_, ?_, by omega⟩
      · rw [← hCD]; exact Finset.inter_subset_inter_right hIC
      · rw [← hCD]; exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hCO
  have hcard_pow : D.powerset.card ≤ 2 ^ h := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hDh
  let e : D.powerset ≃ Fin D.powerset.card := D.powerset.equivFin
  let a' : Fin (2 ^ h) → Finset (Fin k) → ℕ := fun i X =>
    if hi : i.val < D.powerset.card then aS (e.symm ⟨i.val, hi⟩).1 X else 0
  let t' : Fin (2 ^ h) → Finset (Fin l) → ℕ := fun i Y =>
    if hi : i.val < D.powerset.card then tS (e.symm ⟨i.val, hi⟩).1 Y else 0
  refine ⟨a', t', fun X Y => ?_⟩
  rw [hF_sum X Y]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ h) => i.val < D.powerset.card)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ h) => ¬ i.val < D.powerset.card), a' i X * t' i Y = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot := (Finset.mem_filter.mp hi).2
    simp only [a', hnot, dite_false, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun S hS => ⟨(e ⟨S, hS⟩).val, by have := (e ⟨S, hS⟩).isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨S, hS⟩).isLt⟩
  · intro S1 h1 S2 h2 hEq
    have hv := congrArg Fin.val hEq
    dsimp only at hv
    have he := e.injective (Fin.ext hv)
    exact congrArg Subtype.val he
  · intro i hi
    have hilt := (Finset.mem_filter.mp hi).2
    refine ⟨(e.symm ⟨i.val, hilt⟩).1, (e.symm ⟨i.val, hilt⟩).2, Fin.ext ?_⟩
    simp
  · intro S hS
    have hilt := (e ⟨S, hS⟩).isLt
    simp only [a', t', hilt, dite_true]
    have heq : (⟨(e ⟨S, hS⟩).val, hilt⟩ : Fin D.powerset.card) = e ⟨S, hS⟩ := Fin.ext rfl
    rw [heq, Equiv.symm_apply_apply]

lemma sum_testBit_pow2 {b x : ℕ} (hx : x < 2 ^ b) :
    ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j => x.testBit j.val = true), 2 ^ j.val = x := by
  induction b generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ b ih =>
    have hq : x / 2 < 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ, mul_comm]
      omega
    have hih := ih hq
    have h1 : ∑ j ∈ (Finset.univ : Finset (Fin (b + 1))).filter (fun j => x.testBit j.val = true), 2 ^ j.val =
        ∑ j : Fin (b + 1), if x.testBit j.val = true then 2 ^ j.val else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [h1, Fin.sum_univ_succ]
    have hrest : ∑ j : Fin b, (if x.testBit j.succ.val = true then 2 ^ j.succ.val else 0) =
        2 * ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j => (x / 2).testBit j.val = true), 2 ^ j.val := by
      rw [Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have htb : ∀ j : Fin b, x.testBit (j.val + 1) = (x / 2).testBit j.val := fun j => by
        rw [Nat.testBit_div_two]
      have hf : (Finset.univ : Finset (Fin b)).filter (fun j => x.testBit j.succ.val = true) =
          (Finset.univ : Finset (Fin b)).filter (fun j => (x / 2).testBit j.val = true) := by
        ext j; simp [Fin.val_succ, htb j]
      rw [← hf]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.val_succ, pow_succ, mul_comm]
    rw [hrest, hih]
    have h0 : x.testBit 0 = decide (x % 2 = 1) := Nat.testBit_zero x
    simp only [Fin.val_zero, pow_zero, h0]
    by_cases hm : x % 2 = 1
    · simp only [hm, decide_true, ite_true]; omega
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false]; omega

def cutSet {h : ℕ} (u : Fin (2 ^ h)) : Finset (Fin h) :=
  Finset.univ.filter fun i : Fin h => u.val.testBit i.val = true

lemma cutSet_inj {h : ℕ} : Function.Injective (@cutSet h) := by
  intro u1 u2 heq
  apply Fin.ext
  have h1 := sum_testBit_pow2 u1.isLt
  have h2 := sum_testBit_pow2 u2.isLt
  rw [← h1, ← h2]
  change ∑ j ∈ cutSet u1, 2 ^ j.val = ∑ j ∈ cutSet u2, 2 ^ j.val
  rw [heq]

set_option maxHeartbeats 800000 in
lemma factors_to_clean_host {k l : ℕ} (h b : ℕ) (F : Finset (Fin k) → Finset (Fin l) → ℕ)
    (hpos : ∃ X Y, 0 < F X Y) (hbound : ∀ X Y, F X Y < 2 ^ b) (hfac : factors h F) :
    ∃ n ≤ k + l + h + b * 2 ^ h * (2 ^ k + 2 ^ l) + 4 * b, host h F n true := by
  classical
  obtain ⟨a0, t0, hF0⟩ := hfac
  let a : Fin (2 ^ h) → Finset (Fin k) → ℕ := fun u X =>
    if ∃ Y, 0 < t0 u Y then a0 u X else 0
  let t : Fin (2 ^ h) → Finset (Fin l) → ℕ := fun u Y =>
    if ∃ X, 0 < a0 u X then t0 u Y else 0
  have hFat : ∀ X Y, F X Y = ∑ u, a u X * t u Y := by
    intro X Y
    rw [hF0 X Y]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [a, t]
    split_ifs with h1 h2 h2
    · rfl
    · push Not at h2; have := Nat.eq_zero_of_le_zero (h2 X); simp [this]
    · push Not at h1; have := Nat.eq_zero_of_le_zero (h1 Y); simp [this]
    · push Not at h1; have := Nat.eq_zero_of_le_zero (h1 Y); simp [this]
  have ha_lt : ∀ u X, a u X < 2 ^ b := by
    intro u X
    simp only [a]
    split_ifs with h1
    · obtain ⟨Y, hY⟩ := h1
      have hle : a0 u X * t0 u Y ≤ F X Y := by
        rw [hF0 X Y]
        exact Finset.single_le_sum (f := fun i => a0 i X * t0 i Y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have h1' : a0 u X ≤ a0 u X * t0 u Y := Nat.le_mul_of_pos_right _ hY
      exact lt_of_le_of_lt (h1'.trans hle) (hbound X Y)
    · exact Nat.two_pow_pos b
  have ht_lt : ∀ u Y, t u Y < 2 ^ b := by
    intro u Y
    simp only [t]
    split_ifs with h1
    · obtain ⟨X, hX⟩ := h1
      have hle : a0 u X * t0 u Y ≤ F X Y := by
        rw [hF0 X Y]
        exact Finset.single_le_sum (f := fun i => a0 i X * t0 i Y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have h1' : t0 u Y ≤ a0 u X * t0 u Y := Nat.le_mul_of_pos_left _ hX
      exact lt_of_le_of_lt (h1'.trans hle) (hbound X Y)
    · exact Nat.two_pow_pos b
  let SelL := { s : Fin (2 ^ h) × Finset (Fin k) × Fin b // (a s.1 s.2.1).testBit s.2.2.val = true }
  let SelR := { s : Fin (2 ^ h) × Finset (Fin l) × Fin b // (t s.1 s.2.1).testBit s.2.2.val = true }
  let Node := Fin k ⊕ Fin l ⊕ Fin h ⊕ SelL ⊕ SelR ⊕ (Fin b × Fin 2) ⊕ (Fin b × Fin 2)
  let n := Fintype.card Node
  have hn_le : n ≤ k + l + h + b * 2 ^ h * (2 ^ k + 2 ^ l) + 4 * b := by
    have hcL : Fintype.card SelL ≤ 2 ^ h * 2 ^ k * b := by
      calc Fintype.card SelL ≤ Fintype.card (Fin (2 ^ h) × Finset (Fin k) × Fin b) :=
            Fintype.card_subtype_le _
        _ = 2 ^ h * (2 ^ k * b) := by simp [Fintype.card_prod, Fintype.card_finset]
        _ = 2 ^ h * 2 ^ k * b := by ring
    have hcR : Fintype.card SelR ≤ 2 ^ h * 2 ^ l * b := by
      calc Fintype.card SelR ≤ Fintype.card (Fin (2 ^ h) × Finset (Fin l) × Fin b) :=
            Fintype.card_subtype_le _
        _ = 2 ^ h * (2 ^ l * b) := by simp [Fintype.card_prod, Fintype.card_finset]
        _ = 2 ^ h * 2 ^ l * b := by ring
    have hn_eq : n = k + l + h + Fintype.card SelL + Fintype.card SelR + 2 * b + 2 * b := by
      simp only [n, Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    nlinarith
  let e : Node ≃ Fin n := Fintype.equivFin Node
  let vP (i : Fin k) : Node := Sum.inl i
  let vQ (j : Fin l) : Node := Sum.inr (Sum.inl j)
  let vD (i : Fin h) : Node := Sum.inr (Sum.inr (Sum.inl i))
  let vSL (s : SelL) : Node := Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
  let vSR (s : SelR) : Node := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))
  let vEL (m : Fin b) (c : Fin 2) : Node := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, c))))))
  let vER (m : Fin b) (c : Fin 2) : Node := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, c))))))
  let wtN : Node → ℕ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr (Sum.inl _)) => 2
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => 1 + (cutSet s.1.1).card + s.1.2.1.card
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))) => 1 + (cutSet s.1.1).card + s.1.2.1.card
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => 1
  let isA : Node → Prop
    | Sum.inl _ => True
    | Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr (Sum.inl _)) => False
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => True
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => False
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => True
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => False
  let isD : Node → Prop
    | Sum.inr (Sum.inr (Sum.inl _)) => True
    | _ => False
  let edgeN (x y : Node) : Prop :=
    (∃ s1 s2 : SelL, s1 ≠ s2 ∧ x = vSL s1 ∧ y = vSL s2) ∨
    (∃ s1 s2 : SelR, s1 ≠ s2 ∧ x = vSR s1 ∧ y = vSR s2) ∨
    (∃ (s : SelL) (i : Fin h), i ∈ cutSet s.1.1 ∧ x = vSL s ∧ y = vD i) ∨
    (∃ (s : SelL) (i : Fin k), i ∈ s.1.2.1 ∧ x = vSL s ∧ y = vP i) ∨
    (∃ (s : SelR) (i : Fin h), i ∈ cutSet s.1.1 ∧ x = vSR s ∧ y = vD i) ∨
    (∃ (s : SelR) (j : Fin l), j ∈ s.1.2.1 ∧ x = vSR s ∧ y = vQ j) ∨
    (∃ m : Fin b, x = vEL m 0 ∧ y = vEL m 1) ∨
    (∃ m : Fin b, x = vER m 0 ∧ y = vER m 1) ∨
    (∃ (s : SelL) (m : Fin b), s.1.2.2.val ≤ m.val ∧ x = vSL s ∧ y = vEL m 0) ∨
    (∃ (s : SelR) (m : Fin b), s.1.2.2.val ≤ m.val ∧ x = vSR s ∧ y = vER m 0)
  let G : Finset (Fin n × Fin n) := Finset.univ.filter fun xy => edgeN (e.symm xy.1) (e.symm xy.2)
  let w : Fin n → ℕ := fun x => wtN (e.symm x)
  let D : Finset (Fin n) := Finset.univ.filter fun x => isD (e.symm x)
  let A : Finset (Fin n) := Finset.univ.filter fun x => isA (e.symm x)
  let p : Fin k → Fin n := fun i => e (vP i)
  let q : Fin l → Fin n := fun j => e (vQ j)
  let SL_sum : ℕ := ∑ s : SelL, wtN (vSL s)
  let SR_sum : ℕ := ∑ s : SelR, wtN (vSR s)
  let K : ℕ := SL_sum + SR_sum + 2 * b - 2
  have hex_pair : ∃ (u : Fin (2 ^ h)) (X : Finset (Fin k)) (Y : Finset (Fin l)) (jL jR : Fin b),
      (a u X).testBit jL.val = true ∧ (t u Y).testBit jR.val = true := by
    obtain ⟨X, Y, hFpos⟩ := hpos
    rw [hFat X Y] at hFpos
    have hex_u : ∃ u : Fin (2 ^ h), 0 < a u X * t u Y := by
      by_contra hno
      push Not at hno
      have h0 : ∑ u : Fin (2 ^ h), a u X * t u Y = 0 :=
        Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hno u)
      omega
    obtain ⟨u, hu⟩ := hex_u
    have ha_pos : 0 < a u X := Nat.pos_of_mul_pos_right hu
    have ht_pos : 0 < t u Y := Nat.pos_of_mul_pos_left hu
    have hL : ∃ jL : Fin b, (a u X).testBit jL.val = true := by
      by_contra hno; push Not at hno
      have := sum_testBit_pow2 (ha_lt u X)
      have hf : (Finset.univ : Finset (Fin b)).filter (fun j => (a u X).testBit j.val = true) = ∅ := by
        ext j; simp [hno j]
      rw [hf, Finset.sum_empty] at this; omega
    have hR : ∃ jR : Fin b, (t u Y).testBit jR.val = true := by
      by_contra hno; push Not at hno
      have := sum_testBit_pow2 (ht_lt u Y)
      have hf : (Finset.univ : Finset (Fin b)).filter (fun j => (t u Y).testBit j.val = true) = ∅ := by
        ext j; simp [hno j]
      rw [hf, Finset.sum_empty] at this; omega
    obtain ⟨jL, hjL⟩ := hL
    obtain ⟨jR, hjR⟩ := hR
    exact ⟨u, X, Y, jL, jR, hjL, hjR⟩
  have hSL_ge1 : 1 ≤ SL_sum := by
    obtain ⟨u, X, _, jL, _, hjL, _⟩ := hex_pair
    let s : SelL := ⟨(u, X, jL), hjL⟩
    have h1 : wtN (vSL s) ≤ SL_sum := Finset.single_le_sum (f := fun s : SelL => wtN (vSL s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    simp only [wtN, vSL] at h1
    omega
  have hSR_ge1 : 1 ≤ SR_sum := by
    obtain ⟨u, _, Y, _, jR, _, hjR⟩ := hex_pair
    let s : SelR := ⟨(u, Y, jR), hjR⟩
    have h1 : wtN (vSR s) ≤ SR_sum := Finset.single_le_sum (f := fun s : SelR => wtN (vSR s)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    simp only [wtN, vSR] at h1
    omega
  have hsum_node : ∀ C : Finset (Fin n),
      let CN : Finset Node := C.map e.symm.toEmbedding
      C.sum w =
        (Finset.univ.filter fun i : Fin k => vP i ∈ CN).card +
        (Finset.univ.filter fun j : Fin l => vQ j ∈ CN).card +
        2 * (Finset.univ.filter fun i : Fin h => vD i ∈ CN).card +
        (Finset.univ.filter fun s : SelL => vSL s ∈ CN).sum (fun s => wtN (vSL s)) +
        (Finset.univ.filter fun s : SelR => vSR s ∈ CN).sum (fun s => wtN (vSR s)) +
        (Finset.univ.filter fun mc : Fin b × Fin 2 => vEL mc.1 mc.2 ∈ CN).card +
        (Finset.univ.filter fun mc : Fin b × Fin 2 => vER mc.1 mc.2 ∈ CN).card := by
    intro C
    let CN : Finset Node := C.map e.symm.toEmbedding
    have h1 : C.sum w = CN.sum wtN := by
      rw [Finset.sum_map]
      rfl
    rw [h1]
    have h2 : CN.sum wtN = ∑ x : Fin k ⊕ Fin l ⊕ Fin h ⊕ SelL ⊕ SelR ⊕ (Fin b × Fin 2) ⊕ (Fin b × Fin 2),
        if x ∈ CN then wtN x else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2]
    simp only [Fintype.sum_sum_type, wtN, vP, vQ, vD, vSL, vSR, vEL, vER,
      Finset.card_filter, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    dsimp only [CN]
    simp only [add_assoc]
    congr!
  have hcov_iff_N : ∀ C : Finset (Fin n),
      (∀ xy ∈ G, xy.1 ∈ C ∨ xy.2 ∈ C) ↔
      ∀ x y : Node, edgeN x y → x ∈ C.map e.symm.toEmbedding ∨ y ∈ C.map e.symm.toEmbedding := by
    intro C
    constructor
    · intro h x y hxy
      have hmem : (e x, e y) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxy⟩
      rcases h (e x, e y) hmem with h1 | h2
      · exact Or.inl (Finset.mem_map.mpr ⟨e x, h1, by simp⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨e y, h2, by simp⟩)
    · intro h xy hxy
      have hedge := (Finset.mem_filter.mp hxy).2
      rcases h (e.symm xy.1) (e.symm xy.2) hedge with h1 | h2
      · obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h1
        exact Or.inl (by rwa [e.symm.injective heq] at hz)
      · obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp h2
        exact Or.inr (by rwa [e.symm.injective heq] at hz)
  have hmin_char : ∀ C : Finset (Fin n), (∀ xy ∈ G, xy.1 ∈ C ∨ xy.2 ∈ C) →
      K ≤ C.sum w ∧
      (C.sum w = K ↔
        ∃ (sL : SelL) (sR : SelR),
          sL.1.1 = sR.1.1 ∧
          (∀ i : Fin h, vD i ∈ C.map e.symm.toEmbedding ↔ i ∈ cutSet sL.1.1) ∧
          (∀ i : Fin k, vP i ∈ C.map e.symm.toEmbedding ↔ i ∈ sL.1.2.1) ∧
          (∀ j : Fin l, vQ j ∈ C.map e.symm.toEmbedding ↔ j ∈ sR.1.2.1) ∧
          (∀ s : SelL, vSL s ∈ C.map e.symm.toEmbedding ↔ s ≠ sL) ∧
          (∀ s : SelR, vSR s ∈ C.map e.symm.toEmbedding ↔ s ≠ sR) ∧
          (∀ m : Fin b,
            ((vEL m 0 ∈ C.map e.symm.toEmbedding ∧ vEL m 1 ∉ C.map e.symm.toEmbedding) ∨
             (m.val < sL.1.2.2.val ∧ vEL m 0 ∉ C.map e.symm.toEmbedding ∧ vEL m 1 ∈ C.map e.symm.toEmbedding))) ∧
          (∀ m : Fin b,
            ((vER m 0 ∈ C.map e.symm.toEmbedding ∧ vER m 1 ∉ C.map e.symm.toEmbedding) ∨
             (m.val < sR.1.2.2.val ∧ vER m 0 ∉ C.map e.symm.toEmbedding ∧ vER m 1 ∈ C.map e.symm.toEmbedding)))) := by
    intro C hcov
    have hcovN := (hcov_iff_N C).mp hcov
    let CN : Finset Node := C.map e.symm.toEmbedding
    let cP := (Finset.univ.filter fun i : Fin k => vP i ∈ CN).card
    let cQ := (Finset.univ.filter fun j : Fin l => vQ j ∈ CN).card
    let cD := (Finset.univ.filter fun i : Fin h => vD i ∈ CN).card
    let cSL := (Finset.univ.filter fun s : SelL => vSL s ∈ CN).sum (fun s => wtN (vSL s))
    let cSR := (Finset.univ.filter fun s : SelR => vSR s ∈ CN).sum (fun s => wtN (vSR s))
    let cEL := (Finset.univ.filter fun mc : Fin b × Fin 2 => vEL mc.1 mc.2 ∈ CN).card
    let cER := (Finset.univ.filter fun mc : Fin b × Fin 2 => vER mc.1 mc.2 ∈ CN).card
    have hCw : C.sum w = cP + cQ + 2 * cD + cSL + cSR + cEL + cER := hsum_node C
    have hEL_ge : b ≤ cEL := by
      have hfib : cEL = ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card := by
        simp only [cEL, Finset.card_filter, Fintype.sum_prod_type]
      rw [hfib]
      calc b = ∑ _m : Fin b, 1 := by simp
        _ ≤ ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card := by
            refine Finset.sum_le_sum fun m _ => ?_
            rcases hcovN (vEL m 0) (vEL m 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩))))))) with h0 | h1
            · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
            · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have hER_ge : b ≤ cER := by
      have hfib : cER = ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card := by
        simp only [cER, Finset.card_filter, Fintype.sum_prod_type]
      rw [hfib]
      calc b = ∑ _m : Fin b, 1 := by simp
        _ ≤ ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card := by
            refine Finset.sum_le_sum fun m _ => ?_
            rcases hcovN (vER m 0) (vER m 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))))))) with h0 | h1
            · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
            · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    have hL_ge : SL_sum - 1 ≤ cD + cP + cSL := by
      by_cases hall : ∀ s : SelL, vSL s ∈ CN
      · have : cSL = SL_sum := by
          have hf : (Finset.univ.filter fun s : SelL => vSL s ∈ CN) = Finset.univ := by ext s; simp [hall s]
          simp [cSL, hf, SL_sum]
        omega
      · push Not at hall
        obtain ⟨sL, hsL⟩ := hall
        have huniq : ∀ s : SelL, s ≠ sL → vSL s ∈ CN := by
          intro s hne
          rcases hcovN (vSL s) (vSL sL) (Or.inl ⟨s, sL, hne, rfl, rfl⟩) with h1 | h2
          · exact h1
          · exact absurd h2 hsL
        have hcSL_eq : cSL + wtN (vSL sL) = SL_sum := by
          have hf : (Finset.univ.filter fun s : SelL => vSL s ∈ CN) = Finset.univ.erase sL := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ⟨fun hm heq => by subst heq; exact hsL hm, fun hne => huniq s hne⟩
          simp only [cSL, SL_sum, hf]
          exact Finset.sum_erase_add _ _ (Finset.mem_univ sL)
        have hDsub : cutSet sL.1.1 ⊆ Finset.univ.filter fun i : Fin h => vD i ∈ CN := by
          intro i hi
          rcases hcovN (vSL sL) (vD i) (Or.inr (Or.inr (Or.inl ⟨sL, i, hi, rfl, rfl⟩))) with h1 | h2
          · exact absurd h1 hsL
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hPsub : sL.1.2.1 ⊆ Finset.univ.filter fun i : Fin k => vP i ∈ CN := by
          intro i hi
          rcases hcovN (vSL sL) (vP i) (Or.inr (Or.inr (Or.inr (Or.inl ⟨sL, i, hi, rfl, rfl⟩)))) with h1 | h2
          · exact absurd h1 hsL
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hcD_ge : (cutSet sL.1.1).card ≤ cD := Finset.card_le_card hDsub
        have hcP_ge : sL.1.2.1.card ≤ cP := Finset.card_le_card hPsub
        simp only [wtN, vSL] at hcSL_eq
        omega
    have hR_ge : SR_sum - 1 ≤ cD + cQ + cSR := by
      by_cases hall : ∀ s : SelR, vSR s ∈ CN
      · have : cSR = SR_sum := by
          have hf : (Finset.univ.filter fun s : SelR => vSR s ∈ CN) = Finset.univ := by ext s; simp [hall s]
          simp [cSR, hf, SR_sum]
        omega
      · push Not at hall
        obtain ⟨sR, hsR⟩ := hall
        have huniq : ∀ s : SelR, s ≠ sR → vSR s ∈ CN := by
          intro s hne
          rcases hcovN (vSR s) (vSR sR) (Or.inr (Or.inl ⟨s, sR, hne, rfl, rfl⟩)) with h1 | h2
          · exact h1
          · exact absurd h2 hsR
        have hcSR_eq : cSR + wtN (vSR sR) = SR_sum := by
          have hf : (Finset.univ.filter fun s : SelR => vSR s ∈ CN) = Finset.univ.erase sR := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ⟨fun hm heq => by subst heq; exact hsR hm, fun hne => huniq s hne⟩
          simp only [cSR, SR_sum, hf]
          exact Finset.sum_erase_add _ _ (Finset.mem_univ sR)
        have hDsub : cutSet sR.1.1 ⊆ Finset.univ.filter fun i : Fin h => vD i ∈ CN := by
          intro i hi
          rcases hcovN (vSR sR) (vD i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sR, i, hi, rfl, rfl⟩))))) with h1 | h2
          · exact absurd h1 hsR
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hQsub : sR.1.2.1 ⊆ Finset.univ.filter fun j : Fin l => vQ j ∈ CN := by
          intro j hj
          rcases hcovN (vSR sR) (vQ j) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sR, j, hj, rfl, rfl⟩)))))) with h1 | h2
          · exact absurd h1 hsR
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have hcD_ge : (cutSet sR.1.1).card ≤ cD := Finset.card_le_card hDsub
        have hcQ_ge : sR.1.2.1.card ≤ cQ := Finset.card_le_card hQsub
        simp only [wtN, vSR] at hcSR_eq
        omega
    refine ⟨by omega, ?_⟩
    constructor
    · intro hEq
      have hL_eq : cD + cP + cSL = SL_sum - 1 := by omega
      have hR_eq : cD + cQ + cSR = SR_sum - 1 := by omega
      have hEL_eq : cEL = b := by omega
      have hER_eq : cER = b := by omega
      have hexL : ∃ sL : SelL, vSL sL ∉ CN := by
        by_contra hall; push Not at hall
        have : cSL = SL_sum := by
          have hf : (Finset.univ.filter fun s : SelL => vSL s ∈ CN) = Finset.univ := by ext s; simp [hall s]
          simp [cSL, hf, SL_sum]
        omega
      have hexR : ∃ sR : SelR, vSR sR ∉ CN := by
        by_contra hall; push Not at hall
        have : cSR = SR_sum := by
          have hf : (Finset.univ.filter fun s : SelR => vSR s ∈ CN) = Finset.univ := by ext s; simp [hall s]
          simp [cSR, hf, SR_sum]
        omega
      obtain ⟨sL, hsL⟩ := hexL
      obtain ⟨sR, hsR⟩ := hexR
      have huniqL : ∀ s : SelL, vSL s ∈ CN ↔ s ≠ sL := by
        intro s; refine ⟨fun hm heq => hsL (heq ▸ hm), fun hne => ?_⟩
        rcases hcovN (vSL s) (vSL sL) (Or.inl ⟨s, sL, hne, rfl, rfl⟩) with h1 | h2
        · exact h1
        · exact absurd h2 hsL
      have huniqR : ∀ s : SelR, vSR s ∈ CN ↔ s ≠ sR := by
        intro s; refine ⟨fun hm heq => hsR (heq ▸ hm), fun hne => ?_⟩
        rcases hcovN (vSR s) (vSR sR) (Or.inr (Or.inl ⟨s, sR, hne, rfl, rfl⟩)) with h1 | h2
        · exact h1
        · exact absurd h2 hsR
      have hcSL_eq : cSL + (1 + (cutSet sL.1.1).card + sL.1.2.1.card) = SL_sum := by
        have hf : (Finset.univ.filter fun s : SelL => vSL s ∈ CN) = Finset.univ.erase sL := by
          ext s; simp [huniqL s]
        simp only [cSL, SL_sum, hf]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ sL)
      have hcSR_eq : cSR + (1 + (cutSet sR.1.1).card + sR.1.2.1.card) = SR_sum := by
        have hf : (Finset.univ.filter fun s : SelR => vSR s ∈ CN) = Finset.univ.erase sR := by
          ext s; simp [huniqR s]
        simp only [cSR, SR_sum, hf]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ sR)
      have hDsubL : cutSet sL.1.1 ⊆ Finset.univ.filter fun i : Fin h => vD i ∈ CN := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcovN (vSL sL) (vD i)
          (Or.inr (Or.inr (Or.inl ⟨sL, i, hi, rfl, rfl⟩)))).resolve_left hsL⟩
      have hPsubL : sL.1.2.1 ⊆ Finset.univ.filter fun i : Fin k => vP i ∈ CN := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcovN (vSL sL) (vP i)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨sL, i, hi, rfl, rfl⟩))))).resolve_left hsL⟩
      have hDsubR : cutSet sR.1.1 ⊆ Finset.univ.filter fun i : Fin h => vD i ∈ CN := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcovN (vSR sR) (vD i)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sR, i, hi, rfl, rfl⟩)))))).resolve_left hsR⟩
      have hQsubR : sR.1.2.1 ⊆ Finset.univ.filter fun j : Fin l => vQ j ∈ CN := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcovN (vSR sR) (vQ j)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sR, j, hj, rfl, rfl⟩))))))).resolve_left hsR⟩
      have hDeqL : cutSet sL.1.1 = Finset.univ.filter fun i : Fin h => vD i ∈ CN :=
        Finset.eq_of_subset_of_card_le hDsubL (by have := Finset.card_le_card hPsubL; omega)
      have hPeqL : sL.1.2.1 = Finset.univ.filter fun i : Fin k => vP i ∈ CN :=
        Finset.eq_of_subset_of_card_le hPsubL (by have := Finset.card_le_card hDsubL; omega)
      have hDeqR : cutSet sR.1.1 = Finset.univ.filter fun i : Fin h => vD i ∈ CN :=
        Finset.eq_of_subset_of_card_le hDsubR (by have := Finset.card_le_card hQsubR; omega)
      have hQeqR : sR.1.2.1 = Finset.univ.filter fun j : Fin l => vQ j ∈ CN :=
        Finset.eq_of_subset_of_card_le hQsubR (by have := Finset.card_le_card hDsubR; omega)
      have hu_eq : sL.1.1 = sR.1.1 := cutSet_inj (hDeqL.trans hDeqR.symm)
      refine ⟨sL, sR, hu_eq, ?_, ?_, ?_, huniqL, huniqR, ?_, ?_⟩
      · intro i; have := Finset.ext_iff.mp hDeqL i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.symm
      · intro i; have := Finset.ext_iff.mp hPeqL i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.symm
      · intro j; have := Finset.ext_iff.mp hQeqR j; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.symm
      · intro m
        have hfib : ∑ m' : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m' c ∈ CN).card = b := by
          simpa only [cEL, Finset.card_filter, Fintype.sum_prod_type] using hEL_eq
        have hge1 : ∀ m' : Fin b, 1 ≤ (Finset.univ.filter fun c : Fin 2 => vEL m' c ∈ CN).card := by
          intro m'
          rcases hcovN (vEL m' 0) (vEL m' 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m', rfl, rfl⟩))))))) with h0 | h1
          · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hm1 : (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card = 1 := by
          by_contra hne
          have hgt : 2 ≤ (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card := by have := hge1 m; omega
          have hsum_gt : b + 1 ≤ ∑ m' : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m' c ∈ CN).card := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
            have hrest : b - 1 ≤ ∑ m' ∈ Finset.univ.erase m, (Finset.univ.filter fun c : Fin 2 => vEL m' c ∈ CN).card := by
              calc b - 1 = ∑ _m' ∈ Finset.univ.erase m, 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun m' _ => hge1 m'
            have hbpos : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at m; exact m.elim0)
            omega
          omega
        by_cases h0 : vEL m 0 ∈ CN
        · left; refine ⟨h0, fun h1 => ?_⟩
          have h2 : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have := Finset.card_le_card h2; simp at this; omega
        · right
          have h1 : vEL m 1 ∈ CN := (hcovN (vEL m 0) (vEL m 1)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))))))).resolve_left h0
          have hlt : m.val < sL.1.2.2.val := by
            by_contra hge
            have hle : sL.1.2.2.val ≤ m.val := by omega
            exact h0 ((hcovN (vSL sL) (vEL m 0)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sL, m, hle, rfl, rfl⟩)))))))))).resolve_left hsL)
          exact ⟨hlt, h0, h1⟩
      · intro m
        have hfib : ∑ m' : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m' c ∈ CN).card = b := by
          simpa only [cER, Finset.card_filter, Fintype.sum_prod_type] using hER_eq
        have hge1 : ∀ m' : Fin b, 1 ≤ (Finset.univ.filter fun c : Fin 2 => vER m' c ∈ CN).card := by
          intro m'
          rcases hcovN (vER m' 0) (vER m' 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m', rfl, rfl⟩)))))))) with h0 | h1
          · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        have hm1 : (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card = 1 := by
          by_contra hne
          have hgt : 2 ≤ (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card := by have := hge1 m; omega
          have hsum_gt : b + 1 ≤ ∑ m' : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m' c ∈ CN).card := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
            have hrest : b - 1 ≤ ∑ m' ∈ Finset.univ.erase m, (Finset.univ.filter fun c : Fin 2 => vER m' c ∈ CN).card := by
              calc b - 1 = ∑ _m' ∈ Finset.univ.erase m, 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun m' _ => hge1 m'
            have hbpos : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at m; exact m.elim0)
            omega
          omega
        by_cases h0 : vER m 0 ∈ CN
        · left; refine ⟨h0, fun h1 => ?_⟩
          have h2 : ({0, 1} : Finset (Fin 2)) ⊆ Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have := Finset.card_le_card h2; simp at this; omega
        · right
          have h1 : vER m 1 ∈ CN := (hcovN (vER m 0) (vER m 1)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩))))))))).resolve_left h0
          have hlt : m.val < sR.1.2.2.val := by
            by_contra hge
            have hle : sR.1.2.2.val ≤ m.val := by omega
            exact h0 ((hcovN (vSR sR) (vER m 0)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨sR, m, hle, rfl, rfl⟩)))))))))).resolve_left hsR)
          exact ⟨hlt, h0, h1⟩
    · rintro ⟨sL, sR, hu, hDc, hPc, hQc, hSLc, hSRc, hELc, hERc⟩
      have hcD_eq : cD = (cutSet sL.1.1).card := by
        dsimp only [cD]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hDc i
      have hcP_eq : cP = sL.1.2.1.card := by
        dsimp only [cP]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hPc i
      have hcQ_eq : cQ = sR.1.2.1.card := by
        dsimp only [cQ]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hQc j
      have hcSL_eq : cSL + (1 + (cutSet sL.1.1).card + sL.1.2.1.card) = SL_sum := by
        have hf : (Finset.univ.filter fun s : SelL => vSL s ∈ CN) = Finset.univ.erase sL := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact hSLc s
        simp only [cSL, SL_sum, hf]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ sL)
      have hcSR_eq : cSR + (1 + (cutSet sR.1.1).card + sR.1.2.1.card) = SR_sum := by
        have hf : (Finset.univ.filter fun s : SelR => vSR s ∈ CN) = Finset.univ.erase sR := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact hSRc s
        simp only [cSR, SR_sum, hf]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ sR)
      have hcEL_eq : cEL = b := by
        have hfib : cEL = ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card := by
          simp only [cEL, Finset.card_filter, Fintype.sum_prod_type]
        rw [hfib]
        have h1 : ∀ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN).card = 1 := by
          intro m
          rcases hELc m with ⟨h0, h1⟩ | ⟨_, h0, h1⟩
          · have hf : (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN) = {0} := by
              ext c; dsimp only [CN]
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.reduceEq, iff_true, iff_false] <;> first | exact h0 | exact h1
            rw [hf, Finset.card_singleton]
          · have hf : (Finset.univ.filter fun c : Fin 2 => vEL m c ∈ CN) = {1} := by
              ext c; dsimp only [CN]
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.reduceEq, iff_true, iff_false] <;> first | exact h0 | exact h1
            rw [hf, Finset.card_singleton]
        simp [h1]
      have hcER_eq : cER = b := by
        have hfib : cER = ∑ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card := by
          simp only [cER, Finset.card_filter, Fintype.sum_prod_type]
        rw [hfib]
        have h1 : ∀ m : Fin b, (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN).card = 1 := by
          intro m
          rcases hERc m with ⟨h0, h1⟩ | ⟨_, h0, h1⟩
          · have hf : (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN) = {0} := by
              ext c; dsimp only [CN]
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.reduceEq, iff_true, iff_false] <;> first | exact h0 | exact h1
            rw [hf, Finset.card_singleton]
          · have hf : (Finset.univ.filter fun c : Fin 2 => vER m c ∈ CN) = {1} := by
              ext c; dsimp only [CN]
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.reduceEq, iff_true, iff_false] <;> first | exact h0 | exact h1
            rw [hf, Finset.card_singleton]
        simp [h1]
      rw [hCw, hcD_eq, hcP_eq, hcQ_eq, hcEL_eq, hcER_eq, ← hu] at *
      omega
  let mkCover (sL : SelL) (sR : SelR) (fL : Fin sL.1.2.2.val → Bool) (fR : Fin sR.1.2.2.val → Bool) : Finset (Fin n) :=
    (Finset.univ.filter fun x : Node =>
      match x with
      | Sum.inl i => i ∈ sL.1.2.1
      | Sum.inr (Sum.inl j) => j ∈ sR.1.2.1
      | Sum.inr (Sum.inr (Sum.inl i)) => i ∈ cutSet sL.1.1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => s ≠ sL
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))) => s ≠ sR
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, c)))))) =>
          if hm : m.val < sL.1.2.2.val then (if fL ⟨m.val, hm⟩ then c = 1 else c = 0) else c = 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, c)))))) =>
          if hm : m.val < sR.1.2.2.val then (if fR ⟨m.val, hm⟩ then c = 1 else c = 0) else c = 0).map e.toEmbedding
  have hmk_cov : ∀ (sL : SelL) (sR : SelR) (hu : sL.1.1 = sR.1.1) fL fR,
      (∀ xy ∈ G, xy.1 ∈ mkCover sL sR fL fR ∨ xy.2 ∈ mkCover sL sR fL fR) ∧
      (mkCover sL sR fL fR).sum w = K := by
    intro sL sR hu fL fR
    have hmem_N : ∀ x : Node, x ∈ (mkCover sL sR fL fR).map e.symm.toEmbedding ↔
        match x with
        | Sum.inl i => i ∈ sL.1.2.1
        | Sum.inr (Sum.inl j) => j ∈ sR.1.2.1
        | Sum.inr (Sum.inr (Sum.inl i)) => i ∈ cutSet sL.1.1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => s ≠ sL
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))) => s ≠ sR
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, c)))))) =>
            if hm : m.val < sL.1.2.2.val then (if fL ⟨m.val, hm⟩ then c = 1 else c = 0) else c = 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, c)))))) =>
            if hm : m.val < sR.1.2.2.val then (if fR ⟨m.val, hm⟩ then c = 1 else c = 0) else c = 0 := by
      intro x
      simp [mkCover]
    have hcov : ∀ xy ∈ G, xy.1 ∈ mkCover sL sR fL fR ∨ xy.2 ∈ mkCover sL sR fL fR := by
      rw [hcov_iff_N]
      intro x y hxy
      rcases hxy with ⟨s1, s2, hne, rfl, rfl⟩ | ⟨s1, s2, hne, rfl, rfl⟩ |
        ⟨s, i, hi, rfl, rfl⟩ | ⟨s, i, hi, rfl, rfl⟩ |
        ⟨s, i, hi, rfl, rfl⟩ | ⟨s, j, hj, rfl, rfl⟩ |
        ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ |
        ⟨s, m, hle, rfl, rfl⟩ | ⟨s, m, hle, rfl, rfl⟩
      · by_cases h1 : s1 = sL
        · subst h1; right; rw [hmem_N]; exact hne.symm
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s1 = sR
        · subst h1; right; rw [hmem_N]; exact hne.symm
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s = sL
        · subst h1; right; rw [hmem_N]; exact hi
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s = sL
        · subst h1; right; rw [hmem_N]; exact hi
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s = sR
        · subst h1; right; rw [hmem_N]; rw [hu]; exact hi
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s = sR
        · subst h1; right; rw [hmem_N]; exact hj
        · left; rw [hmem_N]; exact h1
      · rw [hmem_N, hmem_N]; dsimp only [vEL]
        by_cases hm : m.val < sL.1.2.2.val
        · simp only [hm, dite_true]; cases fL ⟨m.val, hm⟩ <;> simp
        · simp [hm]
      · rw [hmem_N, hmem_N]; dsimp only [vER]
        by_cases hm : m.val < sR.1.2.2.val
        · simp only [hm, dite_true]; cases fR ⟨m.val, hm⟩ <;> simp
        · simp [hm]
      · by_cases h1 : s = sL
        · subst h1; right; rw [hmem_N]; dsimp only [vEL]; simp [show ¬ (m.val < s.1.2.2.val) by omega]
        · left; rw [hmem_N]; exact h1
      · by_cases h1 : s = sR
        · subst h1; right; rw [hmem_N]; dsimp only [vER]; simp [show ¬ (m.val < s.1.2.2.val) by omega]
        · left; rw [hmem_N]; exact h1
    refine ⟨hcov, (hmin_char _ hcov).2.mpr ⟨sL, sR, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i; rw [hmem_N]
    · intro i; rw [hmem_N]
    · intro j; rw [hmem_N]
    · intro s; rw [hmem_N]
    · intro s; rw [hmem_N]
    · intro m; rw [hmem_N, hmem_N]; dsimp only [vEL]
      by_cases hm : m.val < sL.1.2.2.val
      · simp only [hm, dite_true]; cases fL ⟨m.val, hm⟩ <;> simp [hm]
      · simp [hm]
    · intro m; rw [hmem_N, hmem_N]; dsimp only [vER]
      by_cases hm : m.val < sR.1.2.2.val
      · simp only [hm, dite_true]; cases fR ⟨m.val, hm⟩ <;> simp [hm]
      · simp [hm]
  refine ⟨n, hn_le, G, w, D, A, ∅, ∅, p, q, K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD_eq : D = Finset.univ.image (fun i : Fin h => e (vD i)) := by
      ext x
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        rcases he : e.symm x with i | (j | (i | (s | (s | (mc | mc))))) <;> simp [isD, he] at hx
        exact ⟨i, by simp [vD, ← he]⟩
      · rintro ⟨i, rfl⟩; simp [isD, vD]
    rw [hD_eq, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (e.injective h)))),
      Finset.card_univ, Fintype.card_fin]
  · intro i1 i2 h; exact Sum.inl.inj (e.injective h)
  · intro j1 j2 h; exact Sum.inl.inj (Sum.inr.inj (e.injective h))
  · intro i
    simp only [A, D, p, vP, isA, isD, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
    exact id
  · intro j
    simp only [A, D, q, vQ, isA, isD, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
    exact ⟨id, id⟩
  · intro xy hxy h1D h2D
    have hedge := (Finset.mem_filter.mp hxy).2
    simp only [A, D, Finset.mem_filter, Finset.mem_univ, true_and] at h1D h2D ⊢
    rcases hedge with ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
      ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ |
      ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, h1, h2⟩ <;>
      (simp only [h1, h2, isA, isD, vP, vQ, vD, vSL, vSR, vEL, vER] at h1D h2D ⊢; try tauto)
  · intro _
    refine ⟨rfl, rfl, ?_, fun i => by simp only [w, p, vP, wtN, e.symm_apply_apply],
      fun j => by simp only [w, q, vQ, wtN, e.symm_apply_apply]⟩
    intro x
    simp only [w]
    rcases e.symm x with i | (j | (i | (s | (s | (mc | mc))))) <;> simp only [wtN] <;> omega
  · obtain ⟨u, X, Y, jL, jR, hjL, hjR⟩ := hex_pair
    let sL0 : SelL := ⟨(u, X, jL), hjL⟩
    let sR0 : SelR := ⟨(u, Y, jR), hjR⟩
    exact ⟨mkCover sL0 sR0 (fun _ => false) (fun _ => false),
      hmk_cov sL0 sR0 rfl (fun _ => false) (fun _ => false)⟩
  · intro C hcov; exact (hmin_char C hcov).1
  · intro X Y
    rw [hFat X Y]
    let valid (u : Fin (2 ^ h)) :=
      (Finset.univ.filter fun j : Fin b => (a u X).testBit j.val = true) ×ˢ
      (Finset.univ.filter fun j : Fin b => (t u Y).testBit j.val = true)
    let T := Σ u : Fin (2 ^ h), Σ jL : { j : Fin b // (a u X).testBit j.val = true },
      Σ jR : { j : Fin b // (t u Y).testBit j.val = true }, (Fin jL.1.val → Bool) × (Fin jR.1.val → Bool)
    have hT_card : Fintype.card T = ∑ u : Fin (2 ^ h), a u X * t u Y := by
      simp only [T, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hL : ∑ jL : { j : Fin b // (a u X).testBit j.val = true }, 2 ^ jL.1.val = a u X := by
        calc ∑ jL : { j : Fin b // (a u X).testBit j.val = true }, 2 ^ jL.1.val
            = ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j => (a u X).testBit j.val = true), 2 ^ j.val :=
              Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ = a u X := sum_testBit_pow2 (ha_lt u X)
      have hR : ∑ jR : { j : Fin b // (t u Y).testBit j.val = true }, 2 ^ jR.1.val = t u Y := by
        calc ∑ jR : { j : Fin b // (t u Y).testBit j.val = true }, 2 ^ jR.1.val
            = ∑ j ∈ (Finset.univ : Finset (Fin b)).filter (fun j => (t u Y).testBit j.val = true), 2 ^ j.val :=
              Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ = t u Y := sum_testBit_pow2 (ht_lt u Y)
      calc ∑ jL : { j : Fin b // (a u X).testBit j.val = true },
            ∑ jR : { j : Fin b // (t u Y).testBit j.val = true }, 2 ^ jL.1.val * 2 ^ jR.1.val
          = ∑ jL : { j : Fin b // (a u X).testBit j.val = true },
            2 ^ jL.1.val * ∑ jR : { j : Fin b // (t u Y).testBit j.val = true }, 2 ^ jR.1.val := by
            refine Finset.sum_congr rfl fun jL _ => (Finset.mul_sum _ _ _).symm
        _ = (∑ jL : { j : Fin b // (a u X).testBit j.val = true }, 2 ^ jL.1.val) * t u Y := by
            simp_rw [hR]; rw [← Finset.sum_mul]
        _ = a u X * t u Y := by rw [hL]
    rw [← hT_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun z _ => mkCover ⟨(z.1, X, z.2.1.1), z.2.1.2⟩ ⟨(z.1, Y, z.2.2.1.1), z.2.2.1.2⟩ z.2.2.2.1 z.2.2.2.2)
      ?_ ?_ ?_
    · intro z _
      have hmc := hmk_cov ⟨(z.1, X, z.2.1.1), z.2.1.2⟩ ⟨(z.1, Y, z.2.2.1.1), z.2.2.1.2⟩ rfl z.2.2.2.1 z.2.2.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmc.1, hmc.2, Finset.empty_subset _,
        Finset.disjoint_empty_right _, ?_, ?_⟩
      · intro i; simp [mkCover, p, vP]
      · intro j; simp [mkCover, q, vQ]
    · intro z1 _ z2 _ hEq
      have hN : ∀ x : Node, x ∈ (mkCover ⟨(z1.1, X, z1.2.1.1), z1.2.1.2⟩ ⟨(z1.1, Y, z1.2.2.1.1), z1.2.2.1.2⟩
          z1.2.2.2.1 z1.2.2.2.2).map e.symm.toEmbedding ↔
          x ∈ (mkCover ⟨(z2.1, X, z2.2.1.1), z2.2.1.2⟩ ⟨(z2.1, Y, z2.2.2.1.1), z2.2.2.1.2⟩
          z2.2.2.2.1 z2.2.2.2.2).map e.symm.toEmbedding := fun x => by rw [hEq]
      have hsL_eq : (⟨(z1.1, X, z1.2.1.1), z1.2.1.2⟩ : SelL) = ⟨(z2.1, X, z2.2.1.1), z2.2.1.2⟩ := by
        have := hN (vSL ⟨(z1.1, X, z1.2.1.1), z1.2.1.2⟩)
        simp only [mkCover, vSL, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right,
          ne_eq, not_true_eq_false, false_iff, not_not] at this
        exact this
      have hsR_eq : (⟨(z1.1, Y, z1.2.2.1.1), z1.2.2.1.2⟩ : SelR) = ⟨(z2.1, Y, z2.2.2.1.1), z2.2.2.1.2⟩ := by
        have := hN (vSR ⟨(z1.1, Y, z1.2.2.1.1), z1.2.2.1.2⟩)
        simp only [mkCover, vSR, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right,
          ne_eq, not_true_eq_false, false_iff, not_not] at this
        exact this
      rcases z1 with ⟨u1, ⟨jL1, hjL1⟩, ⟨jR1, hjR1⟩, fL1, fR1⟩
      rcases z2 with ⟨u2, ⟨jL2, hjL2⟩, ⟨jR2, hjR2⟩, fL2, fR2⟩
      have hu : u1 = u2 := congrArg (fun s : SelL => s.1.1) hsL_eq
      have hjL : jL1 = jL2 := congrArg (fun s : SelL => s.1.2.2) hsL_eq
      have hjR : jR1 = jR2 := congrArg (fun s : SelR => s.1.2.2) hsR_eq
      subst hu; subst hjL; subst hjR
      have hfL : fL1 = fL2 := by
        funext m
        have := hN (vEL ⟨m.val, lt_trans m.isLt jL1.isLt⟩ 1)
        simp only [mkCover, vEL, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right,
          m.isLt, dite_true] at this
        cases h1 : fL1 m <;> cases h2 : fL2 m <;> simp [h1, h2] at this ⊢
      have hfR : fR1 = fR2 := by
        funext m
        have := hN (vER ⟨m.val, lt_trans m.isLt jR1.isLt⟩ 1)
        simp only [mkCover, vER, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right,
          m.isLt, dite_true] at this
        cases h1 : fR1 m <;> cases h2 : fR2 m <;> simp [h1, h2] at this ⊢
      subst hfL; subst hfR; rfl
    · intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨hcov, hCw, _, _, hCX, hCY⟩
      obtain ⟨⟨⟨uL, XL, jL⟩, hjL⟩, ⟨⟨uR, XR, jR⟩, hjR⟩, hu, hDc, hPc, hQc, hSLc, hSRc, hELc, hERc⟩ :=
        (hmin_char C hcov).2.mp hCw
      dsimp only at hu hDc hPc hQc hSLc hSRc hELc hERc
      have hXeq : XL = X := by
        ext i; rw [← hPc i, hCX i]; simp [p]
      have hYeq : XR = Y := by
        ext j; rw [← hQc j, hCY j]; simp [q]
      subst hXeq; subst hYeq; subst hu
      let fL : Fin jL.val → Bool := fun m =>
        decide (vEL ⟨m.val, lt_trans m.isLt jL.isLt⟩ 1 ∈ C.map e.symm.toEmbedding)
      let fR : Fin jR.val → Bool := fun m =>
        decide (vER ⟨m.val, lt_trans m.isLt jR.isLt⟩ 1 ∈ C.map e.symm.toEmbedding)
      let z : T := ⟨uL, ⟨jL, hjL⟩, ⟨jR, hjR⟩, fL, fR⟩
      refine ⟨z, Finset.mem_univ _, ?_⟩
      ext x
      have hiff : e.symm x ∈ (mkCover ⟨(z.1, XL, z.2.1.1), z.2.1.2⟩ ⟨(z.1, XR, z.2.2.1.1), z.2.2.1.2⟩
          z.2.2.2.1 z.2.2.2.2).map e.symm.toEmbedding ↔ e.symm x ∈ C.map e.symm.toEmbedding := by
        dsimp only [z]
        simp only [mkCover, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, exists_exists_and_eq_and, e.symm_apply_apply, exists_eq_right]
        generalize hy : e.symm x = y
        rcases y with i | (j | (i | (s | (s | (⟨m, c⟩ | ⟨m, c⟩)))))
        · simpa only [Finset.mem_map, Equiv.toEmbedding_apply, vP] using (hPc i).symm
        · simpa only [Finset.mem_map, Equiv.toEmbedding_apply, vQ] using (hQc j).symm
        · simpa only [Finset.mem_map, Equiv.toEmbedding_apply, vD] using (hDc i).symm
        · simpa only [Finset.mem_map, Equiv.toEmbedding_apply, vSL] using (hSLc s).symm
        · simpa only [Finset.mem_map, Equiv.toEmbedding_apply, vSR] using (hSRc s).symm
        · rcases hELc m with ⟨h0, h1⟩ | ⟨hm, h0, h1⟩
          · by_cases hm : m.val < jL.val
            · simp only [hm, dite_true, fL, h1, decide_false, Bool.false_eq_true, ite_false]
              simp only [Finset.mem_map, Equiv.toEmbedding_apply, vEL] at h0 h1
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
                first | exact h0 | exact h1
            · simp only [hm, dite_false]
              simp only [Finset.mem_map, Equiv.toEmbedding_apply, vEL] at h0 h1
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
                first | exact h0 | exact h1
          · simp only [hm, dite_true, fL, h1, decide_true, ite_true]
            simp only [Finset.mem_map, Equiv.toEmbedding_apply, vEL] at h0 h1
            fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
              first | exact h0 | exact h1
        · rcases hERc m with ⟨h0, h1⟩ | ⟨hm, h0, h1⟩
          · by_cases hm : m.val < jR.val
            · simp only [hm, dite_true, fR, h1, decide_false, Bool.false_eq_true, ite_false]
              simp only [Finset.mem_map, Equiv.toEmbedding_apply, vER] at h0 h1
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
                first | exact h0 | exact h1
            · simp only [hm, dite_false]
              simp only [Finset.mem_map, Equiv.toEmbedding_apply, vER] at h0 h1
              fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
                first | exact h0 | exact h1
          · simp only [hm, dite_true, fR, h1, decide_true, ite_true]
            simp only [Finset.mem_map, Equiv.toEmbedding_apply, vER] at h0 h1
            fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, true_iff, false_iff] <;>
              first | exact h0 | exact h1
      simpa using hiff

end PEqualNP.Outside.L_lib_1570

theorem PEqualNP.Outside.L_lib_1570 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k l h b : Nat) (F : Finset (Fin k) → Finset (Fin l) → Nat),
(∃ X Y, 0 < F X Y) → (∀ X Y, F X Y < 2 ^ b) →
let host := fun (n : Nat) (clean : Bool) =>
  ∃ (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (D A I O : Finset (Fin n))
    (p : Fin k → Fin n) (q : Fin l → Fin n) (K : Nat),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ j, q j ∉ A ∧ q j ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ x, 0 < w x) ∧
      (∀ i, w (p i) = 1) ∧ (∀ j, w (q j) = 1)) ∧
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
    ∀ X Y, F X Y = (Finset.univ.filter (fun C : Finset (Fin n) =>
      cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C))).card
let factors := ∃ (a : Fin (2 ^ h) → Finset (Fin k) → Nat)
  (t : Fin (2 ^ h) → Finset (Fin l) → Nat),
  ∀ X Y, F X Y = ∑ i, a i X * t i Y
((∃ n, host n false) ↔ factors) ∧
  (factors → ∃ n ≤ k + l + h + b * 2 ^ h * (2 ^ k + 2 ^ l) + 4*b, host n true)) := by
  intro k l h b F hpos hbound
  dsimp only
  refine ⟨⟨fun hh => PEqualNP.Outside.L_lib_1570.host_to_factors h F (by
      obtain ⟨n, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hh
      exact ⟨n, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun X Y => by convert h10 X Y⟩),
    fun hf => by
      obtain ⟨n, _, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, _, h8, h9, h10⟩ :=
        PEqualNP.Outside.L_lib_1570.factors_to_clean_host h b F hpos hbound hf
      exact ⟨n, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, (fun hc => by cases hc),
        h8, h9, fun X Y => by convert h10 X Y⟩⟩,
    fun hf => by
      obtain ⟨n, hle, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        PEqualNP.Outside.L_lib_1570.factors_to_clean_host h b F hpos hbound hf
      exact ⟨n, hle, G, w, D, A, I, O, p, q, K, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        fun X Y => by convert h10 X Y⟩⟩
