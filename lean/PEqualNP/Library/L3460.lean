import Mathlib
import PEqualNP.Library.L3458
import PEqualNP.Library.L3459

/-! L-lib-3460: the Erdos-Rado sunflower lemma in a plain finite form (a known result rebuilt).
Proof: induction on ℓ. L3458 gives p pairwise disjoint members (core ∅) or a small hitting set;
L3459 then gives a heavy point a; erase a, apply the induction hypothesis, insert a into the core.
A member ∅ is handled apart: it joins p - 1 disjoint nonempty members. -/

namespace PEqualNP.Library.Floor3460

theorem small_p {α : Type} [DecidableEq α] (p : ℕ) (F : Finset (Finset α)) (hp : p ≤ 1)
    (hF : 0 < F.card) :
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hF
  interval_cases p
  · exact ⟨∅, ∅, Finset.empty_subset _, rfl, by simp⟩
  · refine ⟨∅, {A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, ?_⟩
    intro B hB C hC hBC
    rw [Finset.mem_singleton] at hB hC
    exact absurd (hB.trans hC.symm) hBC

theorem lift {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)) (a : α)
    (hF : ∀ A ∈ F, A.card ≤ ℓ + 1)
    (IH : ∀ (G : Finset (Finset α)), (∀ A ∈ G, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < G.card →
      ∃ Y : Finset α, ∃ P ⊆ G, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y)
    (hd : ℓ.factorial * (p - 1) ^ ℓ < (F.filter (fun A => a ∈ A)).card) :
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  have hinj : Set.InjOn (fun A : Finset α => A.erase a)
      ((F.filter (fun A => a ∈ A) : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA B hB hAB
    have hA' := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hB' := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have h := congrArg (insert a) hAB
    simp only at h
    rwa [Finset.insert_erase hA', Finset.insert_erase hB'] at h
  have hHcard : ((F.filter (fun A => a ∈ A)).image (fun A => A.erase a)).card
      = (F.filter (fun A => a ∈ A)).card := Finset.card_image_of_injOn hinj
  have hHle : ∀ B ∈ (F.filter (fun A => a ∈ A)).image (fun A => A.erase a), B.card ≤ ℓ := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_filter] at hA
    have := hF A hA.1
    rw [Finset.card_erase_of_mem hA.2]
    omega
  have hHa : ∀ B ∈ (F.filter (fun A => a ∈ A)).image (fun A => A.erase a), a ∉ B := by
    intro B hB
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.notMem_erase a A
  obtain ⟨Y, Q, hQH, hQc, hQ⟩ := IH _ hHle (by rw [hHcard]; exact hd)
  have hinj2 : Set.InjOn (insert a) (Q : Set (Finset α)) := by
    intro B hB C hC hBC
    have hB' := hHa B (hQH (Finset.mem_coe.mp hB))
    have hC' := hHa C (hQH (Finset.mem_coe.mp hC))
    have h := congrArg (fun S => S.erase a) hBC
    rwa [Finset.erase_insert hB', Finset.erase_insert hC'] at h
  refine ⟨insert a Y, Q.image (insert a), ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨A0, hA0, rfl⟩ := Finset.mem_image.mp (hQH hB)
    rw [Finset.mem_filter] at hA0
    rw [Finset.insert_erase hA0.2]
    exact hA0.1
  · rw [Finset.card_image_of_injOn hinj2, hQc]
  · intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
    have hne : A' ≠ B' := fun h => hAB (h ▸ rfl)
    rw [← Finset.insert_inter_distrib, hQ A' hA' B' hB' hne]

theorem main {α : Type} [DecidableEq α] (ℓ : ℕ) : ∀ (p : ℕ) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < F.card →
    ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  induction ℓ with
  | zero =>
    intro p F hF hc
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp (hF A hA))
    have h1 := Finset.card_le_card hsub
    simp only [Nat.factorial_zero, pow_zero, Nat.mul_one, Finset.card_singleton] at hc h1
    omega
  | succ ℓ IH =>
    intro p F hF hc
    by_cases hp : p ≤ 1
    · exact small_p p F hp (by omega)
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hq1 : q + 2 - 1 = q + 1 := by omega
    have hq2 : q + 2 - 1 - 1 = q := by omega
    have hMpos : 0 < ℓ.factorial * (q + 1) ^ ℓ :=
      Nat.mul_pos (Nat.factorial_pos ℓ) (pow_pos (by omega) ℓ)
    have hc' : (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) < F.card := by
      have e : (ℓ + 1).factorial * (q + 2 - 1) ^ (ℓ + 1)
          = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by
        rw [hq1, Nat.factorial_succ, pow_succ]; ring
      rw [← e]; exact hc
    have hprod : 0 < (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hMpos
    by_cases he : (∅ : Finset α) ∈ F
    · have hF'c : (F.erase ∅).card + 1 = F.card := Finset.card_erase_add_one he
      have hF'le : ∀ A ∈ F.erase ∅, A.card ≤ ℓ + 1 :=
        fun A hA => hF A (Finset.mem_of_mem_erase hA)
      rcases PEqualNP.Library.L3458 (ℓ + 1) (q + 2 - 1) (F.erase ∅) hF'le with
        ⟨G, hGF, hGc, hG⟩ | ⟨U, hUc, hU⟩
      · have hGe : (∅ : Finset α) ∉ G := fun h => Finset.notMem_erase ∅ F (hGF h)
        refine ⟨∅, insert ∅ G, ?_, ?_, ?_⟩
        · exact Finset.insert_subset he (hGF.trans (Finset.erase_subset _ _))
        · rw [Finset.card_insert_of_notMem hGe, hGc]; omega
        · intro A hA B hB hAB
          rcases Finset.mem_insert.mp hA with rfl | hA <;>
            rcases Finset.mem_insert.mp hB with rfl | hB
          · exact absurd rfl hAB
          · simp
          · simp
          · exact Finset.disjoint_iff_inter_eq_empty.mp (hG A hA B hB hAB)
      · have hF'pos : 0 < (F.erase ∅).card := by omega
        obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hF'pos
        have hA0ne : A0.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA0)
        have hUne : U.Nonempty := by
          obtain ⟨x, hx⟩ := hU A0 hA0 hA0ne
          exact ⟨x, (Finset.mem_inter.mp hx).2⟩
        obtain ⟨a, _, ha⟩ := PEqualNP.Library.L3459 U (F.erase ∅) hUne hU
        have hfil : (F.erase ∅).filter (fun A => A.Nonempty) = F.erase ∅ := by
          apply Finset.filter_true_of_mem
          intro A hA
          exact Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)
        have hfa : ((F.erase ∅).filter (fun A => a ∈ A)).card ≤ (F.filter (fun A => a ∈ A)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        rw [hfil] at ha
        apply lift ℓ (q + 2) F a hF (IH (q + 2))
        rw [hq1]
        by_contra hd
        push_neg at hd
        rw [hq2] at hUc
        have h1 : (F.erase ∅).card ≤ (q * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) :=
          ha.trans (Nat.mul_le_mul hUc (hfa.trans hd))
        have h2 : (q * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) + (ℓ + 1) * (ℓ.factorial * (q + 1) ^ ℓ)
            = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by ring
        have h3 : 0 < (ℓ + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := Nat.mul_pos (by omega) hMpos
        omega
    · rcases PEqualNP.Library.L3458 (ℓ + 1) (q + 2) F hF with ⟨G, hGF, hGc, hG⟩ | ⟨U, hUc, hU⟩
      · exact ⟨∅, G, hGF, hGc,
          fun A hA B hB hAB => Finset.disjoint_iff_inter_eq_empty.mp (hG A hA B hB hAB)⟩
      · have hFpos : 0 < F.card := by omega
        obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hFpos
        have hA0ne : A0.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hA0))
        have hUne : U.Nonempty := by
          obtain ⟨x, hx⟩ := hU A0 hA0 hA0ne
          exact ⟨x, (Finset.mem_inter.mp hx).2⟩
        obtain ⟨a, _, ha⟩ := PEqualNP.Library.L3459 U F hUne hU
        have hfil : F.filter (fun A => A.Nonempty) = F := by
          apply Finset.filter_true_of_mem
          intro A hA
          exact Finset.nonempty_iff_ne_empty.mpr (fun h => he (h ▸ hA))
        rw [hfil] at ha
        apply lift ℓ (q + 2) F a hF (IH (q + 2))
        rw [hq1]
        by_contra hd
        push_neg at hd
        rw [hq1] at hUc
        have h1 : F.card ≤ ((q + 1) * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ) :=
          ha.trans (Nat.mul_le_mul hUc hd)
        have h2 : ((q + 1) * (ℓ + 1)) * (ℓ.factorial * (q + 1) ^ ℓ)
            = (ℓ + 1) * (q + 1) * (ℓ.factorial * (q + 1) ^ ℓ) := by ring
        omega

end PEqualNP.Library.Floor3460

theorem PEqualNP.Library.L3460 : ∀ {α : Type} [DecidableEq α] (ℓ p : ℕ) (F : Finset (Finset α)),
  (∀ A ∈ F, A.card ≤ ℓ) → ℓ.factorial * (p - 1) ^ ℓ < F.card →
  ∃ Y : Finset α, ∃ P ⊆ F, P.card = p ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → A ∩ B = Y := by
  intro α _ ℓ p F
  exact PEqualNP.Library.Floor3460.main ℓ p F
