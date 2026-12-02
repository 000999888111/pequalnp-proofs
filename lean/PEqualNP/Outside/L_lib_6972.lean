import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_6972 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1986589906 : Nat) + (3367984773 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  dsimp only at h
  obtain ⟨cover, hcard, hiff⟩ := h
  have key : ∀ (c : Fin 6 → Fin 3) (p q r : Fin 6 → Bool), (∀ k, r k = p k ∨ p k ≠ q k) →
      (∀ k, c k = (2 : Fin 3) ∨ c k = (if p k then 1 else 0)) →
      (∀ k, c k = (2 : Fin 3) ∨ c k = (if q k then 1 else 0)) →
      ∀ k, c k = (2 : Fin 3) ∨ c k = (if r k then 1 else 0) := by
    intro c p q r hr hp hq k
    rcases hr k with h | h
    · rw [h]; exact hp k
    · rcases hp k with h1 | h1
      · exact Or.inl h1
      · rcases hq k with h2 | h2
        · exact Or.inl h2
        · exfalso
          clear hr hp hq
          rcases Bool.eq_false_or_eq_true (p k) with hp' | hp' <;>
            rcases Bool.eq_false_or_eq_true (q k) with hq' | hq' <;> simp_all
  obtain ⟨c0, hc0, hv0⟩ := (hiff ![true, false, false, false, false, false]).mp (by decide)
  obtain ⟨c1, hc1, hv1⟩ := (hiff ![true, true, false, false, true, false]).mp (by decide)
  obtain ⟨c2, hc2, hv2⟩ := (hiff ![true, false, false, true, true, false]).mp (by decide)
  obtain ⟨c3, hc3, hv3⟩ := (hiff ![true, false, false, true, false, true]).mp (by decide)
  obtain ⟨c4, hc4, hv4⟩ := (hiff ![true, false, true, false, true, false]).mp (by decide)
  obtain ⟨c5, hc5, hv5⟩ := (hiff ![true, true, true, false, false, true]).mp (by decide)
  obtain ⟨c6, hc6, hv6⟩ := (hiff ![false, false, true, false, false, false]).mp (by decide)
  obtain ⟨c7, hc7, hv7⟩ := (hiff ![false, true, true, false, true, false]).mp (by decide)
  obtain ⟨c8, hc8, hv8⟩ := (hiff ![false, true, false, true, true, false]).mp (by decide)
  obtain ⟨c9, hc9, hv9⟩ := (hiff ![false, false, false, false, false, true]).mp (by decide)
  obtain ⟨c10, hc10, hv10⟩ := (hiff ![false, false, true, true, false, true]).mp (by decide)
  obtain ⟨c11, hc11, hv11⟩ := (hiff ![false, false, true, false, true, true]).mp (by decide)
  obtain ⟨c12, hc12, hv12⟩ := (hiff ![true, true, false, true, true, true]).mp (by decide)
  obtain ⟨c13, hc13, hv13⟩ := (hiff ![false, true, true, true, true, true]).mp (by decide)
  obtain ⟨c14, hc14, hv14⟩ := (hiff ![true, true, true, true, false, false]).mp (by decide)
  obtain ⟨c15, hc15, hv15⟩ := (hiff ![false, false, true, true, true, false]).mp (by decide)
  obtain ⟨c16, hc16, hv16⟩ := (hiff ![false, true, false, true, false, true]).mp (by decide)
  have e0_1 : c0 ≠ c1 := by
    intro heq
    rw [← heq] at hv1
    exact absurd ((hiff ![true, false, false, false, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, true, false, false, true, false] ![true, false, false, false, true, false] (by decide) hv0 hv1⟩) (by decide)
  have e0_2 : c0 ≠ c2 := by
    intro heq
    rw [← heq] at hv2
    exact absurd ((hiff ![true, false, false, false, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, false, false, true, true, false] ![true, false, false, false, true, false] (by decide) hv0 hv2⟩) (by decide)
  have e0_3 : c0 ≠ c3 := by
    intro heq
    rw [← heq] at hv3
    exact absurd ((hiff ![true, false, false, false, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, false, false, true, false, true] ![true, false, false, false, false, true] (by decide) hv0 hv3⟩) (by decide)
  have e0_4 : c0 ≠ c4 := by
    intro heq
    rw [← heq] at hv4
    exact absurd ((hiff ![true, false, false, false, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, false, true, false, true, false] ![true, false, false, false, true, false] (by decide) hv0 hv4⟩) (by decide)
  have e0_5 : c0 ≠ c5 := by
    intro heq
    rw [← heq] at hv5
    exact absurd ((hiff ![true, false, true, false, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, true, true, false, false, true] ![true, false, true, false, false, true] (by decide) hv0 hv5⟩) (by decide)
  have e0_6 : c0 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![true, false, true, false, false, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, false, true, false, false, false] ![true, false, true, false, false, false] (by decide) hv0 hv6⟩) (by decide)
  have e0_7 : c0 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![true, true, true, false, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, true, true, false, true, false] ![true, true, true, false, true, false] (by decide) hv0 hv7⟩) (by decide)
  have e0_8 : c0 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![true, true, false, true, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, true, false, true, true, false] ![true, true, false, true, true, false] (by decide) hv0 hv8⟩) (by decide)
  have e0_9 : c0 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![true, false, false, false, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, false, false, false, false, true] ![true, false, false, false, false, true] (by decide) hv0 hv9⟩) (by decide)
  have e0_10 : c0 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, false, true, true, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, false, true, true, false, true] ![true, false, true, true, false, true] (by decide) hv0 hv10⟩) (by decide)
  have e0_11 : c0 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![true, false, true, false, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, false, true, false, true, true] ![true, false, true, false, false, true] (by decide) hv0 hv11⟩) (by decide)
  have e0_12 : c0 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, true, false, true, true, true] ![true, false, false, true, true, true] (by decide) hv0 hv12⟩) (by decide)
  have e0_13 : c0 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, true, true, true, true, true] ![true, false, true, true, true, true] (by decide) hv0 hv13⟩) (by decide)
  have e0_14 : c0 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, false, true, false, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![true, true, true, true, false, false] ![true, true, false, true, false, false] (by decide) hv0 hv14⟩) (by decide)
  have e0_15 : c0 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, false, true, true, false]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, false, true, true, true, false] ![false, false, false, true, true, false] (by decide) hv0 hv15⟩) (by decide)
  have e0_16 : c0 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c0, hc0, key c0 ![true, false, false, false, false, false] ![false, true, false, true, false, true] ![false, false, false, true, false, true] (by decide) hv0 hv16⟩) (by decide)
  have e1_2 : c1 ≠ c2 := by
    intro heq
    rw [← heq] at hv2
    exact absurd ((hiff ![true, true, false, true, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, false, false, true, true, false] ![true, true, false, true, true, false] (by decide) hv1 hv2⟩) (by decide)
  have e1_3 : c1 ≠ c3 := by
    intro heq
    rw [← heq] at hv3
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, false, false, true, false, true] ![true, false, false, true, true, true] (by decide) hv1 hv3⟩) (by decide)
  have e1_4 : c1 ≠ c4 := by
    intro heq
    rw [← heq] at hv4
    exact absurd ((hiff ![true, true, true, false, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, false, true, false, true, false] ![true, true, true, false, true, false] (by decide) hv1 hv4⟩) (by decide)
  have e1_5 : c1 ≠ c5 := by
    intro heq
    rw [← heq] at hv5
    exact absurd ((hiff ![true, true, false, false, false, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, true, true, false, false, true] ![true, true, false, false, false, true] (by decide) hv1 hv5⟩) (by decide)
  have e1_6 : c1 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![true, true, true, false, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, false, true, false, false, false] ![true, true, true, false, true, false] (by decide) hv1 hv6⟩) (by decide)
  have e1_7 : c1 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![true, true, true, false, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, true, true, false, true, false] ![true, true, true, false, true, false] (by decide) hv1 hv7⟩) (by decide)
  have e1_8 : c1 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![true, true, false, true, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, true, false, true, true, false] ![true, true, false, true, true, false] (by decide) hv1 hv8⟩) (by decide)
  have e1_9 : c1 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![true, true, false, false, false, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, false, false, false, false, true] ![true, true, false, false, false, true] (by decide) hv1 hv9⟩) (by decide)
  have e1_10 : c1 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, false, true, true, false, true] ![true, false, true, true, true, true] (by decide) hv1 hv10⟩) (by decide)
  have e1_11 : c1 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, false, true, false, true, true] ![false, true, true, false, true, true] (by decide) hv1 hv11⟩) (by decide)
  have e1_12 : c1 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, true, false, true, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, true, false, true, true, true] ![true, true, false, true, true, false] (by decide) hv1 hv12⟩) (by decide)
  have e1_13 : c1 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, true, true, true, true, true] ![false, true, false, true, true, true] (by decide) hv1 hv13⟩) (by decide)
  have e1_14 : c1 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![true, true, true, true, false, false] ![true, true, true, true, true, false] (by decide) hv1 hv14⟩) (by decide)
  have e1_15 : c1 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, false, true, true, true, false] ![true, true, true, true, true, false] (by decide) hv1 hv15⟩) (by decide)
  have e1_16 : c1 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c1, hc1, key c1 ![true, true, false, false, true, false] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv1 hv16⟩) (by decide)
  have e2_3 : c2 ≠ c3 := by
    intro heq
    rw [← heq] at hv3
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![true, false, false, true, false, true] ![true, false, false, true, true, true] (by decide) hv2 hv3⟩) (by decide)
  have e2_4 : c2 ≠ c4 := by
    intro heq
    rw [← heq] at hv4
    exact absurd ((hiff ![true, false, false, false, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![true, false, true, false, true, false] ![true, false, false, false, true, false] (by decide) hv2 hv4⟩) (by decide)
  have e2_5 : c2 ≠ c5 := by
    intro heq
    rw [← heq] at hv5
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![true, true, true, false, false, true] ![true, false, true, true, true, true] (by decide) hv2 hv5⟩) (by decide)
  have e2_6 : c2 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![false, false, false, true, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, false, true, false, false, false] ![false, false, false, true, true, false] (by decide) hv2 hv6⟩) (by decide)
  have e2_7 : c2 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, true, true, false, true, false] ![true, true, true, true, true, false] (by decide) hv2 hv7⟩) (by decide)
  have e2_8 : c2 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![true, true, false, true, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, true, false, true, true, false] ![true, true, false, true, true, false] (by decide) hv2 hv8⟩) (by decide)
  have e2_9 : c2 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, false, false, false, false, true] ![true, false, false, true, true, true] (by decide) hv2 hv9⟩) (by decide)
  have e2_10 : c2 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, false, true, true, false, true] ![true, false, true, true, true, true] (by decide) hv2 hv10⟩) (by decide)
  have e2_11 : c2 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, false, true, false, true, true] ![true, false, true, true, true, true] (by decide) hv2 hv11⟩) (by decide)
  have e2_12 : c2 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![true, true, false, true, true, true] ![true, false, false, true, true, true] (by decide) hv2 hv12⟩) (by decide)
  have e2_13 : c2 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, true, true, true, true, true] ![true, false, true, true, true, true] (by decide) hv2 hv13⟩) (by decide)
  have e2_14 : c2 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![true, true, true, true, false, false] ![true, true, true, true, true, false] (by decide) hv2 hv14⟩) (by decide)
  have e2_15 : c2 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, false, true, true, false]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, false, true, true, true, false] ![false, false, false, true, true, false] (by decide) hv2 hv15⟩) (by decide)
  have e2_16 : c2 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c2, hc2, key c2 ![true, false, false, true, true, false] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv2 hv16⟩) (by decide)
  have e3_4 : c3 ≠ c4 := by
    intro heq
    rw [← heq] at hv4
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![true, false, true, false, true, false] ![true, false, true, true, true, true] (by decide) hv3 hv4⟩) (by decide)
  have e3_5 : c3 ≠ c5 := by
    intro heq
    rw [← heq] at hv5
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![true, true, true, false, false, true] ![true, true, true, true, false, true] (by decide) hv3 hv5⟩) (by decide)
  have e3_6 : c3 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![true, false, true, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, false, true, false, false, false] ![true, false, true, true, false, true] (by decide) hv3 hv6⟩) (by decide)
  have e3_7 : c3 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, true, true, false, true, false] ![true, false, true, true, true, true] (by decide) hv3 hv7⟩) (by decide)
  have e3_8 : c3 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, true, false, true, true, false] ![false, true, false, true, true, true] (by decide) hv3 hv8⟩) (by decide)
  have e3_9 : c3 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, false, false, false, false, true] ![false, false, false, true, false, true] (by decide) hv3 hv9⟩) (by decide)
  have e3_10 : c3 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, false, true, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, false, true, true, false, true] ![true, false, true, true, false, true] (by decide) hv3 hv10⟩) (by decide)
  have e3_11 : c3 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, false, true, false, true, true] ![true, false, true, true, true, true] (by decide) hv3 hv11⟩) (by decide)
  have e3_12 : c3 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, false, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![true, true, false, true, true, true] ![true, false, false, true, true, true] (by decide) hv3 hv12⟩) (by decide)
  have e3_13 : c3 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, true, true, true, true, true] ![true, false, true, true, true, true] (by decide) hv3 hv13⟩) (by decide)
  have e3_14 : c3 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv3 hv14⟩) (by decide)
  have e3_15 : c3 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, false, true, true, true, false] ![true, false, true, true, true, true] (by decide) hv3 hv15⟩) (by decide)
  have e3_16 : c3 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c3, hc3, key c3 ![true, false, false, true, false, true] ![false, true, false, true, false, true] ![false, false, false, true, false, true] (by decide) hv3 hv16⟩) (by decide)
  have e4_5 : c4 ≠ c5 := by
    intro heq
    rw [← heq] at hv5
    exact absurd ((hiff ![true, false, true, false, false, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![true, true, true, false, false, true] ![true, false, true, false, false, true] (by decide) hv4 hv5⟩) (by decide)
  have e4_6 : c4 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, false, true, false, false, false] ![false, false, true, false, true, false] (by decide) hv4 hv6⟩) (by decide)
  have e4_7 : c4 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![true, true, true, false, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, true, true, false, true, false] ![true, true, true, false, true, false] (by decide) hv4 hv7⟩) (by decide)
  have e4_8 : c4 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, true, false, true, true, false] ![true, true, true, true, true, false] (by decide) hv4 hv8⟩) (by decide)
  have e4_9 : c4 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![true, false, true, false, false, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, false, false, false, false, true] ![true, false, true, false, false, true] (by decide) hv4 hv9⟩) (by decide)
  have e4_10 : c4 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, false, true, true, false, true] ![true, false, true, true, true, true] (by decide) hv4 hv10⟩) (by decide)
  have e4_11 : c4 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, false, true, false, true, true] ![false, false, true, false, true, false] (by decide) hv4 hv11⟩) (by decide)
  have e4_12 : c4 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![true, true, false, true, true, true] ![true, false, true, true, true, true] (by decide) hv4 hv12⟩) (by decide)
  have e4_13 : c4 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, true, true, true, true, true] ![true, false, true, true, true, true] (by decide) hv4 hv13⟩) (by decide)
  have e4_14 : c4 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![true, true, true, true, false, false] ![true, true, true, true, true, false] (by decide) hv4 hv14⟩) (by decide)
  have e4_15 : c4 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, false, true, true, true, false] ![false, false, true, false, true, false] (by decide) hv4 hv15⟩) (by decide)
  have e4_16 : c4 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c4, hc4, key c4 ![true, false, true, false, true, false] ![false, true, false, true, false, true] ![true, false, true, true, true, true] (by decide) hv4 hv16⟩) (by decide)
  have e5_6 : c5 ≠ c6 := by
    intro heq
    rw [← heq] at hv6
    exact absurd ((hiff ![false, true, true, false, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, false, true, false, false, false] ![false, true, true, false, false, true] (by decide) hv5 hv6⟩) (by decide)
  have e5_7 : c5 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, true, true, false, true, false] ![false, true, true, false, true, true] (by decide) hv5 hv7⟩) (by decide)
  have e5_8 : c5 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, true, false, true, true, false] ![false, true, false, true, true, true] (by decide) hv5 hv8⟩) (by decide)
  have e5_9 : c5 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![false, true, true, false, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, false, false, false, false, true] ![false, true, true, false, false, true] (by decide) hv5 hv9⟩) (by decide)
  have e5_10 : c5 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, false, true, true, false, true] ![true, true, true, true, false, true] (by decide) hv5 hv10⟩) (by decide)
  have e5_11 : c5 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, false, true, false, true, true] ![false, true, true, false, true, true] (by decide) hv5 hv11⟩) (by decide)
  have e5_12 : c5 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![true, true, false, true, true, true] ![true, true, true, true, false, true] (by decide) hv5 hv12⟩) (by decide)
  have e5_13 : c5 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, true, true, true, true, true] ![false, true, true, false, true, true] (by decide) hv5 hv13⟩) (by decide)
  have e5_14 : c5 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv5 hv14⟩) (by decide)
  have e5_15 : c5 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, false, true, true, true, false] ![true, false, true, true, true, true] (by decide) hv5 hv15⟩) (by decide)
  have e5_16 : c5 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c5, hc5, key c5 ![true, true, true, false, false, true] ![false, true, false, true, false, true] ![true, true, true, true, false, true] (by decide) hv5 hv16⟩) (by decide)
  have e6_7 : c6 ≠ c7 := by
    intro heq
    rw [← heq] at hv7
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, true, true, false, true, false] ![false, false, true, false, true, false] (by decide) hv6 hv7⟩) (by decide)
  have e6_8 : c6 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![false, false, false, true, true, false]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, true, false, true, true, false] ![false, false, false, true, true, false] (by decide) hv6 hv8⟩) (by decide)
  have e6_9 : c6 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![false, false, true, false, false, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, false, false, false, false, true] ![false, false, true, false, false, true] (by decide) hv6 hv9⟩) (by decide)
  have e6_10 : c6 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![false, false, true, false, false, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, false, true, true, false, true] ![false, false, true, false, false, true] (by decide) hv6 hv10⟩) (by decide)
  have e6_11 : c6 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, false, true, false, false, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, false, true, false, true, true] ![false, false, true, false, false, true] (by decide) hv6 hv11⟩) (by decide)
  have e6_12 : c6 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![true, true, false, true, true, true] ![true, false, true, true, true, true] (by decide) hv6 hv12⟩) (by decide)
  have e6_13 : c6 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, true, true, true, true, true] ![false, false, true, true, true, true] (by decide) hv6 hv13⟩) (by decide)
  have e6_14 : c6 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, false, true, false, false, false]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![true, true, true, true, false, false] ![true, false, true, false, false, false] (by decide) hv6 hv14⟩) (by decide)
  have e6_15 : c6 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, false, true, true, true, false] ![false, false, true, false, true, false] (by decide) hv6 hv15⟩) (by decide)
  have e6_16 : c6 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c6, hc6, key c6 ![false, false, true, false, false, false] ![false, true, false, true, false, true] ![false, false, false, true, false, true] (by decide) hv6 hv16⟩) (by decide)
  have e7_8 : c7 ≠ c8 := by
    intro heq
    rw [← heq] at hv8
    exact absurd ((hiff ![false, true, false, false, true, false]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, true, false, true, true, false] ![false, true, false, false, true, false] (by decide) hv7 hv8⟩) (by decide)
  have e7_9 : c7 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, false, false, false, false, true] ![false, true, true, false, true, true] (by decide) hv7 hv9⟩) (by decide)
  have e7_10 : c7 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, false, true, true, false, true] ![false, false, true, true, true, true] (by decide) hv7 hv10⟩) (by decide)
  have e7_11 : c7 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, false, true, false, true, true] ![false, true, true, false, true, true] (by decide) hv7 hv11⟩) (by decide)
  have e7_12 : c7 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![true, true, false, true, true, true] ![false, true, false, true, true, true] (by decide) hv7 hv12⟩) (by decide)
  have e7_13 : c7 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, true, true, false, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, true, true, true, true, true] ![false, true, true, false, true, true] (by decide) hv7 hv13⟩) (by decide)
  have e7_14 : c7 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![true, true, true, true, false, false] ![true, true, true, true, true, false] (by decide) hv7 hv14⟩) (by decide)
  have e7_15 : c7 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, false, true, false]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, false, true, true, true, false] ![false, false, true, false, true, false] (by decide) hv7 hv15⟩) (by decide)
  have e7_16 : c7 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c7, hc7, key c7 ![false, true, true, false, true, false] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv7 hv16⟩) (by decide)
  have e8_9 : c8 ≠ c9 := by
    intro heq
    rw [← heq] at hv9
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, false, false, false, false, true] ![false, true, false, true, true, true] (by decide) hv8 hv9⟩) (by decide)
  have e8_10 : c8 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, false, true, true, false, true] ![false, false, true, true, true, true] (by decide) hv8 hv10⟩) (by decide)
  have e8_11 : c8 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, false, true, false, true, true] ![false, false, true, true, true, true] (by decide) hv8 hv11⟩) (by decide)
  have e8_12 : c8 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![true, true, false, true, true, true] ![false, true, false, true, true, true] (by decide) hv8 hv12⟩) (by decide)
  have e8_13 : c8 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, true, true, true, true, true] ![false, true, false, true, true, true] (by decide) hv8 hv13⟩) (by decide)
  have e8_14 : c8 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![true, true, true, true, false, false] ![true, true, true, true, true, false] (by decide) hv8 hv14⟩) (by decide)
  have e8_15 : c8 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, false, true, true, false]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, false, true, true, true, false] ![false, false, false, true, true, false] (by decide) hv8 hv15⟩) (by decide)
  have e8_16 : c8 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c8, hc8, key c8 ![false, true, false, true, true, false] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv8 hv16⟩) (by decide)
  have e9_10 : c9 ≠ c10 := by
    intro heq
    rw [← heq] at hv10
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![false, false, true, true, false, true] ![false, false, false, true, false, true] (by decide) hv9 hv10⟩) (by decide)
  have e9_11 : c9 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, false, true, false, false, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![false, false, true, false, true, true] ![false, false, true, false, false, true] (by decide) hv9 hv11⟩) (by decide)
  have e9_12 : c9 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![true, true, false, true, true, true] ![false, true, false, true, true, true] (by decide) hv9 hv12⟩) (by decide)
  have e9_13 : c9 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![false, true, true, true, true, true] ![false, false, true, true, true, true] (by decide) hv9 hv13⟩) (by decide)
  have e9_14 : c9 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv9 hv14⟩) (by decide)
  have e9_15 : c9 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![false, false, true, true, true, false] ![false, false, true, true, true, true] (by decide) hv9 hv15⟩) (by decide)
  have e9_16 : c9 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c9, hc9, key c9 ![false, false, false, false, false, true] ![false, true, false, true, false, true] ![false, false, false, true, false, true] (by decide) hv9 hv16⟩) (by decide)
  have e10_11 : c10 ≠ c11 := by
    intro heq
    rw [← heq] at hv11
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![false, false, true, false, true, true] ![false, false, true, true, true, true] (by decide) hv10 hv11⟩) (by decide)
  have e10_12 : c10 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![true, true, false, true, true, true] ![true, false, true, true, true, true] (by decide) hv10 hv12⟩) (by decide)
  have e10_13 : c10 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![false, true, true, true, true, true] ![false, false, true, true, true, true] (by decide) hv10 hv13⟩) (by decide)
  have e10_14 : c10 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv10 hv14⟩) (by decide)
  have e10_15 : c10 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![false, false, true, true, true, false] ![false, false, true, true, true, true] (by decide) hv10 hv15⟩) (by decide)
  have e10_16 : c10 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, false, true, false, true]).mpr ⟨c10, hc10, key c10 ![false, false, true, true, false, true] ![false, true, false, true, false, true] ![false, false, false, true, false, true] (by decide) hv10 hv16⟩) (by decide)
  have e11_12 : c11 ≠ c12 := by
    intro heq
    rw [← heq] at hv12
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c11, hc11, key c11 ![false, false, true, false, true, true] ![true, true, false, true, true, true] ![true, false, true, true, true, true] (by decide) hv11 hv12⟩) (by decide)
  have e11_13 : c11 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c11, hc11, key c11 ![false, false, true, false, true, true] ![false, true, true, true, true, true] ![false, false, true, true, true, true] (by decide) hv11 hv13⟩) (by decide)
  have e11_14 : c11 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c11, hc11, key c11 ![false, false, true, false, true, true] ![true, true, true, true, false, false] ![true, false, true, true, true, true] (by decide) hv11 hv14⟩) (by decide)
  have e11_15 : c11 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c11, hc11, key c11 ![false, false, true, false, true, true] ![false, false, true, true, true, false] ![false, false, true, true, true, true] (by decide) hv11 hv15⟩) (by decide)
  have e11_16 : c11 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c11, hc11, key c11 ![false, false, true, false, true, true] ![false, true, false, true, false, true] ![false, false, true, true, true, true] (by decide) hv11 hv16⟩) (by decide)
  have e12_13 : c12 ≠ c13 := by
    intro heq
    rw [← heq] at hv13
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c12, hc12, key c12 ![true, true, false, true, true, true] ![false, true, true, true, true, true] ![false, true, false, true, true, true] (by decide) hv12 hv13⟩) (by decide)
  have e12_14 : c12 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c12, hc12, key c12 ![true, true, false, true, true, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv12 hv14⟩) (by decide)
  have e12_15 : c12 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![true, false, true, true, true, true]).mpr ⟨c12, hc12, key c12 ![true, true, false, true, true, true] ![false, false, true, true, true, false] ![true, false, true, true, true, true] (by decide) hv12 hv15⟩) (by decide)
  have e12_16 : c12 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c12, hc12, key c12 ![true, true, false, true, true, true] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv12 hv16⟩) (by decide)
  have e13_14 : c13 ≠ c14 := by
    intro heq
    rw [← heq] at hv14
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c13, hc13, key c13 ![false, true, true, true, true, true] ![true, true, true, true, false, false] ![true, true, true, true, false, true] (by decide) hv13 hv14⟩) (by decide)
  have e13_15 : c13 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c13, hc13, key c13 ![false, true, true, true, true, true] ![false, false, true, true, true, false] ![false, false, true, true, true, true] (by decide) hv13 hv15⟩) (by decide)
  have e13_16 : c13 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, true, false, true, true, true]).mpr ⟨c13, hc13, key c13 ![false, true, true, true, true, true] ![false, true, false, true, false, true] ![false, true, false, true, true, true] (by decide) hv13 hv16⟩) (by decide)
  have e14_15 : c14 ≠ c15 := by
    intro heq
    rw [← heq] at hv15
    exact absurd ((hiff ![true, true, true, true, true, false]).mpr ⟨c14, hc14, key c14 ![true, true, true, true, false, false] ![false, false, true, true, true, false] ![true, true, true, true, true, false] (by decide) hv14 hv15⟩) (by decide)
  have e14_16 : c14 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![true, true, true, true, false, true]).mpr ⟨c14, hc14, key c14 ![true, true, true, true, false, false] ![false, true, false, true, false, true] ![true, true, true, true, false, true] (by decide) hv14 hv16⟩) (by decide)
  have e15_16 : c15 ≠ c16 := by
    intro heq
    rw [← heq] at hv16
    exact absurd ((hiff ![false, false, true, true, true, true]).mpr ⟨c15, hc15, key c15 ![false, false, true, true, true, false] ![false, true, false, true, false, true] ![false, false, true, true, true, true] (by decide) hv15 hv16⟩) (by decide)
  have hF : ({c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16} : Finset (Fin 6 → Fin 3)).card = 17 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e0_1, e0_2, e0_3, e0_4, e0_5, e0_6, e0_7, e0_8, e0_9, e0_10, e0_11, e0_12, e0_13, e0_14, e0_15, e0_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e1_2, e1_3, e1_4, e1_5, e1_6, e1_7, e1_8, e1_9, e1_10, e1_11, e1_12, e1_13, e1_14, e1_15, e1_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e2_3, e2_4, e2_5, e2_6, e2_7, e2_8, e2_9, e2_10, e2_11, e2_12, e2_13, e2_14, e2_15, e2_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e3_4, e3_5, e3_6, e3_7, e3_8, e3_9, e3_10, e3_11, e3_12, e3_13, e3_14, e3_15, e3_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e4_5, e4_6, e4_7, e4_8, e4_9, e4_10, e4_11, e4_12, e4_13, e4_14, e4_15, e4_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e5_6, e5_7, e5_8, e5_9, e5_10, e5_11, e5_12, e5_13, e5_14, e5_15, e5_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e6_7, e6_8, e6_9, e6_10, e6_11, e6_12, e6_13, e6_14, e6_15, e6_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e7_8, e7_9, e7_10, e7_11, e7_12, e7_13, e7_14, e7_15, e7_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e8_9, e8_10, e8_11, e8_12, e8_13, e8_14, e8_15, e8_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e9_10, e9_11, e9_12, e9_13, e9_14, e9_15, e9_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e10_11, e10_12, e10_13, e10_14, e10_15, e10_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e11_12, e11_13, e11_14, e11_15, e11_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e12_13, e12_14, e12_15, e12_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e13_14, e13_15, e13_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e14_15, e14_16⟩), Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact e15_16), Finset.card_singleton]
  have hsub : ({c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16} : Finset (Fin 6 → Fin 3)) ⊆ cover := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (rwa [h])
  have hle := Finset.card_le_card hsub
  rw [hF] at hle
  omega
