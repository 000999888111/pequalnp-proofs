import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6720

-- One branching step and fooling sets: every cube of a cover lies inside the true set. The cube covering the point p is
-- inside one of the listed prime cubes Q; for each Q, K true points outside Q pairwise have a false point in their span,
-- so they need K cubes other than the one through p. (Fooling-set shape as in odinfree's refutations of this wave.)
theorem fooling2 {f : (Fin 6 → Bool) → Prop} [DecidablePred f] (K m : ℕ) (p : Fin 6 → Bool) (hp : f p)
    (Qs : Fin m → Fin 6 → Fin 3) (Ss : Fin m → Finset (Fin 6 → Bool))
    (hQ : ∀ c : Fin 6 → Fin 3, (∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) → f x) →
      (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if p i then 1 else 0)) →
      ∃ j : Fin m, ∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) →
        ∀ i : Fin 6, Qs j i = (2 : Fin 3) ∨ Qs j i = (if x i then 1 else 0))
    (hS1 : ∀ j : Fin m, K ≤ (Ss j).card)
    (hS2 : ∀ j : Fin m, ∀ s ∈ Ss j, f s ∧ ¬ ∀ i : Fin 6, Qs j i = (2 : Fin 3) ∨ Qs j i = (if s i then 1 else 0))
    (hS3 : ∀ j : Fin m, ∀ s ∈ Ss j, ∀ t ∈ Ss j, s ≠ t → ∃ z : Fin 6 → Bool, ¬ f z ∧ ∀ i, s i = t i → z i = s i) :
    ¬ ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ K ∧ ∀ x : Fin 6 → Bool,
      (f x ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  rintro ⟨cover, hcard, hiff⟩
  obtain ⟨c, hc, hpc⟩ := (hiff p).mp hp
  have himp : ∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) → f x :=
    fun x hx => (hiff x).mpr ⟨c, hc, hx⟩
  obtain ⟨j, hcq⟩ := hQ c himp hpc
  have hK := hS1 j
  have hSq := hS2 j
  have hpair := hS3 j
  have hcov : ∀ s ∈ Ss j, ∃ d ∈ cover.erase c, ∀ i : Fin 6, d i = (2 : Fin 3) ∨ d i = (if s i then 1 else 0) := by
    intro s hs
    obtain ⟨d, hd, hsd⟩ := (hiff s).mp (hSq s hs).1
    refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, hsd⟩
    rintro rfl
    exact (hSq s hs).2 (hcq s hsd)
  choose! φ hφmem hφin using hcov
  have hinj : Set.InjOn φ (Ss j) := by
    intro s hs t ht hst
    by_contra hne
    obtain ⟨z, hz, hzst⟩ := hpair s hs t ht hne
    apply hz
    refine (hiff z).mpr ⟨φ s, (Finset.mem_erase.mp (hφmem s hs)).2, fun i => ?_⟩
    rcases hφin s hs i with h2 | hsi
    · exact Or.inl h2
    · right
      by_cases heq : s i = t i
      · rw [hzst i heq]; exact hsi
      · exfalso
        rcases hφin t ht i with h2' | hti
        · rw [← hst, hsi] at h2'
          cases h : s i <;> simp [h] at h2'
        · rw [← hst, hsi] at hti
          apply heq
          cases h1 : s i <;> cases h2 : t i <;> simp [h1, h2] at hti ⊢
  have hle := Finset.card_le_card_of_injOn φ (fun s hs => hφmem s hs) hinj
  have hce := Finset.card_erase_of_mem hc
  have hpos : 0 < cover.card := Finset.card_pos.mpr ⟨c, hc⟩
  omega

end PEqualNP.Outside.L_lib_6720

theorem PEqualNP.Outside.L_lib_6720 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1707753400 : Nat) + (1639382303 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  exact PEqualNP.Outside.L_lib_6720.fooling2 (f := fun x => Nat.testBit ((1707753400 : Nat) + (1639382303 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) 14 2 ![true, true, false, false, false, false] (by decide +kernel)
    (![![1, 1, 0, 2, 0, 2], ![1, 1, 2, 0, 2, 0]] : Fin 2 → Fin 6 → Fin 3)
    (![({![false, true, false, false, true, true], ![true, false, false, false, true, false], ![true, false, false, false, false, true], ![true, true, true, false, false, false], ![false, true, true, false, true, false], ![true, true, true, false, true, true], ![false, false, true, false, true, true], ![false, true, true, true, true, true], ![false, false, true, false, false, false], ![true, false, false, true, false, false], ![false, true, false, true, true, false], ![false, false, false, true, true, true], ![false, true, false, true, false, true], ![true, false, true, true, true, false]} : Finset (Fin 6 → Bool)), ({![true, false, false, false, true, false], ![false, true, true, false, true, false], ![false, true, false, false, true, true], ![true, true, true, false, true, true], ![false, false, true, false, true, true], ![false, true, true, true, true, true], ![true, false, false, false, false, true], ![true, false, true, false, false, false], ![true, false, true, true, true, false], ![true, false, false, true, false, false], ![false, true, false, true, true, false], ![false, false, false, true, true, true], ![true, true, false, true, false, true], ![false, false, true, true, false, true]} : Finset (Fin 6 → Bool))] : Fin 2 → Finset (Fin 6 → Bool))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
