import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6668

-- A fooling set: K+1 true points of the table, pairwise such that the smallest subcube containing both holds a false
-- point. Every cube of a cover lies inside the true set, so no cube covers two of them: a cover needs K+1 cubes.
-- (The same proof shape as odinfree's refutations of this wave: fooling set, kernel decision, pigeonhole.)
theorem fooling {f : (Fin 6 → Bool) → Prop} [DecidablePred f] (S : Finset (Fin 6 → Bool)) (K : ℕ)
    (hS : K < S.card) (htrue : ∀ s ∈ S, f s)
    (hpair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∃ z : Fin 6 → Bool, ¬ f z ∧ ∀ i, s i = t i → z i = s i) :
    ¬ ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ K ∧ ∀ x : Fin 6 → Bool,
      (f x ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  rintro ⟨cover, hcard, hiff⟩
  have hc : ∀ s ∈ S, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if s i then 1 else 0) :=
    fun s hs => (hiff s).mp (htrue s hs)
  choose! φ hφmem hφin using hc
  have hinj : Set.InjOn φ S := by
    intro s hs t ht hst
    by_contra hne
    obtain ⟨z, hz, hzst⟩ := hpair s hs t ht hne
    apply hz
    refine (hiff z).mpr ⟨φ s, hφmem s hs, fun i => ?_⟩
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
  omega

end PEqualNP.Outside.L_lib_6668

theorem PEqualNP.Outside.L_lib_6668 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4184738612 : Nat) + (2106844107 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  exact PEqualNP.Outside.L_lib_6668.fooling (f := fun x => Nat.testBit ((4184738612 : Nat) + (2106844107 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true)
    ({![false, true, false, false, false, false], ![false, false, true, false, false, false], ![true, true, false, true, false, false], ![true, true, false, false, true, false], ![true, false, true, false, true, false], ![false, true, true, false, true, false], ![false, false, false, true, true, false], ![true, true, true, true, true, false], ![true, true, false, false, false, true], ![false, true, true, false, false, true], ![true, false, false, true, false, true], ![true, false, false, false, true, true], ![false, false, true, false, true, true], ![true, true, true, false, true, true], ![true, true, false, true, true, true], ![true, false, true, true, true, true], ![false, true, true, true, true, true]} : Finset (Fin 6 → Bool)) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) h
