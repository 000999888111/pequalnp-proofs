import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6862
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![16, 34, 21, 22, 8, 28, 46, 4, 33, 26, 15, 19, 25, 61]
private def off : Fin 14 → Fin 14 → Nat := ![![16, 0, 17, 18, 0, 20, 0, 0, 0, 18, 0, 17, 17, 17], ![0, 34, 0, 2, 0, 0, 38, 0, 32, 2, 2, 2, 0, 32], ![17, 0, 21, 20, 0, 20, 6, 20, 1, 17, 7, 17, 17, 29], ![18, 2, 20, 22, 0, 20, 6, 6, 0, 18, 6, 18, 17, 20], ![0, 0, 0, 0, 8, 24, 10, 0, 0, 10, 10, 0, 24, 13], ![20, 0, 20, 20, 24, 28, 44, 20, 0, 24, 13, 17, 24, 29], ![0, 38, 6, 6, 10, 44, 46, 6, 32, 10, 47, 2, 10, 44], ![0, 0, 20, 6, 0, 20, 6, 4, 0, 0, 6, 0, 0, 13], ![0, 32, 1, 0, 0, 0, 32, 0, 33, 0, 1, 1, 1, 41], ![18, 2, 17, 18, 10, 24, 10, 0, 0, 26, 10, 18, 24, 24], ![0, 2, 7, 6, 10, 13, 47, 6, 1, 10, 15, 3, 13, 13], ![17, 2, 17, 18, 0, 17, 2, 0, 1, 18, 3, 19, 17, 17], ![17, 0, 17, 17, 24, 24, 10, 0, 1, 24, 13, 17, 25, 29], ![17, 32, 29, 20, 13, 29, 44, 13, 41, 24, 13, 17, 29, 61]]
private theorem ones : ∀ i : Fin 14, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 14, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 14 ≤ C.card := by
  classical
  have pick (i : Fin 14) : ∃ c : ↥C, fits c.val (bits (one i)) := by
    obtain ⟨c, hc, h⟩ := (hC _).1 (ones i)
    exact ⟨⟨c, hc⟩, h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    obtain ⟨bad, mix⟩ := gaps a b ne
    apply bad
    apply (hC _).2
    refine ⟨(f a).val, (f a).property, ?_⟩
    intro i
    rcases mix i with h | h
    · rw [h]; exact hf a i
    · rw [h, eq]; exact hf b i
  simpa using Fintype.card_le_of_injective f inj
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6862

theorem PEqualNP.Outside.L_lib_6862 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3731479344 : Nat) + (3926540342 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6862.certificate
