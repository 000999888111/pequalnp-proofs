import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6868
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1908613930 : Nat) + (2662315802 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![36, 60, 29, 30, 23, 5, 3, 24, 17, 53, 42, 50, 57, 45, 63]
private def off : Fin 15 → Fin 15 → Nat := ![![36, 52, 4, 4, 4, 4, 0, 0, 0, 37, 32, 32, 32, 37, 37], ![52, 60, 61, 62, 20, 4, 0, 56, 20, 52, 46, 52, 56, 61, 61], ![4, 61, 29, 31, 21, 21, 7, 25, 21, 21, 10, 18, 25, 61, 31], ![4, 62, 31, 30, 31, 4, 2, 26, 18, 20, 10, 18, 25, 12, 31], ![4, 20, 21, 31, 23, 7, 7, 18, 19, 21, 2, 18, 19, 7, 31], ![4, 4, 21, 4, 7, 5, 7, 0, 21, 21, 0, 0, 21, 37, 7], ![0, 0, 7, 2, 7, 7, 3, 0, 19, 7, 2, 2, 11, 7, 7], ![0, 56, 25, 26, 18, 0, 0, 24, 25, 20, 10, 18, 25, 12, 25], ![0, 20, 21, 18, 19, 21, 19, 25, 17, 21, 0, 18, 25, 21, 19], ![37, 52, 21, 20, 21, 21, 7, 20, 21, 53, 32, 52, 61, 37, 61], ![32, 46, 10, 10, 2, 0, 2, 10, 0, 32, 42, 34, 43, 43, 43], ![32, 52, 18, 18, 18, 0, 2, 18, 18, 52, 34, 50, 56, 32, 54], ![32, 56, 25, 25, 19, 21, 11, 25, 25, 61, 43, 56, 57, 61, 61], ![37, 61, 61, 12, 7, 37, 7, 12, 21, 37, 43, 32, 61, 45, 61], ![37, 61, 31, 31, 31, 7, 7, 25, 19, 61, 43, 54, 61, 61, 63]]
private theorem ones : ∀ i : Fin 15, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 15, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 15 ≤ C.card := by
  classical
  have pick (i : Fin 15) : ∃ c : ↥C, fits c.val (bits (one i)) := by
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1908613930 : Nat) + (2662315802 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6868

theorem PEqualNP.Outside.L_lib_6868 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1908613930 : Nat) + (2662315802 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6868.certificate
