import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6504

def S : Finset (Fin 6 → Bool) := {![true, true, false, false, false, false], ![true, false, true, false, false, false], ![false, true, true, false, false, false], ![false, true, false, false, true, false], ![false, false, true, false, true, false], ![true, true, true, false, true, false], ![false, false, false, true, true, false], ![true, true, false, true, true, false], ![true, false, true, true, true, false], ![false, true, false, false, false, true], ![false, false, true, false, false, true], ![true, true, true, false, false, true], ![true, false, true, true, false, true], ![false, true, true, true, false, true], ![false, false, false, false, true, true], ![false, true, true, false, true, true], ![true, false, false, true, true, true]}

set_option maxRecDepth 100000 in
theorem S_card : S.card = 17 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem S_on : ∀ x ∈ S, Nat.testBit ((2845157500 : Nat) + (1120102039 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem S_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z : Fin 6 → Bool,
    Nat.testBit ((2845157500 : Nat) + (1120102039 : Nat) * 4294967296) (∑ i : Fin 6, if z i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, z i = x i ∨ z i = y i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6504

theorem PEqualNP.Outside.L_lib_6504 : (
¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2845157500 : Nat) + (1120102039 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))
) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have key : ∀ x ∈ PEqualNP.Outside.L_lib_6504.S, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0) :=
    fun x hx => (hcov x).mp (PEqualNP.Outside.L_lib_6504.S_on x hx)
  choose! f hf using key
  have inj : Set.InjOn f (PEqualNP.Outside.L_lib_6504.S : Set (Fin 6 → Bool)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨z, hz, hzi⟩ := PEqualNP.Outside.L_lib_6504.S_sep x hx y hy hne
    have hzc : ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if z i then 1 else 0) := by
      refine ⟨f x, (hf x hx).1, fun i => ?_⟩
      rcases hzi i with e | e
      · rw [e]; exact (hf x hx).2 i
      · rw [e, hxy]; exact (hf y hy).2 i
    have ht := (hcov z).mpr hzc
    rw [hz] at ht
    exact Bool.noConfusion ht
  have hle := Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1) inj
  have hc := PEqualNP.Outside.L_lib_6504.S_card
  omega
