import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6664_aux

def target : Nat := (3584378722 : Nat) + (1161186237 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def bits (z : Nat) (i : Fin 6) : Bool := z.testBit i.val

def selected (i : Fin 15) : Nat := ![6, 49, 1, 21, 31, 39, 43, 46, 52, 28, 10, 16, 32, 50, 56] i

def obstacle (i j : Fin 15) : Nat :=
  (![![0, 0, 0, 4, 7, 7, 2, 38, 4, 4, 2, 0, 0, 2, 0], ![0, 0, 17, 17, 17, 33, 33, 33, 48, 17, 0, 17, 33, 48, 48], ![0, 17, 0, 17, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0], ![4, 17, 17, 0, 29, 7, 3, 4, 20, 20, 0, 17, 0, 17, 17], ![7, 17, 3, 29, 0, 7, 11, 15, 20, 29, 11, 17, 0, 19, 25], ![7, 33, 3, 7, 7, 0, 47, 38, 38, 4, 2, 0, 33, 38, 33], ![2, 33, 3, 3, 11, 47, 0, 42, 33, 11, 11, 0, 33, 42, 42], ![38, 33, 0, 4, 15, 38, 42, 0, 38, 12, 42, 0, 38, 38, 42], ![4, 48, 0, 20, 20, 38, 33, 38, 0, 20, 0, 20, 48, 48, 48], ![4, 17, 0, 20, 29, 4, 11, 12, 20, 0, 12, 20, 0, 20, 60], ![2, 0, 0, 0, 11, 2, 11, 42, 0, 12, 0, 0, 0, 2, 42], ![0, 17, 0, 17, 17, 0, 0, 0, 20, 20, 0, 0, 0, 48, 48], ![0, 33, 0, 0, 0, 33, 33, 38, 48, 0, 0, 0, 0, 48, 48], ![2, 48, 0, 17, 19, 38, 42, 38, 48, 20, 2, 48, 48, 0, 48], ![0, 48, 0, 17, 25, 33, 42, 42, 48, 60, 42, 48, 48, 48, 0]] : Fin 15 → Fin 15 → Nat) i j

theorem selectedTrue : ∀ i, target.testBit (code (bits (selected i))) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem separates : ∀ i j, i ≠ j →
    target.testBit (code (bits (obstacle i j))) = false ∧
    ∀ t, bits (obstacle i j) t = bits (selected i) t ∨
      bits (obstacle i j) t = bits (selected j) t := by decide +kernel

end PEqualNP.Outside.L_lib_6664_aux

open PEqualNP.Outside.L_lib_6664_aux

theorem PEqualNP.Outside.L_lib_6664 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3584378722 : Nat) + (1161186237 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, hsize, hexact⟩
  have covered (i : Fin 15) := (hexact (bits (selected i))).mp (selectedTrue i)
  choose cube hmem hmatch using covered
  let pick (i : Fin 15) : ↥cover := ⟨cube i, hmem i⟩
  have inj : Function.Injective pick := by
    intro i j same
    by_contra different
    have eqCube : cube i = cube j := congrArg Subtype.val same
    obtain ⟨outside, between⟩ := separates i j different
    have inside := (hexact (bits (obstacle i j))).mpr (by
      refine ⟨cube i, hmem i, ?_⟩
      intro t
      rcases between t with left | right
      · rw [left]
        exact hmatch i t
      · rw [right, eqCube]
        exact hmatch j t)
    change target.testBit (code (bits (obstacle i j))) = true at inside
    exact Bool.noConfusion (outside.symm.trans inside)
  have bound := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega
