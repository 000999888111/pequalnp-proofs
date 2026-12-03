import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7524

def liftStep : Fin 4 → Fin 4 → ZMod 3 → ZMod 3 := fun u v s =>
    if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then Equiv.swap (0 : ZMod 3) 1 s
    else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then Equiv.swap (1 : ZMod 3) 2 s
    else s

def Hn : Matrix (ZMod 3 × {e : Fin 4 × Fin 4 // e.1 ≠ e.2})
    (ZMod 3 × {e : Fin 4 × Fin 4 // e.1 ≠ e.2}) ℕ := fun x y =>
      if x.2.val.2 = y.2.val.1 ∧ y.2.val.2 ≠ x.2.val.1 ∧
          y.1 = liftStep x.2.val.1 x.2.val.2 x.1 then 1 else 0

set_option maxRecDepth 100000 in
theorem hn : Matrix.trace (Hn ^ 3) = 30 := by decide +kernel

end PEqualNP.Outside.L_lib_7524

theorem PEqualNP.Outside.L_lib_7524 : (∀ (R : Type) [CommRing R],
  let E := {e : Fin 4 × Fin 4 // e.1 ≠ e.2}
  let H : (Fin 4 → Fin 4 → ZMod 3 → ZMod 3) → Matrix (ZMod 3 × E) (ZMod 3 × E) R :=
    fun step x y =>
      if x.2.val.2 = y.2.val.1 ∧ y.2.val.2 ≠ x.2.val.1 ∧
          y.1 = step x.2.val.1 x.2.val.2 x.1 then 1 else 0
  let liftStep : Fin 4 → Fin 4 → ZMod 3 → ZMod 3 := fun u v s =>
    if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then Equiv.swap (0 : ZMod 3) 1 s
    else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then Equiv.swap (1 : ZMod 3) 2 s
    else s
  Matrix.trace ((H liftStep) ^ 3) = 30) := by
  intro R _ E H liftStep
  have hH : H liftStep = (Nat.castRingHom R).mapMatrix L_lib_7524.Hn := by
    ext x y
    simp only [H, liftStep, RingHom.mapMatrix_apply, Matrix.map_apply, L_lib_7524.Hn,
      L_lib_7524.liftStep]
    split_ifs <;> simp
  rw [hH, ← map_pow, RingHom.mapMatrix_apply]
  have h := AddMonoidHom.map_trace (Nat.castRingHom R).toAddMonoidHom (L_lib_7524.Hn ^ 3)
  rw [L_lib_7524.hn] at h
  exact h.symm.trans (by norm_num)
