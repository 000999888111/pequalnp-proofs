import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7530

theorem triv : True := trivial

end PEqualNP.Outside.L_lib_7530

theorem PEqualNP.Outside.L_lib_7530 : (∀ (δ : Fin 4 → Fin 4 → ZMod 3), (∀ u v, u ≠ v → δ v u = -δ u v) →
  let W : List (Fin 4 × Fin 4) :=
    [(1,2),(2,0),(0,1),(1,3),(3,0),(0,2),(2,1),(1,0),(0,3),(3,1)]
  let liftStep : Fin 4 → Fin 4 → ZMod 3 → ZMod 3 := fun u v s =>
    if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then Equiv.swap (0 : ZMod 3) 1 s
    else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then Equiv.swap (1 : ZMod 3) 2 s
    else s
  (∀ s : ZMod 3, W.foldl (fun t e => t + δ e.1 e.2) s = s) ∧
    (∀ s : ZMod 3, W.foldl (fun t e => liftStep e.1 e.2 t) s ≠ s)) := by
  intro δ h
  dsimp only
  refine ⟨?_, by decide +kernel⟩
  intro s
  simp only [List.foldl_cons, List.foldl_nil]
  rw [h 1 2 (by decide), h 2 0 (by decide), h 0 1 (by decide), h 1 3 (by decide), h 3 0 (by decide)]
  ring
