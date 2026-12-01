import Mathlib
import PEqualNP.Defs

-- Orthogonal dimension argument adapted from L_lib_118 at
-- 2e3a6db200171d519138b12517d47a95ead38f8e, lean/PEqualNP/Outside/L_lib_118.lean.
-- Here the intersection is bounded by both subspaces; no isotropy is required.
theorem PEqualNP.Outside.L_pcx_092 : ∀ (n : ℕ) (B : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2)) (U : Submodule (ZMod 2) (Fin n → ZMod 2)), B.Nondegenerate → (∀ v, B v v = 0) → 2 * Module.finrank (ZMod 2) U ≤ n + (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) (U ⊓ B.orthogonal U : Submodule (ZMod 2) (Fin n → ZMod 2))) := by
  intro n B U hB _
  have horth := LinearMap.BilinForm.finrank_orthogonal hB U
  have hU := Submodule.finrank_le U
  have hleft : Module.finrank (ZMod 2) (U ⊓ B.orthogonal U : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤ Module.finrank (ZMod 2) U :=
    Submodule.finrank_mono inf_le_left
  have hright : Module.finrank (ZMod 2) (U ⊓ B.orthogonal U : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤ Module.finrank (ZMod 2) (B.orthogonal U) :=
    Submodule.finrank_mono inf_le_right
  have hamb : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  omega
