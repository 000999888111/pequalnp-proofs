import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_085 : ((∀ y0 y1 y3 : Bool, xor (y0 && xor y1 y3) (!y0 && y3) = xor y3 (y0 && y1)) ∧ ∀ t u v : Bool, xor t (u && v) = (if u = true then xor t v else t)) := by
  constructor
  · intro y0 y1 y3
    cases y0 <;> cases y1 <;> cases y3 <;> rfl
  · intro t u v
    cases t <;> cases u <;> cases v <;> rfl
