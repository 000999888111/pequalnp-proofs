import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_119921 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (1048575 : ℕ).testBit (5 * u.val + v.val)) 0) := by
  rintro ⟨⟨gs, out⟩, _, hs, hr⟩
  have hg : gs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
  subst gs
  have ha := hr (0 : Fin 4) (0 : Fin 5)
  have hb := hr (1 : Fin 4) (1 : Fin 5)
  change [true,false,false,false,true,false,false,false,false].getD out false = true at ha
  change [false,true,false,false,false,true,false,false,false].getD out false = true at hb
  by_cases h : out < 9
  · have forbid : ∀ z : Fin 9,
        [true,false,false,false,true,false,false,false,false].getD z.val false = true →
        [false,true,false,false,false,true,false,false,false].getD z.val false ≠ true := by decide
    exact forbid ⟨out,h⟩ ha hb
  · have hd := List.getD_eq_default [true,false,false,false,true,false,false,false,false]
        false (show [true,false,false,false,true,false,false,false,false].length ≤ out from Nat.le_of_not_gt h)
    rw [hd] at ha
    contradiction
