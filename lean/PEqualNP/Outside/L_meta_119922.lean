import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_119922 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 3) (v : Fin 6) => (262143 : ℕ).testBit (6 * u.val + v.val)) 0) := by
  rintro ⟨⟨gs, out⟩, _, hs, hr⟩
  have hg : gs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hs)
  subst gs
  have ha := hr (0 : Fin 3) (0 : Fin 6)
  have hb := hr (1 : Fin 3) (1 : Fin 6)
  change [true,false,false,true,false,false,false,false,false].getD out false = true at ha
  change [false,true,false,false,true,false,false,false,false].getD out false = true at hb
  by_cases h : out < 9
  · have forbid : ∀ z : Fin 9,
        [true,false,false,true,false,false,false,false,false].getD z.val false = true →
        [false,true,false,false,true,false,false,false,false].getD z.val false ≠ true := by decide
    exact forbid ⟨out,h⟩ ha hb
  · have hd := List.getD_eq_default [true,false,false,true,false,false,false,false,false]
        false (show [true,false,false,true,false,false,false,false,false].length ≤ out from Nat.le_of_not_gt h)
    rw [hd] at ha
    contradiction
