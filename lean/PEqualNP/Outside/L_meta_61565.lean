import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_61565 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 0 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 1048576 (5 * i.val + j.val)) C) := by
  rintro ⟨⟨gates, out⟩, _, _, hs, hr⟩
  have hg : gates = [] := by simpa [Circuit.size] using hs
  subst gates
  have h40 : (oneEach (4 : Fin 5) (0 : Fin 5)).getD out false = true := hr 4 0
  have h41 : (oneEach (4 : Fin 5) (1 : Fin 5)).getD out false = false := hr 4 1
  have h00 : (oneEach (0 : Fin 5) (0 : Fin 5)).getD out false = false := hr 0 0
  by_cases h : out < 10
  · have bad : ∀ i : Fin 10, ¬ (
        (oneEach (4 : Fin 5) (0 : Fin 5)).getD i.val false = true ∧
        (oneEach (4 : Fin 5) (1 : Fin 5)).getD i.val false = false ∧
        (oneEach (0 : Fin 5) (0 : Fin 5)).getD i.val false = false) := by decide
    exact bad ⟨out, h⟩ ⟨h40, h41, h00⟩
  · have hlen : (oneEach (4 : Fin 5) (0 : Fin 5)).length ≤ out := by
      simpa [oneEach] using Nat.le_of_not_lt h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at h40
