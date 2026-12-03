import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7571

def L : Fin 5 → Fin 3 → Bool :=
  ![![true, false, false], ![false, true, false], ![false, false, true], ![false, true, true],
    ![true, true, false]]

theorem omits : ∀ i : Fin 5, ∃ c : Fin 3, L i c = false := by decide

theorem clash : ∀ a b c d e : Fin 3,
    (L 0 a = true ∧ L 1 b = true ∧ L 2 c = true ∧ L 3 d = true ∧ L 4 e = true) →
    (a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = a) := by decide

theorem odd7 : ∀ a b c d e f h : Bool,
    ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ f ≠ e ∧ f ≠ h ∧ h ≠ a) := by
  intro a b c d e f h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases h <;> decide

end PEqualNP.Outside.L_lib_7571

theorem PEqualNP.Outside.L_lib_7571 : (∃ L : Fin 5 → Fin 3 → Bool,
  (∀ i : Fin 5, ∃ c : Fin 3, L i c = false) ∧
  (∀ f : Fin 5 → Fin 3, (∀ i : Fin 5, L i (f i) = true) → ∃ i : Fin 5, f i = f (i + 1)) ∧
  (∀ g : Fin 5 → Fin 3 → Bool,
    ∃ (i : Fin 5) (c1 c2 : Fin 3),
      L i c1 = true ∧ L (i + 1) c2 = true ∧ c1 ≠ c2 ∧ g i c1 = g (i + 1) c2)) := by
  refine ⟨PEqualNP.Outside.L_lib_7571.L, PEqualNP.Outside.L_lib_7571.omits, ?_, ?_⟩
  · intro f hf
    rcases PEqualNP.Outside.L_lib_7571.clash (f 0) (f 1) (f 2) (f 3) (f 4) ⟨hf 0, hf 1, hf 2, hf 3, hf 4⟩ with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · intro g
    by_contra hne
    have H : ∀ (i : Fin 5) (c1 c2 : Fin 3), PEqualNP.Outside.L_lib_7571.L i c1 = true → PEqualNP.Outside.L_lib_7571.L (i + 1) c2 = true →
        c1 ≠ c2 → g i c1 ≠ g (i + 1) c2 :=
      fun i c1 c2 h1 h2 h3 he => hne ⟨i, c1, c2, h1, h2, h3, he⟩
    exact PEqualNP.Outside.L_lib_7571.odd7 (g 0 0) (g 1 1) (g 2 2) (g 3 1) (g 4 0) (g 3 2) (g 4 1)
      ⟨H 0 0 1 (by decide) (by decide) (by decide), H 1 1 2 (by decide) (by decide) (by decide),
       H 2 2 1 (by decide) (by decide) (by decide), H 3 1 0 (by decide) (by decide) (by decide),
       H 3 2 0 (by decide) (by decide) (by decide), H 3 2 1 (by decide) (by decide) (by decide),
       H 4 1 0 (by decide) (by decide) (by decide)⟩
