import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140202_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem tab : ∀ a0 a1 a2 a3 a4 a5 : Bool,
    C0.eval (List.ofFn ![a0, a1, a2, a3, a4, a5]) = (14754072758166028032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![a0, a1, a2, a3, a4, a5]) := by
  decide +kernel

theorem vec_eq (x : Fin 6 → Bool) : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
  funext t
  fin_cases t <;> rfl

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754072758166028032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨C0, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by simp, by simp⟩
  · decide
  · intro x
    have h := tab (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    rwa [vec_eq x] at h

end PEqualNP.Outside.L_meta_140202_aux

theorem PEqualNP.Outside.L_meta_140202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754072758166028032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  PEqualNP.Outside.L_meta_140202_aux.main
