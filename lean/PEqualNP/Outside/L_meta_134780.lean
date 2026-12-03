import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134780

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [2, 4]⟩,
      ⟨GateOp.not, [6]⟩,
      ⟨GateOp.and, [2, 3]⟩,
      ⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.and, [0, 9]⟩,
      ⟨GateOp.and, [4, 10]⟩,
      ⟨GateOp.or, [7, 8]⟩,
      ⟨GateOp.or, [12, 11]⟩
    ],
    output := 13 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ x : Fin 6 → Bool, ckt.eval (List.ofFn x) =
    (18062529699582115599 : Nat).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134780

theorem PEqualNP.Outside.L_meta_134780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 9 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18062529699582115599 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_134780.ckt, PEqualNP.Outside.L_meta_134780.fan, by decide, by decide,
    PEqualNP.Outside.L_meta_134780.ev⟩
