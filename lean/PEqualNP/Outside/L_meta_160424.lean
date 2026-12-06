import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160424

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 5]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [6, 6]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [11, 12]⟩], 13⟩

theorem ok0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem big : ∀ x : Fin 6 → Bool, C0.eval (List.ofFn x) = (18446744073387376640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_160424

theorem PEqualNP.Outside.L_meta_160424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073387376640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_160424.C0, PEqualNP.Outside.L_meta_160424.ok0, by decide, PEqualNP.Outside.L_meta_160424.big⟩
