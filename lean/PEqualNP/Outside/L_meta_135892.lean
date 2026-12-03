import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135892

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135892

theorem PEqualNP.Outside.L_meta_135892 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 11 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17299435442808004768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  exact ⟨PEqualNP.Outside.L_meta_135892.circ, PEqualNP.Outside.L_meta_135892.fan, by decide, rfl, by decide, by decide⟩
