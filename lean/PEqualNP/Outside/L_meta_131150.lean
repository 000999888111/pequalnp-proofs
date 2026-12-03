import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131150_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131150_aux

open PEqualNP.Outside.L_meta_131150_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_131150 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2498090195634618304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  refine ⟨witness, basis, by decide, ?_⟩
  decide +kernel
