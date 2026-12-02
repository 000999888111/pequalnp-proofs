import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131055_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131055_aux

open PEqualNP.Outside.L_meta_131055_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_131055 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835214366965525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨witness, basis, by decide, ?_⟩
  decide +kernel
