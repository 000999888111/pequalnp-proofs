import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131063

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem witFan : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem witSize : wit.size ≤ 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witEval : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) =
    (18415068788685830015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_131063

theorem PEqualNP.Outside.L_meta_131063 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18415068788685830015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact ⟨PEqualNP.Outside.L_meta_131063.wit, PEqualNP.Outside.L_meta_131063.witFan, PEqualNP.Outside.L_meta_131063.witSize, PEqualNP.Outside.L_meta_131063.witEval⟩
