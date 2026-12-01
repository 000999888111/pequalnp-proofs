import PEqualNP.Defs
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_meta_114380_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 9]⟩,
    ⟨.or, [8, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩,
    ⟨.and, [6, 14]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [12, 17]⟩,
    ⟨.or, [15, 18]⟩], 19⟩

lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_114380_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_114380_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_114380 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      ((3402771705834242976 : ℕ) * 10 ^ 20 + 8986083653184389120).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact ⟨witness, witness_legal, by decide, by decide +kernel⟩
