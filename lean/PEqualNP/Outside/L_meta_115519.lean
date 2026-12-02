import PEqualNP.Defs
import Mathlib.Data.Fintype.Pi

-- The circuit and fan-in check are adapted from
-- lean/PEqualNP/Outside/V_meta_100167__k9.lean at e921bcb9d62554aae3ad95f6b435a015780d5f8c.
-- Apache License 2.0. Only the upper-bound witness is used here.
namespace PEqualNP.Outside.L_meta_115519_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩,
    ⟨.and, [3, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 2]⟩,
    ⟨.and, [5, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 9]⟩], 15⟩

private lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_115519_aux

open PEqualNP.Outside.L_meta_115519_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_115519 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759381685141887778816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨witness, witness_legal, by decide, by decide +kernel⟩
