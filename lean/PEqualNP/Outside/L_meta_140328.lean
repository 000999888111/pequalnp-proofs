import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140328_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩

lemma witness_legal : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140328_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_140328 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45035996284190720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_140328_aux.witness, PEqualNP.Outside.L_meta_140328_aux.witness_legal, by decide, by decide +kernel⟩
