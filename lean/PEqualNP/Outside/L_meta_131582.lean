import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131582_aux

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit where
  gates := [
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [5, 12]⟩,
    ⟨GateOp.and, [3, 14]⟩,
    ⟨GateOp.and, [13, 11]⟩,
    ⟨GateOp.or, [16, 15]⟩
  ]
  output := 17

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp, by decide⟩

lemma witness_size : witnessCircuit.size ≤ 12 := by
  decide

lemma witness_eval :
    ∀ x : Fin 6 → Bool, witnessCircuit.eval (List.ofFn x) =
      (9167358173835210928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_131582_aux

theorem PEqualNP.Outside.L_meta_131582 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9167358173835210928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_131582_aux.witnessCircuit,
   PEqualNP.Outside.L_meta_131582_aux.witness_fanInTwo,
   PEqualNP.Outside.L_meta_131582_aux.witness_size,
   PEqualNP.Outside.L_meta_131582_aux.witness_eval⟩
