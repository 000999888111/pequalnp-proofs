import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130741_aux

open PEqualNP.CircuitLowerBounds

def witnessCircuit : Circuit where
  gates := [
    ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.and, [14, 13]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [12, 2]⟩,
    ⟨GateOp.or, [18, 14]⟩,
    ⟨GateOp.or, [16, 15]⟩,
    ⟨GateOp.not, [20]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [21, 19]⟩,
    ⟨GateOp.or, [10, 17]⟩,
    ⟨GateOp.and, [22, 24]⟩,
    ⟨GateOp.or, [25, 23]⟩
  ]
  output := 26

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp, by decide⟩

lemma witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  decide

lemma witness_notCount : PEqualNP.NotBracket.notCount witnessCircuit ≤ 1 := by
  decide

lemma witness_size : witnessCircuit.size ≤ 15 := by
  decide

lemma witness_rep :
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) witnessCircuit := by
  decide

end PEqualNP.Outside.L_meta_130741_aux

theorem PEqualNP.Outside.L_meta_130741 :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_130741_aux.witnessCircuit,
   PEqualNP.Outside.L_meta_130741_aux.witness_fanInTwo,
   PEqualNP.Outside.L_meta_130741_aux.witness_readsBack,
   PEqualNP.Outside.L_meta_130741_aux.witness_notCount,
   PEqualNP.Outside.L_meta_130741_aux.witness_size,
   PEqualNP.Outside.L_meta_130741_aux.witness_rep⟩
