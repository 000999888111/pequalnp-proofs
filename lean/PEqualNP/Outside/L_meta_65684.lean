import PEqualNP.Defs
import Mathlib.Tactic

theorem PEqualNP.Outside.L_meta_65684 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362465 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or,[6,7]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and,[1,10]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[2,3]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[7,8]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and,[12,13]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[6,9]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.and,[4,15]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[5,11]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[17,14]⟩,⟨PEqualNP.CircuitLowerBounds.GateOp.or,[18,16]⟩],19⟩
  refine ⟨C,?_,?_,by decide +kernel,by decide +kernel⟩
  · intro g hg
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro j hj i hi
    change j<10 at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt,C] at hi <;> omega
