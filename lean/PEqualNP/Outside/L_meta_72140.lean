import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72140

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 8]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [15, 9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [17, 16]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [4, 19]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [21, 18]⟩,
    ⟨.or, [22, 20]⟩], 23⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_72140

theorem PEqualNP.Outside.L_meta_72140 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614029 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_72140.witness, PEqualNP.Outside.L_meta_72140.witnessFit, by decide +kernel, by decide, by decide +kernel⟩
