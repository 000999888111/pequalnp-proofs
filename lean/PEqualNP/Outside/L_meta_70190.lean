import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70190

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [13, 18]⟩, ⟨.not, [20]⟩, ⟨.and, [19, 21]⟩], 22⟩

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

theorem witnessReads : NestedCover.ReadsBack 10 witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_70190

theorem PEqualNP.Outside.L_meta_70190 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 13 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770021 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70190.witness, PEqualNP.Outside.L_meta_70190.witnessFit, PEqualNP.Outside.L_meta_70190.witnessReads, by decide, by decide +kernel⟩
