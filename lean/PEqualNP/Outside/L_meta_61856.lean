import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61856

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.L_meta_61856

theorem PEqualNP.Outside.L_meta_61856 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4295777 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_61856.witness, PEqualNP.Outside.L_meta_61856.witnessFit, PEqualNP.Outside.L_meta_61856.witnessReads, by decide, by decide +kernel⟩
