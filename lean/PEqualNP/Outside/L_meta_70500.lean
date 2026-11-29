import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70500_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [14, 20]⟩, ⟨.and, [10, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_70500_aux

theorem PEqualNP.Outside.L_meta_70500 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098534 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_70500_aux.witness, PEqualNP.Outside.L_meta_70500_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
