import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67314_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [6, 18]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [7, 21]⟩, ⟨.or, [5, 22]⟩, ⟨.or, [10, 23]⟩, ⟨.or, [13, 19]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [8, 26]⟩], 27⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_67314_aux

theorem PEqualNP.Outside.L_meta_67314 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50690122551 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67314_aux.witness, PEqualNP.Outside.L_meta_67314_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
