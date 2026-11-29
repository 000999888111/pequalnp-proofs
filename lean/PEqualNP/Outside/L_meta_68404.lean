import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68404_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [3, 21]⟩, ⟨.or, [10, 22]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [14, 25]⟩, ⟨.or, [24, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_68404_aux

theorem PEqualNP.Outside.L_meta_68404 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56187493581 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68404_aux.witness, PEqualNP.Outside.L_meta_68404_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
