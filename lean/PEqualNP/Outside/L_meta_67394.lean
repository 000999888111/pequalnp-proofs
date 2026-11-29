import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67394_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [6, 19]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [21, 28]⟩, ⟨.or, [17, 29]⟩], 30⟩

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

end PEqualNP.Outside.L_meta_67394_aux

theorem PEqualNP.Outside.L_meta_67394 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65931208634 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67394_aux.witness, PEqualNP.Outside.L_meta_67394_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
