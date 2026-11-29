import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65270_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_65270_aux

theorem PEqualNP.Outside.L_meta_65270 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446949 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65270_aux.witness, PEqualNP.Outside.L_meta_65270_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
