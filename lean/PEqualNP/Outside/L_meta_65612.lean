import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65612_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [15, 19]⟩], 20⟩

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

end PEqualNP.Outside.L_meta_65612_aux

theorem PEqualNP.Outside.L_meta_65612 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361414 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65612_aux.witness, PEqualNP.Outside.L_meta_65612_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
