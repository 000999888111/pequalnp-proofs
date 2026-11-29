import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64824_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [3, 19]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [13, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_64824_aux

theorem PEqualNP.Outside.L_meta_64824 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18327815 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_64824_aux.witness, PEqualNP.Outside.L_meta_64824_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
