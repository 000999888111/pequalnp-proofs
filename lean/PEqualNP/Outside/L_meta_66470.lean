import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66470_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [15, 20]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [9, 23]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [21, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_66470_aux

theorem PEqualNP.Outside.L_meta_66470 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22071438617 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66470_aux.witness, PEqualNP.Outside.L_meta_66470_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
