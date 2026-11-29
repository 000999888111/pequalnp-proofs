import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66454_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 18]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [10, 21]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [8, 24]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [17, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_66454_aux

theorem PEqualNP.Outside.L_meta_66454 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34735675471 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66454_aux.witness, PEqualNP.Outside.L_meta_66454_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
