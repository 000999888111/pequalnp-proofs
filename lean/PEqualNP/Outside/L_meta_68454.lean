import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68454_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 20]⟩, ⟨.or, [11, 21]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [19, 23]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [11, 20]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [26, 28]⟩], 29⟩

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

end PEqualNP.Outside.L_meta_68454_aux

theorem PEqualNP.Outside.L_meta_68454 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45548602566 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_68454_aux.witness, PEqualNP.Outside.L_meta_68454_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
