import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66354_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [17, 22]⟩, ⟨.and, [16, 23]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [15, 25]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [24, 28]⟩], 29⟩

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

end PEqualNP.Outside.L_meta_66354_aux

theorem PEqualNP.Outside.L_meta_66354 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65420070795 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66354_aux.witness, PEqualNP.Outside.L_meta_66354_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
