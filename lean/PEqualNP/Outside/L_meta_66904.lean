import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66904_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [9, 17]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [6, 22]⟩, ⟨.or, [2, 23]⟩, ⟨.and, [20, 24]⟩, ⟨.or, [8, 25]⟩, ⟨.or, [20, 24]⟩, ⟨.and, [26, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_66904_aux

theorem PEqualNP.Outside.L_meta_66904 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17045769725 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66904_aux.witness, PEqualNP.Outside.L_meta_66904_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
