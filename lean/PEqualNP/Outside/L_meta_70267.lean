import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70267_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [7, 18]⟩, ⟨.and, [13, 19]⟩], 20⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_70267_aux

theorem PEqualNP.Outside.L_meta_70267 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950625 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_70267_aux.witness, PEqualNP.Outside.L_meta_70267_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
