import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66396_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [11, 17]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [21, 23]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [24, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_66396_aux

theorem PEqualNP.Outside.L_meta_66396 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20371858180 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_66396_aux.witness, PEqualNP.Outside.L_meta_66396_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
