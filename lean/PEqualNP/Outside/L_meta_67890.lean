import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67890_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [6, 20]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [1, 22]⟩, ⟨.or, [21, 23]⟩, ⟨.and, [8, 17]⟩, ⟨.or, [11, 25]⟩, ⟨.or, [24, 26]⟩, ⟨.and, [19, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_67890_aux

theorem PEqualNP.Outside.L_meta_67890 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51078420017 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67890_aux.witness, PEqualNP.Outside.L_meta_67890_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
