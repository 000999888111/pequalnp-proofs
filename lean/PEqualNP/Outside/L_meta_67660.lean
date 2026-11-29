import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67660_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [15, 21]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [14, 24]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [25, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_67660_aux

theorem PEqualNP.Outside.L_meta_67660 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27371577950 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67660_aux.witness, PEqualNP.Outside.L_meta_67660_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
