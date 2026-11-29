import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67220_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 23]⟩, ⟨.or, [10, 24]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [22, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_67220_aux

theorem PEqualNP.Outside.L_meta_67220 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32396812539 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67220_aux.witness, PEqualNP.Outside.L_meta_67220_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
