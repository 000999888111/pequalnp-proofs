import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70964_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [6, 24]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [16, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_70964_aux

theorem PEqualNP.Outside.L_meta_70964 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49175375401 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_70964_aux.witness, PEqualNP.Outside.L_meta_70964_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
