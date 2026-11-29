import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80002_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 10]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [16, 20]⟩, ⟨.and, [15, 21]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [0, 26]⟩, ⟨.or, [19, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_80002_aux

theorem PEqualNP.Outside.L_meta_80002 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53878702527 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80002_aux.witness, PEqualNP.Outside.L_meta_80002_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
