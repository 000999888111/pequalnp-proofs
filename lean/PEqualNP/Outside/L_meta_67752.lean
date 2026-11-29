import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67752_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [5, 23]⟩, ⟨.and, [20, 24]⟩, ⟨.or, [17, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_67752_aux

theorem PEqualNP.Outside.L_meta_67752 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23375643572 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_67752_aux.witness, PEqualNP.Outside.L_meta_67752_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩
