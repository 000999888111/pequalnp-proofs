import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_61896

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

theorem witnessBack : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel

end PEqualNP.Outside.L_meta_61896

open PEqualNP.Outside.L_meta_61896 in
theorem PEqualNP.Outside.L_meta_61896 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5343297 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, witnessBack, by decide, by decide +kernel⟩
