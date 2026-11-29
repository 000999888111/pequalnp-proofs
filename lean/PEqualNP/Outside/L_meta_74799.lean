import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_74799_aux

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [17, 18]⟩, ⟨.not, [20]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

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
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_74799_aux

open PEqualNP.Outside.L_meta_74799_aux in
theorem PEqualNP.Outside.L_meta_74799 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983915 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
