import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_74801_aux

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [5, 16]⟩, ⟨.not, [19]⟩, ⟨.not, [15]⟩, ⟨.or, [10, 20]⟩, ⟨.not, [18]⟩, ⟨.not, [23]⟩, ⟨.or, [21, 22]⟩, ⟨.and, [24, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_74801_aux

open PEqualNP.Outside.L_meta_74801_aux in
theorem PEqualNP.Outside.L_meta_74801 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983918 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
