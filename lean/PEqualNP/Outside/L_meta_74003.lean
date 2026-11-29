import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_74003_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [7, 21]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [3, 19]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [22, 25]⟩, ⟨.or, [24, 26]⟩, ⟨.and, [23, 27]⟩], 28⟩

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
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_74003_aux

open PEqualNP.Outside.L_meta_74003_aux in
theorem PEqualNP.Outside.L_meta_74003 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935275 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
