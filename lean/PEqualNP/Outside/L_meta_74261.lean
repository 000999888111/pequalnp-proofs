import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_74261_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [16, 24]⟩, ⟨.or, [20, 22]⟩, ⟨.and, [13, 25]⟩, ⟨.or, [23, 27]⟩, ⟨.and, [26, 28]⟩], 29⟩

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

end PEqualNP.Outside.L_meta_74261_aux

open PEqualNP.Outside.L_meta_74261_aux in
theorem PEqualNP.Outside.L_meta_74261 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081004 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
