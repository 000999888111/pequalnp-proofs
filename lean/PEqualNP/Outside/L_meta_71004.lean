import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71004_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [0, 18]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [22, 24]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [6, 25]⟩, ⟨.and, [23, 27]⟩, ⟨.and, [26, 28]⟩, ⟨.or, [21, 29]⟩], 30⟩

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

end PEqualNP.Outside.L_meta_71004_aux

open PEqualNP.Outside.L_meta_71004_aux in
theorem PEqualNP.Outside.L_meta_71004 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21500910816 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
