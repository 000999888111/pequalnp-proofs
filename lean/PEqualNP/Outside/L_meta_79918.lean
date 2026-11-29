import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_79918_aux

def witness : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [17, 19]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 20]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [6, 27]⟩, ⟨.or, [2, 25]⟩, ⟨.or, [24, 26]⟩, ⟨.and, [28, 29]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [30, 31]⟩, ⟨.or, [32, 33]⟩], 34⟩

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

end PEqualNP.Outside.L_meta_79918_aux

open PEqualNP.Outside.L_meta_79918_aux in
theorem PEqualNP.Outside.L_meta_79918 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51539269911 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
