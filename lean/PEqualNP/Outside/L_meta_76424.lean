import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_76424_aux

def witness : Circuit :=
  ⟨[⟨.or, [8, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [2, 19]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [0, 22]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [13, 21]⟩, ⟨.or, [17, 24]⟩, ⟨.or, [22, 28]⟩, ⟨.and, [27, 29]⟩, ⟨.or, [3, 30]⟩, ⟨.and, [26, 31]⟩, ⟨.or, [25, 32]⟩], 33⟩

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

end PEqualNP.Outside.L_meta_76424_aux

open PEqualNP.Outside.L_meta_76424_aux in
theorem PEqualNP.Outside.L_meta_76424 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31557400624 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
