import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71020_aux

def witness : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 16]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [10, 21]⟩, ⟨.and, [23, 27]⟩, ⟨.or, [18, 22]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [29, 30]⟩, ⟨.or, [28, 31]⟩, ⟨.or, [24, 32]⟩], 33⟩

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

end PEqualNP.Outside.L_meta_71020_aux

open PEqualNP.Outside.L_meta_71020_aux in
theorem PEqualNP.Outside.L_meta_71020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29563166539 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
