import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_79986_aux

def witness : Circuit :=
  ⟨[⟨.or, [7, 11]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [2, 19]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [9, 22]⟩, ⟨.or, [20, 23]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_79986_aux

open PEqualNP.Outside.L_meta_79986_aux in
theorem PEqualNP.Outside.L_meta_79986 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42457890320 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
