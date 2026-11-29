import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_76076_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 21]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [6, 23]⟩, ⟨.and, [24, 27]⟩, ⟨.or, [22, 28]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [29, 30]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_76076_aux

open PEqualNP.Outside.L_meta_76076_aux in
theorem PEqualNP.Outside.L_meta_76076 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24929456706 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
