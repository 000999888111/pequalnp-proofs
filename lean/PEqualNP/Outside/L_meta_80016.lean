import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_80016_aux

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [2, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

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

end PEqualNP.Outside.L_meta_80016_aux

open PEqualNP.Outside.L_meta_80016_aux in
theorem PEqualNP.Outside.L_meta_80016 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39749828700 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
