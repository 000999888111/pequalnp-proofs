import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_79994_aux

def witness : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [0, 13]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [21, 25]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [8, 26]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [27, 30]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_79994_aux

open PEqualNP.Outside.L_meta_79994_aux in
theorem PEqualNP.Outside.L_meta_79994 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50211654307 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
