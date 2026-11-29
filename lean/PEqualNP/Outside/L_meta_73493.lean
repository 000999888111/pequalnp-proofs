import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_73493_aux

def witness : Circuit :=
  ⟨[⟨.or, [0, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 17]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [11, 21]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [14, 23]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [24, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_73493_aux

open PEqualNP.Outside.L_meta_73493_aux in
theorem PEqualNP.Outside.L_meta_73493 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620194 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
