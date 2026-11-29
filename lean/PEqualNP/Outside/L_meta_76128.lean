import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_76128_aux

def witness : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 20]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [18, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [14, 25]⟩, ⟨.or, [24, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_76128_aux

open PEqualNP.Outside.L_meta_76128_aux in
theorem PEqualNP.Outside.L_meta_76128 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32987347968 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
