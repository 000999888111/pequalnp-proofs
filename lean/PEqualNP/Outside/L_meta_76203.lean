import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_76203_aux

def witness : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 17]⟩, ⟨.or, [4, 20]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [8, 26]⟩, ⟨.or, [25, 27]⟩], 28⟩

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

end PEqualNP.Outside.L_meta_76203_aux

open PEqualNP.Outside.L_meta_76203_aux in
theorem PEqualNP.Outside.L_meta_76203 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8539834856 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
