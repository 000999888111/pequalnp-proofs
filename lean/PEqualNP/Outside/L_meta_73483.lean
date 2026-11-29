import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_73483_aux

def witness : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [19, 21]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [18, 23]⟩], 24⟩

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

end PEqualNP.Outside.L_meta_73483_aux

open PEqualNP.Outside.L_meta_73483_aux in
theorem PEqualNP.Outside.L_meta_73483 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24619305 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
