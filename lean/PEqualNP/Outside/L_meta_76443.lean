import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_76443_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [8, 16]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 16]⟩, ⟨.and, [7, 17]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [23, 25]⟩, ⟨.or, [21, 24]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [22, 28]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [29, 30]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_76443_aux

open PEqualNP.Outside.L_meta_76443_aux in
theorem PEqualNP.Outside.L_meta_76443 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
