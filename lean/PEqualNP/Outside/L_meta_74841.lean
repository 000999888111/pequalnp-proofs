import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_74841_aux

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [11, 19]⟩, ⟨.not, [22]⟩, ⟨.and, [10, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_74841_aux

open PEqualNP.Outside.L_meta_74841_aux in
theorem PEqualNP.Outside.L_meta_74841 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057646 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
