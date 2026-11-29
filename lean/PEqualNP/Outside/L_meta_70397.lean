import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_70397_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [4, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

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
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_70397_aux

open PEqualNP.Outside.L_meta_70397_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_70397 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15994979 (5 * i.val + j.val)) C) := by
  refine ⟨witness, witnessFit, ?_, by decide +kernel, ?_⟩
  · intro j hj
    have hj9 : j < 9 := by simpa [witness] using hj
    interval_cases j <;> simp [witness, PEqualNP.MetaComplexity.NestedCover.gateAt]
  · intro u v
    revert u v
    decide +kernel
