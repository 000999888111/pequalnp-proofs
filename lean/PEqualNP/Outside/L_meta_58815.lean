import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_58815_aux

def witness : Circuit :=
  ⟨[⟨.and, [5, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [0, 13]⟩, ⟨.not, [15]⟩, ⟨.not, [8]⟩, ⟨.or, [16, 14]⟩, ⟨.not, [18]⟩], 19⟩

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

end PEqualNP.Outside.L_meta_58815_aux

open PEqualNP.Outside.L_meta_58815_aux in
theorem PEqualNP.Outside.L_meta_58815 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (551767483 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
