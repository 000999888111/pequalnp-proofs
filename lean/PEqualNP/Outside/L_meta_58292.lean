import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58292_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
     ⟨.and, [0, 1]⟩,
     ⟨.or, [2, 4]⟩,
     ⟨.not, [7]⟩,
     ⟨.and, [3, 8]⟩,
     ⟨.or, [0, 10]⟩,
     ⟨.or, [5, 11]⟩,
     ⟨.and, [2, 12]⟩,
     ⟨.or, [2, 12]⟩,
     ⟨.not, [14]⟩,
     ⟨.or, [13, 15]⟩,
     ⟨.or, [6, 16]⟩,
     ⟨.and, [9, 17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58292_aux

open PEqualNP.Outside.L_meta_58292_aux in
theorem PEqualNP.Outside.L_meta_58292 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270700477 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
