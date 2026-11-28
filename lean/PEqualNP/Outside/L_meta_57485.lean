import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57485_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
     ⟨.and, [2, 4]⟩,
     ⟨.or, [1, 4]⟩,
     ⟨.and, [3, 8]⟩,
     ⟨.or, [0, 9]⟩,
     ⟨.or, [2, 9]⟩,
     ⟨.or, [1, 10]⟩,
     ⟨.and, [6, 10]⟩,
     ⟨.or, [11, 12]⟩,
     ⟨.or, [7, 13]⟩,
     ⟨.not, [15]⟩,
     ⟨.and, [14, 16]⟩], 17⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_57485_aux

open PEqualNP.Outside.L_meta_57485_aux in
theorem PEqualNP.Outside.L_meta_57485 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4378041 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
