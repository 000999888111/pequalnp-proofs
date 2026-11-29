import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58210_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.or, [3, 5]⟩,
     ⟨.or, [0, 6]⟩,
     ⟨.or, [0, 7]⟩,
     ⟨.or, [2, 8]⟩,
     ⟨.not, [9]⟩,
     ⟨.and, [10, 11]⟩,
     ⟨.or, [1, 12]⟩,
     ⟨.and, [12, 13]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.not, [15]⟩,
     ⟨.and, [16, 17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58210_aux

open PEqualNP.Outside.L_meta_58210_aux in
theorem PEqualNP.Outside.L_meta_58210 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270550958 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
