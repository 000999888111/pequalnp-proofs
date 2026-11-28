import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57842_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.or, [0, 6]⟩,
     ⟨.and, [1, 7]⟩,
     ⟨.or, [8, 9]⟩,
     ⟨.not, [9]⟩,
     ⟨.or, [1, 10]⟩,
     ⟨.not, [10]⟩,
     ⟨.and, [7, 11]⟩,
     ⟨.or, [3, 13]⟩,
     ⟨.or, [12, 14]⟩,
     ⟨.and, [15, 16]⟩,
     ⟨.not, [17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_57842_aux

open PEqualNP.Outside.L_meta_57842_aux in
theorem PEqualNP.Outside.L_meta_57842 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116663 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
