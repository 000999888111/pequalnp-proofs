import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58553_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
     ⟨.not, [6]⟩,
     ⟨.or, [0, 6]⟩,
     ⟨.and, [7, 8]⟩,
     ⟨.or, [4, 8]⟩,
     ⟨.not, [9]⟩,
     ⟨.or, [5, 10]⟩,
     ⟨.or, [3, 11]⟩,
     ⟨.or, [1, 12]⟩,
     ⟨.and, [1, 12]⟩,
     ⟨.and, [7, 13]⟩,
     ⟨.and, [14, 16]⟩,
     ⟨.not, [17]⟩,
     ⟨.or, [15, 18]⟩], 19⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58553_aux

open PEqualNP.Outside.L_meta_58553_aux in
theorem PEqualNP.Outside.L_meta_58553 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214967 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
