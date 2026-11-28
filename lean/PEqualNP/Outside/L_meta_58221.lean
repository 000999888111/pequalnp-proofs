import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58221_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
     ⟨.or, [0, 5]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.or, [2, 7]⟩,
     ⟨.or, [1, 8]⟩,
     ⟨.and, [1, 9]⟩,
     ⟨.or, [3, 10]⟩,
     ⟨.and, [9, 12]⟩,
     ⟨.or, [6, 13]⟩,
     ⟨.or, [1, 14]⟩,
     ⟨.not, [15]⟩,
     ⟨.or, [0, 16]⟩,
     ⟨.or, [11, 17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58221_aux

open PEqualNP.Outside.L_meta_58221_aux in
theorem PEqualNP.Outside.L_meta_58221 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551359 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
