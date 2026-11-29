import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58399_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
     ⟨.and, [0, 5]⟩,
     ⟨.and, [2, 6]⟩,
     ⟨.and, [3, 6]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [4, 9]⟩,
     ⟨.or, [4, 10]⟩,
     ⟨.not, [11]⟩,
     ⟨.or, [0, 12]⟩,
     ⟨.or, [1, 13]⟩,
     ⟨.and, [12, 15]⟩,
     ⟨.or, [14, 15]⟩,
     ⟨.not, [17]⟩,
     ⟨.or, [16, 18]⟩], 19⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58399_aux

open PEqualNP.Outside.L_meta_58399_aux in
theorem PEqualNP.Outside.L_meta_58399 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114852 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
