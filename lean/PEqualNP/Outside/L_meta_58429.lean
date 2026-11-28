import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58429_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
     ⟨.or, [3, 5]⟩,
     ⟨.or, [1, 5]⟩,
     ⟨.not, [8]⟩,
     ⟨.or, [6, 8]⟩,
     ⟨.and, [7, 8]⟩,
     ⟨.and, [8, 9]⟩,
     ⟨.and, [4, 9]⟩,
     ⟨.and, [0, 10]⟩,
     ⟨.or, [0, 13]⟩,
     ⟨.or, [11, 15]⟩,
     ⟨.not, [16]⟩,
     ⟨.or, [14, 17]⟩,
     ⟨.or, [12, 18]⟩], 19⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58429_aux

open PEqualNP.Outside.L_meta_58429_aux in
theorem PEqualNP.Outside.L_meta_58429 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147766 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
