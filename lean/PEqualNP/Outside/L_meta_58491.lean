import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58491_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩,
     ⟨.or, [0, 5]⟩,
     ⟨.or, [1, 6]⟩,
     ⟨.or, [4, 6]⟩,
     ⟨.or, [3, 7]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.and, [9, 10]⟩,
     ⟨.not, [11]⟩,
     ⟨.or, [0, 13]⟩,
     ⟨.or, [12, 14]⟩,
     ⟨.and, [12, 14]⟩,
     ⟨.not, [15]⟩,
     ⟨.and, [11, 17]⟩,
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

end PEqualNP.Outside.L_meta_58491_aux

open PEqualNP.Outside.L_meta_58491_aux in
theorem PEqualNP.Outside.L_meta_58491 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181044 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
