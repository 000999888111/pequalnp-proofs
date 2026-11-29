import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58841_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.and, [1, 7]⟩,
     ⟨.or, [6, 7]⟩,
     ⟨.not, [9]⟩,
     ⟨.or, [2, 9]⟩,
     ⟨.or, [8, 10]⟩,
     ⟨.and, [3, 11]⟩,
     ⟨.not, [11]⟩,
     ⟨.or, [0, 14]⟩,
     ⟨.or, [12, 15]⟩,
     ⟨.and, [2, 15]⟩,
     ⟨.or, [13, 17]⟩,
     ⟨.not, [18]⟩,
     ⟨.and, [16, 19]⟩], 20⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58841_aux

open PEqualNP.Outside.L_meta_58841_aux in
theorem PEqualNP.Outside.L_meta_58841 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116659 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
