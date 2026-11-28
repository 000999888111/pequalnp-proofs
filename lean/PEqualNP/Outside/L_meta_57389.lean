import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57389_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
     ⟨.not, [4]⟩,
     ⟨.or, [1, 5]⟩,
     ⟨.or, [6, 7]⟩,
     ⟨.and, [0, 8]⟩,
     ⟨.or, [0, 8]⟩,
     ⟨.or, [2, 9]⟩,
     ⟨.and, [7, 11]⟩,
     ⟨.not, [13]⟩,
     ⟨.or, [1, 14]⟩,
     ⟨.and, [12, 15]⟩,
     ⟨.or, [10, 16]⟩], 17⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_57389_aux

open PEqualNP.Outside.L_meta_57389_aux in
theorem PEqualNP.Outside.L_meta_57389 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214834 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
