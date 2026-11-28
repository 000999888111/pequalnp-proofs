import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58563_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
     ⟨.and, [1, 3]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.or, [0, 7]⟩,
     ⟨.not, [9]⟩,
     ⟨.and, [8, 10]⟩,
     ⟨.and, [1, 10]⟩,
     ⟨.and, [2, 11]⟩,
     ⟨.or, [1, 11]⟩,
     ⟨.not, [14]⟩,
     ⟨.or, [12, 15]⟩,
     ⟨.and, [6, 16]⟩,
     ⟨.or, [13, 17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_58563_aux

open PEqualNP.Outside.L_meta_58563_aux in
theorem PEqualNP.Outside.L_meta_58563 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297017 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
