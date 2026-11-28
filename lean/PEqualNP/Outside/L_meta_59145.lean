import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59145_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
     ⟨.or, [4, 5]⟩,
     ⟨.and, [0, 7]⟩,
     ⟨.not, [7]⟩,
     ⟨.or, [1, 8]⟩,
     ⟨.or, [6, 10]⟩,
     ⟨.or, [9, 10]⟩,
     ⟨.or, [5, 11]⟩,
     ⟨.or, [2, 11]⟩,
     ⟨.and, [7, 12]⟩,
     ⟨.not, [13]⟩,
     ⟨.or, [3, 14]⟩,
     ⟨.or, [15, 16]⟩,
     ⟨.and, [0, 17]⟩,
     ⟨.and, [17, 18]⟩,
     ⟨.or, [19, 20]⟩], 21⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_59145_aux

open PEqualNP.Outside.L_meta_59145_aux in
theorem PEqualNP.Outside.L_meta_59145 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376510 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
