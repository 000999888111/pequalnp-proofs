import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57789_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
     ⟨.and, [1, 2]⟩,
     ⟨.or, [3, 4]⟩,
     ⟨.or, [0, 7]⟩,
     ⟨.and, [6, 8]⟩,
     ⟨.or, [5, 10]⟩,
     ⟨.or, [9, 11]⟩,
     ⟨.not, [12]⟩,
     ⟨.and, [11, 12]⟩,
     ⟨.not, [14]⟩,
     ⟨.and, [0, 14]⟩,
     ⟨.and, [13, 15]⟩,
     ⟨.or, [16, 17]⟩], 18⟩

private def gateOK (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem shape : FanInTwo witness := by
  have checked : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  have good := List.all_eq_true.mp checked g hg
  cases h : g.op <;> simp [gateOK, h] at good ⊢ <;> assumption

end PEqualNP.Outside.L_meta_57789_aux

open PEqualNP.Outside.L_meta_57789_aux in
theorem PEqualNP.Outside.L_meta_57789 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (18104 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨witness, shape, by decide +kernel, by decide +kernel⟩
