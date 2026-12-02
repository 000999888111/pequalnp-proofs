import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1310

open PEqualNP.CircuitLowerBounds

private theorem fold_length (gs : List Gate) (d : List ℕ) :
    (gs.foldl (fun w g => w ++ [g.lineDegree w]) d).length = d.length + gs.length := by
  induction gs generalizing d with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

end PEqualNP.Outside.L_meta_1310

theorem PEqualNP.Outside.L_meta_1310 : ∀ (n : ℕ) (marked : Finset ℕ) (gs : List PEqualNP.CircuitLowerBounds.Gate) (a b : ℕ), (PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs ++ [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [a, b]], output := 0 } n marked = PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs, output := 0 } n marked ++ [((PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs, output := 0 } n marked).getD a 0) + ((PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs, output := 0 } n marked).getD b 0)]) ∧ (PEqualNP.CircuitLowerBounds.Circuit.lineDeg { gates := gs ++ [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [a, b]], output := n + gs.length } n marked = ((PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs, output := 0 } n marked).getD a 0) + ((PEqualNP.CircuitLowerBounds.Circuit.lineDegrees { gates := gs, output := 0 } n marked).getD b 0)) := by
  intro n marked gs a b
  let d := PEqualNP.CircuitLowerBounds.Circuit.lineDegrees ⟨gs, 0⟩ n marked
  have hl : d.length = n + gs.length := by
    simp [d, PEqualNP.CircuitLowerBounds.Circuit.lineDegrees, L_meta_1310.fold_length]
  have he (out : ℕ) :
      PEqualNP.CircuitLowerBounds.Circuit.lineDegrees
        ⟨gs ++ [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [a, b]⟩], out⟩ n marked =
        d ++ [d.getD a 0 + d.getD b 0] := by
    simp [d, PEqualNP.CircuitLowerBounds.Circuit.lineDegrees, List.foldl_append,
      PEqualNP.CircuitLowerBounds.Gate.lineDegree]
  refine ⟨he 0, ?_⟩
  rw [PEqualNP.CircuitLowerBounds.Circuit.lineDeg, he, ← hl,
    List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  rfl
