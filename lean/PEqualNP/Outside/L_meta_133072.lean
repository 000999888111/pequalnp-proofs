import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133072

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  PEqualNP.CircuitLowerBounds.Circuit.mk [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 17]⟩] 18

private lemma h64 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    wit.eval [b0, b1, b2, b3, b4, b5] =
      (18158444209209262986 : ℕ).testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) := by
  decide +kernel

private lemma hidx (x : Fin 6 → Bool) :
    PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
  simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]

private lemma hof (x : Fin 6 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp [List.ofFn_succ]

theorem prove_upper :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158444209209262986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, ?_⟩
  intro x
  dsimp only
  rw [hof, hidx]
  exact h64 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_133072

theorem PEqualNP.Outside.L_meta_133072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158444209209262986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Outside.L_meta_133072.prove_upper
