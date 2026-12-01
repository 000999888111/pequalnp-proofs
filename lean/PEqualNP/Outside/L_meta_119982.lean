import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119982

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [4, 8]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [2, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.not, [0]⟩,
  ⟨.or, [6, 14]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.not, [16]⟩,
  ⟨.or, [5, 17]⟩,
  ⟨.and, [15, 18]⟩,
  ⟨.or, [13, 19]⟩], 20⟩

def rowValue (i j : Fin 5) : Bool :=
  let v0 := decide ((0 : Fin 5) = i)
  let v1 := decide ((1 : Fin 5) = i)
  let v2 := decide ((2 : Fin 5) = i)
  let v3 := decide ((3 : Fin 5) = i)
  let v4 := decide ((4 : Fin 5) = i)
  let v5 := decide ((0 : Fin 5) = j)
  let v6 := decide ((1 : Fin 5) = j)
  let v7 := decide ((2 : Fin 5) = j)
  let v8 := decide ((3 : Fin 5) = j)
  let v9 := decide ((4 : Fin 5) = j)
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v4, v8]
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v9]
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v2, v11]
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v10, v12]
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v0]
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v14]
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v10, v12]
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v16]
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v17]
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v15, v18]
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v13, v19]
  v20

def step (ws : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun k => ws.getD k false)]

theorem trace (i j : Fin 5) : circuit.eval (PEqualNP.Represents.oneEach i j) = rowValue i j := by
  let v0 := decide ((0 : Fin 5) = i)
  let v1 := decide ((1 : Fin 5) = i)
  let v2 := decide ((2 : Fin 5) = i)
  let v3 := decide ((3 : Fin 5) = i)
  let v4 := decide ((4 : Fin 5) = i)
  let v5 := decide ((0 : Fin 5) = j)
  let v6 := decide ((1 : Fin 5) = j)
  let v7 := decide ((2 : Fin 5) = j)
  let v8 := decide ((3 : Fin 5) = j)
  let v9 := decide ((4 : Fin 5) = j)
  have ih : PEqualNP.Represents.oneEach i j = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := rfl
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v4, v8]
  have h10 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] ⟨.or, [4, 8]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v9]
  have h11 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] ⟨.or, [3, 9]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := rfl
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v2, v11]
  have h12 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ⟨.or, [2, 11]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] := rfl
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v10, v12]
  have h13 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] ⟨.and, [10, 12]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] := rfl
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v0]
  have h14 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] ⟨.not, [0]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] := rfl
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v6, v14]
  have h15 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] ⟨.or, [6, 14]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := rfl
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v10, v12]
  have h16 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ⟨.or, [10, 12]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := rfl
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v16]
  have h17 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] ⟨.not, [16]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] := rfl
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v17]
  have h18 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] ⟨.or, [5, 17]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] := rfl
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v15, v18]
  have h19 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] ⟨.and, [15, 18]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := rfl
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v13, v19]
  have h20 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] ⟨.or, [13, 19]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] := rfl
  change (List.foldl step (PEqualNP.Represents.oneEach i j) circuit.gates).getD 20 false = _
  simp only [ih, circuit, List.foldl_cons, List.foldl_nil, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> rfl

theorem rows : ∀ i j : Fin 5, rowValue i j = Nat.testBit 18130146 (5 * i.val + j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_119982

theorem PEqualNP.Outside.L_meta_119982 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130146 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_119982.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · intro i j
    exact (PEqualNP.Outside.L_meta_119982.trace i j).trans (PEqualNP.Outside.L_meta_119982.rows i j)
