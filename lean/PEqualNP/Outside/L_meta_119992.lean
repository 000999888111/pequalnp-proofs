import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119992

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [4, 6]⟩,
  ⟨.or, [5, 10]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.and, [2, 11]⟩,
  ⟨.or, [3, 13]⟩,
  ⟨.or, [9, 14]⟩,
  ⟨.or, [5, 15]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.not, [17]⟩,
  ⟨.and, [12, 16]⟩,
  ⟨.or, [18, 19]⟩], 20⟩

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
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v4, v6]
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v10]
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v8, v10]
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v11]
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v13]
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v9, v14]
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v15]
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v12, v15]
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v17]
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v12, v16]
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v18, v19]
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
  let v10 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v4, v6]
  have h10 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] ⟨.or, [4, 6]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] := rfl
  let v11 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v10]
  have h11 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] ⟨.or, [5, 10]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := rfl
  let v12 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v8, v10]
  have h12 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] ⟨.or, [8, 10]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] := rfl
  let v13 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v2, v11]
  have h13 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] ⟨.and, [2, 11]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] := rfl
  let v14 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v3, v13]
  have h14 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] ⟨.or, [3, 13]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] := rfl
  let v15 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v9, v14]
  have h15 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14] ⟨.or, [9, 14]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := rfl
  let v16 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v5, v15]
  have h16 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] ⟨.or, [5, 15]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] := rfl
  let v17 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v12, v15]
  have h17 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16] ⟨.or, [12, 15]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] := rfl
  let v18 := PEqualNP.CircuitLowerBounds.GateOp.eval .not [v17]
  have h18 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17] ⟨.not, [17]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] := rfl
  let v19 := PEqualNP.CircuitLowerBounds.GateOp.eval .and [v12, v16]
  have h19 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18] ⟨.and, [12, 16]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := rfl
  let v20 := PEqualNP.CircuitLowerBounds.GateOp.eval .or [v18, v19]
  have h20 : step [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] ⟨.or, [18, 19]⟩ = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20] := rfl
  change (List.foldl step (PEqualNP.Represents.oneEach i j) circuit.gates).getD 20 false = _
  simp only [ih, circuit, List.foldl_cons, List.foldl_nil, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;> rfl

theorem rows : ∀ i j : Fin 5, rowValue i j = Nat.testBit 18159781 (5 * i.val + j.val) := by decide +kernel

end PEqualNP.Outside.L_meta_119992

theorem PEqualNP.Outside.L_meta_119992 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18159781 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_119992.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · intro i j
    exact (PEqualNP.Outside.L_meta_119992.trace i j).trans (PEqualNP.Outside.L_meta_119992.rows i j)
