import PEqualNP.Defs

/-! An explicit circuit of 19 gates, checked on the 36 one-row-one-column inputs. -/

theorem PEqualNP.Outside.L_meta_62050 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19519380536 (6 * i.val + j.val)) C :=
  ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [26, 27]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩], 30⟩, by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide⟩
