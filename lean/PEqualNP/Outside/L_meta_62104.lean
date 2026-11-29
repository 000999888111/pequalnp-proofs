import PEqualNP.Defs

/-! An explicit circuit of 21 gates, checked on the 36 one-row-one-column inputs. -/

theorem PEqualNP.Outside.L_meta_62104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3437064413 (6 * i.val + j.val)) C :=
  ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 27]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 29]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 27]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 31]⟩], 32⟩, by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide⟩
