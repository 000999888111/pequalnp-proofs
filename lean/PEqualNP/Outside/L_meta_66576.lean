import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66576

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨GateOp.or,  [7, 11]⟩   -- 12: c1 | c5
      , ⟨GateOp.or,  [0, 1]⟩    -- 13: r0 | r1
      , ⟨GateOp.or,  [13, 4]⟩   -- 14: r0 | r1 | r4
      , ⟨GateOp.and, [14, 12]⟩  -- 15: {r0, r1, r4} x {c1, c5}
      , ⟨GateOp.or,  [3, 4]⟩    -- 16: r3 | r4
      , ⟨GateOp.or,  [16, 5]⟩   -- 17: r3 | r4 | r5
      , ⟨GateOp.or,  [8, 10]⟩   -- 18: c2 | c4
      , ⟨GateOp.and, [17, 18]⟩  -- 19: {r3, r4, r5} x {c2, c4}
      , ⟨GateOp.or,  [2, 5]⟩    -- 20: r2 | r5
      , ⟨GateOp.or,  [9, 10]⟩   -- 21: c3 | c4
      , ⟨GateOp.and, [20, 21]⟩  -- 22: {r2, r5} x {c3, c4}
      , ⟨GateOp.or,  [1, 3]⟩    -- 23: r1 | r3
      , ⟨GateOp.and, [23, 6]⟩   -- 24: {r1, r3} x {c0}
      , ⟨GateOp.or,  [15, 19]⟩  -- 25: b1 | b2
      , ⟨GateOp.or,  [22, 24]⟩  -- 26: b3 | b4
      , ⟨GateOp.or,  [25, 26]⟩  -- 27: output
      ]
    output := 27 }

theorem witness_monotone2 : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem witness_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  intro j hj
  have h16 : j < 16 := hj
  interval_cases j <;> decide

theorem witness_size : witness.size ≤ 18 := by
  decide

theorem witness_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30976346338 (6 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_66576

theorem PEqualNP.Outside.L_meta_66576 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30976346338 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_66576.witness,
   PEqualNP.Outside.L_meta_66576.witness_monotone2,
   PEqualNP.Outside.L_meta_66576.witness_readsBack,
   PEqualNP.Outside.L_meta_66576.witness_size,
   PEqualNP.Outside.L_meta_66576.witness_represents⟩
