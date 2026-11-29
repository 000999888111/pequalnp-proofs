import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67388

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Share column unions, and use the same column mask for rows 0 and 5.
private def circuit : Circuit :=
  ⟨[⟨.or, [7, 9]⟩,     -- 12: column mask 10
    ⟨.or, [12, 11]⟩,   -- 13: column mask 42
    ⟨.or, [12, 6]⟩,    -- 14: column mask 11
    ⟨.or, [8, 10]⟩,    -- 15: column mask 20
    ⟨.or, [13, 15]⟩,   -- 16: column mask 62
    ⟨.or, [9, 11]⟩,    -- 17: column mask 40
    ⟨.or, [15, 17]⟩,   -- 18: column mask 60
    ⟨.or, [18, 6]⟩,    -- 19: column mask 61
    ⟨.or, [6, 8]⟩,     -- 20: column mask 5
    ⟨.or, [0, 5]⟩,
    ⟨.and, [21, 16]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.and, [2, 19]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.and, [4, 20]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [27, 28]⟩,
    ⟨.or, [29, 26]⟩], 30⟩

private theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst g <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem readsBack : NestedCover.ReadsBack 12 circuit := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66659015358 (6 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_67388

open PEqualNP.Outside.L_meta_67388 in
theorem PEqualNP.Outside.L_meta_67388 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 22 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66659015358 (6 * i.val + j.val)) C := by
  exact ⟨circuit, monotone, readsBack, by decide, represents⟩
