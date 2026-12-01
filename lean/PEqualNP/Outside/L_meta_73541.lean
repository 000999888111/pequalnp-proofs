import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73541

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755559 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73541

theorem PEqualNP.Outside.L_meta_73541 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755559 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73541.circuit, PEqualNP.Outside.L_meta_73541.gates_ok, PEqualNP.Outside.L_meta_73541.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73541.rep_ok⟩
