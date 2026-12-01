import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73137

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [9, 12]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.or, [14, 18]⟩], 19⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73137

theorem PEqualNP.Outside.L_meta_73137 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73137.circuit, PEqualNP.Outside.L_meta_73137.gates_ok, PEqualNP.Outside.L_meta_73137.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73137.rep_ok⟩
