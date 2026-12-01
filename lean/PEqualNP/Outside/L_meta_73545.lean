import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73545

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755563 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73545

theorem PEqualNP.Outside.L_meta_73545 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755563 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73545.circuit, PEqualNP.Outside.L_meta_73545.gates_ok, PEqualNP.Outside.L_meta_73545.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73545.rep_ok⟩
