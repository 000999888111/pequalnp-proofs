import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73211

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.not, [17]⟩], 18⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620387 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73211

theorem PEqualNP.Outside.L_meta_73211 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620387 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73211.circuit, PEqualNP.Outside.L_meta_73211.gates_ok, PEqualNP.Outside.L_meta_73211.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73211.rep_ok⟩
