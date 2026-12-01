import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73241

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 7]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.not, [18]⟩], 19⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem reads_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  decide +kernel

theorem rep_ok : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_73241

theorem PEqualNP.Outside.L_meta_73241 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_73241.circuit, PEqualNP.Outside.L_meta_73241.gates_ok, PEqualNP.Outside.L_meta_73241.reads_ok, by decide,
    PEqualNP.Outside.L_meta_73241.rep_ok⟩
