import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79904_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit where
  gates := [
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [12, 16]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [14, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [18, 8]⟩,
    ⟨.and, [19, 9]⟩,
    ⟨.and, [20, 10]⟩,
    ⟨.and, [17, 11]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩,
    ⟨.or, [30, 26]⟩]
  output := 31

end PEqualNP.Outside.L_meta_79904_aux

theorem PEqualNP.Outside.L_meta_79904 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 24 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27334005620 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_79904_aux.witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.Outside.L_meta_79904_aux.witness, PEqualNP.MetaComplexity.Monotone2,
    Set.mem_insert_iff, Set.mem_singleton_iff]

