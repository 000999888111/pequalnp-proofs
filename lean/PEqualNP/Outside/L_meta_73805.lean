import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73805_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gates : List Gate := [⟨.or, [0, 9]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [17, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 16]⟩]

def circuit : Circuit := ⟨gates, 20⟩

theorem fan : FanInTwo circuit := by
  intro g hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 10 circuit := by
  have ordered : ∀ j : Fin gates.length,
      ((NestedCover.gateAt circuit j.val).inputs.all
        fun i => decide (i < 10 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (ordered ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_73805_aux

theorem PEqualNP.Outside.L_meta_73805 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922543 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_73805_aux.circuit, PEqualNP.Outside.L_meta_73805_aux.fan,
    PEqualNP.Outside.L_meta_73805_aux.earlier, by decide +kernel, by decide +kernel⟩
