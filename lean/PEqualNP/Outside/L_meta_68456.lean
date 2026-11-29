import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68456_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [10, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [8, 18]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [17, 20]⟩, ⟨.and, [16, 23]⟩, ⟨.or, [24, 22]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_68456_aux

theorem PEqualNP.Outside.L_meta_68456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19318512643 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_68456_aux.ckt, PEqualNP.Outside.L_meta_68456_aux.fan, PEqualNP.Outside.L_meta_68456_aux.rb, by decide, by decide +kernel⟩
