import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80794_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [7, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [18, 17]⟩, ⟨.and, [22, 21]⟩, ⟨.or, [24, 23]⟩], 25⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 12 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_80794_aux

theorem PEqualNP.Outside.L_meta_80794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20811843024 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_80794_aux.ckt, PEqualNP.Outside.L_meta_80794_aux.fan, PEqualNP.Outside.L_meta_80794_aux.rb, by decide, by decide +kernel⟩
