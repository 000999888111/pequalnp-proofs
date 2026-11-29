import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65780_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def ckt : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 21]⟩], 25⟩

lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65780_aux

open PEqualNP.Outside.L_meta_65780_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_65780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395367 (5 * i.val + j.val)) C) := by
  exact ⟨ckt, fan, rb, by decide, by decide +kernel⟩
