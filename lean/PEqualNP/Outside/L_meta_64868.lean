import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64868_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def ckt : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [23, 20]⟩], 24⟩

lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_64868_aux

open PEqualNP.Outside.L_meta_64868_aux

theorem PEqualNP.Outside.L_meta_64868 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331811 (5 * i.val + j.val)) C) := by
  exact ⟨ckt, fan, rb, by decide, by decide +kernel⟩
