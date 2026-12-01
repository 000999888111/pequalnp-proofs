import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123467_aux

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩

lemma fit : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  intro j hj i hi
  simp only [wit, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [PEqualNP.MetaComplexity.NestedCover.gateAt, wit, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega

lemma hsz : wit.size ≤ 6 := by decide

lemma hrep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) wit := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_123467_aux

theorem PEqualNP.Outside.L_meta_123467 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400737 (5 * i.val + j.val)) C
:=
  ⟨PEqualNP.Outside.L_meta_123467_aux.wit,
   PEqualNP.Outside.L_meta_123467_aux.fit,
   PEqualNP.Outside.L_meta_123467_aux.rb,
   PEqualNP.Outside.L_meta_123467_aux.hsz,
   PEqualNP.Outside.L_meta_123467_aux.hrep⟩
