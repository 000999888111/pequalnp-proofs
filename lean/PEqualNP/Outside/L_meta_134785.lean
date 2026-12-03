import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134785_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [8]⟩,
    ⟨.and, [10, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [14, 13]⟩], 15⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem table : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) =
    (11566264755211599874 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_134785_aux

theorem PEqualNP.Outside.L_meta_134785 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 10 ∧
  ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (11566264755211599874 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_134785_aux.witness, PEqualNP.Outside.L_meta_134785_aux.fan, by decide, by decide, PEqualNP.Outside.L_meta_134785_aux.table⟩
