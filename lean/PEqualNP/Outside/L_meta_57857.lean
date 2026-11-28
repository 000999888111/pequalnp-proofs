import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57857

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  { gates :=
      [ ⟨.not, [0]⟩
      , ⟨.or, [4, 5]⟩
      , ⟨.and, [6, 7]⟩
      , ⟨.or, [2, 4]⟩
      , ⟨.and, [0, 3]⟩
      , ⟨.and, [1, 6]⟩
      , ⟨.and, [9, 11]⟩
      , ⟨.and, [0, 2]⟩
      , ⟨.or, [1, 8]⟩
      , ⟨.or, [13, 14]⟩
      , ⟨.or, [10, 15]⟩
      , ⟨.not, [16]⟩
      , ⟨.or, [12, 17]⟩ ]
    output := 18 }

theorem fanInTwo_witness : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem eval_witness :
    ∀ i j : Fin 6,
      witness.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2147633 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57857

theorem PEqualNP.Outside.L_meta_57857 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147633 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨PEqualNP.Outside.L_meta_57857.witness,
   PEqualNP.Outside.L_meta_57857.fanInTwo_witness,
   by decide,
   PEqualNP.Outside.L_meta_57857.eval_witness⟩
