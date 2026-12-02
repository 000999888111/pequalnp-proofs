import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_127706_aux

open PEqualNP.CircuitLowerBounds

theorem ofFnN (x : Fin 9 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8] := by
  simp [List.ofFn_succ]

def c1 : Circuit := { gates := [
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [4, 11]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.and, [7, 19]⟩,
    ⟨GateOp.or, [16, 20]⟩,
    ⟨GateOp.or, [12, 21]⟩], output := 22 }

set_option maxRecDepth 100000 in
theorem e1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool, c1.eval [a0, a1, a2, a3, a4, a5, a6, a7, a8] = (((a0 && a4 && a8) || (a0 && a5 && a7) || (a1 && a3 && a8) || (a1 && a5 && a6) || (a2 && a3 && a7) || (a2 && a4 && a6))) := by
  decide +kernel

theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_127706_aux

theorem PEqualNP.Outside.L_meta_127706 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 14 ∧ ∀ x : Fin 9 → Bool, C.eval (List.ofFn x) = ((x 0 && x 4 && x 8) || (x 0 && x 5 && x 7) || (x 1 && x 3 && x 8) || (x 1 && x 5 && x 6) || (x 2 && x 3 && x 7) || (x 2 && x 4 && x 6)) := by
  exact ⟨PEqualNP.Outside.L_meta_127706_aux.c1, PEqualNP.Outside.L_meta_127706_aux.f1, by decide, fun x => by rw [PEqualNP.Outside.L_meta_127706_aux.ofFnN x]; exact PEqualNP.Outside.L_meta_127706_aux.e1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)⟩
