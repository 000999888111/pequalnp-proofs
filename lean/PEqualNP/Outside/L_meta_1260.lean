import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1260_aux

open PEqualNP.CircuitLowerBounds

def c1 : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [16, 11]⟩], 17⟩

theorem mono : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;> simp

theorem k1 : ∀ a b c d e f g h : Bool, c1.eval [a, b, c, d, e, f, g, h] = ((a && b) || (a && c) || (a && d) || (a && e) || (b && c) || (b && f) || (b && g) || (c && h)) := by
  decide

end PEqualNP.Outside.L_meta_1260_aux

open PEqualNP.Outside.L_meta_1260_aux in
theorem PEqualNP.Outside.L_meta_1260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 10 ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 5) || (x 1 && x 6) || (x 2 && x 7)) x := by
  refine ⟨c1, mono, ?_, ?_⟩
  · decide
  · intro x
    have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
      simp [List.ofFn_succ]
    rw [h]
    exact k1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
