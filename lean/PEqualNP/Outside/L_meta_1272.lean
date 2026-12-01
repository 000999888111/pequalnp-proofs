import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1272

open PEqualNP.CircuitLowerBounds

private theorem ofFn8 (x : Fin 8 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

private def c1 : Circuit :=
  { gates := [⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [11, 16]⟩, ⟨GateOp.or, [9, 17]⟩], output := 18 }

private theorem e1 : ∀ a b c d e f g h : Bool,
    c1.eval [a, b, c, d, e, f, g, h] = ((a && b) || (a && c) || (a && d) || (a && e) || (b && c) || (b && f) || (c && g) || (d && h)) := by
  decide +kernel

private theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_1272

theorem PEqualNP.Outside.L_meta_1272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 5) || (x 2 && x 6) || (x 3 && x 7)) x :=
  ⟨PEqualNP.Outside.L_meta_1272.c1, PEqualNP.Outside.L_meta_1272.f1, by decide,
    fun x => by
      rw [PEqualNP.Outside.L_meta_1272.ofFn8 x]
      exact PEqualNP.Outside.L_meta_1272.e1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)⟩
