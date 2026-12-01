import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1249

open PEqualNP.CircuitLowerBounds

private theorem ofFn8 (x : Fin 8 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

private def c1 : Circuit :=
  { gates := [⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [16, 17]⟩], output := 18 }

private theorem e1 : ∀ a b c d e f g h : Bool,
    c1.eval [a, b, c, d, e, f, g, h] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && c) || (d && g) || (e && h)) := by
  decide +kernel

private theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_1249

theorem PEqualNP.Outside.L_meta_1249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 3 && x 6) || (x 4 && x 7)) x :=
  ⟨PEqualNP.Outside.L_meta_1249.c1, PEqualNP.Outside.L_meta_1249.f1, by decide,
    fun x => by
      rw [PEqualNP.Outside.L_meta_1249.ofFn8 x]
      exact PEqualNP.Outside.L_meta_1249.e1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)⟩
