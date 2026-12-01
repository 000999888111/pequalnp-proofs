import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1241

open PEqualNP.CircuitLowerBounds

private theorem ofFn8 (x : Fin 8 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

private def c1 : Circuit :=
  { gates := [⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [14, 17]⟩], output := 18 }

private theorem e1 : ∀ a b c d e f g h : Bool,
    c1.eval [a, b, c, d, e, f, g, h] = ((a && b) || (a && c) || (a && d) || (a && e) || (a && f) || (b && c) || (d && e) || (g && h)) := by
  decide +kernel

private theorem f1 : PEqualNP.MetaComplexity.Monotone2 c1 := by
  intro g hg
  simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_1241

theorem PEqualNP.Outside.L_meta_1241 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = (fun x : Fin 8 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 3 && x 4) || (x 6 && x 7)) x :=
  ⟨PEqualNP.Outside.L_meta_1241.c1, PEqualNP.Outside.L_meta_1241.f1, by decide,
    fun x => by
      rw [PEqualNP.Outside.L_meta_1241.ofFn8 x]
      exact PEqualNP.Outside.L_meta_1241.e1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)⟩
