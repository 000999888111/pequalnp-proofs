import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1218
open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [20, 6]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [26, 6]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [29, 6]⟩, ⟨.and, [30, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [32, 5]⟩, ⟨.and, [33, 13]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [35, 22]⟩, ⟨.or, [36, 25]⟩, ⟨.or, [37, 28]⟩, ⟨.or, [38, 31]⟩, ⟨.or, [39, 34]⟩], output := 40 }

def fast (x y : Fin 7 → Bool) : Bool :=
  let w14 := x 0 || x 1
  let w15 := w14 || x 2
  let w16 := w15 && y 0
  let w17 := x 0 || x 3
  let w18 := w17 || x 4
  let w19 := w18 && y 1
  let w20 := x 0 || x 5
  let w21 := w20 || x 6
  let w22 := w21 && y 2
  let w23 := x 1 || x 3
  let w24 := w23 || x 5
  let w25 := w24 && y 3
  let w26 := x 1 || x 4
  let w27 := w26 || x 6
  let w28 := w27 && y 4
  let w29 := x 2 || x 3
  let w30 := w29 || x 6
  let w31 := w30 && y 5
  let w32 := x 2 || x 4
  let w33 := w32 || x 5
  let w34 := w33 && y 6
  let w35 := w16 || w19
  let w36 := w35 || w22
  let w37 := w36 || w25
  let w38 := w37 || w28
  let w39 := w38 || w31
  let w40 := w39 || w34
  w40

def target (x y : Fin 7 → Bool) : Bool :=
  decide (∃ (p : Fin 7) (w : Fin 7), (fun (p : Fin 7) (w : Fin 7) => decide ((p.val, w.val) ∈ ([(0, 0), (1, 0), (2, 0), (0, 1), (3, 1), (4, 1), (0, 2), (5, 2), (6, 2), (1, 3), (3, 3), (5, 3), (1, 4), (4, 4), (6, 4), (2, 5), (3, 5), (6, 5), (2, 6), (4, 6), (5, 6)] : List (ℕ × ℕ)))) p w = true ∧ x p = true ∧ y w = true)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eval_eq : ∀ x y : Fin 7 → Bool,
    Circuit.eval circ (List.ofFn x ++ List.ofFn y) = fast x y := by
  intro x y
  rw [show List.ofFn x ++ List.ofFn y = [x 0, x 1, x 2, x 3, x 4, x 5, x 6,
      y 0, y 1, y 2, y 3, y 4, y 5, y 6] from rfl]
  simp [Circuit.eval, Circuit.wires, GateOp.eval, circ, fast]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fast_target : ∀ x y : Fin 7 → Bool, fast x y = target x y := by
  decide

end PEqualNP.Outside.L_meta_1218

open PEqualNP.Outside.L_meta_1218 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_1218 :
  ∀ (x : Fin 7 → Bool) (y : Fin 7 → Bool), ({ gates := [⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [27, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [30, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [33, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [35, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [36, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [37, 28]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [38, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [39, 34]⟩], output := 40 } : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x ++ List.ofFn y) = decide (∃ (p : Fin 7) (w : Fin 7), (fun (p : Fin 7) (w : Fin 7) => decide ((p.val, w.val) ∈ ([(0, 0), (1, 0), (2, 0), (0, 1), (3, 1), (4, 1), (0, 2), (5, 2), (6, 2), (1, 3), (3, 3), (5, 3), (1, 4), (4, 4), (6, 4), (2, 5), (3, 5), (6, 5), (2, 6), (4, 6), (5, 6)] : List (ℕ × ℕ)))) p w = true ∧ x p = true ∧ y w = true) := by
  intro x y
  change Circuit.eval circ (List.ofFn x ++ List.ofFn y) = target x y
  rw [eval_eq, fast_target]
