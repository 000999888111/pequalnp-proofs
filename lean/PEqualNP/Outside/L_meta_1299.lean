import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1299
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates := [⟨.or, [0, 1]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [23, 6]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [26, 5]⟩, ⟨.and, [27, 11]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [29, 6]⟩, ⟨.and, [30, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [32, 6]⟩, ⟨.and, [33, 13]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [35, 22]⟩, ⟨.or, [36, 25]⟩, ⟨.or, [37, 28]⟩, ⟨.or, [38, 31]⟩, ⟨.or, [39, 34]⟩], output := 40 }

def fastZ (z : Fin 14 → Bool) : Bool :=
  let w14 := z 0 || z 1
  let w15 := w14 || z 3
  let w16 := w15 && z 7
  let w17 := z 1 || z 2
  let w18 := w17 || z 4
  let w19 := w18 && z 8
  let w20 := z 2 || z 3
  let w21 := w20 || z 5
  let w22 := w21 && z 9
  let w23 := z 3 || z 4
  let w24 := w23 || z 6
  let w25 := w24 && z 10
  let w26 := z 0 || z 4
  let w27 := w26 || z 5
  let w28 := w27 && z 11
  let w29 := z 1 || z 5
  let w30 := w29 || z 6
  let w31 := w30 && z 12
  let w32 := z 0 || z 2
  let w33 := w32 || z 6
  let w34 := w33 && z 13
  let w35 := w16 || w19
  let w36 := w35 || w22
  let w37 := w36 || w25
  let w38 := w37 || w28
  let w39 := w38 || w31
  let w40 := w39 || w34
  w40

def target (z : Fin 14 → Bool) : Prop :=
  ∃ p l : Fin 7, ((p.val + 7 - l.val) % 7 = 0 ∨ (p.val + 7 - l.val) % 7 = 1 ∨ (p.val + 7 - l.val) % 7 = 3) ∧ z (Fin.castAdd 7 p) = true ∧ z (Fin.natAdd 7 l) = true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eval_eq_z : ∀ z : Fin 14 → Bool,
    Circuit.eval circ (List.ofFn z) = fastZ z := by
  intro z
  rw [show List.ofFn z = [z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7, z 8, z 9, z 10, z 11, z 12, z 13] from rfl]
  simp [Circuit.eval, Circuit.wires, GateOp.eval, circ, fastZ]

def targetDecidable (z : Fin 14 → Bool) : Decidable (target z) := by
  unfold target
  exact Fintype.decidableExistsFintype

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fast_target : ∀ z : Fin 14 → Bool, (fastZ z = true ↔ target z) := by
  letI : DecidablePred (fun z : Fin 14 → Bool => fastZ z = true ↔ target z) := fun z => by
    letI : Decidable (target z) := targetDecidable z
    infer_instance
  decide

end PEqualNP.Outside.L_meta_1299

open PEqualNP.Outside.L_meta_1299 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_1299 :
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit, C = { gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [23, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [24, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [26, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [27, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [29, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [30, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [32, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [33, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [35, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [36, 25] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [37, 28] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [38, 31] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [39, 34] }], output := 40 } → PEqualNP.MetaComplexity.Monotone2 C ∧ C.size = 27 ∧ PEqualNP.CircuitLowerBounds.HasLineDegree (7 + 7) (Finset.Ico 7 (7 + 7)) C 1 ∧ (∀ z : Fin (7 + 7) → Bool, PEqualNP.MetaComplexity.circuitFun (7 + 7) C z = true ↔ ∃ p l : Fin 7, ((p.val + 7 - l.val) % 7 = 0 ∨ (p.val + 7 - l.val) % 7 = 1 ∨ (p.val + 7 - l.val) % 7 = 3) ∧ z (Fin.castAdd 7 p) = true ∧ z (Fin.natAdd 7 l) = true) := by
  intro C hC
  subst C
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Monotone2, circ]
  · rfl
  · decide
  · intro z
    change Circuit.eval circ (List.ofFn z) = true ↔ target z
    rw [eval_eq_z z]
    exact fast_target z
