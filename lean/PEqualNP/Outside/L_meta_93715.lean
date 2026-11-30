import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93715

def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 7]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 0]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 13]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [24, 1]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 25]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [26, 14]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [28, 4]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 8]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [30, 2]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 31]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [32, 15]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 27]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [34, 33]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 13]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [36, 37]⟩]
  output := 35

def outA : ℕ := 35

def outB : ℕ := 38


theorem evA : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool), (witness.wires [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).getD 35 false = ((b0 && b4 && b7 && b9 && b3) || (b0 && b4 && b8 && b9 && b2) || (b0 && b5 && b7 && b8 && b3) || (b0 && b5 && b9 && b8 && b1) || (b0 && b6 && b8 && b7 && b2) || (b0 && b6 && b9 && b7 && b1) || (b1 && b4 && b5 && b9 && b3) || (b1 && b4 && b6 && b9 && b2) || (b1 && b7 && b5 && b6 && b3) || (b1 && b8 && b6 && b5 && b2) || (b2 && b5 && b4 && b8 && b3) || (b2 && b7 && b4 && b6 && b3)) := by
  decide +kernel

theorem evB : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool), (witness.wires [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]).getD 38 false = ((b0 && b4 && b7 && b2) || (b0 && b5 && b7 && b1) || (b1 && b4 && b5 && b2)) := by
  decide +kernel

def isAO : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.and => true
  | PEqualNP.CircuitLowerBounds.GateOp.or => true
  | _ => false

theorem ops : ∀ g ∈ witness.gates, isAO g.op = true ∧ g.inputs.length ≤ 2 := by
  decide +kernel

theorem idx : ∀ p ∈ witness.gates.zipIdx, ∀ a ∈ p.1.inputs, a < 10 + p.2 := by
  decide +kernel

end PEqualNP.Outside.L_meta_93715

theorem PEqualNP.Outside.L_meta_93715 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 31 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 4 && x 7 && x 9 && x 3) || (x 0 && x 4 && x 8 && x 9 && x 2) || (x 0 && x 5 && x 7 && x 8 && x 3) || (x 0 && x 5 && x 9 && x 8 && x 1) || (x 0 && x 6 && x 8 && x 7 && x 2) || (x 0 && x 6 && x 9 && x 7 && x 1) || (x 1 && x 4 && x 5 && x 9 && x 3) || (x 1 && x 4 && x 6 && x 9 && x 2) || (x 1 && x 7 && x 5 && x 6 && x 3) || (x 1 && x 8 && x 6 && x 5 && x 2) || (x 2 && x 5 && x 4 && x 8 && x 3) || (x 2 && x 7 && x 4 && x 6 && x 3))) ∧ (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 4 && x 7 && x 2) || (x 0 && x 5 && x 7 && x 1) || (x 1 && x 4 && x 5 && x 2))) := by
  refine ⟨PEqualNP.Outside.L_meta_93715.witness, ?_, ?_, ?_, 35, 38, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_meta_93715.ops g hg
    refine ⟨?_, h2⟩
    revert h1
    cases g.op <;> simp [PEqualNP.Outside.L_meta_93715.isAO]
  · decide +kernel
  · intro k g h a ha
    have hm : (g, k) ∈ PEqualNP.Outside.L_meta_93715.witness.gates.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using h
    exact PEqualNP.Outside.L_meta_93715.idx (g, k) hm a ha
  · intro x
    have := PEqualNP.Outside.L_meta_93715.evA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    simpa [List.ofFn_succ] using this
  · intro x
    have := PEqualNP.Outside.L_meta_93715.evB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    simpa [List.ofFn_succ] using this
