import PEqualNP.Defs
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_137552

open PEqualNP.AndCount

-- The finite boundary check follows the method of L_meta_1006.lean at
-- 5ba47192a05007f453a200c8fc62ca621972cac5, with the three gates and graph below.
def circuit : AndCountCircuit 8 where
  size := 3
  leftVars := ![{1, 2, 4, 5}, {6}, {1, 7}]
  rightVars := ![{0, 7}, {3, 4, 5, 7}, {2, 3}]
  leftGates := ![∅, {0}, {0}]
  rightGates := ![∅, ∅, {1}]
  outVars := ∅
  outGates := {1, 2}

theorem wf : circuit.WellFormed := by
  unfold AndCountCircuit.WellFormed
  decide +kernel

def hood : Fin 8 → ℕ := ![52, 140, 131, 194, 193, 193, 184, 126]

abbrev adjacent (a b : Fin 8) : Prop := (hood a).testBit b.val = true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem boundary : ∀ I : Finset (Fin 8),
    (∀ a ∈ I, ∀ b ∈ I, ¬ adjacent a b) →
    (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adjacent u a) →
    circuit.eval I = false ∧ ∀ u : Fin 8, u ∉ I → circuit.eval (insert u I) = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_137552

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem PEqualNP.Outside.L_meta_137552 :
    let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  intro adj
  refine ⟨PEqualNP.Outside.L_meta_137552.circuit, PEqualNP.Outside.L_meta_137552.wf, by decide, ?_⟩
  have hAdj (a b : Fin 8) : adj a b ↔ PEqualNP.Outside.L_meta_137552.adjacent a b := by
    fin_cases a <;> fin_cases b <;> decide
  intro I h
  simp only [hAdj] at h
  exact PEqualNP.Outside.L_meta_137552.boundary I h.1 h.2
