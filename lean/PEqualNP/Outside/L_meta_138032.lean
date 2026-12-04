import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138032

open PEqualNP.AndCount

abbrev V := Fin 8

-- The finite boundary replay follows the method in
-- 1858c08a267cb6680a5ca5081cb53bb1e19bd800:lean/PEqualNP/Outside/L_meta_1006.lean.
-- This graph uses a different adjacency table and a three-gate circuit.
def neighborhoods : V → ℕ := ![80, 192, 176, 224, 229, 220, 187, 126]

abbrev adjMask (a b : V) := (neighborhoods a).testBit b.val = true

def boundaryCircuit : AndCountCircuit 8 where
  size := 3
  leftVars := ![{1, 3, 4, 5}, {2, 3, 4, 6}, ∅]
  leftGates := ![∅, ∅, {0, 1}]
  rightVars := ![{2, 6, 7}, {0, 5, 7}, {4, 5, 6, 7}]
  rightGates := fun _ => ∅
  outVars := ∅
  outGates := {2}

theorem boundaryCircuit_wf : boundaryCircuit.WellFormed := by
  unfold AndCountCircuit.WellFormed
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem boundaryCircuit_boundary : ∀ I : Finset V,
    (∀ a ∈ I, ∀ b ∈ I, ¬ adjMask a b) →
    (∀ u : V, u ∉ I → ∃ a ∈ I, adjMask u a) →
    boundaryCircuit.eval I = false ∧ ∀ u : V, u ∉ I → boundaryCircuit.eval (insert u I) = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_138032

open PEqualNP.Outside.L_meta_138032

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_meta_138032 :
  let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  intro adj
  have same : ∀ a b : Fin 8, adj a b ↔ adjMask a b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  refine ⟨boundaryCircuit, boundaryCircuit_wf, by decide, ?_⟩
  intro I hI
  apply boundaryCircuit_boundary I
  · intro a ha b hb hab
    exact hI.1 a ha b hb ((same a b).mpr hab)
  · intro u hu
    obtain ⟨a, ha, hua⟩ := hI.2 u hu
    exact ⟨a, ha, (same u a).mp hua⟩
