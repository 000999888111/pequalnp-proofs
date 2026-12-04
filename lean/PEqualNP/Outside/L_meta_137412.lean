import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137412_aux

def wit : PEqualNP.AndCount.AndCountCircuit 8 where
  size := 3
  leftVars := (![{0, 6, 7}, {4, 7}, {2}] : Fin 3 → Finset (Fin 8))
  leftGates := (![∅, {0}, {0, 1}] : Fin 3 → Finset (Fin 3))
  rightVars := (![{3, 4, 5}, {1, 5}, {3, 6, 7}] : Fin 3 → Finset (Fin 8))
  rightGates := (![∅, ∅, {1}] : Fin 3 → Finset (Fin 3))
  outVars := (∅ : Finset (Fin 8))
  outGates := ({2} : Finset (Fin 3))

end PEqualNP.Outside.L_meta_137412_aux

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_137412 : (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  dsimp only
  refine ⟨PEqualNP.Outside.L_meta_137412_aux.wit, ?_, by decide, ?_⟩
  · unfold PEqualNP.AndCount.AndCountCircuit.WellFormed
    decide
  · decide +kernel
