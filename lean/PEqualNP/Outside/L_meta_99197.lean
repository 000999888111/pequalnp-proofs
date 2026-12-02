import Mathlib
import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_99197

def gs : List Gate :=
  [⟨.or, [0,1]⟩,
   ⟨.or, [14,3]⟩,
   ⟨.or, [1,2]⟩,
   ⟨.or, [16,4]⟩,
   ⟨.or, [2,3]⟩,
   ⟨.or, [18,5]⟩,
   ⟨.or, [3,4]⟩,
   ⟨.or, [20,6]⟩,
   ⟨.or, [4,5]⟩,
   ⟨.or, [22,0]⟩,
   ⟨.or, [5,6]⟩,
   ⟨.or, [24,1]⟩,
   ⟨.or, [6,0]⟩,
   ⟨.or, [26,2]⟩,
   ⟨.and, [7,15]⟩,
   ⟨.and, [8,17]⟩,
   ⟨.and, [9,19]⟩,
   ⟨.and, [10,21]⟩,
   ⟨.and, [11,23]⟩,
   ⟨.and, [12,25]⟩,
   ⟨.and, [13,27]⟩,
   ⟨.and, [7,28]⟩,
   ⟨.and, [15,35]⟩,
   ⟨.or, [36,29]⟩,
   ⟨.or, [37,30]⟩,
   ⟨.or, [38,31]⟩,
   ⟨.or, [39,32]⟩,
   ⟨.or, [40,33]⟩,
   ⟨.or, [41,34]⟩]

def A : Circuit := ⟨gs, 42⟩

theorem shape : ∀ (j : ℕ) (g : Gate), A.gates[j]? = some g →
        (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ a b : ℕ,
        g.inputs = [a, b] ∧ a ≠ b ∧ a < 14 + j ∧ b < 14 + j := by
  intro j g h
  have hj : j < 29 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp [A, gs]; omega)] at h
    cases h
  interval_cases j <;> simp [A, gs] at h <;> subst h <;> simp

theorem evalA (x : Fin 14 → Bool) : A.eval (List.ofFn x) =
    ((x 7 && (x 0 || x 1 || x 3)) || (x 8 && (x 1 || x 2 || x 4)) || (x 9 && (x 2 || x 3 || x 5)) || (x 10 && (x 3 || x 4 || x 6)) || (x 11 && (x 4 || x 5 || x 0)) || (x 12 && (x 5 || x 6 || x 1)) || (x 13 && (x 6 || x 0 || x 2))) := by
  simp [A, gs, Circuit.eval, Circuit.wires, GateOp.eval, List.ofFn_succ]
  cases x 0 <;> cases x 1 <;> cases x 3 <;> cases x 7 <;> simp

theorem sem (x : Fin 14 → Bool) : A.eval (List.ofFn x) = true ↔
        ∃ (p l : Fin 7), (p = l ∨ p = l + 1 ∨ p = l + 3) ∧
          x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true := by
  rw [evalA]
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((((⟨h', (h|h)|h⟩ | ⟨h', (h|h)|h⟩) | ⟨h', (h|h)|h⟩) | ⟨h', (h|h)|h⟩) | ⟨h', (h|h)|h⟩) | ⟨h', (h|h)|h⟩) | ⟨h', (h|h)|h⟩)
    exacts [⟨0, 0, by decide, h, h'⟩, ⟨1, 0, by decide, h, h'⟩, ⟨3, 0, by decide, h, h'⟩, ⟨1, 1, by decide, h, h'⟩, ⟨2, 1, by decide, h, h'⟩, ⟨4, 1, by decide, h, h'⟩, ⟨2, 2, by decide, h, h'⟩, ⟨3, 2, by decide, h, h'⟩, ⟨5, 2, by decide, h, h'⟩, ⟨3, 3, by decide, h, h'⟩, ⟨4, 3, by decide, h, h'⟩, ⟨6, 3, by decide, h, h'⟩, ⟨4, 4, by decide, h, h'⟩, ⟨5, 4, by decide, h, h'⟩, ⟨0, 4, by decide, h, h'⟩, ⟨5, 5, by decide, h, h'⟩, ⟨6, 5, by decide, h, h'⟩, ⟨1, 5, by decide, h, h'⟩, ⟨6, 6, by decide, h, h'⟩, ⟨0, 6, by decide, h, h'⟩, ⟨2, 6, by decide, h, h'⟩]
  · rintro ⟨p, l, hpl, hp, hl'⟩
    fin_cases p <;> fin_cases l <;> simp_all (config := {decide := true})

end PEqualNP.Outside.L_meta_99197

theorem PEqualNP.Outside.L_meta_99197 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (29 : ℕ) ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (14 : ℕ) + x2 ∧ x6 < (14 : ℕ) + x2) ∧ (∀ (x2 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x2) = Bool.true ↔ ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), (x3 = x4 ∨ x3 = x4 + (1 : Fin (7 : ℕ)) ∨ x3 = x4 + (3 : Fin (7 : ℕ))) ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true) ∧ ∃ (x2 : ℕ) (x3 : ℕ), (PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 x3 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 x2) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x2).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x2 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x2 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ (∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x2 x4) (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x3 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ ∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x3 x4) (PEqualNP.EdgeOwnership.pairInput (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false) := by
  refine ⟨PEqualNP.Outside.L_meta_99197.A, by decide, PEqualNP.Outside.L_meta_99197.shape, PEqualNP.Outside.L_meta_99197.sem, 21, 22, Or.inl (by decide), rfl,
    Or.inr (by decide), by decide, by decide, rfl, Or.inr (by decide), by decide, by decide⟩
