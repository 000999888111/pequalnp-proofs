import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_20003 : (((Finset.univ.filter (fun c : Fin 5 → ZMod 3 => ∀ i : Fin 5, c i ≠ c (i + 1))).card = 30) ∧
((Finset.univ.filter (fun c : Fin 6 → ZMod 3 => ∀ i : Fin 6, c i ≠ c (i + 1))).card = 66) ∧
(∀ u w : ZMod 3,
  (u = w → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ w)).card = 2) ∧
  (u ≠ w → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ w)).card = 3) ∧
  (u = w → (Finset.univ.filter (fun q : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) =>
    q.1.1 ≠ u ∧ q.1.2 ≠ q.1.1 ∧ q.1.2 ≠ w ∧ q.2.1 ≠ u ∧ q.2.2 ≠ q.2.1 ∧ q.2.2 ≠ w)).card = 4) ∧
  (u ≠ w → (Finset.univ.filter (fun q : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) =>
    q.1.1 ≠ u ∧ q.1.2 ≠ q.1.1 ∧ q.1.2 ≠ w ∧ q.2.1 ≠ u ∧ q.2.2 ≠ q.2.1 ∧ q.2.2 ≠ w)).card = 9)) ∧
(∀ D a b c : ℤ, 0 < D → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = D →
  let w : ℤ → ℤ := fun x => 9 * D - 5 * x;
  w a + w b + w c = 22 * D ∧
  (a < b ↔ w b < w a) ∧
  4 * w a ≤ 9 * w b ∧
  (4 * w a = 9 * w b ↔ a = 0 ∧ b = D))) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro D a b c hD ha hb hc hs
  dsimp only
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega
