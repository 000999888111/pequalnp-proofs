import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7665 : (∀ (k : ℕ) (w : Fin k → ZMod 3) (η : Fin k → ZMod 3 → ℚ),
  (∀ (j : Fin k) (a b : ZMod 3), η j a = η j b) →
  let p : Fin k → ZMod 3 → ℚ := fun j c => η j (c + w j);
  let Q1 : ZMod 3 → ℚ := fun c => (Finset.univ : Finset (Fin k)).prod (fun j => 1 - p j c);
  let Q2 : ZMod 3 → ZMod 3 → ℚ := fun a b =>
    (Finset.univ : Finset (Fin k)).prod (fun j => 1 - p j a - p j b);
  let Q3 : ℚ := (Finset.univ : Finset (Fin k)).prod (fun j => 1 - p j 0 - p j 1 - p j 2);
  let Wout : ZMod 3 → ℚ := fun c => Q1 c - Q2 c (c + 1) - Q2 c (c + 2) + Q3;
  let Wstar : ℚ := Q2 0 1 + Q2 0 2 + Q2 1 2 - 2 * Q3;
  let P1 : ℚ := (Finset.univ : Finset (Fin k)).prod (fun j => 1 - η j 0);
  let P2 : ℚ := (Finset.univ : Finset (Fin k)).prod (fun j => 1 - 2 * η j 0);
  let P3 : ℚ := (Finset.univ : Finset (Fin k)).prod (fun j => 1 - 3 * η j 0);
  (∀ c : ZMod 3, Wout c = P1 - 2 * P2 + P3) ∧
  (Wstar = 3 * P2 - 2 * P3) ∧
  (Wout 0 + Wout 1 + Wout 2 + Wstar = 3 * P1 - 3 * P2 + P3) ∧
  (∀ x : ℚ, (∀ j : Fin k, η j 0 = x) →
    let Zval : ℚ := Wout 0 + Wout 1 + Wout 2 + Wstar;
    Zval ≠ 0 → Wout 0 = x * Zval →
    (∀ c : ZMod 3, Wout c / Zval = x) ∧ Wstar / Zval = 1 - 3 * x)) := by
  intro k w η hη p Q1 Q2 Q3 Wout Wstar P1 P2 P3
  have hp : ∀ j c, p j c = η j 0 := fun j c => hη j _ _
  have h1 : ∀ c, Q1 c = P1 := fun c => Finset.prod_congr rfl fun j _ => by rw [hp]
  have h2 : ∀ a b, Q2 a b = P2 := fun a b => Finset.prod_congr rfl fun j _ => by
    rw [hp, hp]; ring
  have h3 : Q3 = P3 := Finset.prod_congr rfl fun j _ => by rw [hp, hp, hp]; ring
  have hW : ∀ c, Wout c = P1 - 2 * P2 + P3 := fun c => by
    show Q1 c - Q2 c (c + 1) - Q2 c (c + 2) + Q3 = _
    rw [h1, h2, h2, h3]; ring
  have hS : Wstar = 3 * P2 - 2 * P3 := by
    show Q2 0 1 + Q2 0 2 + Q2 1 2 - 2 * Q3 = _
    rw [h2, h2, h2, h3]; ring
  refine ⟨hW, hS, by rw [hW, hW, hW, hS]; ring, ?_⟩
  intro x _ Zval hZ hx
  have hall : ∀ c, Wout c = Wout 0 := fun c => by rw [hW, hW]
  have hZdef : Zval = Wout 0 + Wout 1 + Wout 2 + Wstar := rfl
  have hstar : Wstar = Zval - 3 * Wout 0 := by rw [hZdef, hall 1, hall 2]; ring
  refine ⟨fun c => by rw [hall c, hx]; field_simp, ?_⟩
  rw [hstar, hx]
  field_simp
