import Mathlib

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_7681 :
    let pairDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    (∀ c : Fin 6 → ZMod 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
      let D2 : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => pairDot (c i) (c (i + 2)));
      let D3 : ℤ := pairDot (c 0) (c 3) + pairDot (c 1) (c 4) + pairDot (c 2) (c 5);
      ((D2 = -6 ∧ D3 = 6) ∨ (D2 = 0 ∧ D3 = 0) ∨ (D2 = 6 ∧ D3 = -3) ∨ (D2 = 12 ∧ D3 = -3)) ∧
      (D2 + 2 * D3 = 0 ∨ D2 + 2 * D3 = 6)) ∧
    (∀ c : Fin 7 → ZMod 3, (∀ i : Fin 7, c i ≠ c (i + 1)) →
      let E2 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => pairDot (c i) (c (i + 2)));
      let E3 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => pairDot (c i) (c (i + 3)));
      (E2 = -1 ∨ E2 = 5) ∧
      (E3 = -4 ∨ E3 = -1 ∨ E3 = 2) ∧
      (E2 + E3 = 1 ∨ E2 + E3 = 4)) := by
  constructor <;> decide
