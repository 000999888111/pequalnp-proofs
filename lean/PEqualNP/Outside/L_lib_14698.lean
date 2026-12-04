import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14698 :
    let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
    ∀ c : Fin 6 → ZMod 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
      let S : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => eSign (c i) (c (i + 1)));
      let D2 : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => pDot (c i) (c (i + 2)));
      let D3 : ℤ := pDot (c 0) (c 3) + pDot (c 1) (c 4) + pDot (c 2) (c 5);
      ((S = 6 ∨ S = -6) ↔ D2 = -6) ∧ ((S = 6 ∨ S = -6) ↔ D3 = 6) ∧
      (S = 0 ↔ (0 ≤ D2 ∧ D3 ≤ 0)) ∧
      ((S * S = 36 ∧ D2 = -6 ∧ D3 = 6) ∨ (S = 0 ∧ 0 ≤ D2 ∧ D2 ≤ 12 ∧ -3 ≤ D3 ∧ D3 ≤ 0)) := by
  decide +kernel
