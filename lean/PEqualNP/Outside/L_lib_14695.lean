import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14695 :
    let pDot : ZMod 3 → ZMod 3 → ℤ := fun a b => if a = b then (2 : ℤ) else -1;
    let eSign : ZMod 3 → ZMod 3 → ℤ := fun a b => if b - a = 1 then (1 : ℤ) else -1;
    (∀ c : Fin 7 → ZMod 3, (∀ i : Fin 7, c i ≠ c (i + 1)) →
      let s : Fin 7 → ℤ := fun i => eSign (c i) (c (i + 1));
      let D2 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => pDot (c i) (c (i + 2)));
      let D3 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => pDot (c i) (c (i + 3)));
      let E1 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => s i * s (i + 1));
      let E2 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => s i * s (i + 2));
      let E3 : ℤ := (Finset.univ : Finset (Fin 7)).sum (fun i => s i * s (i + 3));
      E1 + E2 + E3 = 1 ∧ 3 * E1 + 2 * D2 = 7 ∧ 4 * D3 + 2 * D2 + 3 * E3 = 3 ∧ 3 * E2 = 4 * D2 + 4 * D3 - 7) ∧
    (∀ c : Fin 6 → ZMod 3, (∀ i : Fin 6, c i ≠ c (i + 1)) →
      let s : Fin 6 → ℤ := fun i => eSign (c i) (c (i + 1));
      let S : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => s i);
      let D2 : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => pDot (c i) (c (i + 2)));
      let D3 : ℤ := pDot (c 0) (c 3) + pDot (c 1) (c 4) + pDot (c 2) (c 5);
      let E1 : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => s i * s (i + 1));
      let E2 : ℤ := (Finset.univ : Finset (Fin 6)).sum (fun i => s i * s (i + 2));
      3 * E1 + 2 * D2 = 6 ∧ 3 * E2 = 4 * D2 + 8 * D3 - 6 ∧ (S * S = 0 ∨ S * S = 36) ∧ S * S ≤ 4 * D3 + 12) := by
  decide +kernel
