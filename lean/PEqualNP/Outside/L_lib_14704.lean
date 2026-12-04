import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_14704 :
    ∀ c : Fin 7 → ZMod 3, (∀ i : Fin 7, c i ≠ c (i + 1)) →
    let cnt : ZMod 3 → ℕ := fun k => (Finset.univ.filter (fun i : Fin 7 => c i = k)).card;
    let e1 : ZMod 3 := (Finset.univ : Finset (Fin 7)).sum c;
    let p2 : ZMod 3 := (Finset.univ : Finset (Fin 7)).sum (fun i => c i * c i);
    let e2 : ZMod 3 := (Finset.univ : Finset (Fin 7)).sum (fun i =>
    (Finset.univ.filter (fun j : Fin 7 => i < j)).sum (fun j => c i * c j));
    let e3 : ZMod 3 := (Finset.univ : Finset (Fin 7)).sum (fun i =>
    (Finset.univ.filter (fun j : Fin 7 => i < j)).sum (fun j =>
    (Finset.univ.filter (fun k : Fin 7 => j < k)).sum (fun k => c i * c j * c k)));
    (∀ k : ZMod 3, 1 ≤ cnt k ∧ cnt k ≤ 3) ∧
    (∃ k : ZMod 3, cnt k = 3) ∧
    e3 + e1 * p2 = 0 ∧
    e3 + e1 * e2 + e1 = 0 := by
  decide +kernel
