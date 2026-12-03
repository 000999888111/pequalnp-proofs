import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7550 :
    let N : Fin 3 → Finset (Fin 3) := fun v => (Finset.univ : Finset (Fin 3)).erase v;
    let α : Fin 3 → Fin 3 → ℚ := fun u v =>
      if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then (-1 : ℚ) else (2 : ℚ);
    let x : Fin 3 → ℚ := fun v => if v = 0 then (2 : ℚ) else (-1 : ℚ);
    let y : Fin 3 → ℚ := fun v =>
      if v = 0 then (0 : ℚ) else if v = 1 then (1 : ℚ) else (-1 : ℚ);
    let wbh : (Fin 3 → ℚ) → Fin 3 → ℚ := fun f u =>
      (1 + (N u).sum (fun v => (α u v) ^ 2 / ((3 : ℚ) ^ 2 - (α u v) ^ 2))) * f u +
      (N u).sum (fun v => ((3 : ℚ) * α u v / ((3 : ℚ) ^ 2 - (α u v) ^ 2)) * f v);
    let wQuad : ℚ := (Finset.univ : Finset (Fin 3)).sum
      (fun u => x u * wbh x u + 3 * (y u * wbh y u));
    let uQuad : ℚ := 4 * (3 : ℚ) + 2 * (6 : ℚ) * ((2 - (3 : ℚ)) / ((3 : ℚ) ^ 2 - 1));
    (∀ u v, α u v = α v u) ∧
    (∀ u v, v ∈ N u → -(3 : ℚ) < α u v ∧ α u v < (3 : ℚ)) ∧
    (Finset.univ : Finset (Fin 3)).sum (fun u => (N u).sum (fun v => α u v)) = 6 ∧
    uQuad = (21 : ℚ) / 2 ∧
    wQuad = (177 : ℚ) / 10 ∧
    wQuad - uQuad = (36 : ℚ) / 5 ∧
    uQuad < wQuad := by
  decide +kernel
