import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7562 :
  let N : Fin 4 → Finset (Fin 4) := fun v => (Finset.univ : Finset (Fin 4)).erase v;
  let sameEdges : (Fin 4 → Fin 3) → ℕ := fun forb =>
    (Finset.univ : Finset (Fin 4)).sum (fun u =>
      ((N u).filter (fun v => forb v = forb u)).card);
  let totalImp : (Fin 4 → Fin 3) → ℕ := fun forb =>
    (Finset.univ : Finset (Fin 4)).sum (fun u =>
      (N u).sum (fun v => if forb u = forb v then (2 : ℕ) else (1 : ℕ)));
  let forbA : Fin 4 → Fin 3 := fun v =>
    if v.val < 2 then (0 : Fin 3) else if v.val = 2 then (1 : Fin 3) else (2 : Fin 3);
  let forbB : Fin 4 → Fin 3 := fun _ => (0 : Fin 3);
  (Finset.univ : Finset (Fin 4)).sum (fun u => (N u).card) = 12 ∧
  sameEdges forbA = 2 ∧
  totalImp forbA = 14 ∧
  sameEdges forbB = 12 ∧
  totalImp forbB = 24 ∧
  (Finset.univ : Finset (Fin 4 → Fin 3)).sum totalImp = 1296 ∧
  3 * (Finset.univ : Finset (Fin 4 → Fin 3)).sum totalImp = 4 * 3 ^ 4 * 12 := by
  decide +kernel
