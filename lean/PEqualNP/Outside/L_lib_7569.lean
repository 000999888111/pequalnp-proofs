import PEqualNP.Defs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7569 :
  let sgn : Fin 4 → ℕ → ℚ := fun u c =>
    if u = 0 then (1 : ℚ)
    else if u = 1 then (if c % 3 = 0 then (1 : ℚ) else (-1 : ℚ))
    else if u = 2 then (if c % 3 = 1 then (1 : ℚ) else (-1 : ℚ))
    else (if c % 3 = 2 then (1 : ℚ) else (-1 : ℚ));
  let U : Fin 4 → Fin 9 → ℚ := fun u k => sgn u k.val / 3;
  let ip : Fin 4 → Fin 4 → ℚ := fun u v =>
    (Finset.univ : Finset (Fin 9)).sum (fun k => U u k * U v k);
  let exc : Fin 4 → Fin 4 → ℚ := fun u v => ip u v + (1 : ℚ) / 2;
  (∀ u : Fin 4, ip u u = 1) ∧
  (∀ u v : Fin 4, u ≠ v → ip u v = -(1 : ℚ) / 3) ∧
  (Finset.univ : Finset (Fin 4)).sum (fun u =>
    ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => exc u v)) = 2 ∧
  (Finset.univ : Finset (Fin 4)).sum (fun u =>
    ((Finset.univ : Finset (Fin 4)).erase u).sum (fun v => (max (0 : ℚ) (exc u v)) ^ 2)) =
      (1 : ℚ) / 3 := by
  decide +kernel
