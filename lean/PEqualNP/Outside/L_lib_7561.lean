import Mathlib

theorem PEqualNP.Outside.L_lib_7561 :
  let N : Fin 3 → Finset (Fin 3) := fun v => (Finset.univ : Finset (Fin 3)).erase v;
  let volt : Fin 3 → Fin 3 → ZMod 3 := fun u v =>
    if (u.val + 1) % 3 = v.val then (1 : ZMod 3)
    else if (v.val + 1) % 3 = u.val then (2 : ZMod 3) else (0 : ZMod 3);
  let f : Fin 3 → ZMod 3 := fun _ => (0 : ZMod 3);
  let g : Fin 3 → ZMod 3 := fun v =>
    if v = 0 then (0 : ZMod 3) else if v = 1 then (1 : ZMod 3) else (2 : ZMod 3);
  let voltG : Fin 3 → Fin 3 → ZMod 3 := fun u v => volt u v + g u - g v;
  let fG : Fin 3 → ZMod 3 := fun u => f u + g u;
  let x : ZMod 3 → ℤ := fun c => if c = 0 then (2 : ℤ) else (-1 : ℤ);
  let y : ZMod 3 → ℤ := fun c =>
    if c = 0 then (0 : ℤ) else if c = 1 then (1 : ℤ) else (-1 : ℤ);
  let rotRe : ZMod 3 → ℤ → ℤ → ℤ := fun w a b =>
    if w = 0 then 2 * a else if w = 1 then -a - 3 * b else -a + 3 * b;
  let rotIm : ZMod 3 → ℤ → ℤ → ℤ := fun w a b =>
    if w = 0 then 2 * b else if w = 1 then a - b else -a - b;
  let twAdjQuad : (Fin 3 → Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → ℤ := fun vol col =>
    (Finset.univ : Finset (Fin 3)).sum (fun u =>
      (N u).sum (fun v =>
        x (col u) * rotRe (vol u v) (x (col v)) (y (col v)) +
        3 * y (col u) * rotIm (vol u v) (x (col v)) (y (col v))));
  let twBHQuad : (Fin 3 → Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → ℤ := fun vol col =>
    2 * (Finset.univ : Finset (Fin 3)).sum (fun u =>
      ((-2 : ℤ) ^ 2 - 1 + ((N u).card : ℤ)) * ((x (col u)) ^ 2 + 3 * (y (col u)) ^ 2)) -
    (-2 : ℤ) * twAdjQuad vol col;
  let twOpRe : (Fin 3 → Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → Fin 3 → ℤ := fun vol col u =>
    (N u).sum (fun v => rotRe (vol u v) (x (col v)) (y (col v))) +
    ((N u).card : ℤ) * x (col u);
  let twOpIm : (Fin 3 → Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → Fin 3 → ℤ := fun vol col u =>
    (N u).sum (fun v => rotIm (vol u v) (x (col v)) (y (col v))) +
    ((N u).card : ℤ) * y (col u);
  let twEnergy : (Fin 3 → Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → ℤ := fun vol col =>
    (Finset.univ : Finset (Fin 3)).sum (fun u =>
      (twOpRe vol col u) ^ 2 + 3 * (twOpIm vol col u) ^ 2);
  (∀ u v, v ∈ N u → volt v u = -volt u v) ∧
  (∀ u v, v ∈ N u → f v - f u + volt u v ≠ 0) ∧
  (∀ u v, v ∈ N u → fG v - fG u + voltG u v ≠ 0) ∧
  twAdjQuad volt f = -24 ∧
  twAdjQuad voltG fG = -24 ∧
  twBHQuad volt f = 72 ∧
  twBHQuad voltG fG = 72 ∧
  twEnergy volt f = 0 ∧
  twEnergy voltG fG = 0
  := by
  decide
