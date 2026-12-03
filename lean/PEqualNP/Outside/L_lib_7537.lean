import Mathlib

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_lib_7537 :
    let N : Fin 6 → Finset (Fin 6) := fun v =>
      (Finset.univ : Finset (Fin 6)).filter (fun w => w.val % 3 ≠ v.val % 3);
    let x : Fin 6 → ℤ := fun v => if v.val % 3 = 0 then (2 : ℤ) else (-1 : ℤ);
    let y : Fin 6 → ℤ := fun v =>
      if v.val % 3 = 0 then (0 : ℤ) else if v.val % 3 = 1 then (1 : ℤ) else (-1 : ℤ);
    let adjOp : (Fin 6 → ℤ) → Fin 6 → ℤ := fun f v =>
      2 * (N v).sum f + ((N v).card : ℤ) * f v;
    let nbOp : (Fin 6 → ℤ) → Fin 6 → Fin 6 → ℤ := fun f u v =>
      2 * ((N v).erase u).sum f + (((N v).card : ℤ) - 1) * f v;
    (∀ v : Fin 6, v ∉ N v) ∧
      (∀ v w : Fin 6, w ∈ N v ↔ v ∈ N w) ∧
      (∀ v w : Fin 6, w ∈ N v → v.val % 3 ≠ w.val % 3) ∧
      (Finset.univ : Finset (Fin 6)).sum (fun v => (adjOp x v) ^ 2 + 3 * (adjOp y v) ^ 2) = 0 ∧
      (Finset.univ : Finset (Fin 6)).sum (fun v =>
        (N v).sum (fun u => (nbOp x u v) ^ 2 + 3 * (nbOp y u v) ^ 2)) = 288 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp
  · intro v w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_comm
  · intro v w h
    exact (Finset.mem_filter.mp h).2.symm
  · decide
  · decide
