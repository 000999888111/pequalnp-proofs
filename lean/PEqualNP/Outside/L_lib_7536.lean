import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7536 :
let N : Fin 24 → Finset (Fin 24) := fun v =>
  (Finset.univ : Finset (Fin 24)).filter (fun w => w.val % 3 ≠ v.val % 3);
let x : Fin 24 → ℤ := fun v => if v.val % 3 = 0 then (2 : ℤ) else (-1 : ℤ);
let bh : (Fin 24 → ℤ) → Fin 24 → ℤ := fun f v =>
  ((-4 : ℤ) ^ 2 - 1 + ((N v).card : ℤ)) * f v - (-4 : ℤ) * (N v).sum f;
(∀ v : Fin 24, v ∉ N v) ∧
  (∀ v w : Fin 24, w ∈ N v ↔ v ∈ N w) ∧
  (∀ v : Fin 24, (N v).card = 16) ∧
  (∀ v : Fin 24, bh x v = -x v) ∧
  (Finset.univ : Finset (Fin 24)).sum (fun v => (x v) ^ 2) = 48 ∧
  (Finset.univ : Finset (Fin 24)).sum (fun v => x v * bh x v) = -48 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
