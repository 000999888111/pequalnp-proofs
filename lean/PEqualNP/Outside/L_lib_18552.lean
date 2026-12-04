import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18552 : (let u1 : ZMod 3 → ℤ := fun x => if x = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v ≠ c u) →
  let deg : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℤ);
  let dP : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1)).card : ℤ);
  let dM : Fin n → ℤ := fun u => ((Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2)).card : ℤ);
  let S1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => u1 (c v));
  let S2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => u2 (c v));
  let Q1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => u1 (c v) * u1 (c v) - 3 * u2 (c v) * u2 (c v));
  let Q2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => 2 * u1 (c v) * u2 (c v));
  let C1 : Fin n → ℤ := fun u => (S1 u * S1 u - 3 * S2 u * S2 u) - Q1 u;
  let C2 : Fin n → ℤ := fun u => 2 * S1 u * S2 u - Q2 u;
  let align : Fin n → ℤ := fun u => C1 u * u1 (c u) - 3 * C2 u * u2 (c u);
  let ortho : Fin n → ℤ := fun u => C1 u * u2 (c u) + C2 u * u1 (c u);
  ∀ u : Fin n,
    align u = 2 * (deg u * (deg u + 2) - 3 * (dP u - dM u) * (dP u - dM u)) ∧
    ortho u = -4 * (dP u - dM u) * (deg u - 1) ∧
    (dP u = dM u → align u = 2 * deg u * (deg u + 2) ∧ ortho u = 0) ∧
    ((dP u = 0 ∨ dM u = 0) → align u = -4 * deg u * (deg u - 1) ∧ (2 ≤ deg u → align u < 0)) ∧
    (0 < align u ↔ 3 * (dP u - dM u) * (dP u - dM u) < deg u * (deg u + 2))) := by
  intro u1 u2 n adj c hprop deg dP dM S1 S2 Q1 Q2 C1 C2 align ortho u
  have e1 : (1 : ZMod 3) ≠ 0 := by decide
  have e2 : (2 : ZMod 3) ≠ 0 := by decide
  have e21 : (2 : ZMod 3) ≠ 1 := by decide
  have a01 : (0 : ZMod 3) + 1 = 1 := by decide
  have a02 : (0 : ZMod 3) + 2 = 2 := by decide
  have a11 : (1 : ZMod 3) + 1 = 2 := by decide
  have a12 : (1 : ZMod 3) + 2 = 0 := by decide
  have a21 : (2 : ZMod 3) + 1 = 0 := by decide
  have a22 : (2 : ZMod 3) + 2 = 1 := by decide
  have hsplit3 : ∀ a b : ZMod 3, a ≠ b → a = b + 1 ∨ a = b + 2 := by decide
  have h21 : ∀ x : ZMod 3, x + 2 ≠ x + 1 := by decide
  have G : ∀ F : ZMod 3 → ℤ, (Finset.univ.filter (fun v : Fin n => adj u v = true)).sum (fun v => F (c v)) = dP u * F (c u + 1) + dM u * F (c u + 2) := by
    intro F
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => c v = c u + 1)]
    have hA : (Finset.univ.filter (fun v : Fin n => adj u v = true)).filter (fun v => c v = c u + 1) = Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1) := Finset.filter_filter _ _ _
    have hB : (Finset.univ.filter (fun v : Fin n => adj u v = true)).filter (fun v => ¬ c v = c u + 1) = Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro v _
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rcases hsplit3 (c v) (c u) (hprop u v h1) with h | h
        · exact absurd h h2
        · exact h
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [h2]
        exact h21 (c u)
    have hsA : ∑ v ∈ Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1), F (c v) = ∑ v ∈ Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 1), F (c u + 1) :=
      Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2.2])
    have hsB : ∑ v ∈ Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2), F (c v) = ∑ v ∈ Finset.univ.filter (fun v : Fin n => adj u v = true ∧ c v = c u + 2), F (c u + 2) :=
      Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2.2])
    rw [hA, hB, hsA, hsB, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hdeg : deg u = dP u + dM u := by
    have h := G (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hS1 : S1 u = dP u * u1 (c u + 1) + dM u * u1 (c u + 2) := G u1
  have hS2 : S2 u = dP u * u2 (c u + 1) + dM u * u2 (c u + 2) := G u2
  have hQ1 : Q1 u = dP u * (u1 (c u + 1) * u1 (c u + 1) - 3 * u2 (c u + 1) * u2 (c u + 1)) + dM u * (u1 (c u + 2) * u1 (c u + 2) - 3 * u2 (c u + 2) * u2 (c u + 2)) :=
    G (fun a => u1 a * u1 a - 3 * u2 a * u2 a)
  have hQ2 : Q2 u = dP u * (2 * u1 (c u + 1) * u2 (c u + 1)) + dM u * (2 * u1 (c u + 2) * u2 (c u + 2)) :=
    G (fun a => 2 * u1 a * u2 a)
  have hA : align u = 2 * (deg u * (deg u + 2) - 3 * (dP u - dM u) * (dP u - dM u)) ∧ ortho u = -4 * (dP u - dM u) * (deg u - 1) := by
    simp only [align, ortho, C1, C2]
    rw [hS1, hS2, hQ1, hQ2, hdeg]
    rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (c u) with h | h | h <;> rw [h] <;>
      simp only [a01, a02, a11, a12, a21, a22, u1, u2, e1, e2, e21, ↓reduceIte] <;> constructor <;> ring
  obtain ⟨ha, ho⟩ := hA
  refine ⟨ha, ho, ?_, ?_, ?_⟩
  · intro h
    rw [ha, ho, h]
    constructor <;> ring
  · intro h
    have hal : align u = -4 * deg u * (deg u - 1) := by
      rw [ha, hdeg]
      rcases h with h | h <;> rw [h] <;> ring
    refine ⟨hal, fun h2 => ?_⟩
    rw [hal]
    nlinarith [mul_pos (by linarith : (0 : ℤ) < deg u) (by linarith : (0 : ℤ) < deg u - 1)]
  · rw [ha]
    constructor <;> intro h <;> linarith
