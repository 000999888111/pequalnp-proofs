import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16325 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
(∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  let B : (Fin n → Fin n → ℤ) → Fin n → Fin n → ℤ := fun f u v =>
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ w ≠ u)).sum (fun w => f v w);
  let g1 : Fin n → Fin n → ℤ := fun _ y => u1 (c y);
  let g2 : Fin n → Fin n → ℤ := fun _ y => u2 (c y);
  let h1 : Fin n → Fin n → ℤ := fun x _ => u1 (c x);
  let h2 : Fin n → Fin n → ℤ := fun x _ => u2 (c x);
  ∀ u v : Fin n, adj u v = true →
    B g1 u v = -(k : ℤ) * u1 (c v) - u1 (c u) ∧
    B g2 u v = -(k : ℤ) * u2 (c v) - u2 (c u) ∧
    B h1 u v = ((2 * k : ℤ) - 1) * u1 (c v) ∧
    B h2 u v = ((2 * k : ℤ) - 1) * u2 (c v) ∧
    B (B g1) u v + (k : ℤ) * B g1 u v + ((2 * k : ℤ) - 1) * g1 u v = 0 ∧
    B (B g2) u v + (k : ℤ) * B g2 u v + ((2 * k : ℤ) - 1) * g2 u v = 0) ∧
(∀ k : ℕ,
  ((k : ℤ) * (k : ℤ) - 4 * (2 * (k : ℤ) - 1) < 0 ↔ (1 ≤ k ∧ k ≤ 7)) ∧
  (8 ≤ k → 0 < (k : ℤ) * (k : ℤ) - 4 * (2 * (k : ℤ) - 1)))) := by
  intro u1 u2

  have key : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
      (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
      (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
        (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
      ∀ (φ : ZMod 3 → ℤ) (x : Fin n),
        (Finset.univ.filter (fun w : Fin n => adj x w = true)).sum (fun w => φ (c w)) =
          (k : ℤ) * (Finset.univ.filter (fun a : ZMod 3 => a ≠ c x)).sum φ := by
    intro n k adj c hcol hcnt φ x
    rw [← Finset.sum_fiberwise (s := Finset.univ.filter (fun w : Fin n => adj x w = true)) (g := c)
      (f := fun w => φ (c w))]
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hc : ∀ w ∈ (Finset.univ.filter (fun w : Fin n => adj x w = true)).filter (fun w => c w = a),
        φ (c w) = φ a := by
      intro w hw; simp only [Finset.mem_filter] at hw; rw [hw.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.filter_filter]
    split_ifs with ha
    · rw [hcnt x a ha]; simp [mul_comm]
    · have he : Finset.univ.filter (fun w : Fin n => adj x w = true ∧ c w = a) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro h e; exact hcol x w h (by rw [e]; exact (not_not.mp ha).symm)
      simp [he]
  have hz1 : ∀ a : ZMod 3, (Finset.univ.filter (fun b : ZMod 3 => b ≠ a)).sum u1 = - u1 a := by decide
  have hz2 : ∀ a : ZMod 3, (Finset.univ.filter (fun b : ZMod 3 => b ≠ a)).sum u2 = - u2 a := by decide
  refine ⟨?_, ?_⟩
  · intro n k adj c hsym hcol hcnt B g1 g2 h1 h2 u v huv
    have hkey := key n k adj c hcol hcnt

    have hsplit : ∀ (x y : Fin n), adj x y = true → ∀ f : Fin n → ℤ,
        (Finset.univ.filter (fun w : Fin n => adj y w = true ∧ w ≠ x)).sum f =
          (Finset.univ.filter (fun w : Fin n => adj y w = true)).sum f - f x := by
      intro x y hxy f
      have hx : x ∈ Finset.univ.filter (fun w : Fin n => adj y w = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hsym]; exact hxy
      rw [← Finset.sum_erase_add _ _ hx]
      have he : (Finset.univ.filter (fun w : Fin n => adj y w = true)).erase x =
          Finset.univ.filter (fun w : Fin n => adj y w = true ∧ w ≠ x) := by
        ext w; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [he]; ring
    have hdeg : ∀ (x y : Fin n), adj x y = true →
        ((Finset.univ.filter (fun w : Fin n => adj y w = true ∧ w ≠ x)).card : ℤ) = 2 * k - 1 := by
      intro x y hxy
      have h := hsplit x y hxy (fun _ => (1 : ℤ))
      have h3 := hkey (fun _ => (1 : ℤ)) y
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h h3
      have hcard : (Finset.univ.filter (fun a : ZMod 3 => a ≠ c y)).card = 2 := by
        generalize c y = a; revert a; decide
      rw [h, h3, hcard]; push_cast; ring
    have gen : ∀ φ : ZMod 3 → ℤ, (∀ a : ZMod 3, (Finset.univ.filter (fun b : ZMod 3 => b ≠ a)).sum φ = - φ a) →
        ∀ x y : Fin n, adj x y = true →
          B (fun _ y => φ (c y)) x y = -(k : ℤ) * φ (c y) - φ (c x) ∧
          B (fun x _ => φ (c x)) x y = ((2 * k : ℤ) - 1) * φ (c y) := by
      intro φ hφ x y hxy
      constructor
      · show (Finset.univ.filter (fun w : Fin n => adj y w = true ∧ w ≠ x)).sum (fun w => φ (c w)) = _
        rw [hsplit x y hxy, hkey φ y, hφ]; ring
      · show (Finset.univ.filter (fun w : Fin n => adj y w = true ∧ w ≠ x)).sum (fun _ => φ (c y)) = _
        rw [Finset.sum_const, nsmul_eq_mul, hdeg x y hxy]
    have two : ∀ φ : ZMod 3 → ℤ, (∀ a : ZMod 3, (Finset.univ.filter (fun b : ZMod 3 => b ≠ a)).sum φ = - φ a) →
        B (B (fun _ y => φ (c y))) u v + (k : ℤ) * B (fun _ y => φ (c y)) u v +
          ((2 * k : ℤ) - 1) * φ (c v) = 0 := by
      intro φ hφ
      have e1 : B (B (fun _ y => φ (c y))) u v =
          (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ w ≠ u)).sum
            (fun w => -(k : ℤ) * φ (c w) - φ (c v)) := by
        show (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ w ≠ u)).sum
          (fun w => B (fun _ y => φ (c y)) v w) = _
        refine Finset.sum_congr rfl (fun w hw => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact (gen φ hφ v w hw.1).1
      have e2 := (gen φ hφ u v huv).1
      have e3 := (gen φ hφ u v huv).2
      have e4 : B (fun _ y => φ (c y)) u v =
          (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ w ≠ u)).sum (fun w => φ (c w)) := rfl
      have e5 : B (fun x _ => φ (c x)) u v =
          (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ w ≠ u)).sum (fun _ => φ (c v)) := rfl
      rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← e4, ← e5, e3]; ring
    exact ⟨(gen u1 hz1 u v huv).1, (gen u2 hz2 u v huv).1, (gen u1 hz1 u v huv).2, (gen u2 hz2 u v huv).2,
      two u1 hz1, two u2 hz2⟩
  · intro k
    refine ⟨⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩, fun h => ?_⟩
    · have hk : (k : ℤ) ≤ 7 := by
        by_contra hc; push Not at hc; nlinarith
      have hk1 : (1 : ℤ) ≤ k := by
        by_contra hc; push Not at hc
        have : (k : ℤ) = 0 := by omega
        rw [this] at h; norm_num at h
      exact ⟨by exact_mod_cast hk1, by exact_mod_cast hk⟩
    · interval_cases k <;> norm_num
    · have : (8 : ℤ) ≤ k := by exact_mod_cast h
      nlinarith
