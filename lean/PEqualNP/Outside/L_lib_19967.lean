import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_19967 : ((∀ u x : ZMod 3,
  (u = x → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ u ∧ p.1 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ x)).card = 4) ∧
  (u ≠ x → (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 => p.1 ≠ u ∧ p.1 ≠ x ∧ p.2 ≠ u ∧ p.2 ≠ x)).card = 1)) ∧
((Finset.univ.filter (fun c : Fin 4 → ZMod 3 => ∀ i : Fin 4, c i ≠ c (i + 1))).card = 18) ∧
(∀ bx0 bx1 bx2 ma0 ma1 ma2 mb0 mb1 mb2 D : ℤ,
  0 ≤ bx0 → 0 ≤ bx1 → 0 ≤ bx2 → 0 ≤ ma0 → 0 ≤ ma1 → 0 ≤ ma2 → 0 ≤ mb0 → 0 ≤ mb1 → 0 ≤ mb2 →
  bx0 + bx1 + bx2 = D → ma0 + ma1 + ma2 = D → mb0 + mb1 + mb2 = D →
  let Z0 : ℤ := bx0 * (ma1 + ma2) * (mb1 + mb2) + bx1 * ma2 * mb2 + bx2 * ma1 * mb1;
  0 ≤ Z0 ∧ Z0 ≤ D * (ma1 + ma2) * (mb1 + mb2)) ∧
(∀ bx0 bx1 bx2 D t s : ℤ, bx0 + bx1 + bx2 = D →
  bx0 * (t + t) * (s + s) + bx1 * t * s + bx2 * t * s = (D + 3 * bx0) * t * s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro bx0 bx1 bx2 ma0 ma1 ma2 mb0 mb1 mb2 D h0 h1 h2 h3 h4 h5 h6 h7 h8 hb hm hmb
    subst hb
    dsimp only
    constructor
    · nlinarith [mul_nonneg (mul_nonneg h0 (add_nonneg h4 h5)) (add_nonneg h7 h8),
        mul_nonneg (mul_nonneg h1 h5) h8, mul_nonneg (mul_nonneg h2 h4) h7]
    · nlinarith [mul_nonneg (mul_nonneg h1 h4) h7, mul_nonneg (mul_nonneg h1 h4) h8, mul_nonneg (mul_nonneg h1 h5) h7,
        mul_nonneg (mul_nonneg h2 h4) h8, mul_nonneg (mul_nonneg h2 h5) h7, mul_nonneg (mul_nonneg h2 h5) h8]
  · intro bx0 bx1 bx2 D t s h
    subst h
    ring
