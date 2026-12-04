import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16329_aux

theorem variance (E : Nat) (w : Fin E → ℤ) :
    (∑ i, ∑ j, (w i - w j) * (w i - w j)) =
      2 * ((E : ℤ) * (∑ i, w i * w i) - (∑ i, w i)*(∑ i, w i)) := by
  have pair (i j : Fin E) : (w i - w j)*(w i - w j) =
      w i*w i - (2*w i)*w j + w j*w j := by ring
  simp_rw [pair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [← Finset.sum_mul, ← Finset.mul_sum, nsmul_eq_mul]
  ring_nf
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem quadrature (a b RA RM : ℤ) :
  let p := a * (RM * RM)
  let q := b * (RA * RA)
  let S := a*a*(RM*RM) + b*b*(RA*RA)
  (p*a+q*b)*(p*a+q*b)-(p*p*(RA*RA)+q*q*(RM*RM))=S*(S-(RA*RA)*(RM*RM)) := by
  dsimp
  ring

end PEqualNP.Outside.L_lib_16329_aux

theorem PEqualNP.Outside.L_lib_16329 : (∀ (E : ℕ) (w : Fin E → ℤ),
  ((Finset.univ : Finset (Fin E)).sum w) * ((Finset.univ : Finset (Fin E)).sum w) ≤
    (E : ℤ) * (Finset.univ : Finset (Fin E)).sum (fun i => w i * w i) ∧
  2 * ((E : ℤ) * (Finset.univ : Finset (Fin E)).sum (fun i => w i * w i) -
    ((Finset.univ : Finset (Fin E)).sum w) * ((Finset.univ : Finset (Fin E)).sum w)) =
    (Finset.univ : Finset (Fin E)).sum (fun i =>
      (Finset.univ : Finset (Fin E)).sum (fun j => (w i - w j) * (w i - w j)))) ∧
(∀ (a b RA RM : ℤ),
  let p : ℤ := a * (RM * RM);
  let q : ℤ := b * (RA * RA);
  let S : ℤ := a * a * (RM * RM) + b * b * (RA * RA);
  (p * a + q * b) * (p * a + q * b) - (p * p * (RA * RA) + q * q * (RM * RM)) =
    S * (S - (RA * RA) * (RM * RM))) ∧
(∀ (a b RA RM : ℤ), 0 < RA → 0 < RM →
  (RA * RA) * (RM * RM) < a * a * (RM * RM) + b * b * (RA * RA) →
  let p : ℤ := a * (RM * RM);
  let q : ℤ := b * (RA * RA);
  p * p * (RA * RA) + q * q * (RM * RM) < (p * a + q * b) * (p * a + q * b)) ∧
((9 : ℤ) < 10 ∧ (6 : ℤ) < 10 ∧ (10 * 10) * (10 * 10) < 9 * 9 * (10 * 10) + 6 * 6 * (10 * 10)) := by
  refine ⟨?_, PEqualNP.Outside.L_lib_16329_aux.quadrature, ?_, by decide⟩
  · intro E w
    have eq := PEqualNP.Outside.L_lib_16329_aux.variance E w
    have nn : 0 ≤ ∑ i, ∑ j, (w i-w j)*(w i-w j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    exact ⟨by linarith, eq.symm⟩
  · intro a b RA RM hRA hRM h
    have hh := PEqualNP.Outside.L_lib_16329_aux.quadrature a b RA RM
    dsimp at hh ⊢
    have ss : 0 < a*a*(RM*RM)+b*b*(RA*RA) :=
      (show 0 < (RA*RA)*(RM*RM) by positivity).trans h
    have positive := mul_pos ss (sub_pos.mpr h)
    linarith
