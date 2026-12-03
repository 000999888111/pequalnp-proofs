import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7678_aux
open MvPolynomial

theorem ren_comp {R : Type} [CommRing R] {G : Type} [Group G] {n : ℕ}
    (actV : G →* Equiv.Perm (Fin n)) (a b : G) (p : MvPolynomial (Fin n) R) :
    rename (fun i => actV a i) (rename (fun i => actV b i) p)
      = rename (fun i => actV (a * b) i) p := by
  rw [rename_rename]
  apply congrArg (fun φ => rename φ p)
  funext i
  simp [Equiv.Perm.mul_apply]

end PEqualNP.Outside.L_lib_7678_aux

open PEqualNP.Outside.L_lib_7678_aux in
theorem PEqualNP.Outside.L_lib_7678 : ∀ {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G] (n m : ℕ)
  (actV : G →* Equiv.Perm (Fin n)) (actE : G →* Equiv.Perm (Fin m))
  (invG : R) (f H : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) R),
  (Fintype.card G : R) * invG = 1 →
  (∀ g : G, MvPolynomial.rename (fun i => actV g i) P = P) →
  (∀ (g : G) (e : Fin m), MvPolynomial.rename (fun i => actV g i) (f e) = f (actE g e)) →
  Finset.univ.sum (fun e : Fin m => H e * f e) = P →
  ∃ Hbar : Fin m → MvPolynomial (Fin n) R,
    (∀ (g : G) (e : Fin m), MvPolynomial.rename (fun i => actV g i) (Hbar e) = Hbar (actE g e)) ∧
    Finset.univ.sum (fun e : Fin m => Hbar e * f e) = P ∧
    (∀ e : Fin m, (Hbar e).totalDegree ≤ Finset.univ.sup (fun j : Fin m => (H j).totalDegree)) := by
  intro R _ G _ _ n m actV actE invG f H P hinv hP hf hsum
  classical
  refine ⟨fun e => MvPolynomial.C invG * Finset.univ.sum
      (fun g : G => MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e))), ?_, ?_, ?_⟩
  · intro h e
    show MvPolynomial.rename (fun i => actV h i) (MvPolynomial.C invG * Finset.univ.sum
      (fun g : G => MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e))))
      = MvPolynomial.C invG * Finset.univ.sum
      (fun g : G => MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g (actE h e))))
    rw [map_mul, MvPolynomial.rename_C, map_sum]
    simp only [ren_comp]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight h)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e1 : h * ((Equiv.mulRight h) k)⁻¹ = k⁻¹ := by
      simp [Equiv.coe_mulRight]
    have e2 : actE ((Equiv.mulRight h) k) e = actE k (actE h e) := by
      simp [Equiv.coe_mulRight, map_mul, Equiv.Perm.mul_apply]
    rw [e1, e2]
  · have key : ∀ g : G, Finset.univ.sum (fun e : Fin m =>
        MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e)) * f e) = P := by
      intro g
      have hfe : ∀ e, f e = MvPolynomial.rename (fun i => actV g⁻¹ i) (f (actE g e)) := by
        intro e
        rw [hf]
        simp [map_inv]
      have ht : ∀ e, MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e)) * f e
          = MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e) * f (actE g e)) := by
        intro e
        rw [map_mul, ← hfe e]
      simp only [ht]
      rw [← map_sum]
      rw [Equiv.sum_comp (actE g) (fun e => H e * f e)]
      rw [hsum, hP]
    have hre : Finset.univ.sum (fun e : Fin m => (MvPolynomial.C invG * Finset.univ.sum
        (fun g : G => MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e)))) * f e)
        = MvPolynomial.C invG * Finset.univ.sum (fun g : G => Finset.univ.sum (fun e : Fin m =>
          MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e)) * f e)) := by
      simp only [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    show Finset.univ.sum (fun e : Fin m => (MvPolynomial.C invG * Finset.univ.sum
        (fun g : G => MvPolynomial.rename (fun i => actV g⁻¹ i) (H (actE g e)))) * f e) = P
    rw [hre]
    simp only [key]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hc : (MvPolynomial.C invG : MvPolynomial (Fin n) R) * (Fintype.card G : MvPolynomial (Fin n) R) = 1 := by
      rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R), ← map_mul, mul_comm, hinv, map_one]
    rw [hc, one_mul]
  · intro e
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le (fun g _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_rename_le _ _) ?_
    exact Finset.le_sup (f := fun j : Fin m => (H j).totalDegree) (Finset.mem_univ _)
