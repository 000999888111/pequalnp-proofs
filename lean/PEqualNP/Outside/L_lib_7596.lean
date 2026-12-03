import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7596_aux

open MvPolynomial

theorem totalDegree_bind_le {R : Type} [CommRing R] {n D : ℕ}
    (g : Fin n → MvPolynomial (Fin n) R) (p : MvPolynomial (Fin n) R)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    (bind₁ g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i * D :=
      Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hg i))
    _ = (∑ i ∈ d.support, d i) * D := (Finset.sum_mul ..).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right D (le_totalDegree hd)
    _ = D * p.totalDegree := Nat.mul_comm _ _

end PEqualNP.Outside.L_lib_7596_aux

theorem PEqualNP.Outside.L_lib_7596 :
∀ {R : Type} [CommRing R] (n D : ℕ)
  (gs : List (Fin n → MvPolynomial (Fin n) R))
  (p : MvPolynomial (Fin n) R),
  (∀ g ∈ gs, ∀ i : Fin n, (g i).totalDegree ≤ D) →
  (gs.foldl (fun q g => MvPolynomial.bind₁ g q) p).totalDegree ≤ D ^ gs.length * p.totalDegree := by
  intro R _ n D gs p
  induction gs generalizing p with
  | nil => simp
  | cons g gs ih =>
    intro h
    have hg := L_lib_7596_aux.totalDegree_bind_le g p (h g List.mem_cons_self)
    calc
      _ ≤ D ^ gs.length * (MvPolynomial.bind₁ g p).totalDegree :=
        ih _ (fun f hf => h f (List.mem_cons_of_mem _ hf))
      _ ≤ D ^ gs.length * (D * p.totalDegree) := Nat.mul_le_mul_left _ hg
      _ = D ^ (g :: gs).length * p.totalDegree := by rw [List.length_cons, pow_succ, mul_assoc]
