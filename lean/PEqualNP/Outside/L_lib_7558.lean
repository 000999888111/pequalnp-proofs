import Mathlib

namespace PEqualNP.Outside.L_lib_7558

private def twist {R : Type} [CommRing R] (a x : R) : R :=
  a + (1 - a ^ 2) * x

private def edgeCoeff {R : Type} [CommRing R] (a b x y : R) : R :=
  a * b * x * y - a * b + a * x + b * y

private lemma edge_factor {R : Type} [CommRing R] (a b x y : R)
    (ha : a ^ 3 - a = 0) (hb : b ^ 3 - b = 0) :
    (a - b) * (x - b) * (a - y) = edgeCoeff a b x y * (twist a x - twist b y) := by
  unfold twist edgeCoeff
  linear_combination x * (b * x * y - b + x) * ha - y * (a * x * y - a + y) * hb

private lemma twist_sq {R : Type} [CommRing R] (a x : R)
    (ha : a ^ 3 - a = 0) (hx : x ^ 3 - x = 0) : x * (twist a x ^ 2 - 1) = 0 := by
  unfold twist
  linear_combination x * (a - 2 * x) * ha + (1 - a ^ 2) ^ 2 * hx

private lemma odd_difference {R : Type} [CommRing R] (k : ℕ)
    (t : Fin (2 * k + 3) → R) (U : R) (ht : ∀ i, U * (t i ^ 2 - 1) = 0) :
    U * (∏ i, (t i - t (i + 1))) = 0 := by
  let d (i : Fin (2 * k + 2)) : R := t i.castSucc - t i.succ
  let C : R := U * ∏ i, d i
  -- The common multiplier omits the wraparound edge.
  have hpair (i : Fin (2 * k + 2)) : C * (t i.castSucc + t i.succ) = 0 := by
    let E := (Finset.univ.erase i).prod d
    have hsplit : E * d i = ∏ j, d j := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    calc
      C * (t i.castSucc + t i.succ) =
          E * (U * (t i.castSucc ^ 2 - 1) - U * (t i.succ ^ 2 - 1)) := by
        dsimp only [C]
        rw [← hsplit]
        dsimp only [d]
        ring
      _ = 0 := by rw [ht, ht, sub_self, mul_zero]
  let F (m : ℕ) : R := C * t ⟨m % (2 * k + 3), Nat.mod_lt _ (by omega)⟩
  have hF (m : ℕ) (hm : m < 2 * k + 3) : F m = C * t ⟨m, hm⟩ := by
    apply congrArg (fun j : Fin (2 * k + 3) => C * t j)
    exact Fin.ext (Nat.mod_eq_of_lt hm)
  have hstep (m : ℕ) (hm : m < 2 * k + 2) : F (m + 1) = -F m := by
    rw [hF (m + 1) (by omega), hF m (by omega)]
    have h := hpair ⟨m, hm⟩
    change C * (t ⟨m, by omega⟩ + t ⟨m + 1, by omega⟩) = 0 at h
    linear_combination h
  have heven (j : ℕ) (hj : j ≤ k + 1) : F (2 * j) = F 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
          hstep (2 * j + 1) (by omega), hstep (2 * j) (by omega), neg_neg]
        exact ih (by omega)
  have hends : C * t (Fin.last (2 * k + 2)) = C * t 0 := by
    have h : F (2 * k + 2) = F 0 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega]
      exact heven (k + 1) le_rfl
    rw [hF (2 * k + 2) (by omega), hF 0 (by omega)] at h
    exact h
  have hcast (i : Fin (2 * k + 2)) : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    exact Nat.mod_eq_of_lt i.succ.isLt
  have hlast : Fin.last (2 * k + 2) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    exact Nat.mod_self _
  have hsplit : (∏ i, (t i - t (i + 1))) =
      (∏ i, d i) * (t (Fin.last (2 * k + 2)) - t 0) := by
    rw [Fin.prod_univ_castSucc]
    simp only [hcast, hlast, d]
  rw [hsplit, ← mul_assoc]
  change C * (t (Fin.last (2 * k + 2)) - t 0) = 0
  rw [mul_sub, hends, sub_self]

private lemma zero_product {R : Type} [CommRing R] (k : ℕ) (u w : Fin (2 * k + 3) → R)
    (hu : ∀ i, u i ^ 3 - u i = 0) (hw : ∀ i, w i ^ 3 - w i = 0) :
    (∏ i, u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) = 0 := by
  let t (i : Fin (2 * k + 3)) := twist (w i) (u i)
  let q (i : Fin (2 * k + 3)) := edgeCoeff (w i) (w (i + 1)) (u i) (u (i + 1))
  let U := ∏ i, u i
  have hsq (i : Fin (2 * k + 3)) : U * (t i ^ 2 - 1) = 0 := by
    have h : u i * (t i ^ 2 - 1) = 0 := twist_sq (w i) (u i) (hw i) (hu i)
    dsimp only [U]
    rw [← Finset.prod_erase_mul Finset.univ u (Finset.mem_univ i), mul_assoc, h, mul_zero]
  have hfactor (i : Fin (2 * k + 3)) :
      u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1)) =
        (u i * (t i - t (i + 1))) * q i := by
    calc
      _ = u i * ((w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) := by ring
      _ = _ := by
        rw [edge_factor _ _ _ _ (hw i) (hw (i + 1))]
        change u i * (q i * (t i - t (i + 1))) = _
        ring
  have hzero := odd_difference k t U hsq
  calc
    _ = (U * ∏ i, (t i - t (i + 1))) * ∏ i, q i := by
      simp_rw [hfactor, Finset.prod_mul_distrib, U]
    _ = 0 := by rw [hzero, zero_mul]

end PEqualNP.Outside.L_lib_7558

theorem PEqualNP.Outside.L_lib_7558 :
    ∀ {R : Type} [CommRing R] (k : ℕ) (u w : Fin (2 * k + 3) → R),
      ∃ (A B : Fin (2 * k + 3) → R),
        Finset.univ.prod (fun i : Fin (2 * k + 3) =>
          u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) =
        Finset.univ.sum (fun i : Fin (2 * k + 3) =>
          A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i)) := by
  intro R _ k u w
  let v : Fin (2 * k + 3) ⊕ Fin (2 * k + 3) → R :=
    Sum.elim (fun i => w i ^ 3 - w i) (fun i => u i ^ 3 - u i)
  let I := Ideal.span (Set.range v)
  let a (i : Fin (2 * k + 3)) := Ideal.Quotient.mk I (u i)
  let b (i : Fin (2 * k + 3)) := Ideal.Quotient.mk I (w i)
  have ha (i) : a i ^ 3 - a i = 0 := by
    have hm : u i ^ 3 - u i ∈ I := Ideal.mem_span_range_self (f := v) (x := Sum.inr i)
    simpa only [a, map_sub, map_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hb (i) : b i ^ 3 - b i = 0 := by
    have hm : w i ^ 3 - w i ∈ I := Ideal.mem_span_range_self (f := v) (x := Sum.inl i)
    simpa only [b, map_sub, map_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hm : (∏ i, u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_prod, map_mul, map_sub, a, b] using
      PEqualNP.Outside.L_lib_7558.zero_product k a b ha hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  refine ⟨fun i => c (Sum.inl i), fun i => c (Sum.inr i), ?_⟩
  rw [← hc, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl
