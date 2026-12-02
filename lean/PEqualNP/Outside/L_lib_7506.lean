import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_7506

private lemma endpoint_sum {R : Type} [CommRing R] (n : ℕ) (a : Fin (n + 2) → R) :
    Finset.univ.sum (fun i : Fin (n + 2) => (-1 : R) ^ i.val * (a i + a (i + 1))) =
      a 0 + (-1 : R) ^ (n + 1) * a 0 := by
  have hstep (i : Fin (n + 1)) : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    have hlt : i.val + 1 < n + 2 := by omega
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ, Nat.mod_eq_of_lt hlt]
  have hlast : Fin.last (n + 1) + 1 = (0 : Fin (n + 2)) := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_last, Fin.val_one, Fin.val_zero, Nat.mod_self]
  let f : Fin (n + 2) → R := fun i => (-1 : R) ^ i.val * a i
  have hparts := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have hdiff : (Finset.univ.sum fun i : Fin (n + 1) => f i.castSucc) -
      (Finset.univ.sum fun i : Fin (n + 1) => f i.succ) = f 0 - f (Fin.last (n + 1)) :=
    sub_eq_sub_iff_add_eq_add.mpr hparts
  rw [Fin.sum_univ_castSucc]
  calc
    _ = (Finset.univ.sum fun i : Fin (n + 1) => f i.castSucc - f i.succ) +
        (-1 : R) ^ (n + 1) * (a (Fin.last (n + 1)) + a 0) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [hstep]
        simp only [f, Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
      · rw [hlast, Fin.val_last]
    _ = _ := by
      rw [Finset.sum_sub_distrib, hdiff]
      simp only [f, Fin.val_zero, pow_zero, one_mul, Fin.val_last]
      ring

private lemma translated_cubic {R : Type} [CommRing R] (h : (3 : R) = 0) (u v : R) :
    (u - v) ^ 3 - (u - v) = (u ^ 3 - u) - (v ^ 3 - v) := by
  calc
    _ = (u ^ 3 - u) - (v ^ 3 - v) + (3 : R) * (u * v ^ 2 - u ^ 2 * v) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

private lemma erase_pair_product {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a d : ι → R) (i j : ι) (h : j ≠ i) :
    ((Finset.univ.erase i).erase j).prod a * (Finset.univ.erase i).prod d *
      (a i * a j * d i) = Finset.univ.prod a * Finset.univ.prod d := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩
  calc
    _ = (a i * (a j * ((Finset.univ.erase i).erase j).prod a)) *
        (d i * (Finset.univ.erase i).prod d) := by ring
    _ = _ := by
      rw [Finset.mul_prod_erase _ _ hmem, Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

end PEqualNP.Outside.L_lib_7506

theorem PEqualNP.Outside.L_lib_7506 : ∀ {R : Type} [CommRing R], (3 : R) = 0 → ∀ (k : ℕ) (x0 : R) (x : Fin (2 * k + 3) → R),
  let a : Fin (2 * k + 3) → R := fun i => x i - x0
  let z : Fin (2 * k + 3) → R := fun i => (x i ^ 3 - x i) - (x0 ^ 3 - x0)
  let Q0 : R := (Finset.univ.erase (0 : Fin (2 * k + 3))).prod a *
    Finset.univ.prod (fun i : Fin (2 * k + 3) => a i - a (i + 1))
  Finset.univ.prod (fun i : Fin (2 * k + 3) => a i * (a i - a (i + 1))) =
    2 * a 0 * Finset.univ.sum (fun i : Fin (2 * k + 3) =>
      (-1 : R) ^ i.val *
        (((Finset.univ.erase i).erase (i + 1)).prod a *
          (Finset.univ.erase i).prod (fun j : Fin (2 * k + 3) => a j - a (j + 1))) *
        (a (i + 1) * z i - a i * z (i + 1))) - z 0 * Q0 := by
  intro R _ h k x0 x a z Q0
  let d : Fin (2 * k + 3) → R := fun i => a i - a (i + 1)
  let P : R := Finset.univ.prod (fun i => a i * d i)
  have hP : P = Finset.univ.prod a * Finset.univ.prod d := Finset.prod_mul_distrib
  have hz (i : Fin (2 * k + 3)) : z i = a i ^ 3 - a i :=
    (PEqualNP.Outside.L_lib_7506.translated_cubic h (x i) x0).symm
  let w : Fin (2 * k + 3) → R := fun i =>
    ((Finset.univ.erase i).erase (i + 1)).prod a * (Finset.univ.erase i).prod d
  have hedge (i : Fin (2 * k + 3)) :
      w i * (a (i + 1) * z i - a i * z (i + 1)) = (a i + a (i + 1)) * P := by
    have hne : i + 1 ≠ i := by
      intro he
      have hv := congrArg Fin.val he
      rw [Fin.val_add, Fin.val_one] at hv
      have hi := i.isLt
      by_cases hlt : i.val + 1 < 2 * k + 3
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have hwrap : i.val + 1 = 2 * k + 3 := by omega
        rw [hwrap, Nat.mod_self] at hv
        omega
    calc
      _ = (a i + a (i + 1)) * (w i * (a i * a (i + 1) * d i)) := by
        rw [hz, hz]
        dsimp only [d]
        ring
      _ = _ := by rw [PEqualNP.Outside.L_lib_7506.erase_pair_product a d i (i + 1) hne, ← hP]
  have hsign : (-1 : R) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
  have hsum : Finset.univ.sum (fun i : Fin (2 * k + 3) =>
      (-1 : R) ^ i.val * w i * (a (i + 1) * z i - a i * z (i + 1))) = 2 * a 0 * P := by
    calc
      _ = Finset.univ.sum (fun i : Fin (2 * k + 3) =>
          ((-1 : R) ^ i.val * (a i + a (i + 1))) * P) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, hedge, ← mul_assoc]
      _ = _ := by
        rw [← Finset.sum_mul, PEqualNP.Outside.L_lib_7506.endpoint_sum (2 * k + 1) a, hsign,
          one_mul]
        ring
  have hfactor : P = a 0 * Q0 := by
    rw [hP]
    change _ = a 0 * ((Finset.univ.erase 0).prod a * Finset.univ.prod d)
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  have hfour : (4 : R) = 1 := by
    calc
      (4 : R) = 3 + 1 := by ring
      _ = 1 := by rw [h, zero_add]
  change P = 2 * a 0 * Finset.univ.sum (fun i : Fin (2 * k + 3) =>
    (-1 : R) ^ i.val * w i * (a (i + 1) * z i - a i * z (i + 1))) - z 0 * Q0
  rw [hsum, hz]
  symm
  calc
    _ = (4 : R) * (a 0 ^ 2 * P) - (a 0 ^ 3 - a 0) * Q0 := by ring
    _ = P := by
      rw [hfour, one_mul, hfactor]
      ring
