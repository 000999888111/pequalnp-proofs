import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_lib_7339

open scoped BigOperators

private noncomputable def root : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma root_primitive : IsPrimitiveRoot root 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

private noncomputable def character (x : ZMod 3) : ℂ := root ^ x.val

private lemma character_zero : character 0 = 1 := by
  rw [character, ZMod.val_zero, pow_zero]

private lemma character_add (x y : ZMod 3) :
    character (x + y) = character x * character y := by
  change root ^ (x + y).val = root ^ x.val * root ^ y.val
  rw [ZMod.val_add, ← pow_eq_pow_mod _ root_primitive.pow_eq_one, pow_add]

private lemma character_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 3) :
    character (∑ i ∈ s, a i) = ∏ i ∈ s, character (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, character_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, ih]

private lemma orthogonality (b : ZMod 3) :
    (∑ a : ZMod 3, character (a * b)) = if b = 0 then 3 else 0 := by
  by_cases h : b = 0
  · simp [h, character_zero, ZMod.card]
  · rw [if_neg h]
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    calc
      (∑ a : ZMod 3, character (a * b)) = ∑ a : ZMod 3, character a :=
        Fintype.sum_equiv (Equiv.mulRight₀ b h) _ _ (fun _ => rfl)
      _ = ∑ i : Fin 3, root ^ i.val := rfl
      _ = 0 := (Fin.sum_univ_eq_sum_range (fun i => root ^ i) 3).trans
        (root_primitive.geom_sum_eq_zero (by decide))

private noncomputable def coefficient (a : ZMod 3) : ℂ :=
  if a = 0 then 2 else -1

private lemma edge_sum (x : ZMod 3) :
    (∑ a : ZMod 3, coefficient a * character (a * x)) =
      if x ≠ 0 then 3 else 0 := by
  have hterm (a : ZMod 3) : coefficient a * character (a * x) =
      (if a = 0 then (3 : ℂ) else 0) - character (a * x) := by
    by_cases h : a = 0
    · norm_num [h, coefficient, character_zero]
    · simp [h, coefficient]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', orthogonality]
  by_cases h : x = 0 <;> simp [h]

private def balance {n m : ℕ} (src dst : Fin m → Fin n)
    (f : Fin m → ZMod 3) (v : Fin n) : ZMod 3 :=
  ∑ e : Fin m, ((if src e = v then f e else 0) - (if dst e = v then f e else 0))

private lemma incidence {n m : ℕ} (src dst : Fin m → Fin n)
    (f : Fin m → ZMod 3) (c : Fin n → ZMod 3) :
    (∑ e : Fin m, f e * (c (src e) - c (dst e))) =
      ∑ v : Fin n, c v * balance src dst f v := by
  simp_rw [balance, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  simp only [mul_comm (f e)]

private lemma indicator_prod {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (∏ i : Fin k, if p i then (3 : ℂ) else 0) =
      if ∀ i : Fin k, p i then (3 : ℂ) ^ k else 0 := by
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : ∀ i : Fin k, p i <;> simp [h]

private lemma sum_over_colors {n m : ℕ} (src dst : Fin m → Fin n) (f : Fin m → ZMod 3) :
    (∑ c : Fin n → ZMod 3, ∏ e : Fin m,
      character (f e * (c (src e) - c (dst e)))) =
      if ∀ v : Fin n, balance src dst f v = 0 then (3 : ℂ) ^ n else 0 := by
  calc
    _ = ∑ c : Fin n → ZMod 3, ∏ v : Fin n, character (c v * balance src dst f v) := by
      simp_rw [← character_sum, incidence src dst f]
    _ = ∏ v : Fin n, ∑ a : ZMod 3, character (a * balance src dst f v) :=
      (Fintype.prod_sum (fun v a => character (a * balance src dst f v))).symm
    _ = _ := by
      simp_rw [orthogonality]
      exact indicator_prod _

private def weight {m : ℕ} (f : Fin m → ZMod 3) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun e => f e ≠ 0)).card

private lemma coefficient_prod {m : ℕ} (f : Fin m → ZMod 3) :
    (∏ e : Fin m, coefficient (f e)) = (2 : ℂ) ^ (m - weight f) * (-1) ^ weight f := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun e => f e = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  change _ + weight f = m at h
  have hc : ((Finset.univ : Finset (Fin m)).filter (fun e => f e = 0)).card = m - weight f := by
    omega
  unfold coefficient
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc] <;> rfl

private lemma color_count {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ c : Fin n → ZMod 3, ∏ e : Fin m, ∑ a : ZMod 3,
      coefficient a * character (a * (c (src e) - c (dst e)))) =
    (3 : ℂ) ^ m * ((Finset.univ.filter (fun c : Fin n → ZMod 3 =>
      ∀ e : Fin m, c (src e) ≠ c (dst e))).card : ℂ) := by
  simp_rw [edge_sum, sub_ne_zero]
  simp_rw [indicator_prod]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : ∀ e : Fin m, c (src e) ≠ c (dst e) <;> simp [h]

private lemma flow_count {n m : ℕ} (src dst : Fin m → Fin n) :
    (∑ c : Fin n → ZMod 3, ∏ e : Fin m, ∑ a : ZMod 3,
      coefficient a * character (a * (c (src e) - c (dst e)))) =
    (3 : ℂ) ^ n * ∑ f ∈ Finset.univ.filter (fun f => ∀ v, balance src dst f v = 0),
      (2 : ℂ) ^ (m - weight f) * (-1) ^ weight f := by
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum, sum_over_colors, coefficient_prod]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : ∀ v, balance src dst f v = 0 <;> simp [h, mul_comm]

private lemma complex_identity {n m : ℕ} (src dst : Fin m → Fin n) :
    (3 : ℂ) ^ m * ((Finset.univ.filter (fun c : Fin n → ZMod 3 =>
      ∀ e : Fin m, c (src e) ≠ c (dst e))).card : ℂ) =
    (3 : ℂ) ^ n * ∑ f ∈ Finset.univ.filter (fun f => ∀ v, balance src dst f v = 0),
      (2 : ℂ) ^ (m - weight f) * (-1) ^ weight f :=
  (color_count src dst).symm.trans (flow_count src dst)

end PEqualNP.Outside.L_lib_7339

theorem PEqualNP.Outside.L_lib_7339 : ∀ (n m : ℕ) (src dst : Fin m → Fin n),
  let colorings : Finset (Fin n → ZMod 3) :=
    (Finset.univ : Finset (Fin n → ZMod 3)).filter (fun c => ∀ e : Fin m, c (src e) ≠ c (dst e))
  let flows : Finset (Fin m → ZMod 3) :=
    (Finset.univ : Finset (Fin m → ZMod 3)).filter (fun f =>
      ∀ v : Fin n,
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (if src e = v then f e else (0 : ZMod 3)) - (if dst e = v then f e else (0 : ZMod 3))) = (0 : ZMod 3))
  let wt (f : Fin m → ZMod 3) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => f e ≠ (0 : ZMod 3))).card
  (3 : ℤ) ^ m * (colorings.card : ℤ) =
    (3 : ℤ) ^ n * Finset.sum flows (fun f => (2 : ℤ) ^ (m - wt f) * (-1 : ℤ) ^ (wt f)) := by
  intro n m src dst
  dsimp only
  apply (Int.cast_injective : Function.Injective (fun x : ℤ => (x : ℂ)))
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum,
    Int.cast_neg, Int.cast_one]
  exact PEqualNP.Outside.L_lib_7339.complex_identity src dst
