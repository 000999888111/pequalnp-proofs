import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Polynomial in
theorem PEqualNP.Outside.L_lib_15915 : ∀ (n M : ℕ) (c : Fin n → ZMod 3),
  (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin n => c i = k)).card ≤ M) →
  let n0 : ℕ := (Finset.univ.filter (fun i : Fin n => c i = 0)).card;
  let n1 : ℕ := (Finset.univ.filter (fun i : Fin n => c i = 1)).card;
  let n2 : ℕ := (Finset.univ.filter (fun i : Fin n => c i = 2)).card;
  let Q : Polynomial (ZMod 3) := (Finset.univ : Finset (Fin n)).prod (fun i => Polynomial.X - Polynomial.C (c i));
  let R : Polynomial (ZMod 3) :=
    Polynomial.X ^ (M - n0) * (Polynomial.X - 1) ^ (M - n1) * (Polynomial.X - 2) ^ (M - n2);
  Q * R = ((Polynomial.X : Polynomial (ZMod 3)) ^ 3 - Polynomial.X) ^ M ∧
  Q ∣ ((Polynomial.X : Polynomial (ZMod 3)) ^ 3 - Polynomial.X) ^ M ∧
  n0 + n1 + n2 = n ∧
  n ≤ 3 * M := by
  intro n M c h n0 n1 n2 Q R
  have h0 : n0 ≤ M := h 0
  have h1 : n1 ≤ M := h 1
  have h2 : n2 ≤ M := h 2
  have cases3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have e01 : (0 : ZMod 3) ≠ 1 := by decide
  have e02 : (0 : ZMod 3) ≠ 2 := by decide
  have e12 : (1 : ZMod 3) ≠ 2 := by decide
  have cnt : n0 + n1 + n2 = n := by
    have hs : (∑ i : Fin n, ((if c i = 0 then 1 else 0 : ℕ) +
        (if c i = 1 then 1 else 0) + (if c i = 2 then 1 else 0))) =
        ∑ _i : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases cases3 (c i) with e|e|e <;>
        simp [e, e01, e02, e12, Ne.symm e01, Ne.symm e02, Ne.symm e12]
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter, n0, n1, n2] using hs
  have eqQ : Q = X ^ n0 * (X - 1) ^ n1 * (X - 2) ^ n2 := by
    have hp : Q = ∏ i : Fin n, ((if c i = 0 then (X : Polynomial (ZMod 3)) else 1) *
        (if c i = 1 then X - 1 else 1) * (if c i = 2 then X - 2 else 1)) := by
      unfold Q
      apply Finset.prod_congr rfl
      intro i _
      rcases cases3 (c i) with e|e|e <;>
        simp [map_ofNat, e, e01, e02, e12, Ne.symm e01, Ne.symm e02, Ne.symm e12]
    simpa only [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, n0, n1, n2] using hp
  have e3 : (3 : Polynomial (ZMod 3)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 3 →+* Polynomial (ZMod 3)) (show (3 : ZMod 3) = 0 by decide)
  have fac : (X : Polynomial (ZMod 3)) ^ 3 - X = X * (X - 1) * (X - 2) := by
    linear_combination (X ^ 2 - X) * e3
  have ans : Q * R = ((X : Polynomial (ZMod 3)) ^ 3 - X) ^ M := by
    rw [eqQ, fac, mul_pow, mul_pow]
    unfold R
    calc
      _ = ((X : Polynomial (ZMod 3)) ^ n0 * (X : Polynomial (ZMod 3)) ^ (M - n0)) * (((X : Polynomial (ZMod 3)) - 1) ^ n1 * ((X : Polynomial (ZMod 3)) - 1) ^ (M - n1)) *
          (((X : Polynomial (ZMod 3)) - 2) ^ n2 * ((X : Polynomial (ZMod 3)) - 2) ^ (M - n2)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le h0,
        Nat.add_sub_of_le h1, Nat.add_sub_of_le h2]
  exact ⟨ans, ⟨R, ans.symm⟩, cnt, by omega⟩
