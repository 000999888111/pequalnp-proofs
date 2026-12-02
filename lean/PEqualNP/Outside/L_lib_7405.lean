import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7405

open Finset

def sgn (b : Bool) : ℚ := if b then 1 else -1

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

theorem cross_sum {m : ℕ} (e f : Fin m) :
    ∑ s : Fin m → Bool, sgn (s e) * sgn (s f) = if e = f then (2 : ℚ) ^ m else 0 := by
  split_ifs with h
  · subst h
    simp [sgn_sq]
  · have hinv : Function.Involutive (fun s : Fin m → Bool => Function.update s e (!s e)) := by
      intro s
      funext x
      by_cases hx : x = e
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    let σ : Equiv.Perm (Fin m → Bool) :=
      { toFun := fun s => Function.update s e (!s e)
        invFun := fun s => Function.update s e (!s e)
        left_inv := hinv
        right_inv := hinv }
    have key := Equiv.sum_comp σ (fun s : Fin m → Bool => sgn (s e) * sgn (s f))
    have hf : ∀ s : Fin m → Bool,
        sgn ((σ s) e) * sgn ((σ s) f) = - (sgn (s e) * sgn (s f)) := by
      intro s
      show sgn (Function.update s e (!s e) e) * sgn (Function.update s e (!s e) f) = _
      rw [Function.update_self, Function.update_of_ne (Ne.symm h), sgn_not]
      ring
    simp only [hf, Finset.sum_neg_distrib] at key
    linarith

theorem cube_sum {m : ℕ} (z : Fin m → ℚ) :
    ∑ s : Fin m → Bool, (∑ e, z e * sgn (s e)) ^ 2 = (2 : ℚ) ^ m * ∑ e, z e * z e := by
  have h1 : ∀ s : Fin m → Bool, (∑ e, z e * sgn (s e)) ^ 2
      = ∑ e, ∑ f, z e * z f * (sgn (s e) * sgn (s f)) := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_))
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool))) (t := (Finset.univ : Finset (Fin m))), ← Finset.mul_sum, cross_sum]
  simp [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

end PEqualNP.Outside.L_lib_7405

open PEqualNP.Outside.L_lib_7405 in
theorem PEqualNP.Outside.L_lib_7405 : ∀ (m k : ℕ) (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ),
  (∀ i : Fin k, (0 : ℚ) ≤ α i) →
  (∀ i : Fin k, (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => Z i e * Z i e)) →
  let sumA : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i : Fin k => α i)
  let M : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of (fun e f : Fin m =>
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * (Z i e : ℚ) * (Z i f : ℚ)))
  let sign (b : Bool) : ℚ := if b then (1 : ℚ) else (-1 : ℚ)
  (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) ∧
  (∀ (L : ℚ),
    (∀ x : Fin m → ℚ,
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (Finset.univ : Finset (Fin m)).sum (fun f : Fin m => x e * M e f * x f)) ≤
      L * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => x e * x e)) →
    (9 : ℚ) * sumA ≤ (m : ℚ) * L) ∧
  ((2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
    (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) ∧
  (∃ s : Fin m → Bool,
    (9 : ℚ) * sumA ≤
      (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
        α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))) := by
  intro m k α Z hα hZ sumA M sign
  have hsign : ∀ b, sign b = sgn b := fun b => rfl
  have htr : ∑ e, M e e = ∑ i, α i * ∑ e, (Z i e : ℚ) * (Z i e : ℚ) := by
    simp only [M, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    ring
  have h1 : (9 : ℚ) * sumA ≤ ∑ e, M e e := by
    rw [htr]
    simp only [sumA]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h9 : (9 : ℚ) ≤ ∑ e, (Z i e : ℚ) * (Z i e : ℚ) := by exact_mod_cast hZ i
    nlinarith [hα i]
  have hcube : ∑ s : Fin m → Bool, ∑ i, α i * (∑ e, (Z i e : ℚ) * sign (s e)) ^ 2
      = (2 : ℚ) ^ m * ∑ e, M e e := by
    rw [htr, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    simp only [hsign]
    rw [cube_sum]
    ring
  have h3 : (2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
      ∑ s : Fin m → Bool, ∑ i, α i * (∑ e, (Z i e : ℚ) * sign (s e)) ^ 2 := by
    rw [hcube]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨h1, ?_, h3, ?_⟩
  · intro L hL
    have hj : ∀ j : Fin m, M j j ≤ L := by
      intro j
      have := hL (Pi.single j 1)
      simpa [Pi.single_apply] using this
    calc (9 : ℚ) * sumA ≤ ∑ e, M e e := h1
      _ ≤ ∑ _e : Fin m, L := Finset.sum_le_sum (fun j _ => hj j)
      _ = (m : ℚ) * L := by simp
  · have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty := Finset.univ_nonempty
    have hle : ∑ _s : Fin m → Bool, (9 : ℚ) * sumA ≤
        ∑ s : Fin m → Bool, ∑ i, α i * (∑ e, (Z i e : ℚ) * sign (s e)) ^ 2 := by
      refine le_of_eq_of_le ?_ h3
      simp [Fintype.card_bool, Fintype.card_fin]
    obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le hne hle
    exact ⟨s, hs⟩
