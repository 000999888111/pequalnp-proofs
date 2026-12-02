import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7331

theorem key {R : Type} [CommRing R] (h2 : (2 : R) = 0) (n : ℕ) (A : Fin (n + 1) → Fin n → R)
    (Q : Fin (n + 1) → Fin n → Fin n → R) (x : Fin n → R) (i : Fin (n + 1)) :
    (∑ j : Fin n, (A i j + ∑ k : Fin n, (Q i j k + Q i k j) * x k) * x j) = ∑ j : Fin n, A i j * x j := by
  have hS : (∑ j : Fin n, ∑ k : Fin n, Q i k j * x k * x j) = ∑ j : Fin n, ∑ k : Fin n, Q i j k * x k * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  have hexp : (∑ j : Fin n, (A i j + ∑ k : Fin n, (Q i j k + Q i k j) * x k) * x j) =
      (∑ j : Fin n, A i j * x j) + ((∑ j : Fin n, ∑ k : Fin n, Q i j k * x k * x j) +
        ∑ j : Fin n, ∑ k : Fin n, Q i k j * x k * x j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hexp, hS]
  linear_combination (∑ j : Fin n, ∑ k : Fin n, Q i j k * x k * x j) * h2

theorem main : ∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (n : ℕ) (A : Fin (n + 1) → Fin n → R) (Q : Fin (n + 1) → Fin n → Fin n → R) (y : Fin (n + 1) → R) (x : Fin n → R), let lin : Fin (n + 1) → R := fun i => Finset.univ.sum (fun j : Fin n => A i j * x j); let quad : Fin (n + 1) → R := fun i => y i + Finset.univ.sum (fun a : Fin n => Finset.univ.sum (fun b : Fin n => Q i a b * x a * x b)); let J : Fin (n + 1) → Fin n → R := fun i j => A i j + Finset.univ.sum (fun k : Fin n => (Q i j k + Q i k j) * x k); let Mf : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else lin i + quad i); let Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else quad i); Matrix.det Mf = Matrix.det Mq := by
  intro R _ h2 n A Q y x lin quad J Mf Mq
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun d c => if c = Fin.last n then (if h : d.val < n then x ⟨d.val, h⟩ else 1) else (if d = c then 1 else 0)
  have hE : Matrix.det E = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one (fun d _ => ?_)
      by_cases hd : d = Fin.last n
      · subst hd; simp [E]
      · simp [E, hd]
    · intro d c hcd
      have hc : c ≠ Fin.last n := by
        intro h; subst h; exact absurd hcd (not_lt.mpr (Fin.le_last d))
      have hdc : d ≠ c := fun h => (lt_irrefl c) (h ▸ hcd)
      simp [E, hc, hdc]
  have hM : Mf = Mq * E := by
    ext i c
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    by_cases hc : c = Fin.last n
    · subst hc
      have hk := key h2 n A Q x i
      simp [Mf, Mq, E, J, lin, quad] at hk ⊢
      rw [← hk]
    · have hcn : c.val < n := by
        have := c.isLt; have : c.val ≠ n := fun h => hc (Fin.ext (by simp [h])); omega
      obtain ⟨c', rfl⟩ : ∃ c' : Fin n, c = c'.castSucc := ⟨⟨c.val, hcn⟩, Fin.ext rfl⟩
      simp [Mf, Mq, E, Fin.castSucc_inj, (Fin.castSucc_lt_last c').ne, (Fin.castSucc_lt_last c').ne']
  rw [hM, Matrix.det_mul, hE, mul_one]

end PEqualNP.Outside.L_lib_7331

theorem PEqualNP.Outside.L_lib_7331 : (∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (n : ℕ) (A : Fin (n + 1) → Fin n → R) (Q : Fin (n + 1) → Fin n → Fin n → R) (y : Fin (n + 1) → R) (x : Fin n → R), let lin : Fin (n + 1) → R := fun i => Finset.univ.sum (fun j : Fin n => A i j * x j); let quad : Fin (n + 1) → R := fun i => y i + Finset.univ.sum (fun a : Fin n => Finset.univ.sum (fun b : Fin n => Q i a b * x a * x b)); let J : Fin (n + 1) → Fin n → R := fun i j => A i j + Finset.univ.sum (fun k : Fin n => (Q i j k + Q i k j) * x k); let Mf : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else lin i + quad i); let Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else quad i); Matrix.det Mf = Matrix.det Mq) :=
  PEqualNP.Outside.L_lib_7331.main
