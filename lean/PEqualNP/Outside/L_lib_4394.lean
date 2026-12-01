import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4394

open Finset

theorem sum_pick {n k m : ℕ} (R : Finset (Fin n → Bool)) (ps : Fin m → Fin n → Bool)
    (as : Fin m → ZMod k) (hR : ∀ j, ps j ∈ R) (g : (Fin n → Bool) → ZMod k) :
    (∑ p ∈ R, (∑ j, if p = ps j then as j else 0) * g p) = ∑ j, as j * g (ps j) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq' R (ps j)]
  simp [hR j]

theorem sum_pick1 {n k m : ℕ} (R : Finset (Fin n → Bool)) (ps : Fin m → Fin n → Bool)
    (as : Fin m → ZMod k) (hR : ∀ j, ps j ∈ R) :
    (∑ p ∈ R, (∑ j, if p = ps j then as j else 0)) = ∑ j, as j := by
  have h := sum_pick R ps as hR (fun _ => 1)
  simp only [mul_one] at h
  exact h

theorem self_mem {n k : ℕ} (P : (Fin n → Bool) → Prop) {inst : DecidablePred P}
    (x : Fin n → Bool) (hx : P x) :
    (∑ p ∈ @Finset.filter _ P inst Finset.univ, (if p = x then (1 : ZMod k) else 0)) = 1 ∧
      ∀ i, (∑ p ∈ @Finset.filter _ P inst Finset.univ,
          (if p = x then (1 : ZMod k) else 0) * (if p i = true then 1 else 0)) =
        (if x i = true then 1 else 0) := by
  have hm : x ∈ @Finset.filter _ P inst Finset.univ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  refine ⟨?_, fun i => ?_⟩
  · rw [Finset.sum_ite_eq']
    simp [hm]
  · simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [hm]

theorem eqn {n k : ℕ} (R : Finset (Fin n → Bool)) (c : (Fin n → Bool) → ZMod k)
    (x : Fin n → Bool) (h1 : ∑ p ∈ R, c p = 1)
    (h2 : ∀ i, ∑ p ∈ R, c p * (if p i = true then 1 else 0) = (if x i = true then 1 else 0))
    (a : Fin n → ZMod k) (b : ZMod k)
    (ha : ∀ p ∈ R, ∑ i, a i * (if p i = true then 1 else 0) = b) :
    ∑ i, a i * (if x i = true then 1 else 0) = b := by
  calc ∑ i, a i * (if x i = true then 1 else 0)
      = ∑ i, a i * ∑ p ∈ R, c p * (if p i = true then 1 else 0) := by simp only [h2]
    _ = ∑ p ∈ R, c p * ∑ i, a i * (if p i = true then 1 else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ p ∈ R, c p * b := Finset.sum_congr rfl fun p hp => by rw [ha p hp]
    _ = b := by rw [← Finset.sum_mul, h1, one_mul]

end PEqualNP.Outside.L_lib_4394

theorem PEqualNP.Outside.L_lib_4394 :
(let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 2 → Bool) → (Fin 2 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 2 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 2 → Bool) → Finset (Fin 2 → Bool) := fun k R =>
  @Finset.filter (Fin 2 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 2 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 2, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  dsimp only
  symm
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, h1, h2⟩
    clear h1 h2 c
    revert x
    simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
    decide
  · intro hx
    exact ⟨fun p => if p = x then 1 else 0, (PEqualNP.Outside.L_lib_4394.self_mem _ x hx).1, (PEqualNP.Outside.L_lib_4394.self_mem _ x hx).2⟩
