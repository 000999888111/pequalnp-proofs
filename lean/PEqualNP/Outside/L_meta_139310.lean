import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139310

def altA {α : Type} (e : α → Bool) : List α → ℤ
  | [] => 0
  | d :: ds => (if e d = true then 1 else 0) - altA e ds

theorem fold_eq {α : Type} (e : α → Bool) : ∀ (ds : List α) (x s : ℤ),
    (ds.foldl (fun (acc : Int × Int) (d : α) =>
      (acc.1 + acc.2 * (if e d = true then 1 else 0), -acc.2)) (x, s)).1 = x + s * altA e ds
  | [], x, s => by simp [altA]
  | d :: ds, x, s => by
    rw [List.foldl_cons, fold_eq e ds]
    simp only [altA]
    ring

theorem sum_eq {α : Type} (e : α → Bool) : ∀ (ds : List α) (k : ℕ),
    ((ds.mapIdx (fun (i : Nat) (d : α) => (decide ((i + k) % 2 = 1), d))).map
      (fun p : Bool × α => (if p.1 = true then (-1 : ℚ) else 1) *
        (if e p.2 = true then (1 : ℚ) else 0))).sum = (-1 : ℚ) ^ k * (altA e ds : ℚ)
  | [], k => by simp [altA]
  | d :: ds, k => by
    rw [List.mapIdx_cons, List.map_cons, List.sum_cons]
    have hf : (fun (i : Nat) (d : α) => (decide ((i + 1 + k) % 2 = 1), d)) =
        (fun (i : Nat) (d : α) => (decide ((i + (k + 1)) % 2 = 1), d)) := by
      funext i d
      rw [show i + 1 + k = i + (k + 1) by omega]
    simp only [] at hf ⊢
    rw [hf, sum_eq e ds (k + 1)]
    simp only [altA, zero_add]
    push_cast
    rcases Nat.even_or_odd k with hk | hk
    · have h1 : k % 2 = 0 := Nat.even_iff.mp hk
      have h2 : (-1 : ℚ) ^ k = 1 := hk.neg_one_pow
      simp [h1, h2, pow_succ]
      split_ifs <;> ring
    · have h1 : k % 2 = 1 := Nat.odd_iff.mp hk
      have h2 : (-1 : ℚ) ^ k = -1 := hk.neg_one_pow
      simp [h1, h2, pow_succ]
      split_ifs <;> ring

theorem main_aux : ∀ (α : Type) (e : α → Bool) (ds : List α),
  (((ds.foldl (fun (acc : Int × Int) (d : α) =>
      (acc.1 + acc.2 * (if e d = true then 1 else 0), -acc.2)) (0, 1)).1 : Int) : ℚ) =
    ((ds.mapIdx (fun (i : Nat) (d : α) => (decide (i % 2 = 1), d))).map
      (fun p : Bool × α => (if p.1 = true then (-1 : ℚ) else 1) *
        (if e p.2 = true then (1 : ℚ) else 0))).sum := by
  intro α e ds
  rw [fold_eq e ds 0 1]
  have h := sum_eq e ds 0
  simp only [add_zero, pow_zero, one_mul] at h
  rw [h]
  push_cast
  ring

end PEqualNP.Outside.L_meta_139310

theorem PEqualNP.Outside.L_meta_139310 : ∀ (α : Type) (e : α → Bool) (ds : List α),
  (((ds.foldl (fun (acc : Int × Int) (d : α) =>
      (acc.1 + acc.2 * (if e d = true then 1 else 0), -acc.2)) (0, 1)).1 : Int) : ℚ) =
    ((ds.mapIdx (fun (i : Nat) (d : α) => (decide (i % 2 = 1), d))).map
      (fun p : Bool × α => (if p.1 = true then (-1 : ℚ) else 1) *
        (if e p.2 = true then (1 : ℚ) else 0))).sum :=
  PEqualNP.Outside.L_meta_139310.main_aux
