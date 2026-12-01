import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5100_aux

theorem pos {n k m : ℕ} (R : Finset (Fin n → Bool)) (bit : Bool → ZMod k) (A0 : Fin m → ZMod k)
    (A : Fin m → Fin n → ZMod k)
    (hA : ∀ j, ∀ p ∈ R, A0 j + ∑ i, A j i * bit (p i) = 0)
    (hF : ∀ x, (∀ j, A0 j + ∑ i, A j i * bit (x i) = 0) → x ∈ R) :
    @Finset.filter (Fin n → Bool) (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
      (fun x => Classical.propDecidable _) Finset.univ = R := by
  classical
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, c, h1, h2⟩
    apply hF x
    intro j
    calc A0 j + ∑ i, A j i * bit (x i)
        = A0 j * ∑ p ∈ R, c p + ∑ i, A j i * ∑ p ∈ R, c p * bit (p i) := by
          rw [h1, mul_one]; simp only [h2]
      _ = ∑ p ∈ R, c p * (A0 j + ∑ i, A j i * bit (p i)) := by
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Finset.univ)]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := Finset.sum_eq_zero fun p hp => by rw [hA j p hp, mul_zero]
  · intro hx
    refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · rw [Finset.sum_ite_eq' R x]; simp [hx]
    · simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' R x]; simp [hx]

theorem neg {n k : ℕ} (R : Finset (Fin n → Bool)) (bit : Bool → ZMod k) (x : Fin n → Bool)
    (c : (Fin n → Bool) → ZMod k) (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i)) (hx : x ∉ R) :
    ¬ (@Finset.filter (Fin n → Bool) (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
      (fun x => Classical.propDecidable _) Finset.univ = R) := by
  classical
  intro h
  apply hx
  rw [← h, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, c, h1, h2⟩

def R : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({18, 20, 21, 22, 23, 24, 26, 29, 30, 33, 36, 37, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 84, 85, 86, 87, 90, 91, 94, 97, 98, 101, 103, 104, 105, 106, 107, 109} : Finset Nat) ↔ (0 : Nat) = 1))

def x : Fin 7 → Bool := ![false, true, false, false, true, false, false]

def c : (Fin 7 → Bool) → ZMod 2 := fun p : Fin 7 → Bool => if p = ![false, false, false, false, false, false, false] then (1 : ZMod 2) else if p = ![false, true, false, false, false, false, false] then (1 : ZMod 2) else if p = ![false, false, false, false, true, false, false] then (1 : ZMod 2) else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : (∑ p ∈ R, c p) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : ∀ i, (∑ p ∈ R, c p * (fun v : Bool => if v then (1 : ZMod 2) else 0) (p i)) = (fun v : Bool => if v then (1 : ZMod 2) else 0) (x i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem hx : x ∉ R := by decide +kernel

end PEqualNP.Outside.L_lib_5100_aux

theorem PEqualNP.Outside.L_lib_5100 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({18, 20, 21, 22, 23, 24, 26, 29, 30, 33, 36, 37, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 84, 85, 86, 87, 90, 91, 94, 97, 98, 101, 103, 104, 105, 106, 107, 109} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5100_aux.neg (n := 7) (k := 2) PEqualNP.Outside.L_lib_5100_aux.R (fun v : Bool => if v then (1 : ZMod 2) else 0) PEqualNP.Outside.L_lib_5100_aux.x PEqualNP.Outside.L_lib_5100_aux.c PEqualNP.Outside.L_lib_5100_aux.h1 PEqualNP.Outside.L_lib_5100_aux.h2 PEqualNP.Outside.L_lib_5100_aux.hx (Eq.symm h)
