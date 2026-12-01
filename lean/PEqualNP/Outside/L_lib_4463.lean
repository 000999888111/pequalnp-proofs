import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4463

theorem key {n k : ℕ} (R : Finset (Fin n → Bool)) (b : Bool → ZMod k) (c : (Fin n → Bool) → ZMod k)
    (x : Fin n → Bool) (hc : (∑ p ∈ R, c p) = 1) (hx : ∀ i, (∑ p ∈ R, c p * b (p i)) = b (x i))
    (u : ZMod k) (w : Fin n → ZMod k) :
    (∑ p ∈ R, c p * (u + ∑ i, w i * b (p i))) = u + ∑ i, w i * b (x i) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, hc, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hx i, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  ring

theorem vanish {n k : ℕ} (R : Finset (Fin n → Bool)) (b : Bool → ZMod k) (c : (Fin n → Bool) → ZMod k)
    (x : Fin n → Bool) (hc : (∑ p ∈ R, c p) = 1) (hx : ∀ i, (∑ p ∈ R, c p * b (p i)) = b (x i))
    (L : List (ZMod k × (Fin n → ZMod k))) (hL : ∀ q ∈ L, ∀ p ∈ R, q.1 + ∑ i, q.2 i * b (p i) = 0) :
    ∀ q ∈ L, q.1 + ∑ i, q.2 i * b (x i) = 0 := by
  intro q hq
  rw [← key R b c x hc hx q.1 q.2]
  exact Finset.sum_eq_zero (fun p hp => by rw [hL q hq p hp, mul_zero])

def certs : List (ZMod 2 × (Fin 4 → ZMod 2)) := [((1 : ZMod 2), (![1, 1, 1, 1] : Fin 4 → ZMod 2))]

end PEqualNP.Outside.L_lib_4463

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_4463 :
(let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  have hL : ∀ q ∈ L_lib_4463.certs, ∀ p ∈ (Finset.univ.filter (fun x : Fin 4 → Bool => ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))),
      q.1 + ∑ i, q.2 i * (fun v : Bool => if v = true then (1 : ZMod 2) else 0) (p i) = 0 := by
    decide +kernel
  have hall : ∀ x : Fin 4 → Bool, (∀ q ∈ L_lib_4463.certs, q.1 + ∑ i, q.2 i * (fun v : Bool => if v = true then (1 : ZMod 2) else 0) (x i) = 0) →
      ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) := by
    decide +kernel
  have h : ∀ x : Fin 4 → Bool, ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1) ↔ ∃ c : (Fin 4 → Bool) → ZMod 2,
      (∑ p ∈ (Finset.univ.filter (fun x : Fin 4 → Bool => ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))), c p) = 1 ∧
      ∀ i, (∑ p ∈ (Finset.univ.filter (fun x : Fin 4 → Bool => ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))), c p * (fun v : Bool => if v = true then (1 : ZMod 2) else 0) (p i)) = (fun v : Bool => if v = true then (1 : ZMod 2) else 0) (x i) := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ Finset.univ.filter (fun x : Fin 4 → Bool => ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      refine ⟨fun q => if q = x then 1 else 0, ?_, fun i => ?_⟩
      · rw [Finset.sum_eq_single x (fun b _ hb => if_neg hb) (fun hn => absurd hx' hn), if_pos rfl]
      · rw [Finset.sum_eq_single x (fun b _ hb => by simp only [if_neg hb, zero_mul]) (fun hn => absurd hx' hn)]
        simp only [if_pos, one_mul]
    · rintro ⟨c, hc, hx⟩
      exact hall x (L_lib_4463.vanish (Finset.univ.filter (fun x : Fin 4 → Bool => ((∑ i : Fin 4, if x i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 7, 8, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))) (fun v : Bool => if v = true then (1 : ZMod 2) else 0) c x hc hx L_lib_4463.certs hL)
  dsimp only
  ext x
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h x
