import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5018

theorem eqOf {n k : ℕ} (R : Finset (Fin n → Bool)) (F : List (ZMod k × (Fin n → ZMod k)))
    (h1 : ∀ f ∈ F, ∀ p ∈ R, f.1 + ∑ i, f.2 i * (if p i then (1 : ZMod k) else 0) = 0)
    (h2 : ∀ x : Fin n → Bool, x ∉ R → ∃ f ∈ F, f.1 + ∑ i, f.2 i * (if x i then (1 : ZMod k) else 0) ≠ 0) :
    (@Finset.filter (Fin n → Bool) (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
      (fun x => Classical.propDecidable _) Finset.univ) = R := by
  classical
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, c, hs, hi⟩
    by_contra hn
    obtain ⟨f, hf, hne⟩ := h2 x hn
    apply hne
    have key : ∑ p ∈ R, c p * (f.1 + ∑ i, f.2 i * (if p i then (1 : ZMod k) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [h1 f hf p hp, mul_zero]
    have expand : ∑ p ∈ R, c p * (f.1 + ∑ i, f.2 i * (if p i then (1 : ZMod k) else 0))
        = f.1 * (∑ p ∈ R, c p) + ∑ i, f.2 i * (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun p _ => by ring))
    rw [expand, hs, mul_one] at key
    simpa only [hi] using key
  · intro hx
    refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
    · show (∑ p ∈ R, if p = x then (1 : ZMod k) else 0) = 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd hx h
    · intro i
      rw [Finset.sum_eq_single x]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd hx h

theorem neOf {n k : ℕ} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∉ R) (c : (Fin n → Bool) → ZMod k)
    (hs : (∑ p ∈ R, c p) = 1)
    (hi : ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0)) :
    ¬ ((@Finset.filter (Fin n → Bool) (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
      (fun x => Classical.propDecidable _) Finset.univ) = R) := by
  classical
  intro h
  have m : x ∈ (@Finset.filter (Fin n → Bool) (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
      (fun x => Classical.propDecidable _) Finset.univ) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hs, hi⟩
  rw [h] at m
  exact hx m

end PEqualNP.Outside.L_lib_5018

open PEqualNP.Outside.L_lib_5018 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5018 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 18, 20, 24, 28, 30, 32, 33, 36, 40, 44, 45, 48, 49, 50, 52, 54, 56, 57, 60, 61, 62, 65, 66, 67, 70, 71, 73, 75, 77, 78, 79, 82, 83, 87, 91, 94, 95, 97, 99, 103, 107, 109, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact neOf (n := 7) (k := 3) _ ![true, true, false, false, false, false, false] (by decide +kernel)
    (fun p => ((([(![false, false, false, false, false, false, false], 2), (![true, false, false, false, false, false, false], 1), (![false, true, false, false, false, false, false], 1)] : List ((Fin 7 → Bool) × ZMod 3)).find? (fun e => decide (e.1 = p))).map Prod.snd).getD 0)
    (by decide +kernel) (by decide +kernel) h.symm
