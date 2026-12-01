import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5092

theorem form_zero {K k : ℕ} (R : Finset (Fin K → Bool)) (x : Fin K → Bool) (c : (Fin K → Bool) → ZMod k)
    (bit : Bool → ZMod k)
    (h1 : (∑ p ∈ R, c p) = 1) (h2 : ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i))
    (a0 : ZMod k) (a : Fin K → ZMod k) (hv : ∀ p ∈ R, a0 + ∑ i, a i * bit (p i) = 0) :
    a0 + ∑ i, a i * bit (x i) = 0 := by
  have e : a0 + ∑ i, a i * bit (x i) = ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) := by
    have s1 : ∑ p ∈ R, c p * (a0 + ∑ i, a i * bit (p i)) = (∑ p ∈ R, c p) * a0 + ∑ p ∈ R, ∑ i, a i * (c p * bit (p i)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [s1, h1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, h2 i]
  rw [e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hv p hp, mul_zero])

def x0 : Fin 7 → Bool := ![false, false, false, false, false, false, false]

def c0 : (Fin 7 → Bool) → ZMod 4 := fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then 1 else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then 1 else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 3 else 0

end PEqualNP.Outside.L_lib_5092

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5092 : (
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)
) := by
  intro h
  dsimp only at h
  have hx : PEqualNP.Outside.L_lib_5092.x0 ∈ Finset.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1)) Finset.univ := by
    rw [h]
    refine (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_5092.c0, ?_, ?_⟩
    · beta_reduce
      decide +kernel
    · beta_reduce
      decide +kernel
  exact absurd hx (by decide +kernel)
