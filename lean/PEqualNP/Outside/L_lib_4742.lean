import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4742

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

def x0 : Fin 6 → Bool := ![false, false, true, false, false, false]

def c0 : (Fin 6 → Bool) → ZMod 3 := fun p => if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then 1 else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 2 else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 7 then 1 else 0

end PEqualNP.Outside.L_lib_4742

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4742 : (
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)
) := by
  intro h
  dsimp only at h
  have hx : PEqualNP.Outside.L_lib_4742.x0 ∈ Finset.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1)) Finset.univ := by
    rw [h]
    refine (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, PEqualNP.Outside.L_lib_4742.c0, ?_, ?_⟩
    · beta_reduce
      decide +kernel
    · beta_reduce
      decide +kernel
  exact absurd hx (by decide +kernel)
