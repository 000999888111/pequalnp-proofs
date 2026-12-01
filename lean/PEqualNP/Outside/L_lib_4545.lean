import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4545

theorem sep (R : Finset (Fin 5 → Bool)) (a : Fin 5 → ZMod 4) (b : ZMod 4)
    (hR : ∀ p ∈ R, (∑ i, a i * (if p i = true then 1 else 0)) + b = 0)
    (x : Fin 5 → Bool) (c : (Fin 5 → Bool) → ZMod 4) (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * (if p i = true then 1 else 0)) = (if x i = true then 1 else 0)) :
    (∑ i, a i * (if x i = true then 1 else 0)) + b = 0 := by
  have e : (∑ p ∈ R, c p * ((∑ i, a i * (if p i = true then (1 : ZMod 4) else 0)) + b)) =
      (∑ i, a i * (if x i = true then (1 : ZMod 4) else 0)) + b := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_mul, h1, one_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← h2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  rw [← e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])

end PEqualNP.Outside.L_lib_4545

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4545 :
  (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  dsimp only
  ext x
  rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable _)]
  constructor
  · intro hx
    refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · rw [Finset.sum_eq_single_of_mem x hx (fun p _ hp => by simp [hp])]
      simp
    · rw [Finset.sum_eq_single_of_mem x hx (fun p _ hp => by simp [hp])]
      simp
  · rintro ⟨-, c, h1, h2⟩
    have hr : (Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1)) : Finset (Fin 5 → Bool)) = ∅ := by decide +kernel
    rw [hr, Finset.sum_empty] at h1
    exact absurd h1 (by decide)
