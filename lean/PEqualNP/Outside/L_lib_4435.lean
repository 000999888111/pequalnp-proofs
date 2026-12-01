import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4435

theorem sep (R : Finset (Fin 4 → Bool)) (a : Fin 4 → ZMod 3) (b : ZMod 3)
    (hR : ∀ p ∈ R, (∑ i, a i * (if p i = true then 1 else 0)) + b = 0)
    (x : Fin 4 → Bool) (c : (Fin 4 → Bool) → ZMod 3) (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * (if p i = true then 1 else 0)) = (if x i = true then 1 else 0)) :
    (∑ i, a i * (if x i = true then 1 else 0)) + b = 0 := by
  have e : (∑ p ∈ R, c p * ((∑ i, a i * (if p i = true then (1 : ZMod 3) else 0)) + b)) =
      (∑ i, a i * (if x i = true then (1 : ZMod 3) else 0)) + b := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_mul, h1, one_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← h2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  rw [← e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])

end PEqualNP.Outside.L_lib_4435

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4435 :
  (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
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
    have s0 := PEqualNP.Outside.L_lib_4435.sep _ (![1, 1, 1, 2] : Fin 4 → ZMod 3) 2 (by decide +kernel) x c h1 h2
    have key : ∀ y : Fin 4 → Bool, (∑ i, (![1, 1, 1, 2] : Fin 4 → ZMod 3) i * (if y i = true then 1 else 0)) + 2 = 0 → y ∈ (Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1)) : Finset (Fin 4 → Bool)) := by decide +kernel
    exact key x s0
