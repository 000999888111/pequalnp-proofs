import Mathlib

namespace PEqualNP.Outside.L_lib_5076

noncomputable def hullD (n k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool)
    (fun x => ∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0))
    (fun x => Classical.propDecidable _) Finset.univ

theorem hullD_sub (n k : Nat) (R : Finset (Fin n → Bool)) : R ⊆ hullD n k R := by
  classical
  intro x hx
  unfold hullD
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ x, fun p => if p = x then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_eq' R x]
    simp [hx]
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' R x]
    simp [hx]

theorem hullD_ne (n k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∉ R)
    (c : (Fin n → Bool) → ZMod k) (h1 : (∑ p ∈ R, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) = (if x i then (1 : ZMod k) else 0)) :
    hullD n k R ≠ R := by
  classical
  intro h
  have hm : x ∈ hullD n k R := by
    unfold hullD
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ x, c, h1, h2⟩
  rw [h] at hm
  exact hx hm

theorem hullD_eq (n k : Nat) (R : Finset (Fin n → Bool))
    (u : (Fin n → Bool) → ZMod k) (w : (Fin n → Bool) → Fin n → ZMod k)
    (h : ∀ x : Fin n → Bool, x ∉ R →
      (∀ p ∈ R, u x + ∑ i, w x i * (if p i then (1 : ZMod k) else 0) = 0) ∧
      u x + ∑ i, w x i * (if x i then (1 : ZMod k) else 0) ≠ 0) :
    hullD n k R = R := by
  classical
  apply Finset.Subset.antisymm _ (hullD_sub n k R)
  intro x hx
  by_contra hxR
  obtain ⟨h0, h1⟩ := h x hxR
  unfold hullD at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨_, c, hc1, hc2⟩ := hx
  apply h1
  have key : ∑ p ∈ R, c p * (u x + ∑ i, w x i * (if p i then (1 : ZMod k) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [h0 p hp, mul_zero]
  have expand : ∑ p ∈ R, c p * (u x + ∑ i, w x i * (if p i then (1 : ZMod k) else 0)) =
      u x * (∑ p ∈ R, c p) + ∑ i, w x i * (∑ p ∈ R, c p * (if p i then (1 : ZMod k) else 0)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro p _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      ring
  rw [expand, hc1] at key
  simp only [hc2] at key
  rw [mul_one] at key
  exact key

end PEqualNP.Outside.L_lib_5076

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5076 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 40, 42, 44, 48, 49, 50, 52, 53, 54, 56, 58, 60, 62, 65, 67, 69, 71, 73, 74, 75, 77, 78, 79, 83, 85, 87, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 115, 117, 119, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5076.hullD_ne 7 2 _ (fun i : Fin 7 => Nat.testBit 3 i.val) (by decide)
    (fun p => ([1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (ZMod 2)).getD (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) 0) (by decide) (by decide) (Eq.symm h)
