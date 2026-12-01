import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5132_aux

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

end PEqualNP.Outside.L_lib_5132_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5132 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_5132_aux.hullD_ne 7 3 _ (fun i => ([true, false, false, false, false, false, false] : List Bool).getD i.val false) (by decide +kernel)
    (fun x => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] : List (ZMod 3)).getD (∑ i : Fin 7, if x i = true then 2 ^ (i : Nat) else 0 : Nat) 0) (by decide +kernel) (by decide +kernel) h.symm
