import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5124

open Finset in
theorem sep_not {n k : ℕ} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (u : ZMod k) (w : Fin n → ZMod k)
    (hR : ∀ p ∈ R, u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0) = 0)
    (hx : u + ∑ i, w i * (if x i = true then (1 : ZMod k) else 0) ≠ 0) :
    ¬ ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
        ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod k) else 0)) = (if x i = true then (1 : ZMod k) else 0) := by
  rintro ⟨c, h1, h2⟩
  apply hx
  have h0 : ∑ p ∈ R, c p * (u + ∑ i, w i * (if p i = true then (1 : ZMod k) else 0)) = 0 :=
    Finset.sum_eq_zero (fun p hp => by rw [hR p hp, mul_zero])
  refine Eq.trans ?_ h0
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · rw [← Finset.sum_mul, h1, one_mul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← h2 i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

def REL : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 39, 41, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 86, 88, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
def InH (R : Finset (Fin 7 → Bool)) (x : (Fin 7 → Bool)) : Prop := ∃ c : (Fin 7 → Bool) → ZMod 2, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod 2) else 0)) = (if x i = true then (1 : ZMod 2) else 0)
def X0 : (Fin 7 → Bool) := ![true, false, false, false, false, false, false]
def C0 : (Fin 7 → Bool) → ZMod 2 := fun p => if p = ![false, true, false, false, false, false, false] then 1 else if p = ![false, false, false, true, false, false, false] then 1 else if p = ![true, true, false, true, false, false, false] then 1 else 0
set_option maxRecDepth 100000 in
theorem x_out : X0 ∉ REL := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_one : (∑ p ∈ REL, C0 p) = 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c_pt : ∀ i, (∑ p ∈ REL, C0 p * (if p i = true then (1 : ZMod 2) else 0)) = (if X0 i = true then (1 : ZMod 2) else 0) := by decide +kernel
theorem main : ¬ ((@Finset.filter (Fin 7 → Bool) (fun x => InH REL x) (fun x => Classical.propDecidable (InH REL x)) Finset.univ) = REL) := by
  intro h
  have hm : X0 ∈ (@Finset.filter (Fin 7 → Bool) (fun x => InH REL x) (fun x => Classical.propDecidable (InH REL x)) Finset.univ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨C0, c_one, c_pt⟩
  rw [h] at hm
  exact x_out hm
end PEqualNP.Outside.L_lib_5124

theorem PEqualNP.Outside.L_lib_5124 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 39, 41, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 86, 88, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) :=
  fun h => PEqualNP.Outside.L_lib_5124.main h.symm
