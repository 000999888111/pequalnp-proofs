import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4330_aux

theorem weighted {n k m : Nat} {R : Finset (Fin n → Bool)}
    (bit : Bool → ZMod k) (x : Fin n → Bool)
    (point : Fin m → Fin n → Bool) (weight : Fin m → ZMod k)
    (member : ∀ j, point j ∈ R) (total : ∑ j, weight j = 1)
    (coord : ∀ i, ∑ j, weight j * bit (point j i) = bit (x i)) :
    ∃ c : (Fin n → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * bit (p i)) = bit (x i) := by
  classical
  let c (p : Fin n → Bool) : ZMod k := ∑ j, if point j = p then weight j else 0
  have gather (f : (Fin n → Bool) → ZMod k) :
      (∑ p ∈ R, c p * f p) = ∑ j, weight j * f (point j) := by
    simp only [c, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_ite_eq_of_mem R (point j) (fun p => weight j * f p) (member j)
  refine ⟨c, ?_, fun i => (gather (fun p => bit (p i))).trans (coord i)⟩
  simpa only [mul_one] using (gather (fun _ => 1)).trans (by simpa only [mul_one] using total)

theorem distinguish {α : Type*} (x : α) {S T : Finset α} (hs : x ∈ S) (ht : x ∉ T) : S ≠ T := by
  intro h
  exact ht (h ▸ hs)

end PEqualNP.Outside.L_lib_4330_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem PEqualNP.Outside.L_lib_4330 : ¬ (
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 18, 21, 29, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 98, 106, 109, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  apply PEqualNP.Outside.L_lib_4330_aux.distinguish (fun i : Fin 7 => (1 : Nat).testBit i.val)
  · apply (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply PEqualNP.Outside.L_lib_4330_aux.weighted (k := 3) (fun b => if b then 1 else 0)
      (fun i : Fin 7 => (1 : Nat).testBit i.val)
      (fun j i => ((![0, 2, 3] : Fin 3 → Nat) j).testBit i.val) ![1, 2, 1]
    · intro j
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      revert j
      decide +kernel
    · decide +kernel
    · decide +kernel
  · intro h
    have hm := (Finset.mem_filter.mp h).2
    revert hm
    decide +kernel
