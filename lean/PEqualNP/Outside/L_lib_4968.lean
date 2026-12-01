import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4968

theorem key {K M n : Nat} (f : (Fin K → Bool) → Prop) [DecidablePred f]
    (P : Fin n → Fin K → Bool) (C : Fin n → ZMod M) (x : Fin K → Bool)
    (hP : ∀ j, f (P j)) (hx : ¬ f x) (h1 : (∑ j, C j) = 1)
    (h2 : ∀ i, (∑ j, C j * (if P j i = true then 1 else 0)) = (if x i = true then 1 else 0)) :
    ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
      let InHull : (k : Nat) → Finset (Fin K → Bool) → (Fin K → Bool) → Prop := fun k R x =>
        ∃ c : (Fin K → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
      let hull : (k : Nat) → Finset (Fin K → Bool) → Finset (Fin K → Bool) := fun k R =>
        @Finset.filter (Fin K → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
          Finset.univ
      let rel : Finset (Fin K → Bool) := Finset.univ.filter f
      rel = hull M rel) := by
  classical
  intro h
  have hP' : ∀ j, P j ∈ Finset.univ.filter f := fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP j⟩
  have h' : Finset.univ.filter f = @Finset.filter (Fin K → Bool)
      (fun x => ∃ c : (Fin K → Bool) → ZMod M, (∑ p ∈ Finset.univ.filter f, c p) = 1 ∧
        ∀ i, (∑ p ∈ Finset.univ.filter f, c p * (if p i = true then 1 else 0)) = (if x i = true then 1 else 0))
      (fun x => Classical.propDecidable _) Finset.univ := h
  apply hx
  have hin : x ∈ Finset.univ.filter f := by
    rw [h', Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p => ∑ j, if p = P j then C j else 0, ?_, fun i => ?_⟩
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', hP', ite_true]
      exact h1
    · simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', hP', ite_true]
      exact h2 i
  exact (Finset.mem_filter.mp hin).2

end PEqualNP.Outside.L_lib_4968

theorem PEqualNP.Outside.L_lib_4968 :
  ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 8, 12, 16, 18, 20, 24, 28, 32, 33, 34, 36, 40, 44, 48, 50, 52, 56, 60, 67, 71, 75, 77, 79, 83, 87, 91, 93, 94, 95, 99, 103, 107, 109, 111, 115, 119, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  rel = hull 2 rel) := by
  exact PEqualNP.Outside.L_lib_4968.key _
    (![![false, false, false, false, false, false, false],
      ![true, false, false, false, false, false, false],
      ![false, true, false, false, false, false, false]] : Fin 3 → Fin 7 → Bool)
    (![1, 1, 1] : Fin 3 → ZMod 2)
    (![true, true, false, false, false, false, false] : Fin 7 → Bool)
    (by decide) (by decide) (by decide) (by decide)
