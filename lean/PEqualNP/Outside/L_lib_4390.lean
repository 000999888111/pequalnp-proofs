import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4390 :
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 2 → Bool) → (Fin 2 → Bool) → Prop :=
      fun k R x =>
        ∃ c : (Fin 2 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧
            ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 2 → Bool) → Finset (Fin 2 → Bool) :=
      fun k R =>
        @Finset.filter (Fin 2 → Bool) (fun x => InHull k R x)
          (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
    let rel : Finset (Fin 2 → Bool) :=
      Finset.univ.filter (fun p =>
        ((∑ i : Fin 2, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
            ({} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 2 rel := by
  classical
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 2 → Bool) → (Fin 2 → Bool) → Prop :=
    fun k R x =>
      ∃ c : (Fin 2 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧
          ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 2 → Bool) → Finset (Fin 2 → Bool) :=
    fun k R =>
      @Finset.filter (Fin 2 → Bool) (fun x => InHull k R x)
        (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
  let rel : Finset (Fin 2 → Bool) :=
    Finset.univ.filter (fun p =>
      ((∑ i : Fin 2, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
          ({} : Finset Nat) ↔ (0 : Nat) = 1))
  change rel = hull 2 rel
  have hrel : rel = Finset.univ := by
    ext p
    simp [rel]
  ext x
  rw [hrel]
  constructor
  · intro _
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold InHull
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [eq_comm]
    · intro i
      simp [eq_comm]
  · simp
