import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3496 :
∀ (b : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let cyl : (Fin b → Fin b) → Finset (Fin b → Bool) → Finset (Fin b → Bool) :=
    fun e R => Finset.univ.filter (fun x => x ∘ e ∈ R)
  let join : (Fin b → Fin b) → Finset (Fin b → Bool) → (Fin b → Fin b) → Finset (Fin b → Bool) →
      Finset (Fin b → Bool) := fun e₁ R₁ e₂ R₂ => cyl e₁ R₁ ∩ cyl e₂ R₂
  let pairRel : (Fin b → Bool) → Finset (Fin b → Bool) := fun p => {p, swap p}
  ∀ (σ : Type) (C : Set (Finset (Fin b → Bool))) (S : Finset (Fin b → Bool) → σ) (J : σ → σ → σ)
    (E : σ → Bool),
  (∀ R ∈ C, SwapClosed R) →
  (∀ R ∈ C, ∀ p : Fin b → Bool, S (join id R id (pairRel p)) = J (S R) (S (pairRel p))) →
  (∀ R ∈ C, ∀ p : Fin b → Bool,
    (E (S (join id R id (pairRel p))) = true ↔ join id R id (pairRel p) = ∅)) →
  ∀ R₁ ∈ C, ∀ R₂ ∈ C, S R₁ = S R₂ → R₁ = R₂ := by
  classical
  intro b
  dsimp only
  intro σ C S J E hclosed hjoin hdetect R₁ h₁ R₂ h₂ heq
  have swapSwap (z : Fin b → Bool) : (fun i => !(!z i)) = z := by
    funext i
    simp
  have test (R : Finset (Fin b → Bool)) (hR : R ∈ C) (p : Fin b → Bool) :
      E (J (S R) (S {p, fun i => !p i})) = true ↔ p ∉ R := by
    rw [← hjoin R hR p, hdetect R hR p]
    constructor
    · intro hem hp
      have hm : p ∈ (Finset.univ.filter (fun x : Fin b → Bool => x ∘ id ∈ R) ∩
          Finset.univ.filter (fun x : Fin b → Bool => x ∘ id ∈ ({p, fun i => !p i} : Finset _))) := by
        simp [hp]
      rw [hem] at hm
      exact Finset.notMem_empty _ hm
    · intro hp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_id,
        Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.2 with h | h
      · exact hp (h ▸ hz.1)
      · have hs := hclosed R hR z hz.1
        rw [h, swapSwap] at hs
        exact hp hs
  ext p
  have h : p ∉ R₁ ↔ p ∉ R₂ := by rw [← test R₁ h₁, ← test R₂ h₂, heq]
  exact not_iff_not.mp h

