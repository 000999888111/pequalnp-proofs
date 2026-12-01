import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3495 : (∀ (b : Nat),
  let swap : (Fin b → Bool) → (Fin b → Bool) := fun p i => !p i
  let SwapClosed : Finset (Fin b → Bool) → Prop := fun R => ∀ p ∈ R, swap p ∈ R
  let cyl : (Fin b → Fin b) → Finset (Fin b → Bool) → Finset (Fin b → Bool) :=
    fun e R => Finset.univ.filter (fun x => x ∘ e ∈ R)
  let join : (Fin b → Fin b) → Finset (Fin b → Bool) → (Fin b → Fin b) → Finset (Fin b → Bool) →
      Finset (Fin b → Bool) := fun e₁ R₁ e₂ R₂ => cyl e₁ R₁ ∩ cyl e₂ R₂
  ∀ (σ : Type) (S : Finset (Fin b → Bool) → σ) (J : σ → σ → σ) (E : σ → Bool),
  (∀ R T : Finset (Fin b → Bool), SwapClosed R → SwapClosed T → S (join id R id T) = J (S R) (S T)) →
  (∀ R : Finset (Fin b → Bool), SwapClosed R → (E (S R) = true ↔ R = ∅)) →
  ∀ R₁ R₂ : Finset (Fin b → Bool), SwapClosed R₁ → SwapClosed R₂ → S R₁ = S R₂ → R₁ = R₂) := by
  intro b
  dsimp only
  intro σ S J E joinCompat detectsEmpty R T closedR closedT equalSummary
  classical
  ext p
  let flip (q : Fin b → Bool) : Fin b → Bool := fun i => !q i
  have involutive (q : Fin b → Bool) : flip (flip q) = q := by
    funext i
    simp [flip]
  let orbit : Finset (Fin b → Bool) := {p, flip p}
  have closedOrbit : ∀ q ∈ orbit, flip q ∈ orbit := by
    intro q hq
    have choices : q = p ∨ q = flip p := by simpa [orbit] using hq
    rcases choices with rfl | rfl
    · simp [orbit]
    · simp [orbit, involutive]
  have cylId (X : Finset (Fin b → Bool)) :
      Finset.univ.filter (fun x => x ∘ id ∈ X) = X := by
    ext x
    simp
  have closedInter (X : Finset (Fin b → Bool)) (hX : ∀ q ∈ X, flip q ∈ X) :
      ∀ q ∈ X ∩ orbit, flip q ∈ X ∩ orbit := by
    intro q hq
    obtain ⟨inX, inOrbit⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_inter.mpr ⟨hX q inX, closedOrbit q inOrbit⟩
  have equalInter : S (R ∩ orbit) = S (T ∩ orbit) := by
    calc
      S (R ∩ orbit) = J (S R) (S orbit) := by
        simpa only [cylId] using joinCompat R orbit closedR closedOrbit
      _ = J (S T) (S orbit) := by rw [equalSummary]
      _ = S (T ∩ orbit) := by
        simpa only [cylId] using (joinCompat T orbit closedT closedOrbit).symm
  have sameEmpty : R ∩ orbit = ∅ ↔ T ∩ orbit = ∅ := by
    rw [← detectsEmpty (R ∩ orbit) (closedInter R closedR),
      ← detectsEmpty (T ∩ orbit) (closedInter T closedT), equalInter]
  have memberIff (X : Finset (Fin b → Bool)) (hX : ∀ q ∈ X, flip q ∈ X) :
      p ∈ X ↔ X ∩ orbit ≠ ∅ := by
    constructor
    · intro hp empty
      have inside : p ∈ X ∩ orbit := Finset.mem_inter.mpr ⟨hp, by simp [orbit]⟩
      simp [empty] at inside
    · intro nonempty
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
      obtain ⟨inX, inOrbit⟩ := Finset.mem_inter.mp hq
      have choices : q = p ∨ q = flip p := by simpa [orbit] using inOrbit
      rcases choices with rfl | rfl
      · exact inX
      · simpa only [involutive] using hX (flip p) inX
  exact (memberIff R closedR).trans ((not_congr sameEmpty).trans (memberIff T closedT).symm)
