import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_144

theorem split (M q : ℕ) : ∀ (l : List ℕ) (K : ℕ), (∀ a ∈ l, a ≤ q) →
    ∃ p r : List ℕ, p ++ r = l ∧ M * p.sum ≤ K + M * q ∧
      (M * r.sum + K ≤ M * l.sum ∨ r = []) := by
  intro l
  induction l with
  | nil =>
    intro K _
    exact ⟨[], [], rfl, by simp, Or.inr rfl⟩
  | cons a t ih =>
    intro K hq
    have haq : a ≤ q := hq a (by simp)
    have hMa : M * a ≤ M * q := Nat.mul_le_mul_left M haq
    have htq : ∀ b ∈ t, b ≤ q := fun b hb => hq b (by simp [hb])
    by_cases hK : K ≤ M * a
    · refine ⟨[a], t, rfl, ?_, Or.inl ?_⟩
      · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      · simp only [List.sum_cons, Nat.mul_add]
        omega
    · obtain ⟨p, r, hpr, hp, hr⟩ := ih (K - M * a) htq
      refine ⟨a :: p, r, by simp [hpr], ?_, ?_⟩
      · simp only [List.sum_cons, Nat.mul_add]
        omega
      · rcases hr with hr | hr
        · left
          simp only [List.sum_cons, Nat.mul_add]
          omega
        · exact Or.inr hr

theorem blocks (M q K : ℕ) : ∀ (n : ℕ) (l : List ℕ), (∀ a ∈ l, a ≤ q) →
    M * l.sum ≤ (n + 1) * K →
    ∃ B : Fin (n + 1) → List ℕ, (List.ofFn B).flatten = l ∧
      ∀ i, M * (B i).sum ≤ K + M * q := by
  intro n
  induction n with
  | zero =>
    intro l _ hl
    refine ⟨fun _ => l, by simp, ?_⟩
    intro i
    show M * l.sum ≤ K + M * q
    simp only [Nat.zero_add, Nat.one_mul] at hl
    omega
  | succ n ih =>
    intro l hq hl
    obtain ⟨p, r, hpr, hp, hr⟩ := split M q l K hq
    have hrq : ∀ b ∈ r, b ≤ q := by
      intro b hb
      apply hq b
      rw [← hpr]
      simp [hb]
    have hrK : M * r.sum ≤ (n + 1) * K := by
      rcases hr with hr | hr
      · have e : (n + 1 + 1) * K = (n + 1) * K + K := by ring
        omega
      · subst hr
        simp
    obtain ⟨B, hB, hBs⟩ := ih r hrq hrK
    refine ⟨Fin.cons p B, ?_, ?_⟩
    · have e : (List.ofFn (Fin.cons p B : Fin (n + 1 + 1) → List ℕ)).flatten
          = p ++ (List.ofFn B).flatten := by
        simp
      rw [e, hB, hpr]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hp
      · intro j
        simpa using hBs j

end PEqualNP.Outside.L_gct_144

theorem PEqualNP.Outside.L_gct_144 : ∀ (M q : ℕ) (l : List ℕ), 1 ≤ M → (∀ a ∈ l, a ≤ q) → ∃ B : Fin M → List ℕ, (List.ofFn B).flatten = l ∧ ∀ i, M * (B i).sum ≤ l.sum + M * q := by
  intro M q l hM hq
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  exact PEqualNP.Outside.L_gct_144.blocks (n + 1) q l.sum n l hq le_rfl
