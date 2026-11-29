import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_135

lemma inner (c : ℕ) (e k : ℕ) (m : ℕ → ℕ) (hco : Nat.Coprime e c)
    (hk : ∑ a ∈ Finset.range e, a * m a = e * k) :
    ∑ a ∈ Finset.range e, (1 - (a : ZMod c) * ((e : ZMod c))⁻¹) * (m a : ZMod c)
      = ((∑ a ∈ Finset.range e, m a : ℕ) : ZMod c) - (k : ZMod c) := by
  have h1 : (e : ZMod c) * (e : ZMod c)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one e hco
  have h2 : ((∑ a ∈ Finset.range e, a * m a : ℕ) : ZMod c) = (e : ZMod c) * (k : ZMod c) := by
    rw [hk]
    push_cast
    rfl
  have h3 : ∑ a ∈ Finset.range e, (1 - (a : ZMod c) * ((e : ZMod c))⁻¹) * (m a : ZMod c)
      = ((∑ a ∈ Finset.range e, m a : ℕ) : ZMod c)
        - (e : ZMod c)⁻¹ * ((∑ a ∈ Finset.range e, a * m a : ℕ) : ZMod c) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h3, h2]
  linear_combination (-(k : ZMod c)) * h1

lemma bnd (e k : ℕ) (m : ℕ → ℕ) (he : 2 ≤ e) (hm : ∀ a, m a ≠ 0 → 1 ≤ a ∧ a + 1 ≤ e)
    (hk : ∑ a ∈ Finset.range e, a * m a = e * k) :
    k ≤ ∑ a ∈ Finset.range e, m a ∧ (k = ∑ a ∈ Finset.range e, m a → ∀ a, m a = 0)
      ∧ (k = 0 → ∀ a, m a = 0) := by
  have h1 : ∑ a ∈ Finset.range e, (a * m a + m a) ≤ ∑ a ∈ Finset.range e, e * m a := by
    apply Finset.sum_le_sum
    intro a _
    by_cases h : m a = 0
    · simp [h]
    · have h5 := (hm a h).2
      nlinarith
  have h2 : ∑ a ∈ Finset.range e, m a ≤ ∑ a ∈ Finset.range e, a * m a := by
    apply Finset.sum_le_sum
    intro a _
    by_cases h : m a = 0
    · simp [h]
    · have h5 := (hm a h).1
      nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hk] at h1
  rw [hk] at h2
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ a ∈ Finset.range e, m a := ⟨_, rfl⟩
  rw [← hM] at h1 h2 ⊢
  have hall : M = 0 → ∀ a, m a = 0 := by
    intro h0 a
    by_contra h
    have ha := (hm a h).2
    have h6 : m a ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    omega
  have hkM : k ≤ M := Nat.le_of_mul_le_mul_left (by omega : e * k ≤ e * M) (by omega)
  refine ⟨hkM, ?_, ?_⟩
  · intro h
    apply hall
    rw [h] at h1
    omega
  · intro h
    apply hall
    rw [h, mul_zero] at h2
    omega

theorem main : ∀ (c : ℕ) (lam : ℤ) (b : ℕ) (e : Fin b → ℕ) (m : Fin b → ℕ → ℕ) (m0 : ℕ), 2 ≤ c → IsCoprime lam (c : ℤ) → (∀ B, 2 ≤ e B ∧ Nat.Coprime (e B) c) → (∀ B a, m B a ≠ 0 → 1 ≤ a ∧ a + 1 ≤ e B) → (∀ B, e B ∣ ∑ a ∈ Finset.range (e B), a * m B a) → m0 + 1 ≤ c → m0 + ∑ B, ∑ a ∈ Finset.range (e B), m B a ≤ c → (lam : ZMod c) * ((m0 : ZMod c) + ∑ B, ∑ a ∈ Finset.range (e B), (1 - (a : ZMod c) * ((e B : ZMod c))⁻¹) * (m B a : ZMod c)) = 0 → m0 = 0 ∧ ∀ B a, m B a = 0 := by
  intro c lam b e m m0 hc hlam he hm hdvd hm0 hN hz
  obtain ⟨u, v, huv⟩ := hlam
  have hu : (u : ZMod c) * (lam : ZMod c) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod c) huv
    push_cast at h
    simpa using h
  have hz2 : (m0 : ZMod c) + ∑ B, ∑ a ∈ Finset.range (e B),
      (1 - (a : ZMod c) * ((e B : ZMod c))⁻¹) * (m B a : ZMod c) = 0 := by
    have h := congrArg (fun z => (u : ZMod c) * z) hz
    simp only [mul_zero, ← mul_assoc, hu, one_mul] at h
    exact h
  have hdvd' : ∀ B, ∃ k, ∑ a ∈ Finset.range (e B), a * m B a = e B * k := fun B => hdvd B
  choose k hk using hdvd'
  have hin := fun B => inner c (e B) (k B) (m B) (he B).2 (hk B)
  have hb := fun B => bnd (e B) (k B) (m B) (he B).1 (hm B) (hk B)
  rw [Finset.sum_congr rfl (fun B _ => hin B), Finset.sum_sub_distrib] at hz2
  have hcast : ((m0 + ∑ B, ∑ a ∈ Finset.range (e B), m B a : ℕ) : ZMod c)
      = ((∑ B, k B : ℕ) : ZMod c) := by
    push_cast at hz2 ⊢
    linear_combination hz2
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  have hKN : ∑ B, k B ≤ ∑ B, ∑ a ∈ Finset.range (e B), m B a :=
    Finset.sum_le_sum (fun B _ => (hb B).1)
  have hd : c ∣ (m0 + ∑ B, ∑ a ∈ Finset.range (e B), m B a) - ∑ B, k B :=
    (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
  have hall : ∀ B a, m B a = 0 := by
    by_cases h0 : (m0 + ∑ B, ∑ a ∈ Finset.range (e B), m B a) - ∑ B, k B = 0
    · have hKe : ∑ B, k B = ∑ B, ∑ a ∈ Finset.range (e B), m B a := by omega
      have h7 := (Finset.sum_eq_sum_iff_of_le (fun B _ => (hb B).1)).1 hKe
      intro B
      exact (hb B).2.1 (h7 B (Finset.mem_univ B))
    · have h8 := Nat.le_of_dvd (by omega) hd
      have hK0 : ∑ B, k B = 0 := by omega
      have h7 := Finset.sum_eq_zero_iff.1 hK0
      intro B
      exact (hb B).2.2 (h7 B (Finset.mem_univ B))
  refine ⟨?_, hall⟩
  have hN0 : ∑ B, ∑ a ∈ Finset.range (e B), m B a = 0 :=
    Finset.sum_eq_zero (fun B _ => Finset.sum_eq_zero (fun a _ => hall B a))
  have hK0 : ∑ B, k B = 0 := by omega
  rw [hN0, hK0] at hd
  exact Nat.eq_zero_of_dvd_of_lt hd (by omega)

end PEqualNP.Outside.L_gct_135

theorem PEqualNP.Outside.L_gct_135 : ∀ (c : ℕ) (lam : ℤ) (b : ℕ) (e : Fin b → ℕ) (m : Fin b → ℕ → ℕ) (m0 : ℕ), 2 ≤ c → IsCoprime lam (c : ℤ) → (∀ B, 2 ≤ e B ∧ Nat.Coprime (e B) c) → (∀ B a, m B a ≠ 0 → 1 ≤ a ∧ a + 1 ≤ e B) → (∀ B, e B ∣ ∑ a ∈ Finset.range (e B), a * m B a) → m0 + 1 ≤ c → m0 + ∑ B, ∑ a ∈ Finset.range (e B), m B a ≤ c → (lam : ZMod c) * ((m0 : ZMod c) + ∑ B, ∑ a ∈ Finset.range (e B), (1 - (a : ZMod c) * ((e B : ZMod c))⁻¹) * (m B a : ZMod c)) = 0 → m0 = 0 ∧ ∀ B a, m B a = 0 :=
  PEqualNP.Outside.L_gct_135.main
