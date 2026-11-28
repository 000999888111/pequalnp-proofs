import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1560

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def psi (W : Submodule F K) {j : ℕ} (u : Fin j → K) : (Fin j → W) →ₗ[F] K :=
  ∑ i, (LinearMap.mulLeft F (u i)).comp (W.subtype.comp (LinearMap.proj i))

theorem psi_apply (W : Submodule F K) {j : ℕ} (u : Fin j → K) (c : Fin j → W) :
    psi W u c = ∑ i, u i * (c i : K) := by
  simp [psi]

theorem build [Finite F] [FiniteDimensional F K] (W : Submodule F K) :
    ∀ j : ℕ, j * Module.finrank F W ≤ Module.finrank F K →
      ∃ u : Fin j → K, Function.Injective (psi W u) := by
  classical
  have : Finite K := Module.finite_of_finite F
  intro j
  induction j with
  | zero => intro _; exact ⟨Fin.elim0, fun a b _ => funext fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, hu⟩ := ih (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ j)) hj)
    let m : (Fin j → W) × {w : W // w ≠ 0} → K := fun p => psi W u p.1 / (p.2.1 : K)
    have hns : ¬ Function.Surjective m := by
      intro hs
      have h1 := Nat.card_le_card_of_surjective m hs
      have h2 : Nat.card {w : W // w ≠ 0} < Nat.card W := Finite.card_subtype_lt (x := 0) (by simp)
      have h3 : 0 < Nat.card W ^ j := pow_pos Nat.card_pos _
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin] at h1
      have h4 : Nat.card W ^ (j + 1) ≤ Nat.card K := by
        rw [Module.natCard_eq_pow_finrank (K := F) (V := W),
          Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.card_pos hj
      rw [pow_succ] at h4
      have := Nat.mul_lt_mul_of_pos_left h2 h3
      omega
    obtain ⟨a, ha⟩ := not_forall.mp hns
    refine ⟨Fin.cons a u, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [psi_apply, Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have ht : psi W u (Fin.tail c) = ∑ i : Fin j, u i * (c i.succ : K) := psi_apply W u _
    by_cases h0 : c 0 = 0
    · have h5 : Fin.tail c = 0 := hu (by rw [map_zero, ht]; simpa [h0] using hc)
      rw [← Fin.cons_self_tail c, h0, h5]
      funext i
      cases i using Fin.cases <;> simp
    · refine absurd ⟨(-Fin.tail c, ⟨c 0, h0⟩), ?_⟩ ha
      have hc0 : (c 0 : K) ≠ 0 := by simpa using h0
      simp only [m, map_neg, ht]
      rw [div_eq_iff hc0]
      linear_combination -hc

end PEqualNP.Outside.L_lib_1560

theorem PEqualNP.Outside.L_lib_1560 :
∀ (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (W : Submodule F K) (r : ℕ),
  (∃ u : Fin r → K, ∀ g : Fin r → (W →ₗ[F] F),
    ∃ f : K →ₗ[F] F, ∀ (j : Fin r) (w : W), f (u j * (w : K)) = g j w) ↔
    r * Module.finrank F W ≤ Module.finrank F K := by
  classical
  intro F K _ _ _ _ _ W r
  open PEqualNP.Outside.L_lib_1560 in
  constructor
  · rintro ⟨u, hu⟩
    have hinj : Function.Injective (psi W u) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext j
      refine (Module.forall_dual_apply_eq_zero_iff F (c j)).mp fun φ => ?_
      obtain ⟨f, hf⟩ := hu (Pi.single j φ)
      have := congrArg f hc
      rw [psi_apply, map_sum, map_zero] at this
      simp only [hf] at this
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at this
      simpa using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi_fintype] using this
  · intro h
    obtain ⟨u, hu⟩ := build W r h
    refine ⟨u, fun g => ?_⟩
    obtain ⟨h', hh'⟩ := (psi W u).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
    refine ⟨(∑ j, (g j).comp (LinearMap.proj j)).comp h', fun j w => ?_⟩
    have e : u j * (w : K) = psi W u (Pi.single j w) := by
      rw [psi_apply]
      simp [Pi.single_apply, apply_ite, Finset.sum_ite_eq']
    rw [e, LinearMap.comp_apply, ← LinearMap.comp_apply h' (psi W u), hh']
    simp [Pi.single_apply, apply_ite, Finset.sum_ite_eq']
