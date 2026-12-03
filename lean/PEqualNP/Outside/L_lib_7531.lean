import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace PEqualNP.Outside.L_lib_7531_aux

lemma prime_card {α : Type} [Fintype α] [DecidableEq α]
    (p : ℕ) (hp : p.Prime) (τ : Equiv.Perm α)
    (ht : τ ^ p = 1) (hf : ∀ x, τ x ≠ x) : p ∣ Fintype.card α := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : τ.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact hf x
  rw [← Finset.card_univ, ← hs, ← τ.sum_cycleType,
    Equiv.Perm.cycleType_of_pow_prime_eq_one ht, Multiset.sum_replicate]
  exact dvd_mul_left p _

end PEqualNP.Outside.L_lib_7531_aux

open PEqualNP.Outside.L_lib_7531_aux in
theorem PEqualNP.Outside.L_lib_7531 : ∀ (p n l : ℕ), Nat.Prime p →
  ∀ (adj : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)),
    (∀ u v : Fin n, adj (σ u) (σ v) = adj u v) →
    σ ^ p = 1 →
    (∀ u : Fin n, σ u ≠ u) →
    p ∣ (Finset.univ.filter (fun w : Fin (l + 1) → Fin n =>
      ∀ i : Fin (l + 1), adj (w i) (w (i + 1)) = true ∧ w (i + 1 + 1) ≠ w i)).card := by
  classical
  intro p n l hp adj σ hadj hpow hfree
  let P : (Fin (l + 1) → Fin n) → Prop := fun w =>
    ∀ i : Fin (l + 1), adj (w i) (w (i + 1)) = true ∧ w (i + 1 + 1) ≠ w i
  let e : Equiv.Perm (Fin (l + 1) → Fin n) := Equiv.piCongrRight (fun _ => σ)
  have he (w) : P (e w) ↔ P w := by
    change (∀ i : Fin (l + 1), adj (σ (w i)) (σ (w (i + 1))) = true ∧
      σ (w (i + 1 + 1)) ≠ σ (w i)) ↔ _
    simp only [hadj, ne_eq, σ.injective.eq_iff]
    rfl
  let τ : Equiv.Perm {w // P w} := e.subtypePerm he
  have hv (k : ℕ) (w : {w // P w}) (i : Fin (l + 1)) :
      ((τ ^ k) w).val i = (σ ^ k) (w.val i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      change σ (((τ ^ k) w).val i) = σ ((σ ^ k) (w.val i))
      rw [ih]
  have ht : τ ^ p = 1 := by
    apply Equiv.ext
    intro w
    apply Subtype.ext
    funext i
    change ((τ ^ p) w).val i = w.val i
    rw [hv, hpow]
    rfl
  have hf : ∀ w, τ w ≠ w := by
    intro w hw
    have hi := congrArg (fun z : {w // P w} => z.val (0 : Fin (l + 1))) hw
    exact hfree _ hi
  simpa only [Fintype.card_subtype] using prime_card p hp τ ht hf
