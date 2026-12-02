import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7327_aux

theorem key {ι : Type*} [DecidableEq ι] (X Y : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, X i + ∑ k ∈ s, Y k * ∏ i ∈ s.erase k, X i ≤ ∏ i ∈ s, (X i + Y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∑ k ∈ s, Y k * ∏ i ∈ (insert a s).erase k, X i
        = X a * ∑ k ∈ s, Y k * ∏ i ∈ s.erase k, X i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hka : a ≠ k := fun h => ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hka,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, h1, Finset.prod_insert ha,
      Finset.prod_insert ha]
    have e : X a * ∏ i ∈ s, X i + (Y a * ∏ i ∈ s, X i + X a * ∑ k ∈ s, Y k * ∏ i ∈ s.erase k, X i)
        = X a * (∏ i ∈ s, X i + ∑ k ∈ s, Y k * ∏ i ∈ s.erase k, X i) + Y a * ∏ i ∈ s, X i := by
      ring
    rw [e, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) ih))

theorem decompA (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ) (h00 : A 0 0 = 1) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, A i (σ i)
      = ∑ e : Equiv.Perm (Fin n), (∏ i, A i.succ (e i).succ
          + ∑ k, A k.succ 0 * A 0 (e k).succ * ∏ i ∈ Finset.univ.erase k, A i.succ (e i).succ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have h0 : ∀ e : Equiv.Perm (Fin n),
      ∏ i, A i (Equiv.Perm.decomposeFin.symm (0, e) i) = ∏ i, A i.succ (e i).succ := by
    intro e
    rw [Fin.prod_univ_succ]
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ, h00]
  have h1 : ∀ e : Equiv.Perm (Fin n),
      ∑ j : Fin n, ∏ i, A i (Equiv.Perm.decomposeFin.symm (j.succ, e) i)
        = ∑ k, A k.succ 0 * A 0 (e k).succ * ∏ i ∈ Finset.univ.erase k, A i.succ (e i).succ := by
    intro e
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_right]
    rw [Finset.prod_congr rfl (g := fun i => A i.succ (e i).succ)]
    · ring
    · intro i hi
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact Fin.succ_ne_zero _
      · exact fun h => hik (e.injective (Fin.succ_injective _ h))
  rw [Finset.sum_comm, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun e _ => h0 e)
  · exact Finset.sum_congr rfl (fun e _ => h1 e)

end PEqualNP.Outside.L_lib_7327_aux

open PEqualNP.Outside.L_lib_7327_aux in
theorem PEqualNP.Outside.L_lib_7327 : ∀ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ),
  A 0 0 = 1 →
  let B : Fin n → Fin n → ℕ := fun i j => A i.succ j.succ + A i.succ 0 * A 0 j.succ
  let permA : ℕ := Finset.univ.sum (fun σ : Equiv.Perm (Fin (n + 1)) => Finset.univ.prod (fun i : Fin (n + 1) => A i (σ i)))
  let permB : ℕ := Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => B i (σ i)))
  permA ≤ permB ∧ (permB = 1 → permA = 1) := by
  intro n A h00 B permA permB
  have hA : permA = ∑ e : Equiv.Perm (Fin n), (∏ i, A i.succ (e i).succ
          + ∑ k, A k.succ 0 * A 0 (e k).succ * ∏ i ∈ Finset.univ.erase k, A i.succ (e i).succ) :=
    decompA n A h00
  have hB : permB = ∑ e : Equiv.Perm (Fin n),
      ∏ i, (A i.succ (e i).succ + A i.succ 0 * A 0 (e i).succ) := rfl
  have hle : permA ≤ permB := by
    rw [hA, hB]
    refine Finset.sum_le_sum (fun e _ => ?_)
    have := key (fun i => A i.succ (e i).succ) (fun i => A i.succ 0 * A 0 (e i).succ) Finset.univ
    simpa only using this
  refine ⟨hle, fun h1 => ?_⟩
  rcases Nat.lt_or_ge permA 1 with h | h
  swap
  · omega
  exfalso
  have h0 : permA = 0 := by omega
  rw [hA, Finset.sum_eq_zero_iff] at h0
  have hB1 : permB ≠ 0 := by omega
  rw [hB] at hB1 h1
  obtain ⟨e0, -, he0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB1
  have he0 := Finset.prod_ne_zero_iff.mp he0'
  have hTA := Nat.eq_zero_of_add_eq_zero (h0 e0 (Finset.mem_univ _))
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hTA.1
  have hY := Finset.sum_eq_zero_iff.mp hTA.2
  have hYk : A k.succ 0 * A 0 (e0 k).succ ≠ 0 := fun h =>
    he0 k (Finset.mem_univ _) (by simp [hk, h])
  have hk2 := hY k (Finset.mem_univ _)
  rcases Nat.mul_eq_zero.mp hk2 with h | h
  · exact hYk h
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.mp h
  have hlk : l ≠ k := Finset.ne_of_mem_erase hl
  have hYl : A l.succ 0 * A 0 (e0 l).succ ≠ 0 := fun h =>
    he0 l (Finset.mem_univ _) (by simp [hl0, h])
  obtain ⟨e', he'⟩ : ∃ e' : Equiv.Perm (Fin n), e' = e0 * Equiv.swap k l := ⟨_, rfl⟩
  have hne : e0 ≠ e' := by
    intro h
    have h2 : e0 k = e' k := by rw [h]
    rw [he', Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h2
    exact hlk (e0.injective h2).symm
  have hTB' : ∏ i, (A i.succ (e' i).succ + A i.succ 0 * A 0 (e' i).succ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨hk1, hk2⟩ := mul_ne_zero_iff.mp hYk
    obtain ⟨hl1, hl2⟩ := mul_ne_zero_iff.mp hYl
    by_cases hik : i = k
    · subst hik
      rw [he', Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact fun h => Nat.mul_ne_zero hk1 hl2 (Nat.eq_zero_of_add_eq_zero h).2
    by_cases hil : i = l
    · subst hil
      rw [he', Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact fun h => Nat.mul_ne_zero hl1 hk2 (Nat.eq_zero_of_add_eq_zero h).2
    · rw [he', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik hil]
      exact he0 i (Finset.mem_univ _)
  have hsub : ∑ e ∈ ({e0, e'} : Finset (Equiv.Perm (Fin n))),
      ∏ i, (A i.succ (e i).succ + A i.succ 0 * A 0 (e i).succ)
      ≤ ∑ e : Equiv.Perm (Fin n), ∏ i, (A i.succ (e i).succ + A i.succ 0 * A 0 (e i).succ) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at hsub
  omega
