import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity

namespace PEqualNP.Outside.L_lib_7377

private lemma leaf_dvd {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2) (a : Fin m → ℤ)
    (u : Fin n) (i : Fin m)
    (hi : (edge i).1 = u ∨ (edge i).2 = u)
    (huniq : ∀ j, a j ≠ 0 → ((edge j).1 = u ∨ (edge j).2 = u) → j = i)
    (hflow : (3 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun j =>
      (if (edge j).2 = u then a j else 0) - (if (edge j).1 = u then a j else 0))) :
    (3 : ℤ) ∣ a i := by
  let f : Fin m → ℤ := fun j =>
    (if (edge j).2 = u then a j else 0) - (if (edge j).1 = u then a j else 0)
  have hsum : (Finset.univ : Finset (Fin m)).sum f = f i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_cases hj : a j = 0
      · simp [f, hj]
      · have hsrc : (edge j).1 ≠ u := fun h => hji (huniq j hj (Or.inl h))
        have hdst : (edge j).2 ≠ u := fun h => hji (huniq j hj (Or.inr h))
        simp [f, hsrc, hdst]
    · simp
  change (3 : ℤ) ∣ Finset.univ.sum f at hflow
  rw [hsum] at hflow
  rcases hi with hsrc | hdst
  · have hdst : (edge i).2 ≠ u := fun h => hloop i (hsrc.trans h.symm)
    simpa [f, hsrc, hdst] using hflow
  · have hsrc : (edge i).1 ≠ u := fun h => hloop i (h.trans hdst.symm)
    simpa [f, hsrc, hdst] using hflow

private lemma dvd_sum_sq_sub {m : ℕ} (a : Fin m → ℤ) :
    (2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun i => a i ^ 2) -
      Finset.univ.sum a := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have hparity := Int.sq_emod_two (a i)
  omega

end PEqualNP.Outside.L_lib_7377

theorem PEqualNP.Outside.L_lib_7377 : ∀ (n m : ℕ) (edge : Fin m → Fin n × Fin n),
  (∀ i : Fin m, (edge i).1 ≠ (edge i).2) →
  (∀ S : Finset (Fin m), S.Nonempty → S.card ≤ 7 →
    ∃ u : Fin n, (S.filter (fun i => (edge i).1 = u ∨ (edge i).2 = u)).card = 1) →
  ∀ a : Fin m → ℤ,
    (∀ u : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun i =>
        (if (edge i).2 = u then a i else 0) - (if (edge i).1 = u then a i else 0))) →
    ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum a) →
    (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun i => (a i) ^ 2) := by
  intro n m edge hloop hleaf a hflow hodd
  by_contra! hsmall
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  have hmem (i : Fin m) : i ∈ S ↔ a i ≠ 0 := by
    simp [S]
  have hnonempty : S.Nonempty := by
    by_contra h
    have hz (i : Fin m) : a i = 0 := by
      by_contra hi
      exact h ⟨i, (hmem i).mpr hi⟩
    exact hodd (by simp only [hz, Finset.sum_const_zero, dvd_zero])
  have hnthree (i : Fin m) (hi : a i ≠ 0) : ¬ (3 : ℤ) ∣ a i := by
    have hle : a i ^ 2 ≤ Finset.univ.sum (fun j => a j ^ 2) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
    have hlt : a i ^ 2 < (3 : ℤ) ^ 2 := lt_of_le_of_lt hle hsmall
    obtain ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq' hlt (by decide)
    omega
  have hcard : 8 ≤ S.card := by
    by_contra! h
    obtain ⟨u, hu⟩ := hleaf S hnonempty (by omega)
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hu
    have himem : i ∈ S.filter (fun j => (edge j).1 = u ∨ (edge j).2 = u) := by
      rw [hi]
      exact Finset.mem_singleton_self i
    obtain ⟨hiS, hiu⟩ := Finset.mem_filter.mp himem
    apply hnthree i ((hmem i).mp hiS)
    refine PEqualNP.Outside.L_lib_7377.leaf_dvd edge hloop a u i
      hiu ?_ (hflow u)
    intro j hj hju
    have hjmem : j ∈ S.filter (fun k => (edge k).1 = u ∨ (edge k).2 = u) :=
      Finset.mem_filter.mpr ⟨(hmem j).mpr hj, hju⟩
    rw [hi] at hjmem
    exact Finset.mem_singleton.mp hjmem
  have hcount : (S.card : ℤ) ≤ Finset.univ.sum (fun i => a i ^ 2) := by
    calc
      (S.card : ℤ) = S.sum (fun _ => (1 : ℤ)) := by simp
      _ ≤ S.sum (fun i => a i ^ 2) := Finset.sum_le_sum fun i hi => by
        have hp : 0 < a i ^ 2 := sq_pos_of_ne_zero ((hmem i).mp hi)
        omega
      _ ≤ Finset.univ.sum (fun i => a i ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => sq_nonneg (a i))
  have hd := PEqualNP.Outside.L_lib_7377.dvd_sum_sq_sub a
  omega
