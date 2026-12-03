import Mathlib

open Finset

namespace PEqualNP.Outside.L_lib_7552

lemma telescope {α R : Type*} [LinearOrder α] [CommRing R]
    (s : Finset α) (f g c : α → R) (k : R) (h : ∀ i, f i - g i = k * c i) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      k * ∑ i ∈ s, c i * (∏ u ∈ s.filter (· < i), f u) * (∏ v ∈ s.filter (i < ·), g v) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha' : a ∉ s := fun hm => (lt_irrefl a) (ha a hm)
    have hp : (insert a s).filter (· < a) = s := by
      ext x
      simp [eq_comm (a := x) (b := a)]
      aesop
    have hs : (insert a s).filter (a < ·) = ∅ := by
      ext x
      simp only [mem_filter, mem_insert, notMem_empty, iff_false]
      rintro ⟨rfl | hx, hh⟩
      · exact (lt_irrefl _) hh
      · exact (not_lt_of_ge (ha x hx).le) hh
    have he : ∀ i ∈ s,
        c i * (∏ u ∈ (insert a s).filter (· < i), f u) *
          (∏ v ∈ (insert a s).filter (i < ·), g v) =
        (c i * (∏ u ∈ s.filter (· < i), f u) * (∏ v ∈ s.filter (i < ·), g v)) * g a := by
      intro i hi
      simp only [Finset.filter_insert, ha i hi, not_lt_of_ge (ha i hi).le, ite_true, ite_false]
      rw [prod_insert (fun hm => ha' (mem_filter.mp hm).1)]
      ring
    rw [prod_insert ha', prod_insert ha', sum_insert ha', hp, hs, prod_empty, mul_one,
      sum_congr rfl he, ← sum_mul, mul_add, ← mul_assoc k _ (g a), ← ih]
    linear_combination (∏ i ∈ s, f i) * h a

end PEqualNP.Outside.L_lib_7552

theorem PEqualNP.Outside.L_lib_7552 :
    ∀ {R : Type} [CommRing R] (d : ℕ) (c b : Fin d → R) (t : R),
      2 * Finset.univ.prod (fun j : Fin d => c j * t + b j) =
        2 * (Finset.univ.sum (fun i : Fin d =>
          (Finset.univ.filter (fun j : Fin d => i < j)).sum (fun j =>
            c i * c j *
              (Finset.univ.filter (fun u : Fin d => u < i)).prod (fun u => c u * t + b u) *
              (Finset.univ.filter (fun v : Fin d => i < v ∧ v < j)).prod (fun v => b v - c v) *
              (Finset.univ.filter (fun w : Fin d => j < w)).prod (fun w => b w + c w)))) * (t ^ 2 - 1) +
        (t + 1) * Finset.univ.prod (fun j : Fin d => b j + c j) +
        (1 - t) * Finset.univ.prod (fun j : Fin d => b j - c j) := by
  intro R _ d c b t
  let U : Finset (Fin d) := univ
  let f := fun j => c j * t + b j
  let p := fun j => b j + c j
  let m := fun j => b j - c j
  let P := fun g : Fin d → R => ∏ j ∈ U, g j
  let A := fun (g : Fin d → R) j => ∏ u ∈ U.filter (· < j), g u
  let B := fun j => ∏ w ∈ U.filter (j < ·), p w
  let S := fun g => ∑ j ∈ U, c j * A g j * B j
  let F := fun i j => c i * c j * A f i *
    (∏ v ∈ U.filter (fun v => i < v ∧ v < j), m v) * B j
  let Q := ∑ i ∈ U, ∑ j ∈ U.filter (i < ·), F i j
  change 2 * P f = 2 * Q * (t ^ 2 - 1) + (t + 1) * P p + (1 - t) * P m
  have ht : P f - P p = (t - 1) * S f :=
    PEqualNP.Outside.L_lib_7552.telescope U f p c (t - 1) (fun j => by dsimp [f, p]; ring)
  have hm : P p - P m = 2 * S m := by
    have h := PEqualNP.Outside.L_lib_7552.telescope U m p c (-2) (fun j => by dsimp [m, p]; ring)
    change P m - P p = -2 * S m at h
    linear_combination -h
  have hq : S f - S m = (t + 1) * Q := by
    unfold S
    rw [← sum_sub_distrib]
    have hswap : Q = ∑ j ∈ U, ∑ i ∈ U.filter (· < j), F i j := by
      unfold Q
      simp only [sum_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    apply sum_congr rfl
    intro j _
    have hj : A f j - A m j = (t + 1) * ∑ i ∈ U.filter (· < j),
        c i * A f i * (∏ v ∈ U.filter (fun v => i < v ∧ v < j), m v) := by
      have h := PEqualNP.Outside.L_lib_7552.telescope (U.filter (· < j)) f m c
        (t + 1) (fun i => by dsimp [f, m]; ring)
      unfold A at *
      rw [h]
      congr 1
      apply sum_congr rfl
      intro i hi
      have hij := (mem_filter.mp hi).2
      have hpre : (U.filter (· < j)).filter (· < i) = U.filter (· < i) := by
        ext u
        simp only [mem_filter]
        exact ⟨fun ⟨⟨hu, _⟩, hui⟩ => ⟨hu, hui⟩,
          fun ⟨hu, hui⟩ => ⟨⟨hu, lt_trans hui hij⟩, hui⟩⟩
      rw [hpre, filter_filter]
      simp only [and_comm]
    calc
      _ = c j * (A f j - A m j) * B j := by ring
      _ = _ := by
        simp only [hj, mul_sum, sum_mul]
        apply sum_congr rfl
        intro i _
        dsimp [F]
        ring
  linear_combination 2 * ht - (t - 1) * hm + 2 * (t - 1) * hq
