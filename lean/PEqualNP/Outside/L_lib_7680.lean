import Mathlib

namespace PEqualNP.Outside.L_lib_7680

open Finset

private def weight {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℤ :=
  if adj u v = true then 1 else 0

private def edges {n : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, weight adj u v

private theorem sumWeight {n : ℕ} (adj : Fin n → Fin n → Bool)
    (S : Finset (Fin n)) (v : Fin n) :
    ∑ u ∈ S, weight adj u v = ((S.filter (fun u => adj u v = true)).card : ℤ) := by
  simp [weight]

private theorem edgeStep {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hs : ∀ u v, adj u v = adj v u) (hd : ∀ u, adj u u = false)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    edges adj (insert v S) = edges adj S + 2 * ((S.filter (fun u => adj u v = true)).card : ℤ) := by
  have hsym (u : Fin n) : weight adj v u = weight adj u v := by simp [weight, hs v u]
  simp only [edges, Finset.sum_insert hv, Finset.sum_add_distrib]
  rw [show weight adj v v = 0 by simp [weight, hd], zero_add]
  simp_rw [hsym]
  rw [sumWeight]
  ring

private theorem maskSum {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℤ) :
    (∑ u, (if u ∈ S then f u else 0)) = ∑ u ∈ S, f u := by
  rw [Finset.sum_ite]
  simp

private theorem spectral {n d q : ℕ} (L : ℤ) (adj : Fin n → Fin n → Bool)
    (hs : ∀ u v, adj u v = adj v u)
    (hr : ∀ u, (univ.filter (fun v => adj u v = true)).card = d)
    (hb : ∀ x : Fin n → ℤ, (∑ u, x u) = 0 →
      (q : ℤ) * (∑ u, ∑ v, if adj u v = true then x u * x v else 0) ≤
        L * (∑ u, x u * x u))
    (hn : 0 < n) (S : Finset (Fin n)) :
    (n : ℤ) * q * edges adj S ≤ ((q : ℤ) * d - L) * (S.card : ℤ)^2 +
      L * n * S.card := by
  let N : ℤ := n
  let M : ℤ := S.card
  let W := weight adj
  let B (u : Fin n) := ∑ v ∈ S, W u v
  let x (u : Fin n) : ℤ := (if u ∈ S then N else 0) - M
  have hrow (u : Fin n) : ∑ v, W u v = (d : ℤ) := by
    change (∑ v, weight adj u v) = _
    simp [weight, hr]
  have hcol (v : Fin n) : ∑ u, W u v = (d : ℤ) := by
    calc
      (∑ u, W u v) = ∑ u, W v u := by
        apply Finset.sum_congr rfl
        intro u _
        simp [W, weight, hs u v]
      _ = _ := hrow v
  have hB : ∑ u, B u = M * d := by
    change (∑ u, ∑ v ∈ S, W u v) = _
    rw [Finset.sum_comm]
    simp [hcol, M]
  have hx : ∑ u, x u = 0 := by
    simp [x, Finset.sum_sub_distrib, N, M, mul_comm]
  have hinner (u : Fin n) :
      (∑ v, W u v * x v) = N * B u - M * d := by
    calc
      (∑ v, W u v * x v) =
          ∑ v, (N * (if v ∈ S then W u v else 0) - M * W u v) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ S <;> simp [x, hv] <;> ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, maskSum, hrow, B]
  have hquad :
      (∑ u, ∑ v, if adj u v = true then x u * x v else 0) =
        N * (N * edges adj S - M * M * d) := by
    calc
      _ = ∑ u, x u * (∑ v, W u v * x v) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : adj u v = true <;> simp [W, weight, h]
      _ = ∑ u, (N * N * (if u ∈ S then B u else 0) -
          N * M * d * (if u ∈ S then 1 else 0) -
          M * N * B u + M * M * d) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [hinner]
        by_cases hu : u ∈ S <;> simp [x, hu] <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          maskSum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hB]
        change N * N * edges adj S - N * M * d * (M * 1) -
          M * N * (M * d) + M * M * (N * d) = _
        ring
  have hnorm : (∑ u, x u * x u) = N * (N * M - M * M) := by
    calc
      _ = ∑ u, ((N * N - 2 * N * M) * (if u ∈ S then 1 else 0) + M * M) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u ∈ S <;> simp [x, hu] <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, maskSum, Finset.sum_const,
          nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        change (N * N - 2 * N * M) * (M * 1) + M * (N * M) = _
        ring
  have h := hb x hx
  rw [hquad, hnorm] at h
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have hc : N * ((q : ℤ) * (N * edges adj S - M * M * d)) ≤
      N * (L * (N * M - M * M)) := by
    convert h using 1 <;> ring
  have hc' := le_of_mul_le_mul_left hc hN
  change N * q * edges adj S ≤ ((q : ℤ) * d - L) * M^2 + L * N * M
  linarith only [hc']

end PEqualNP.Outside.L_lib_7680

theorem PEqualNP.Outside.L_lib_7680 :
    ∀ (n d q k K : ℕ) (L : ℤ) (adj : Fin n → Fin n → Bool) (T : ℕ → Finset (Fin n)),
      (∀ u v : Fin n, adj u v = adj v u) →
      (∀ u : Fin n, adj u u = false) →
      (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
      (∀ x : Fin n → ℤ, (Finset.univ : Finset (Fin n)).sum x = 0 →
        (q : ℤ) * (Finset.univ : Finset (Fin n)).sum (fun u =>
          (Finset.univ : Finset (Fin n)).sum (fun v =>
            if adj u v = true then x u * x v else (0 : ℤ))) ≤
        L * (Finset.univ : Finset (Fin n)).sum (fun u => x u * x u)) →
      (∀ i : ℕ, i < k → ∃ v : Fin n,
        v ∉ T i ∧ T (i + 1) = insert v (T i) ∧
        2 ≤ ((T i).filter (fun u => adj u v = true)).card) →
      (T 0).card ≤ K → K ≤ (T k).card →
      ((4 : ℤ) * (q : ℤ) - L) * (n : ℤ) * (K : ℤ) ≤
        ((q : ℤ) * (d : ℤ) - L) * ((K : ℤ) * (K : ℤ)) +
          4 * (n : ℤ) * (q : ℤ) * ((T 0).card : ℤ) := by
  intro n d q k K L adj T hs hd hr hb ht hK₀ hKk
  by_cases hn : n = 0
  · have hcard : (T k).card ≤ n := by simpa using Finset.card_le_univ (T k)
    have : K = 0 := by omega
    simp [hn, this]
  have grow (i : ℕ) (hi : i ≤ k) :
      (T i).card = (T 0).card + i ∧
        4 * (i : ℤ) ≤ L_lib_7680.edges adj (T i) := by
    induction i with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, mul_zero, true_and]
      unfold L_lib_7680.edges
      exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by
        unfold L_lib_7680.weight
        split <;> decide))
    | succ i ih =>
      obtain ⟨hc, he⟩ := ih (by omega)
      obtain ⟨v, hv, hvT, hvN⟩ := ht i (by omega)
      rw [hvT, Finset.card_insert_of_notMem hv, L_lib_7680.edgeStep adj hs hd _ _ hv]
      constructor
      · omega
      · have hvN' : (2 : ℤ) ≤ (((T i).filter (fun u => adj u v = true)).card : ℤ) := by
          exact_mod_cast hvN
        push_cast
        omega
  let j := K - (T 0).card
  have hk := (grow k le_rfl).1
  have hj : j ≤ k := by dsimp [j]; omega
  obtain ⟨hc, he⟩ := grow j hj
  have hcard : (T j).card = K := by rw [hc]; dsimp [j]; omega
  have hjK : (j : ℤ) + ((T 0).card : ℤ) = (K : ℤ) := by
    exact_mod_cast (show j + (T 0).card = K by dsimp [j]; omega)
  have hspec := L_lib_7680.spectral L adj hs hr hb (Nat.pos_of_ne_zero hn) (T j)
  rw [hcard] at hspec
  have he' : 4 * (K : ℤ) - 4 * ((T 0).card : ℤ) ≤ L_lib_7680.edges adj (T j) := by
    omega
  have hcombined := (mul_le_mul_of_nonneg_left he' (show 0 ≤ (n : ℤ) * q by positivity)).trans hspec
  linarith only [hcombined]
