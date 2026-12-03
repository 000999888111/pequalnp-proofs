import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7542

private lemma sum_suffix_eq {R : Type} [CommRing R] (k : ℕ) (s : Fin (2 * k + 3) → R) :
    ∀ m : ℕ, (hm : m ≤ 2 * k + 1) →
      (Finset.univ.filter (fun t : Fin (2 * k + 2) => m ≤ t.val)).sum (fun t =>
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t)).prod
          (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => t < j)).prod
          (fun j => s (j.succ + 1) - s j.succ) *
        ((s 0 ^ 2 - 1) - (s t.succ ^ 2 - 1))) =
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => m ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ) *
      (s ⟨m + 1, by omega⟩ + (-1 : R) ^ (m + 1) * s 0) := by
  intro m hm
  have hdesc : ∀ d : ℕ, (hd : d ≤ 2 * k + 1) →
      let m := 2 * k + 1 - d
      (Finset.univ.filter (fun t : Fin (2 * k + 2) => m ≤ t.val)).sum (fun t =>
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t)).prod
          (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => t < j)).prod
          (fun j => s (j.succ + 1) - s j.succ) *
        ((s 0 ^ 2 - 1) - (s t.succ ^ 2 - 1))) =
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
      (Finset.univ.filter (fun j : Fin (2 * k + 2) => m ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ) *
      (s ⟨m + 1, by omega⟩ + (-1 : R) ^ (m + 1) * s 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      dsimp only
      set last : Fin (2 * k + 2) := ⟨2 * k + 1, by omega⟩
      have hfl : Finset.univ.filter (fun t : Fin (2 * k + 2) => 2 * k + 1 - 0 ≤ t.val) = {last} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, last]
        omega
      have hgt : Finset.univ.filter (fun j : Fin (2 * k + 2) => last < j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.lt_def, last]
        omega
      have hlt : Finset.univ.filter (fun j : Fin (2 * k + 2) => j < last) =
          Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < 2 * k + 1 - 0) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, last]; omega
      rw [hfl, Finset.sum_singleton, hgt, Finset.prod_empty, mul_one, Finset.prod_singleton, hlt]
      have hsucc : last.succ + 1 = (0 : Fin (2 * k + 3)) := by
        ext; simp [last, Fin.val_add]
      have hl : (⟨2 * k + 1 - 0 + 1, by omega⟩ : Fin (2 * k + 3)) = last.succ := by
        ext; simp [last]
      have heven : (-1 : R) ^ (2 * k + 1 - 0 + 1) = 1 := by
        have : 2 * k + 1 - 0 + 1 = 2 * (k + 1) := by omega
        rw [this, pow_mul]; norm_num
      rw [hsucc, hl, heven, one_mul]
      ring
    | succ d ih =>
      intro hd
      dsimp only
      set m0 : ℕ := 2 * k + 1 - (d + 1)
      set m1 : ℕ := 2 * k + 1 - d
      have hm1 : m1 = m0 + 1 := by omega
      set t0 : Fin (2 * k + 2) := ⟨m0, by omega⟩
      have hsplit : Finset.univ.filter (fun t : Fin (2 * k + 2) => m0 ≤ t.val) =
          insert t0 (Finset.univ.filter (fun t : Fin (2 * k + 2) => m1 ≤ t.val)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t0]
        omega
      have ht0_not : t0 ∉ Finset.univ.filter (fun t : Fin (2 * k + 2) => m1 ≤ t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t0]; omega
      rw [hsplit, Finset.sum_insert ht0_not, ih (by omega)]
      have hA : Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m1) =
          insert t0 (Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t0]
        omega
      have ht0_notA : t0 ∉ Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t0]; omega
      have hB : Finset.univ.filter (fun j : Fin (2 * k + 2) => m0 ≤ j.val) =
          insert t0 (Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val)) := hsplit
      have hlt0 : Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t0) =
          Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, t0]
      have hgt0 : Finset.univ.filter (fun j : Fin (2 * k + 2) => t0 < j) =
          Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, t0]; omega
      rw [hlt0, hgt0, hA, Finset.prod_insert ht0_notA, Finset.prod_insert ht0_not]
      have hs1 : t0.succ = (⟨m0 + 1, by omega⟩ : Fin (2 * k + 3)) := by ext; simp [t0]
      have hs2 : t0.succ + 1 = (⟨m1 + 1, by omega⟩ : Fin (2 * k + 3)) := by
        ext; simp [t0, Fin.val_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hpow : (-1 : R) ^ (m1 + 1) = -((-1 : R) ^ (m0 + 1)) := by
        rw [hm1, pow_succ]; ring
      have hpow2 : ((-1 : R) ^ (m0 + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have ht0val : t0.val = m0 := rfl
      change ((Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ)) * ((s 0 ^ 2 - 1) - (s t0.succ ^ 2 - 1)) +
        (((s t0.succ + (-1 : R) ^ (t0.val + 1) * s 0) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0)) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ)) * (s ⟨m1 + 1, by omega⟩ + (-1 : R) ^ (m1 + 1) * s 0) =
        ((Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
        ((s (t0.succ + 1) - s t0.succ) *
        (Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ))) * (s ⟨m0 + 1, by omega⟩ + (-1 : R) ^ (m0 + 1) * s 0)
      rw [hs2, hs1, ht0val, hpow]
      set P1 := (Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < m0)).prod
        (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0)
      set P2 := (Finset.univ.filter (fun j : Fin (2 * k + 2) => m1 ≤ j.val)).prod
        (fun j => s (j.succ + 1) - s j.succ)
      set u := s 0
      set x := s ⟨m0 + 1, by omega⟩
      set y := s ⟨m1 + 1, by omega⟩
      set e := (-1 : R) ^ (m0 + 1)
      have hcore : (u ^ 2 - 1) - (x ^ 2 - 1) + (x + e * u) * (y + -e * u) = (y - x) * (x + e * u) := by
        linear_combination -(u ^ 2) * hpow2
      calc P1 * P2 * ((u ^ 2 - 1) - (x ^ 2 - 1)) + (x + e * u) * P1 * P2 * (y + -e * u)
          = P1 * P2 * (((u ^ 2 - 1) - (x ^ 2 - 1)) + (x + e * u) * (y + -e * u)) := by ring
        _ = P1 * P2 * ((y - x) * (x + e * u)) := by rw [hcore]
        _ = P1 * ((y - x) * P2) * (x + e * u) := by ring
  have h1 := hdesc (2 * k + 1 - m) (by omega)
  have heq : 2 * k + 1 - (2 * k + 1 - m) = m := by omega
  simpa only [heq] using h1

end PEqualNP.Outside.L_lib_7542

theorem PEqualNP.Outside.L_lib_7542 :
    ∀ {R : Type} [CommRing R] (k : ℕ) (s : Fin (2 * k + 3) → R),
      Finset.univ.prod (fun i : Fin (2 * k + 3) => s (i + 1) - s i) =
        Finset.univ.sum (fun t : Fin (2 * k + 2) =>
          (Finset.univ.filter (fun j : Fin (2 * k + 2) => j < t)).prod
            (fun j => s j.succ + (-1 : R) ^ (j.val + 1) * s 0) *
          (Finset.univ.filter (fun j : Fin (2 * k + 2) => t < j)).prod
            (fun j => s (j.succ + 1) - s j.succ) *
          ((s 0 ^ 2 - 1) - (s t.succ ^ 2 - 1))) := by
  intro R _ k s
  have h0 := PEqualNP.Outside.L_lib_7542.sum_suffix_eq k s 0 (by omega)
  have hfull : Finset.univ.filter (fun t : Fin (2 * k + 2) => 0 ≤ t.val) = Finset.univ := by
    ext t; simp
  have hemp : Finset.univ.filter (fun j : Fin (2 * k + 2) => j.val < 0) = ∅ := by
    ext j; simp
  rw [hfull, hemp, Finset.prod_empty, one_mul] at h0
  rw [h0]
  have h1 : (⟨0 + 1, by omega⟩ : Fin (2 * k + 3)) = (0 : Fin (2 * k + 3)) + 1 := by
    ext; simp
  rw [h1, pow_one, neg_one_mul, ← sub_eq_add_neg, Fin.prod_univ_succ, mul_comm]
