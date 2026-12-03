import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7663 : ((∀ n0 n1 n2 : ℕ,
  let s : ℕ := n0 + n1 + n2;
  s ^ 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) ∧
  (¬ (3 ∣ s) → s ^ 2 + 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2))) ∧
(let e : ZMod 3 → Fin 3 → ℤ := fun c k =>
    if k.val = ZMod.val c then (2 : ℤ) else -1;
  ∀ (n : ℕ) (S : Finset (Fin n)) (c : Fin n → ZMod 3),
    ¬ (3 ∣ S.card) →
    (6 : ℤ) ≤ (Finset.univ : Finset (Fin 3)).sum (fun k =>
      let vk : ℤ := S.sum (fun v => e (c v) k);
      vk * vk))) := by
  have h1 : ∀ n0 n1 n2 : ℕ,
      let s : ℕ := n0 + n1 + n2;
      s ^ 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) ∧
      (¬ (3 ∣ s) → s ^ 2 + 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2)) := by
    intro n0 n1 n2
    dsimp only
    have hid : 3 * ((n0 : ℤ) ^ 2 + (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2) -
        ((n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ)) ^ 2 =
        ((n0 : ℤ) - (n1 : ℤ)) ^ 2 + ((n1 : ℤ) - (n2 : ℤ)) ^ 2 + ((n2 : ℤ) - (n0 : ℤ)) ^ 2 := by
      ring
    have hsq0 : 0 ≤ ((n0 : ℤ) - (n1 : ℤ)) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ ((n1 : ℤ) - (n2 : ℤ)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ ((n2 : ℤ) - (n0 : ℤ)) ^ 2 := sq_nonneg _
    have hnz_sq : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := by
      intro x hx
      rcases (by omega : x ≤ -1 ∨ 1 ≤ x) with h | h <;> nlinarith
    constructor
    · have hle_z : ((n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ)) ^ 2 ≤
          3 * ((n0 : ℤ) ^ 2 + (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2) := by linarith
      exact_mod_cast hle_z
    · intro hndiv
      have hge2 : 2 ≤ ((n0 : ℤ) - (n1 : ℤ)) ^ 2 + ((n1 : ℤ) - (n2 : ℤ)) ^ 2 +
          ((n2 : ℤ) - (n0 : ℤ)) ^ 2 := by
        by_cases h01 : n0 = n1
        · have h12 : n1 ≠ n2 := by
            intro h12
            exact hndiv ⟨n0, by omega⟩
          have hbd : (n1 : ℤ) - (n2 : ℤ) ≠ 0 := by omega
          have hda : (n2 : ℤ) - (n0 : ℤ) ≠ 0 := by omega
          have hbds := hnz_sq ((n1 : ℤ) - (n2 : ℤ)) hbd
          have hdas := hnz_sq ((n2 : ℤ) - (n0 : ℤ)) hda
          linarith
        · have hab : (n0 : ℤ) - (n1 : ℤ) ≠ 0 := by omega
          have habs := hnz_sq ((n0 : ℤ) - (n1 : ℤ)) hab
          by_cases h12 : n1 = n2
          · have hda : (n2 : ℤ) - (n0 : ℤ) ≠ 0 := by omega
            have hdas := hnz_sq ((n2 : ℤ) - (n0 : ℤ)) hda
            linarith
          · have hbd : (n1 : ℤ) - (n2 : ℤ) ≠ 0 := by omega
            have hbds := hnz_sq ((n1 : ℤ) - (n2 : ℤ)) hbd
            linarith
      have hle_z : ((n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ)) ^ 2 + 2 ≤
          3 * ((n0 : ℤ) ^ 2 + (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2) := by linarith
      exact_mod_cast hle_z
  refine ⟨h1, ?_⟩
  intro e n S c hndiv
  let f0 : Fin n → ℕ := fun v => if (0 : ℕ) = ZMod.val (c v) then 1 else 0
  let f1 : Fin n → ℕ := fun v => if (1 : ℕ) = ZMod.val (c v) then 1 else 0
  let f2 : Fin n → ℕ := fun v => if (2 : ℕ) = ZMod.val (c v) then 1 else 0
  let n0 : ℕ := S.sum f0
  let n1 : ℕ := S.sum f1
  let n2 : ℕ := S.sum f2
  have hcard : n0 + n1 + n2 = S.card := by
    change S.sum f0 + S.sum f1 + S.sum f2 = S.card
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hv : ZMod.val (c v) < 3 := ZMod.val_lt (c v)
    change (if (0 : ℕ) = ZMod.val (c v) then 1 else 0) +
      (if (1 : ℕ) = ZMod.val (c v) then 1 else 0) +
      (if (2 : ℕ) = ZMod.val (c v) then 1 else 0) = 1
    rcases (by omega : ZMod.val (c v) = 0 ∨ ZMod.val (c v) = 1 ∨ ZMod.val (c v) = 2) with h | h | h <;> simp [h]
  have hv0 : S.sum (fun v => e (c v) 0) = 3 * (n0 : ℤ) - (S.card : ℤ) := by
    have hpt : ∀ v ∈ S, e (c v) 0 = 3 * ((f0 v : ℕ) : ℤ) - 1 := by
      intro v _
      change (if (0 : ℕ) = ZMod.val (c v) then (2 : ℤ) else -1) =
        3 * ((if (0 : ℕ) = ZMod.val (c v) then (1 : ℕ) else 0 : ℕ) : ℤ) - 1
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    simp [n0]
  have hv1 : S.sum (fun v => e (c v) 1) = 3 * (n1 : ℤ) - (S.card : ℤ) := by
    have hpt : ∀ v ∈ S, e (c v) 1 = 3 * ((f1 v : ℕ) : ℤ) - 1 := by
      intro v _
      change (if (1 : ℕ) = ZMod.val (c v) then (2 : ℤ) else -1) =
        3 * ((if (1 : ℕ) = ZMod.val (c v) then (1 : ℕ) else 0 : ℕ) : ℤ) - 1
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    simp [n1]
  have hv2 : S.sum (fun v => e (c v) 2) = 3 * (n2 : ℤ) - (S.card : ℤ) := by
    have hpt : ∀ v ∈ S, e (c v) 2 = 3 * ((f2 v : ℕ) : ℤ) - 1 := by
      intro v _
      change (if (2 : ℕ) = ZMod.val (c v) then (2 : ℤ) else -1) =
        3 * ((if (2 : ℕ) = ZMod.val (c v) then (1 : ℕ) else 0 : ℕ) : ℤ) - 1
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
    simp [n2]
  rw [Fin.sum_univ_three]
  dsimp only
  rw [hv0, hv1, hv2]
  have hndiv' : ¬ (3 ∣ n0 + n1 + n2) := by rwa [hcard]
  have hquad_nat : (n0 + n1 + n2) ^ 2 + 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) :=
    (h1 n0 n1 n2).2 hndiv'
  have hquad_int : ((n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ)) ^ 2 + 2 ≤
      3 * ((n0 : ℤ) ^ 2 + (n1 : ℤ) ^ 2 + (n2 : ℤ) ^ 2) := by
    exact_mod_cast hquad_nat
  have hcard_int : (S.card : ℤ) = (n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ) := by
    exact_mod_cast hcard.symm
  rw [hcard_int]
  nlinarith
