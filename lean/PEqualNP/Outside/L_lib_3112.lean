import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3112

private def nxt {q : ℕ} (hq : 0 < q) (i : Fin q) : Fin q :=
  ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩

private def prv {q : ℕ} (hq : 0 < q) (i : Fin q) : Fin q :=
  ⟨(i.val + q - 1) % q, Nat.mod_lt _ hq⟩

private lemma nxt_prv {q : ℕ} (hq : 0 < q) (i : Fin q) : nxt hq (prv hq i) = i := by
  apply Fin.ext
  simp only [nxt, prv]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0]
    have : (q - 1 + 1) % q = 0 := by
      have h1 : q - 1 + 1 = q := by omega
      rw [h1, Nat.mod_self]
    exact this
  · have h1 : (i.val + q - 1) % q = i.val - 1 := by
      have : i.val + q - 1 = (i.val - 1) + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma prv_nxt {q : ℕ} (hq : 0 < q) (i : Fin q) : prv hq (nxt hq i) = i := by
  apply Fin.ext
  simp only [nxt, prv]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = q
  · rw [hlast, Nat.mod_self]
    have h1 : (0 + q - 1) % q = q - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; omega
  · have h1 : (i.val + 1) % q = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + 1 + q - 1 = i.val + q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nxt_ne_self {q : ℕ} (hq : 2 ≤ q) (i : Fin q) : nxt (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nxt] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = q
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private def nxtEquiv {q : ℕ} (hq : 0 < q) : Equiv.Perm (Fin q) :=
  ⟨nxt hq, prv hq, prv_nxt hq, nxt_prv hq⟩

private def cutEdges {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => decide (π i ∈ S) ≠ decide (π (nxt hq i) ∈ S))

private def cutStarts {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => π i ∉ S ∧ π (nxt hq i) ∈ S)

private def cutEnds {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => π i ∈ S ∧ π (nxt hq i) ∉ S)

private lemma cutEdges_card_eq_two_mul_starts {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q))
    (S : Finset (Fin q)) : (cutEdges hq π S).card = 2 * (cutStarts hq π S).card := by
  have hunion : cutEdges hq π S = cutStarts hq π S ∪ cutEnds hq π S := by
    ext i
    simp only [cutEdges, cutStarts, cutEnds, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h1 : π i ∈ S <;> by_cases h2 : π (nxt hq i) ∈ S <;> simp [h1, h2]
  have hdisj : Disjoint (cutStarts hq π S) (cutEnds hq π S) := by
    rw [Finset.disjoint_left]
    intro i hs he
    simp only [cutStarts, cutEnds, Finset.mem_filter] at hs he
    exact hs.2.1 he.2.1
  have hse : (cutStarts hq π S).card = (cutEnds hq π S).card := by
    let f : Fin q → ℤ := fun i => if π i ∈ S then 1 else 0
    have hsum_eq : (∑ i : Fin q, f (nxt hq i)) = ∑ i : Fin q, f i :=
      Equiv.sum_comp (nxtEquiv hq) f
    have hzero : (∑ i : Fin q, (f (nxt hq i) - f i)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hsplit : (∑ i : Fin q, (f (nxt hq i) - f i)) =
        ((cutStarts hq π S).card : ℤ) - ((cutEnds hq π S).card : ℤ) := by
      have hterm : ∀ i : Fin q, f (nxt hq i) - f i =
          (if i ∈ cutStarts hq π S then (1 : ℤ) else 0) -
          (if i ∈ cutEnds hq π S then (1 : ℤ) else 0) := by
        intro i
        simp only [f, cutStarts, cutEnds, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : π i ∈ S <;> by_cases h2 : π (nxt hq i) ∈ S <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hse]
  omega

private lemma cutStarts_pos {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q))
    (S : Finset (Fin q)) (hpos : 0 < S.card) (hlt : S.card < q) :
    0 < (cutStarts hq π S).card := by
  by_contra h0
  have hemp : cutStarts hq π S = ∅ := Finset.card_eq_zero.mp (by omega)
  have hce : cutEdges hq π S = ∅ := by
    have hcard := cutEdges_card_eq_two_mul_starts hq π S
    rw [hemp, Finset.card_empty] at hcard
    exact Finset.card_eq_zero.mp (by omega)
  have hall : ∀ i : Fin q, (π i ∈ S) ↔ (π (nxt hq i) ∈ S) := by
    intro i
    have hnot : i ∉ cutEdges hq π S := by rw [hce]; exact Finset.notMem_empty i
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hnot
    by_cases h1 : π i ∈ S <;> by_cases h2 : π (nxt hq i) ∈ S <;> simp [h1, h2] at hnot ⊢
  have hconst : ∀ k : ℕ, (hk : k < q) → (π ⟨k, hk⟩ ∈ S ↔ π ⟨0, hq⟩ ∈ S) := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      have hk' : k < q := by omega
      have hstep := hall ⟨k, hk'⟩
      have hne : nxt hq ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        simp only [nxt]
        exact Nat.mod_eq_of_lt hk
      rw [hne] at hstep
      exact hstep.symm.trans (ih hk')
  by_cases h0in : π ⟨0, hq⟩ ∈ S
  · have hsub : Finset.univ ⊆ S := by
      intro x _
      have := (hconst (π.symm x).val (π.symm x).isLt).mpr h0in
      simpa using this
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  · have hS0 : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := (hconst (π.symm x).val (π.symm x).isLt).mp (by simpa using hx)
      exact h0in this
    rw [hS0] at hpos
    simp at hpos

private lemma cutEdges_card_ge_two {q : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin q))
    (S : Finset (Fin q)) (hpos : 0 < S.card) (hlt : S.card < q) :
    2 ≤ (cutEdges hq π S).card := by
  have h1 := cutEdges_card_eq_two_mul_starts hq π S
  have h2 := cutStarts_pos hq π S hpos hlt
  omega

private lemma card_sets_small_cut {q : ℕ} (hq : 0 < q) (R : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin q) =>
      (cutEdges hq (Equiv.refl (Fin q)) S).card ≤ R)).card ≤
      2 * ∑ j ∈ Finset.range (R + 1), q.choose j := by
  let Bad := Finset.univ.filter (fun S : Finset (Fin q) =>
    (cutEdges hq (Equiv.refl (Fin q)) S).card ≤ R)
  let Target := (Finset.univ : Finset Bool) ×ˢ
    (Finset.univ.filter (fun C : Finset (Fin q) => C.card ≤ R))
  have hinj : Set.InjOn (fun S : Finset (Fin q) =>
      (decide (⟨0, hq⟩ ∈ S), cutEdges hq (Equiv.refl (Fin q)) S)) Bad := by
    intro S1 _ S2 _ heq
    have h0 : decide (⟨0, hq⟩ ∈ S1) = decide (⟨0, hq⟩ ∈ S2) := congrArg Prod.fst heq
    have hc : cutEdges hq (Equiv.refl (Fin q)) S1 = cutEdges hq (Equiv.refl (Fin q)) S2 :=
      congrArg Prod.snd heq
    have hall : ∀ k : ℕ, (hk : k < q) → (⟨k, hk⟩ ∈ S1 ↔ ⟨k, hk⟩ ∈ S2) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [decide_eq_decide] using h0
      | succ k ih =>
        intro hk
        have hk' : k < q := by omega
        have hprev := ih hk'
        have hmem : (⟨k, hk'⟩ ∈ cutEdges hq (Equiv.refl (Fin q)) S1) ↔
            (⟨k, hk'⟩ ∈ cutEdges hq (Equiv.refl (Fin q)) S2) := by rw [hc]
        simp only [cutEdges, Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        have hne : nxt hq ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext; simp only [nxt]; exact Nat.mod_eq_of_lt hk
        rw [hne] at hmem
        by_cases h1 : (⟨k, hk'⟩ : Fin q) ∈ S1 <;> by_cases h2 : (⟨k + 1, hk⟩ : Fin q) ∈ S1 <;>
          by_cases h3 : (⟨k + 1, hk⟩ : Fin q) ∈ S2 <;> simp_all
    ext x
    exact hall x.val x.isLt
  have hmaps : ∀ S ∈ Bad, (decide (⟨0, hq⟩ ∈ S), cutEdges hq (Equiv.refl (Fin q)) S) ∈ Target := by
    intro S hS
    simp only [Bad, Target, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hS ⊢
    exact hS
  have hle : Bad.card ≤ Target.card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hTcard : Target.card =
      2 * (Finset.univ.filter (fun C : Finset (Fin q) => C.card ≤ R)).card := by
    simp [Target, Finset.card_product]
  have hCcard : (Finset.univ.filter (fun C : Finset (Fin q) => C.card ≤ R)).card =
      ∑ j ∈ Finset.range (R + 1), q.choose j := by
    have hbi : Finset.univ.filter (fun C : Finset (Fin q) => C.card ≤ R) =
        (Finset.range (R + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h; exact ⟨C.card, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hTcard, hCcard] at hle
  exact hle

private lemma sum_choose_chernoff {q R : ℕ} (hR : R ≤ q) :
    (∑ j ∈ Finset.range (R + 1), q.choose j) * 16 ^ (q - R) ≤ 17 ^ q := by
  have h1 : (∑ j ∈ Finset.range (R + 1), q.choose j) * 16 ^ (q - R) =
      ∑ j ∈ Finset.range (R + 1), q.choose j * 16 ^ (q - R) := by
    rw [Finset.sum_mul]
  rw [h1]
  have h2 : (∑ j ∈ Finset.range (R + 1), q.choose j * 16 ^ (q - R)) ≤
      ∑ j ∈ Finset.range (R + 1), q.choose j * 16 ^ (q - j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : (∑ j ∈ Finset.range (R + 1), q.choose j * 16 ^ (q - j)) ≤
      ∑ j ∈ Finset.range (q + 1), q.choose j * 16 ^ (q - j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h4 : (∑ j ∈ Finset.range (q + 1), q.choose j * 16 ^ (q - j)) = 17 ^ q := by
    have hb := add_pow (1 : ℕ) 16 q
    simp only [one_pow, one_mul] at hb
    have h17 : (1 : ℕ) + 16 = 17 := rfl
    rw [h17] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
  omega

private lemma choose_mul_sub {a b : ℕ} (hb : b ≤ a) :
    (a + 1).choose b * (a + 1 - b) = (a + 1) * a.choose b := by
  have h := Nat.add_one_mul_choose_eq a (a - b)
  have h1 : a - b + 1 = a + 1 - b := by omega
  rw [h1, Nat.choose_symm hb, Nat.choose_symm (show b ≤ a + 1 by omega)] at h
  linarith

private lemma choose_3t_ge {t : ℕ} (ht : 1 ≤ t) : 3 * 4 ^ (t - 1) ≤ (3 * t).choose t := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have ih' := ih (by omega)
      have hstep : 4 * (3 * (m + 1)).choose (m + 1) ≤ (3 * (m + 2)).choose (m + 2) := by
        have h1 : (3 * (m + 2)).choose (m + 2) * (m + 2) =
            (3 * m + 6) * (3 * m + 5).choose (m + 1) := by
          have := Nat.add_one_mul_choose_eq (3 * m + 5) (m + 1)
          have heq1 : 3 * m + 5 + 1 = 3 * (m + 2) := by omega
          have heq2 : m + 1 + 1 = m + 2 := by omega
          rw [heq1, heq2] at this
          linarith
        have h2 : (3 * m + 5).choose (m + 1) * (2 * m + 4) =
            (3 * m + 5) * (3 * m + 4).choose (m + 1) := by
          have := choose_mul_sub (a := 3 * m + 4) (b := m + 1) (by omega)
          have heq1 : 3 * m + 4 + 1 = 3 * m + 5 := by omega
          have heq2 : 3 * m + 4 + 1 - (m + 1) = 2 * m + 4 := by omega
          rw [heq1, heq2] at this
          linarith
        have h3 : (3 * m + 4).choose (m + 1) * (2 * m + 3) =
            (3 * m + 4) * (3 * (m + 1)).choose (m + 1) := by
          have := choose_mul_sub (a := 3 * m + 3) (b := m + 1) (by omega)
          have heq1 : 3 * m + 3 + 1 = 3 * m + 4 := by omega
          have heq2 : 3 * m + 3 + 1 - (m + 1) = 2 * m + 3 := by omega
          have heq3 : 3 * m + 3 = 3 * (m + 1) := by omega
          rw [heq1, heq2, heq3] at this
          linarith
        have hprod : (3 * (m + 2)).choose (m + 2) * ((m + 2) * (2 * m + 4) * (2 * m + 3)) =
            (3 * m + 6) * (3 * m + 5) * (3 * m + 4) * (3 * (m + 1)).choose (m + 1) := by
          calc (3 * (m + 2)).choose (m + 2) * ((m + 2) * (2 * m + 4) * (2 * m + 3))
              = ((3 * (m + 2)).choose (m + 2) * (m + 2)) * (2 * m + 4) * (2 * m + 3) := by ring
            _ = (3 * m + 6) * ((3 * m + 5).choose (m + 1) * (2 * m + 4)) * (2 * m + 3) := by
                rw [h1]; ring
            _ = (3 * m + 6) * (3 * m + 5) * ((3 * m + 4).choose (m + 1) * (2 * m + 3)) := by
                rw [h2]; ring
            _ = (3 * m + 6) * (3 * m + 5) * (3 * m + 4) * (3 * (m + 1)).choose (m + 1) := by
                rw [h3]; ring
        have hineq : 4 * ((m + 2) * (2 * m + 4) * (2 * m + 3)) ≤
            (3 * m + 6) * (3 * m + 5) * (3 * m + 4) := by
          have : 4 * ((m + 2) * (2 * m + 4) * (2 * m + 3)) + (11 * m ^ 3 + 47 * m ^ 2 + 62 * m + 24) =
              (3 * m + 6) * (3 * m + 5) * (3 * m + 4) := by ring
          omega
        have hpos : 0 < (m + 2) * (2 * m + 4) * (2 * m + 3) := by positivity
        nlinarith
      have hpow : 3 * 4 ^ (m + 2 - 1) = 4 * (3 * 4 ^ (m + 1 - 1)) := by
        have : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      change 3 * 4 ^ (m + 2 - 1) ≤ (3 * (m + 2)).choose (m + 2)
      rw [hpow]
      omega

private lemma choose_mono_half {q a b : ℕ} (hab : a ≤ b) (hb : b ≤ q / 2) :
    q.choose a ≤ q.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have hk : k ≤ q / 2 := by omega
    have hstep : q.choose k ≤ q.choose (k + 1) := by
      have h := Nat.choose_succ_right_eq q k
      have hle : k + 1 ≤ q - k := by omega
      nlinarith
    exact le_trans (ih hk) hstep

private lemma choose_ge_third {q k : ℕ} (hq : 3 ≤ q) (hlo : q ≤ 3 * k) (hhi : 3 * k ≤ 2 * q) :
    (3 * (q / 3)).choose (q / 3) ≤ q.choose k := by
  have hq3 : q / 3 ≤ k := by omega
  have hkq : k ≤ q - q / 3 := by omega
  have hsym : q.choose (q / 3) ≤ q.choose k := by
    by_cases hhalf : k ≤ q / 2
    · exact choose_mono_half hq3 hhalf
    · have h1 : q - k ≤ q / 2 := by omega
      have h2 : q / 3 ≤ q - k := by omega
      rw [← Nat.choose_symm (by omega : k ≤ q)]
      exact choose_mono_half h2 h1
  have hmono : (3 * (q / 3)).choose (q / 3) ≤ q.choose (q / 3) :=
    Nat.choose_le_choose (q / 3) (by omega)
  exact le_trans hmono hsym

private lemma pow_bound_128 {q : ℕ} (hq : 128 ≤ q) :
    2 ^ 64 * q ^ 12 < 7 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 12 < 7 * k ^ 12 := by
      have h1 : 8 * (k + 1) ≤ 9 * k := by omega
      have h2 : (8 * (k + 1)) ^ 12 ≤ (9 * k) ^ 12 := Nat.pow_le_pow_left h1 12
      rw [mul_pow, mul_pow] at h2
      have h3 : (9 : ℕ) ^ 12 < 7 * 8 ^ 12 := by norm_num
      have hkpos : 0 < k ^ 12 := by positivity
      have h4 : 9 ^ 12 * k ^ 12 < 7 * 8 ^ 12 * k ^ 12 := Nat.mul_lt_mul_of_pos_right h3 hkpos
      have h5 : 8 ^ 12 * (k + 1) ^ 12 < 8 ^ 12 * (7 * k ^ 12) := by linarith
      exact Nat.lt_of_mul_lt_mul_left h5
    calc 2 ^ 64 * (k + 1) ^ 12
        < 2 ^ 64 * (7 * k ^ 12) := Nat.mul_lt_mul_of_pos_left hstep (by positivity)
      _ = 7 * (2 ^ 64 * k ^ 12) := by ring
      _ < 7 * 7 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 7 ^ (k + 1) := by rw [pow_succ']

private lemma chernoff_beats_choose {q : ℕ} (hq : 128 ≤ q) :
    q * (2 * 17 ^ q) ^ 2 < 16 ^ (2 * (q - 2 * (q / 64))) * (3 * 4 ^ (q / 3 - 1)) := by
  let E := 8 * q - 16 * (q / 64) + 2 * (q / 3) - 2
  have h16 : 16 ^ (2 * (q - 2 * (q / 64))) * (3 * 4 ^ (q / 3 - 1)) = 3 * 2 ^ E := by
    have h1 : (16 : ℕ) ^ (2 * (q - 2 * (q / 64))) = 2 ^ (8 * (q - 2 * (q / 64))) := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this, ← pow_mul]
      congr 1; omega
    have h2 : (4 : ℕ) ^ (q / 3 - 1) = 2 ^ (2 * (q / 3 - 1)) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [h1, h2]
    have hmul : 2 ^ (8 * (q - 2 * (q / 64))) * (3 * 2 ^ (2 * (q / 3 - 1))) =
        3 * (2 ^ (8 * (q - 2 * (q / 64))) * 2 ^ (2 * (q / 3 - 1))) := by ring
    rw [hmul, ← pow_add]
    congr 2
    omega
  rw [h16]
  have hE : 101 * q - 40 ≤ 12 * E := by
    dsimp only [E]
    omega
  have hpow12 : (q * (2 * 17 ^ q) ^ 2) ^ 12 < (3 * 2 ^ E) ^ 12 := by
    have hLHS : (q * (2 * 17 ^ q) ^ 2) ^ 12 = 4 ^ 12 * q ^ 12 * (289 ^ 12) ^ q := by
      have h17 : (17 : ℕ) ^ 2 = 289 := by norm_num
      have h17q : (17 ^ q) ^ 2 = 289 ^ q := by rw [← pow_mul, mul_comm q 2, pow_mul, h17]
      calc (q * (2 * 17 ^ q) ^ 2) ^ 12
          = q ^ 12 * (4 * (17 ^ q) ^ 2) ^ 12 := by ring
        _ = 4 ^ 12 * q ^ 12 * (289 ^ q) ^ 12 := by rw [h17q]; ring
        _ = 4 ^ 12 * q ^ 12 * (289 ^ 12) ^ q := by rw [← pow_mul, mul_comm q 12, pow_mul]
    have h7 : 7 * 289 ^ 12 ≤ 2 ^ 101 := by norm_num
    have h7q : 7 ^ q * (289 ^ 12) ^ q ≤ (2 ^ 101) ^ q := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h7 q
    have h2E : (2 ^ 101) ^ q ≤ 2 ^ 40 * (2 ^ E) ^ 12 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hq12 := pow_bound_128 hq
    have h412 : 2 ^ 40 * 4 ^ 12 = 2 ^ 64 := by norm_num
    have hstep1 : 2 ^ 40 * (q * (2 * 17 ^ q) ^ 2) ^ 12 < 2 ^ 40 * (2 ^ E) ^ 12 := by
      calc 2 ^ 40 * (q * (2 * 17 ^ q) ^ 2) ^ 12
          = (2 ^ 64 * q ^ 12) * (289 ^ 12) ^ q := by rw [hLHS]; rw [← h412]; ring
        _ < 7 ^ q * (289 ^ 12) ^ q := Nat.mul_lt_mul_of_pos_right hq12 (by positivity)
        _ ≤ (2 ^ 101) ^ q := h7q
        _ ≤ 2 ^ 40 * (2 ^ E) ^ 12 := h2E
    have hstep2 : (q * (2 * 17 ^ q) ^ 2) ^ 12 < (2 ^ E) ^ 12 :=
      Nat.lt_of_mul_lt_mul_left hstep1
    have h3 : (2 ^ E) ^ 12 ≤ (3 * 2 ^ E) ^ 12 := by
      rw [mul_pow]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact lt_of_lt_of_le hstep2 h3
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_left hge 12
  omega

private lemma fiber_card_eq {q k : ℕ} (S T1 T2 : Finset (Fin q))
    (hS : S.card = k) (hT1 : T1.card = k) (hT2 : T2.card = k) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
      S.map π.symm.toEmbedding = T1)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
      S.map π.symm.toEmbedding = T2)).card := by
  have heq1 : Fintype.card {x : Fin q // x ∈ T1} = Fintype.card {x : Fin q // x ∈ T2} := by
    simp [hT1, hT2]
  have hcompl : ∀ T : Finset (Fin q), Fintype.card {x : Fin q // x ∉ T} = q - T.card := by
    intro T
    rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun x : Fin q => x ∉ T) = Finset.univ \ T := by
      ext x; simp
    rw [hf]
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    omega
  have heq2 : Fintype.card {x : Fin q // x ∉ T1} = Fintype.card {x : Fin q // x ∉ T2} := by
    rw [hcompl T1, hcompl T2, hT1, hT2]
  let e1 := Fintype.equivOfCardEq heq1
  let e2 := Fintype.equivOfCardEq heq2
  let σ : Equiv.Perm (Fin q) :=
    (Equiv.sumCompl (· ∈ T1)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T2)))
  have hσ_mem : ∀ x : Fin q, σ x ∈ T2 ↔ x ∈ T1 := by
    intro x
    by_cases hx : x ∈ T1
    · have : σ x = (e1 ⟨x, hx⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
      rw [this]
      exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).2⟩
    · have : σ x = (e2 ⟨x, hx⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hx]
      rw [this]
      exact ⟨fun h => absurd h (e2 ⟨x, hx⟩).2, fun h => absurd h hx⟩
  refine Finset.card_bij (fun π _ => σ.symm.trans π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_trans_apply, Equiv.symm_symm]
    have hmem : ∀ y : Fin q, y ∈ S.map π.symm.toEmbedding ↔ y ∈ T1 := fun y => by rw [hπ]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hσ_mem _).mpr ((hmem _).mp (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
    · intro hx
      have h1 : σ.symm x ∈ T1 := (hσ_mem (σ.symm x)).mp (by simpa using hx)
      obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp ((hmem _).mpr h1)
      refine ⟨a, ha, ?_⟩
      simpa using congrArg σ heq
  · intro π1 _ π2 _ h
    apply Equiv.ext
    intro x
    simpa using congrArg (fun f => f (σ x)) h
  · intro π hπ
    refine ⟨σ.trans π, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_trans_apply]
    have hmem : ∀ y : Fin q, y ∈ S.map π.symm.toEmbedding ↔ y ∈ T2 := fun y => by rw [hπ]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 : π.symm a ∈ T2 := (hmem _).mp (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      exact (hσ_mem _).mp (by simpa using h1)
    · intro hx
      have h1 : σ x ∈ T2 := (hσ_mem x).mpr hx
      obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp ((hmem _).mpr h1)
      refine ⟨a, ha, ?_⟩
      simpa using congrArg σ.symm heq

private lemma exists_good_perm {q : ℕ} (hq : 64 ≤ q) :
    ∃ π : Equiv.Perm (Fin q),
      ∀ S : Finset (Fin q), q ≤ 3 * S.card → 3 * S.card ≤ 2 * q →
        q / 32 < (cutEdges (by omega) (Equiv.refl (Fin q)) S).card +
                 (cutEdges (by omega) π S).card := by
  have hq0 : 0 < q := by omega
  by_cases hlt128 : q < 128
  · refine ⟨Equiv.refl (Fin q), fun S hlo hhi => ?_⟩
    have h1 := cutEdges_card_ge_two hq0 (Equiv.refl (Fin q)) S (by omega) (by omega)
    omega
  · have hq128 : 128 ≤ q := by omega
    let M := q / 64
    let R := 2 * M
    let Bal := (Finset.univ : Finset (Finset (Fin q))).filter
      (fun S => q ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * q)
    let BadId := (Finset.univ : Finset (Finset (Fin q))).filter
      (fun S => (cutEdges hq0 (Equiv.refl (Fin q)) S).card ≤ R)
    let BadAll := (Finset.univ : Finset (Equiv.Perm (Fin q))).filter
      (fun π => ∃ S ∈ Bal,
        (cutEdges hq0 (Equiv.refl (Fin q)) S).card + (cutEdges hq0 π S).card ≤ q / 32)
    have hcard_BadId : BadId.card * 16 ^ (q - R) ≤ 2 * 17 ^ q := by
      have h1 := card_sets_small_cut hq0 R
      have h2 := sum_choose_chernoff (q := q) (R := R) (by dsimp only [R, M]; omega)
      calc BadId.card * 16 ^ (q - R)
          ≤ (2 * ∑ j ∈ Finset.range (R + 1), q.choose j) * 16 ^ (q - R) :=
            Nat.mul_le_mul_right _ h1
        _ = 2 * ((∑ j ∈ Finset.range (R + 1), q.choose j) * 16 ^ (q - R)) := by ring
        _ ≤ 2 * 17 ^ q := Nat.mul_le_mul_left 2 h2
    have hcut_map : ∀ (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)),
        cutEdges hq0 π S = cutEdges hq0 (Equiv.refl (Fin q)) (S.map π.symm.toEmbedding) := by
      intro π S
      ext i
      simp only [cutEdges, Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Equiv.coe_toEmbedding]
      have hiff : ∀ x : Fin q, (∃ a ∈ S, π.symm a = x) ↔ π x ∈ S := by
        intro x
        constructor
        · rintro ⟨a, ha, rfl⟩; simpa using ha
        · intro hx; exact ⟨π x, hx, by simp⟩
      simp only [hiff]
    have hbad_imp : ∀ π ∈ BadAll, ∃ S ∈ Bal, S ∈ BadId ∧ S.map π.symm.toEmbedding ∈ BadId := by
      intro π hπ
      simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨S, hSbal, hsum⟩ := hπ
      have hSlo : 0 < S.card := by
        simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and] at hSbal; omega
      have hShi : S.card < q := by
        simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and] at hSbal; omega
      have h1 := cutEdges_card_eq_two_mul_starts hq0 (Equiv.refl (Fin q)) S
      have h2 := cutEdges_card_eq_two_mul_starts hq0 π S
      have h1p := cutStarts_pos hq0 (Equiv.refl (Fin q)) S hSlo hShi
      have h2p := cutStarts_pos hq0 π S hSlo hShi
      have hle1 : (cutEdges hq0 (Equiv.refl (Fin q)) S).card ≤ R := by
        dsimp only [R, M]; omega
      have hle2 : (cutEdges hq0 π S).card ≤ R := by
        dsimp only [R, M]; omega
      refine ⟨S, hSbal, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle1⟩
      · rw [hcut_map] at hle2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle2⟩
    have hBadAll_le : BadAll.card ≤
        ∑ S ∈ Bal.filter (· ∈ BadId),
          (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
            S.map π.symm.toEmbedding ∈ BadId)).card := by
      have hsub : BadAll ⊆ (Bal.filter (· ∈ BadId)).biUnion
          (fun S => Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
            S.map π.symm.toEmbedding ∈ BadId)) := by
        intro π hπ
        obtain ⟨S, hSbal, hSid, hSmap⟩ := hbad_imp π hπ
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSbal, hSid⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ π, hSmap⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    let Pcard := Fintype.card (Equiv.Perm (Fin q))
    let Cmin := (3 * (q / 3)).choose (q / 3)
    have hper_S : ∀ S ∈ Bal.filter (· ∈ BadId),
        Cmin * (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
          S.map π.symm.toEmbedding ∈ BadId)).card ≤ BadId.card * Pcard := by
      intro S hS
      have hSbal : S ∈ Bal := (Finset.mem_filter.mp hS).1
      simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and] at hSbal
      let k := S.card
      let GoodK := Finset.powersetCard k (Finset.univ : Finset (Fin q))
      let BadK := GoodK.filter (· ∈ BadId)
      have hGk_card : GoodK.card = q.choose k := by
        simp [GoodK]
      have hS_in_Gk : S ∈ GoodK := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
      let fib := fun T : Finset (Fin q) =>
        Finset.univ.filter (fun π : Equiv.Perm (Fin q) => S.map π.symm.toEmbedding = T)
      have hfib_eq : ∀ T ∈ GoodK, (fib T).card = (fib S).card := by
        intro T hT
        exact fiber_card_eq S T S rfl (Finset.mem_powersetCard.mp hT).2 rfl
      have hpart_all : (∑ T ∈ GoodK, (fib T).card) = Pcard := by
        have hun : GoodK.biUnion fib = Finset.univ := by
          ext π
          simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
          refine ⟨S.map π.symm.toEmbedding, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [k]⟩
        have hdis : Set.PairwiseDisjoint (GoodK : Set (Finset (Fin q))) fib := by
          intro T1 _ T2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro π h1 h2
          simp only [fib, Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        rw [← Finset.card_biUnion hdis, hun, Finset.card_univ]
      have hPeq : q.choose k * (fib S).card = Pcard := by
        rw [← hpart_all, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul, hGk_card]
      have hpart_bad : (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
          S.map π.symm.toEmbedding ∈ BadId)).card = BadK.card * (fib S).card := by
        have hun : BadK.biUnion fib =
            Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
              S.map π.symm.toEmbedding ∈ BadId) := by
          ext π
          simp only [Finset.mem_biUnion, BadK, GoodK, fib, Finset.mem_filter,
            Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨T, ⟨_, hTbad⟩, hEq⟩; rw [hEq]; exact hTbad
          · intro hbad
            exact ⟨S.map π.symm.toEmbedding, ⟨by simp [k], hbad⟩, rfl⟩
        have hdis : Set.PairwiseDisjoint (BadK : Set (Finset (Fin q))) fib := by
          intro T1 _ T2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro π h1 h2
          simp only [fib, Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        rw [← hun, Finset.card_biUnion hdis]
        have hfib_bad : ∀ T ∈ BadK, (fib T).card = (fib S).card :=
          fun T hT => hfib_eq T (Finset.mem_filter.mp hT).1
        rw [Finset.sum_congr rfl hfib_bad, Finset.sum_const, smul_eq_mul]
      have hBk_le : BadK.card ≤ BadId.card :=
        Finset.card_le_card (fun T hT => (Finset.mem_filter.mp hT).2)
      have hCmin_le : Cmin ≤ q.choose k :=
        choose_ge_third (by omega) hSbal.1 hSbal.2
      rw [hpart_bad]
      calc Cmin * (BadK.card * (fib S).card)
          = BadK.card * (Cmin * (fib S).card) := by ring
        _ ≤ BadId.card * (q.choose k * (fib S).card) :=
            Nat.mul_le_mul hBk_le (Nat.mul_le_mul_right _ hCmin_le)
        _ = BadId.card * Pcard := by rw [hPeq]
    have htot : Cmin * BadAll.card ≤ BadId.card * BadId.card * Pcard := by
      calc Cmin * BadAll.card
          ≤ Cmin * ∑ S ∈ Bal.filter (· ∈ BadId),
              (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
                S.map π.symm.toEmbedding ∈ BadId)).card :=
            Nat.mul_le_mul_left Cmin hBadAll_le
        _ = ∑ S ∈ Bal.filter (· ∈ BadId),
              Cmin * (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
                S.map π.symm.toEmbedding ∈ BadId)).card := by rw [Finset.mul_sum]
        _ ≤ ∑ _S ∈ Bal.filter (· ∈ BadId), BadId.card * Pcard :=
            Finset.sum_le_sum hper_S
        _ = (Bal.filter (· ∈ BadId)).card * (BadId.card * Pcard) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ BadId.card * (BadId.card * Pcard) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (fun S hS => (Finset.mem_filter.mp hS).2))
        _ = BadId.card * BadId.card * Pcard := by ring
    have hstrict : BadId.card * BadId.card < Cmin := by
      have hsq : BadId.card * BadId.card * 16 ^ (2 * (q - R)) ≤ (2 * 17 ^ q) ^ 2 := by
        have hmul := Nat.mul_le_mul hcard_BadId hcard_BadId
        have hlhs : BadId.card * 16 ^ (q - R) * (BadId.card * 16 ^ (q - R)) =
            BadId.card * BadId.card * 16 ^ (2 * (q - R)) := by
          rw [two_mul, pow_add]; ring
        rw [hlhs] at hmul
        simpa [sq] using hmul
      have hCmin_ge : 3 * 4 ^ (q / 3 - 1) ≤ Cmin := choose_3t_ge (by omega)
      have hch := chernoff_beats_choose hq128
      have hq1 : (2 * 17 ^ q) ^ 2 ≤ q * (2 * 17 ^ q) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hlt_all : BadId.card * BadId.card * 16 ^ (2 * (q - R)) <
          16 ^ (2 * (q - R)) * Cmin := by
        calc BadId.card * BadId.card * 16 ^ (2 * (q - R))
            ≤ (2 * 17 ^ q) ^ 2 := hsq
          _ ≤ q * (2 * 17 ^ q) ^ 2 := hq1
          _ < 16 ^ (2 * (q - R)) * (3 * 4 ^ (q / 3 - 1)) := hch
          _ ≤ 16 ^ (2 * (q - R)) * Cmin := Nat.mul_le_mul_left _ hCmin_ge
      rw [mul_comm (16 ^ (2 * (q - R))) Cmin] at hlt_all
      exact Nat.lt_of_mul_lt_mul_right hlt_all
    have hPpos : 0 < Pcard := Fintype.card_pos
    have hBadLt : BadAll.card < Pcard := by
      by_contra hge
      push Not at hge
      have h1 : Cmin * Pcard ≤ Cmin * BadAll.card := Nat.mul_le_mul_left Cmin hge
      have h2 : BadId.card * BadId.card * Pcard < Cmin * Pcard :=
        Nat.mul_lt_mul_of_pos_right hstrict hPpos
      omega
    have hne : (Finset.univ \ BadAll).Nonempty := by
      apply Finset.card_pos.mp
      have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BadAll)
      rw [Finset.card_univ] at hcs
      omega
    obtain ⟨π, hπ⟩ := hne
    have hnot : π ∉ BadAll := (Finset.mem_sdiff.mp hπ).2
    refine ⟨π, fun S hlo hhi => ?_⟩
    by_contra hle
    push Not at hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ π,
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hlo, hhi⟩, hle⟩⟩)

private instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
private instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

private def ipBool {r : ℕ} (a b : Fin r → Bool) : Bool :=
  (Finset.univ : Finset (Fin r)).fold xor false (fun k => a k && b k)

private def chi {r : ℕ} (a b : Fin r → Bool) : ℝ :=
  if ipBool a b then -1 else 1

private lemma chi_eq_prod {r : ℕ} (a b : Fin r → Bool) :
    chi a b = ∏ k : Fin r, (if a k && b k then (-1 : ℝ) else 1) := by
  have hgen : ∀ S : Finset (Fin r),
      (if S.fold xor false (fun k => a k && b k) then (-1 : ℝ) else 1) =
        ∏ k ∈ S, (if a k && b k then (-1 : ℝ) else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [Finset.fold_insert hk, Finset.prod_insert hk]
      rw [← ih]
      cases (a k && b k) <;>
        cases (S.fold xor false (fun j => a j && b j)) <;> norm_num
  exact hgen Finset.univ

private lemma chi_orthog {r : ℕ} (a1 a2 : Fin r → Bool) :
    (∑ b : Fin r → Bool, chi a1 b * chi a2 b) = if a1 = a2 then (2 : ℝ) ^ r else 0 := by
  have hprod : ∀ b : Fin r → Bool,
      chi a1 b * chi a2 b = ∏ k : Fin r, (if (xor (a1 k) (a2 k)) && b k then (-1 : ℝ) else 1) := by
    intro b
    rw [chi_eq_prod, chi_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases a1 k <;> cases a2 k <;> cases b k <;> norm_num
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun k bk => if (xor (a1 k) (a2 k)) && bk then (-1 : ℝ) else 1)]
  by_cases heq : a1 = a2
  · subst heq
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, mul_one,
      Finset.prod_const, Fintype.card_fin]
    norm_num
  · simp only [heq, ↓reduceIte]
    have hex : ∃ k : Fin r, a1 k ≠ a2 k := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨k0, hk0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    have hne : xor (a1 k0) (a2 k0) = true := by
      cases h1 : a1 k0 <;> cases h2 : a2 k0 <;> simp_all
    simp [hne]

private lemma ip_bias_bound {r h : ℕ} (hh : 0 < h) (c : Bool)
    (f : (Fin r → Bool) → Fin h) (g : Fin h → (Fin r → Bool) → Bool) :
    let hits := (Finset.univ.filter (fun p : (Fin r → Bool) × (Fin r → Bool) =>
      g (f p.1) p.2 = xor c (ipBool p.1 p.2))).card
    let bias : ℝ := 2 * (hits : ℝ) - ((2 : ℝ) ^ (2 * r))
    bias ^ 2 ≤ (h : ℝ) * (2 : ℝ) ^ (3 * r) := by
  intro hits bias
  let sgnHit : (Fin r → Bool) × (Fin r → Bool) → ℝ :=
    fun p => if g (f p.1) p.2 = xor c (ipBool p.1 p.2) then 1 else -1
  have hbias_eq : bias = ∑ p : (Fin r → Bool) × (Fin r → Bool), sgnHit p := by
    have hcard_tot : (Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card = 2 ^ (2 * r) := by
      simp [Fintype.card_prod, Fintype.card_pi, pow_mul, two_mul, pow_add]
    have hsum : (∑ p : (Fin r → Bool) × (Fin r → Bool), sgnHit p) =
        2 * (hits : ℝ) - ((Finset.univ : Finset ((Fin r → Bool) × (Fin r → Bool))).card : ℝ) := by
      have hterm : ∀ p : (Fin r → Bool) × (Fin r → Bool),
          sgnHit p = (if g (f p.1) p.2 = xor c (ipBool p.1 p.2) then (2 : ℝ) else 0) - 1 := by
        intro p
        dsimp only [sgnHit]
        split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (∑ p : (Fin r → Bool) × (Fin r → Bool),
          if g (f p.1) p.2 = xor c (ipBool p.1 p.2) then (2 : ℝ) else 0) = 2 * (hits : ℝ) := by
        rw [← Finset.sum_filter]
        simp [hits, mul_comm]
      rw [h2]
    rw [hsum, hcard_tot]
    simp [bias]
  let sig : Fin h → (Fin r → Bool) → ℝ := fun y b => if g y b = c then 1 else -1
  have hsgn_fac : ∀ a b : Fin r → Bool, sgnHit (a, b) = sig (f a) b * chi a b := by
    intro a b
    dsimp only [sgnHit, sig, chi]
    cases g (f a) b <;> cases c <;> cases ipBool a b <;> norm_num
  let A : Fin h → Finset (Fin r → Bool) := fun y => Finset.univ.filter (fun a => f a = y)
  let B : Fin h → ℝ := fun y => ∑ b : Fin r → Bool, sig y b * (∑ a ∈ A y, chi a b)
  have hbias_sum : bias = ∑ y : Fin h, B y := by
    rw [hbias_eq, Fintype.sum_prod_type]
    have hsplit : ∀ b : Fin r → Bool,
        (∑ a : Fin r → Bool, sgnHit (a, b)) = ∑ y : Fin h, sig y b * (∑ a ∈ A y, chi a b) := by
      intro b
      simp_rw [hsgn_fac]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hfa : f a = y := (Finset.mem_filter.mp ha).2
      rw [hfa]
    calc (∑ a : Fin r → Bool, ∑ b : Fin r → Bool, sgnHit (a, b))
        = ∑ b : Fin r → Bool, ∑ a : Fin r → Bool, sgnHit (a, b) := Finset.sum_comm
      _ = ∑ b : Fin r → Bool, ∑ y : Fin h, sig y b * (∑ a ∈ A y, chi a b) :=
          Finset.sum_congr rfl fun b _ => hsplit b
      _ = ∑ y : Fin h, B y := Finset.sum_comm
  have hBy_sq : ∀ y : Fin h, (B y) ^ 2 ≤ (2 : ℝ) ^ (2 * r) * ((A y).card : ℝ) := by
    intro y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → Bool))
      (fun b => sig y b) (fun b => ∑ a ∈ A y, chi a b)
    have hsig_sq : (∑ b : Fin r → Bool, (sig y b) ^ 2) = (2 : ℝ) ^ r := by
      have h1 : ∀ b : Fin r → Bool, (sig y b) ^ 2 = 1 := by
        intro b; dsimp only [sig]; split_ifs <;> norm_num
      simp_rw [h1]
      simp [Fintype.card_pi]
    have hchi_sq : (∑ b : Fin r → Bool, (∑ a ∈ A y, chi a b) ^ 2) =
        (2 : ℝ) ^ r * ((A y).card : ℝ) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : (∑ a1 ∈ A y, ∑ b : Fin r → Bool, ∑ a2 ∈ A y, chi a1 b * chi a2 b) =
          ∑ a1 ∈ A y, ∑ a2 ∈ A y, ∑ b : Fin r → Bool, chi a1 b * chi a2 b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      simp_rw [chi_orthog]
      have hinner : ∀ a1 ∈ A y, (∑ a2 ∈ A y, if a1 = a2 then (2 : ℝ) ^ r else 0) = (2 : ℝ) ^ r := by
        intro a1 ha1
        rw [Finset.sum_ite_eq]
        simp [ha1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsig_sq, hchi_sq] at hcs
    have hpow : (2 : ℝ) ^ r * ((2 : ℝ) ^ r * ((A y).card : ℝ)) =
        (2 : ℝ) ^ (2 * r) * ((A y).card : ℝ) := by
      rw [two_mul, pow_add]; ring
    rw [hpow] at hcs
    exact hcs
  have hcs_y := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin h))) (f := B)
  rw [Finset.card_univ, Fintype.card_fin] at hcs_y
  have hsum_A : (∑ y : Fin h, ((A y).card : ℝ)) = (2 : ℝ) ^ r := by
    have hnat : (∑ y : Fin h, (A y).card) = 2 ^ r := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin r → Bool)))
        (t := (Finset.univ : Finset (Fin h))) (g := f)
      simp only [Finset.mem_univ, Finset.filter_true] at this
      rw [this]
      simp [Fintype.card_pi]
    exact_mod_cast hnat
  calc bias ^ 2
      = (∑ y : Fin h, B y) ^ 2 := by rw [hbias_sum]
    _ ≤ (h : ℝ) * ∑ y : Fin h, (B y) ^ 2 := hcs_y
    _ ≤ (h : ℝ) * ∑ y : Fin h, (2 : ℝ) ^ (2 * r) * ((A y).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hBy_sq y) (Nat.cast_nonneg h)
    _ = (h : ℝ) * ((2 : ℝ) ^ (2 * r) * ∑ y : Fin h, ((A y).card : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (h : ℝ) * ((2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r) := by rw [hsum_A]
    _ = (h : ℝ) * (2 : ℝ) ^ (3 * r) := by
        have : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r = (2 : ℝ) ^ (3 * r) := by
          rw [← pow_add]; congr 1; omega
        rw [this]

section TreeCut

variable {q nodes : ℕ}

private def subNodes (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (v : Fin (nodes + 1)) : Finset (Fin (nodes + 1)) :=
  match h : op v with
  | Sum.inl _ => {v}
  | Sum.inr (a, b) =>
    have hlt := hord v a b h
    insert v (subNodes op hord a ∪ subNodes op hord b)
termination_by v.val
decreasing_by
  · exact hlt.1
  · exact hlt.2.1

private lemma subNodes_inl (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (v : Fin (nodes + 1)) (b : Fin q) (h : op v = Sum.inl b) :
    subNodes op hord v = {v} := by
  rw [subNodes]
  split
  · rfl
  · rename_i a b' heq; rw [h] at heq; exact absurd heq (by simp)

private lemma subNodes_inr (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (v a b : Fin (nodes + 1)) (h : op v = Sum.inr (a, b)) :
    subNodes op hord v = insert v (subNodes op hord a ∪ subNodes op hord b) := by
  conv_lhs => rw [subNodes]
  split
  · rename_i b' heq; rw [h] at heq; exact absurd heq (by simp)
  · rename_i a' b' heq; rw [h] at heq; cases heq; rfl

private lemma mem_subNodes_self (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (v : Fin (nodes + 1)) : v ∈ subNodes op hord v := by
  cases h : op v with
  | inl b => rw [subNodes_inl op hord v b h]; simp
  | inr p => rw [subNodes_inr op hord v p.1 p.2 h]; simp

private lemma subNodes_le (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) :
    ∀ v w : Fin (nodes + 1), w ∈ subNodes op hord v → w.val ≤ v.val := by
  intro v
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    intro w hw
    cases h : op v with
    | inl b =>
      rw [subNodes_inl op hord v b h, Finset.mem_singleton] at hw
      subst hw; omega
    | inr p =>
      rw [subNodes_inr op hord v p.1 p.2 h, Finset.mem_insert, Finset.mem_union] at hw
      have hlt := hord v p.1 p.2 h
      rcases hw with rfl | h1 | h2
      · omega
      · have := ih p.1.val (by omega) p.1 rfl w h1; omega
      · have := ih p.2.val (by omega) p.2 rfl w h2; omega

private lemma subNodes_trans (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) :
    ∀ v u w : Fin (nodes + 1), w ∈ subNodes op hord u → u ∈ subNodes op hord v →
      w ∈ subNodes op hord v := by
  intro v
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    intro u w hwu huv
    cases h : op v with
    | inl b =>
      rw [subNodes_inl op hord v b h, Finset.mem_singleton] at huv
      subst huv; exact hwu
    | inr p =>
      rw [subNodes_inr op hord v p.1 p.2 h, Finset.mem_insert, Finset.mem_union] at huv ⊢
      have hlt := hord v p.1 p.2 h
      rcases huv with heq | h1 | h2
      · rw [heq] at hwu
        rw [subNodes_inr op hord v p.1 p.2 h, Finset.mem_insert, Finset.mem_union] at hwu
        exact hwu
      · exact Or.inr (Or.inl (ih p.1.val (by omega) p.1 rfl u w hwu h1))
      · exact Or.inr (Or.inr (ih p.2.val (by omega) p.2 rfl u w hwu h2))

private lemma subNodes_parent (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) :
    ∀ v w : Fin (nodes + 1), w ∈ subNodes op hord v → w ≠ v →
      ∃ p ∈ subNodes op hord v, ∃ a b, op p = Sum.inr (a, b) ∧ (w = a ∨ w = b) := by
  intro v
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    intro w hw hne
    cases h : op v with
    | inl b =>
      rw [subNodes_inl op hord v b h, Finset.mem_singleton] at hw
      exact absurd hw hne
    | inr p =>
      rw [subNodes_inr op hord v p.1 p.2 h, Finset.mem_insert, Finset.mem_union] at hw
      have hlt := hord v p.1 p.2 h
      rcases hw with rfl | h1 | h2
      · exact absurd rfl hne
      · by_cases hwa : w = p.1
        · exact ⟨v, mem_subNodes_self op hord v, p.1, p.2, h, Or.inl hwa⟩
        · obtain ⟨par, hpar, a, b, hop, hor⟩ := ih p.1.val (by omega) p.1 rfl w h1 hwa
          exact ⟨par, by rw [subNodes_inr op hord v p.1 p.2 h]; simp [hpar], a, b, hop, hor⟩
      · by_cases hwb : w = p.2
        · exact ⟨v, mem_subNodes_self op hord v, p.1, p.2, h, Or.inr hwb⟩
        · obtain ⟨par, hpar, a, b, hop, hor⟩ := ih p.2.val (by omega) p.2 rfl w h2 hwb
          exact ⟨par, by rw [subNodes_inr op hord v p.1 p.2 h]; simp [hpar], a, b, hop, hor⟩

private lemma parent_unique
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hpar : ∀ i : Fin (nodes + 1),
      (Finset.univ.filter (fun j : Fin (nodes + 1) =>
        ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      if i = Fin.last nodes then 0 else 1)
    {i p1 p2 : Fin (nodes + 1)}
    (h1 : ∃ a b, op p1 = Sum.inr (a, b) ∧ (i = a ∨ i = b))
    (h2 : ∃ a b, op p2 = Sum.inr (a, b) ∧ (i = a ∨ i = b)) : p1 = p2 := by
  have hle : (Finset.univ.filter (fun j : Fin (nodes + 1) =>
      ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card ≤ 1 := by
    rw [hpar i]; split_ifs <;> omega
  exact Finset.card_le_one.mp hle p1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

private lemma subNodes_disjoint
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin (nodes + 1),
      (Finset.univ.filter (fun j : Fin (nodes + 1) =>
        ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      if i = Fin.last nodes then 0 else 1)
    {v a b : Fin (nodes + 1)} (hv : op v = Sum.inr (a, b)) :
    Disjoint (subNodes op hord a) (subNodes op hord b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hne_ab : a ≠ b := (hord v a b hv).2.2
  have hne : (subNodes op hord a ∩ subNodes op hord b).Nonempty :=
    ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (subNodes op hord a ∩ subNodes op hord b) Fin.val hne
  rcases Finset.mem_inter.mp hm_mem with ⟨hma, hmb⟩
  have hlt_v := hord v a b hv
  by_cases h1 : m = a
  · subst h1
    obtain ⟨p, hp_sub, a', b', hop, hor⟩ := subNodes_parent op hord b m hmb hne_ab
    have hp_eq : p = v := parent_unique op hpar ⟨a', b', hop, hor⟩ ⟨m, b, hv, Or.inl rfl⟩
    subst hp_eq
    have := subNodes_le op hord b p hp_sub
    omega
  · by_cases h2 : m = b
    · subst h2
      obtain ⟨p, hp_sub, a', b', hop, hor⟩ := subNodes_parent op hord a m hma hne_ab.symm
      have hp_eq : p = v := parent_unique op hpar ⟨a', b', hop, hor⟩ ⟨a, m, hv, Or.inr rfl⟩
      subst hp_eq
      have := subNodes_le op hord a p hp_sub
      omega
    · obtain ⟨p1, hp1_sub, a1, b1, hop1, hor1⟩ := subNodes_parent op hord a m hma h1
      obtain ⟨p2, hp2_sub, a2, b2, hop2, hor2⟩ := subNodes_parent op hord b m hmb h2
      have hp_eq : p1 = p2 := parent_unique op hpar ⟨a1, b1, hop1, hor1⟩ ⟨a2, b2, hop2, hor2⟩
      subst hp_eq
      have hp_in : p1 ∈ subNodes op hord a ∩ subNodes op hord b :=
        Finset.mem_inter.mpr ⟨hp1_sub, hp2_sub⟩
      have hle := hm_max p1 hp_in
      have hlt_p := hord p1 a1 b1 hop1
      rcases hor1 with rfl | rfl <;> omega

private lemma mem_subNodes_root
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin (nodes + 1),
      (Finset.univ.filter (fun j : Fin (nodes + 1) =>
        ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      if i = Fin.last nodes then 0 else 1) :
    ∀ w : Fin (nodes + 1), w ∈ subNodes op hord (Fin.last nodes) := by
  intro w
  induction hd : nodes - w.val using Nat.strong_induction_on generalizing w with
  | ind d ih =>
    by_cases hlast : w = Fin.last nodes
    · subst hlast; exact mem_subNodes_self op hord _
    · have hcard : (Finset.univ.filter (fun j : Fin (nodes + 1) =>
          ∃ a b, op j = Sum.inr (a, b) ∧ (w = a ∨ w = b))).card = 1 := by
        simp only [hpar w, hlast, ↓reduceIte]
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
      obtain ⟨a, b, hop, hor⟩ := (Finset.mem_filter.mp hp).2
      have hlt := hord p a b hop
      have hwp : w.val < p.val := by rcases hor with rfl | rfl <;> omega
      have hwlt : w.val < nodes := by
        have := w.isLt
        have : w.val ≠ nodes := fun h => hlast (Fin.ext h)
        omega
      have hp_root : p ∈ subNodes op hord (Fin.last nodes) :=
        ih (nodes - p.val) (by have := p.isLt; omega) p rfl
      have hwp_sub : w ∈ subNodes op hord p := by
        rw [subNodes_inr op hord p a b hop, Finset.mem_insert, Finset.mem_union]
        rcases hor with rfl | rfl
        · exact Or.inr (Or.inl (mem_subNodes_self op hord w))
        · exact Or.inr (Or.inr (mem_subNodes_self op hord w))
      exact subNodes_trans op hord (Fin.last nodes) p w hwp_sub hp_root

private lemma tree_balanced_cut
    (hq : 64 ≤ q)
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin (nodes + 1),
      (Finset.univ.filter (fun j : Fin (nodes + 1) =>
        ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      if i = Fin.last nodes then 0 else 1) :
    let Bad := Finset.univ.filter (fun b : Fin q =>
      1 < (Finset.univ.filter (fun j : Fin (nodes + 1) => op j = Sum.inl b)).card)
    ∃ (vstar : Fin (nodes + 1)) (S : Finset (Fin q)),
      q ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * q ∧
      (∀ j ∈ subNodes op hord vstar, ∀ b : Fin q, op j = Sum.inl b → b ∉ Bad → b ∈ S) ∧
      (∀ j ∉ subNodes op hord vstar, ∀ b : Fin q, op j = Sum.inl b → b ∉ Bad → b ∉ S) := by
  classical
  intro Bad
  let R1 := Finset.univ.filter (fun b : Fin q => ∃ j : Fin (nodes + 1), op j = Sum.inl b)
  by_cases hsmall : 3 * R1.card ≤ 2 * q
  · by_cases hbig : q ≤ 3 * R1.card
    · refine ⟨Fin.last nodes, R1, hbig, hsmall, ?_, ?_⟩
      · intro j _ b hjb _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨j, hjb⟩⟩
      · intro j hj
        exact absurd (mem_subNodes_root op hord hpar j) hj
    · have hlt : R1.card < q / 2 := by omega
      have hrem : q / 2 - R1.card ≤ (Finset.univ \ R1).card := by
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R1)
        simp only [Finset.card_univ, Fintype.card_fin] at hcs
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint R1 T := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxR
      refine ⟨Fin.last nodes, R1 ∪ T, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
      · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
      · intro j _ b hjb _
        exact Finset.mem_union_left T (Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨j, hjb⟩⟩)
      · intro j hj
        exact absurd (mem_subNodes_root op hord hpar j) hj
  · have hR1_gt : 2 * q < 3 * R1.card := by omega
    have hex_leaf : ∀ b : Fin q, ∃ j : Fin (nodes + 1), b ∈ R1 → op j = Sum.inl b := by
      intro b
      by_cases hb : b ∈ R1
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hb).2
        exact ⟨j, fun _ => hj⟩
      · exact ⟨Fin.last nodes, fun h => absurd h hb⟩
    choose ell hell using hex_leaf
    let marks : Fin (nodes + 1) → Finset (Fin q) :=
      fun v => R1.filter (fun b => ell b ∈ subNodes op hord v)
    have hmarks_root : marks (Fin.last nodes) = R1 := by
      ext b
      simp only [marks, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact mem_subNodes_root op hord hpar (ell b)
    have hmarks_leaf : ∀ v b, op v = Sum.inl b → (marks v).card ≤ 1 := by
      intro v b hv
      refine Finset.card_le_one.mpr ?_
      intro b1 hb1 b2 hb2
      have h1 := Finset.mem_filter.mp hb1
      have h2 := Finset.mem_filter.mp hb2
      rw [subNodes_inl op hord v b hv, Finset.mem_singleton] at h1 h2
      have ho1 := hell b1 h1.1
      have ho2 := hell b2 h2.1
      rw [h1.2] at ho1
      rw [h2.2] at ho2
      exact Sum.inl.inj (ho1.symm.trans ho2)
    have hmarks_inr : ∀ v a b, op v = Sum.inr (a, b) →
        (marks v).card = (marks a).card + (marks b).card := by
      intro v a b hv
      have hu : marks v = marks a ∪ marks b := by
        ext x
        simp only [marks, Finset.mem_union, Finset.mem_filter]
        rw [subNodes_inr op hord v a b hv]
        simp only [Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hxR, rfl | h1 | h2⟩
          · have ho := hell x hxR; rw [hv] at ho; exact absurd ho (by simp)
          · exact Or.inl ⟨hxR, h1⟩
          · exact Or.inr ⟨hxR, h2⟩
        · rintro (⟨hxR, h1⟩ | ⟨hxR, h2⟩)
          · exact ⟨hxR, Or.inr (Or.inl h1)⟩
          · exact ⟨hxR, Or.inr (Or.inr h2)⟩
      have hd : Disjoint (marks a) (marks b) := by
        rw [Finset.disjoint_left]
        intro x hxa hxb
        exact Finset.disjoint_left.mp (subNodes_disjoint op hord hpar hv)
          (Finset.mem_filter.mp hxa).2 (Finset.mem_filter.mp hxb).2
      rw [hu, Finset.card_union_of_disjoint hd]
    have hwalk : ∀ v : Fin (nodes + 1), q ≤ 3 * (marks v).card →
        ∃ vstar : Fin (nodes + 1), q ≤ 3 * (marks vstar).card ∧ 3 * (marks vstar).card ≤ 2 * q := by
      intro v
      induction hv : v.val using Nat.strong_induction_on generalizing v with
      | ind m ih =>
        intro hlo
        by_cases hhi : 3 * (marks v).card ≤ 2 * q
        · exact ⟨v, hlo, hhi⟩
        · cases h : op v with
          | inl b =>
            have hle1 := hmarks_leaf v b h
            omega
          | inr p =>
            have hsum := hmarks_inr v p.1 p.2 h
            have hlt := hord v p.1 p.2 h
            by_cases hge : (marks p.2).card ≤ (marks p.1).card
            · exact ih p.1.val (by omega) p.1 rfl (by omega)
            · exact ih p.2.val (by omega) p.2 rfl (by omega)
    obtain ⟨vstar, hlo, hhi⟩ := hwalk (Fin.last nodes) (by rw [hmarks_root]; omega)
    refine ⟨vstar, marks vstar, hlo, hhi, ?_, ?_⟩
    · intro j hj b hjb hnotBad
      have hbR1 : b ∈ R1 := Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨j, hjb⟩⟩
      have hcard_le1 : (Finset.univ.filter (fun i : Fin (nodes + 1) => op i = Sum.inl b)).card ≤ 1 := by
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotBad
        convert hnotBad
      have hj_eq : j = ell b :=
        Finset.card_le_one.mp hcard_le1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩)
          (ell b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hell b hbR1⟩)
      exact Finset.mem_filter.mpr ⟨hbR1, hj_eq ▸ hj⟩
    · intro j hj b hjb hnotBad hmem
      have hbR1 : b ∈ R1 := (Finset.mem_filter.mp hmem).1
      have hell_in : ell b ∈ subNodes op hord vstar := (Finset.mem_filter.mp hmem).2
      have hcard_le1 : (Finset.univ.filter (fun i : Fin (nodes + 1) => op i = Sum.inl b)).card ≤ 1 := by
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotBad
        convert hnotBad
      have hj_eq : j = ell b :=
        Finset.card_le_one.mp hcard_le1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩)
          (ell b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hell b hbR1⟩)
      exact hj (hj_eq ▸ hell_in)

private lemma val_eq_of_sub {α β : Type*}
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (leaf : Fin (nodes + 1) → α → β)
    (join : Fin (nodes + 1) → β → β → β)
    (mask1 mask2 : Fin q → α)
    (val1 val2 : Fin (nodes + 1) → β)
    (hv1 : ∀ j, val1 j = (op j).elim (fun b => leaf j (mask1 b)) (fun z => join j (val1 z.1) (val1 z.2)))
    (hv2 : ∀ j, val2 j = (op j).elim (fun b => leaf j (mask2 b)) (fun z => join j (val2 z.1) (val2 z.2)))
    (v : Fin (nodes + 1))
    (hag : ∀ j ∈ subNodes op hord v, ∀ b : Fin q, op j = Sum.inl b → mask1 b = mask2 b) :
    val1 v = val2 v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rw [hv1 v, hv2 v]
    cases h : op v with
    | inl b =>
      simp only [Sum.elim_inl]
      rw [hag v (mem_subNodes_self op hord v) b h]
    | inr p =>
      simp only [Sum.elim_inr]
      have hlt := hord v p.1 p.2 h
      have h1 := ih p.1.val (by omega) p.1 (fun j hj b hjb =>
        hag j (by rw [subNodes_inr op hord v p.1 p.2 h]; simp [hj]) b hjb) rfl
      have h2 := ih p.2.val (by omega) p.2 (fun j hj b hjb =>
        hag j (by rw [subNodes_inr op hord v p.1 p.2 h]; simp [hj]) b hjb) rfl
      rw [h1, h2]

private lemma val_eq_outside {α β : Type*}
    (op : Fin (nodes + 1) → Fin q ⊕ (Fin (nodes + 1) × Fin (nodes + 1)))
    (hord : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin (nodes + 1),
      (Finset.univ.filter (fun j : Fin (nodes + 1) =>
        ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      if i = Fin.last nodes then 0 else 1)
    (leaf : Fin (nodes + 1) → α → β)
    (join : Fin (nodes + 1) → β → β → β)
    (mask1 mask2 : Fin q → α)
    (val1 val2 : Fin (nodes + 1) → β)
    (hv1 : ∀ j, val1 j = (op j).elim (fun b => leaf j (mask1 b)) (fun z => join j (val1 z.1) (val1 z.2)))
    (hv2 : ∀ j, val2 j = (op j).elim (fun b => leaf j (mask2 b)) (fun z => join j (val2 z.1) (val2 z.2)))
    (vstar : Fin (nodes + 1))
    (hvs : val1 vstar = val2 vstar)
    (hag : ∀ j ∉ subNodes op hord vstar, ∀ b : Fin q, op j = Sum.inl b → mask1 b = mask2 b) :
    ∀ w : Fin (nodes + 1), w ∉ subNodes op hord vstar → val1 w = val2 w := by
  intro w
  induction hw : w.val using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    intro hnot
    rw [hv1 w, hv2 w]
    cases h : op w with
    | inl b =>
      simp only [Sum.elim_inl]
      rw [hag w hnot b h]
    | inr p =>
      simp only [Sum.elim_inr]
      have hlt := hord w p.1 p.2 h
      have hchild : ∀ c : Fin (nodes + 1), (c = p.1 ∨ c = p.2) → c.val < w.val → val1 c = val2 c := by
        intro c hc hclt
        by_cases hcin : c ∈ subNodes op hord vstar
        · by_cases hceq : c = vstar
          · rw [hceq]; exact hvs
          · obtain ⟨par, hpar_in, a', b', hop', hor'⟩ := subNodes_parent op hord vstar c hcin hceq
            have hpeq : par = w := parent_unique op hpar ⟨a', b', hop', hor'⟩ ⟨p.1, p.2, h, hc⟩
            subst hpeq
            exact absurd hpar_in hnot
        · exact ih c.val (by omega) c rfl hcin
      rw [hchild p.1 (Or.inl rfl) hlt.1, hchild p.2 (Or.inr rfl) hlt.2.1]

end TreeCut

private lemma exists_perm_two {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ e : Equiv.Perm (Fin n), e ⟨0, by omega⟩ = x ∧ e ⟨1, by omega⟩ = y := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let p1 : Equiv.Perm (Fin n) := Equiv.swap i0 x
  let y' : Fin n := p1.symm y
  have hy0 : y' ≠ i0 := by
    intro h
    have := congrArg p1 h
    simp only [y', Equiv.apply_symm_apply, p1, Equiv.swap_apply_left] at this
    exact hxy this.symm
  let p2 : Equiv.Perm (Fin n) := Equiv.swap i1 y'
  refine ⟨p2.trans p1, ?_, ?_⟩
  · simp only [Equiv.trans_apply, p2]
    rw [Equiv.swap_apply_of_ne_of_ne h01 hy0.symm]
    simp [p1]
  · change p1 (p2 i1) = y
    simp [p2, y']

section Gadget

private def blkL0 (α β : Bool) (st : Fin 2) (pos : Fin 4) : ℕ :=
  match α, β, st.val, pos.val with
  | false, _, 0, 0 => 0
  | false, _, 0, 1 => 2
  | false, _, 0, 2 => 4
  | false, _, 0, 3 => 3
  | false, _, 1, 0 => 1
  | false, _, 1, 1 => 5
  | false, _, 1, 2 => 6
  | false, _, 1, 3 => 7
  | true, false, 0, 0 => 0
  | true, false, 0, 1 => 2
  | true, false, 0, 2 => 4
  | true, false, 0, 3 => 5
  | true, false, 1, 0 => 1
  | true, false, 1, 1 => 3
  | true, false, 1, 2 => 6
  | true, false, 1, 3 => 7
  | true, true, 0, 0 => 0
  | true, true, 0, 1 => 2
  | true, true, 0, 2 => 6
  | true, true, 0, 3 => 7
  | true, true, 1, 0 => 1
  | true, true, 1, 1 => 3
  | true, true, 1, 2 => 4
  | true, true, 1, 3 => 5
  | _, _, _, _ => 0

private def blkR0 (α β : Bool) (st : Fin 2) (pos : Fin 4) : ℕ :=
  match α, β, st.val, pos.val with
  | false, false, 0, 0 => 4
  | false, false, 0, 1 => 2
  | false, false, 0, 2 => 3
  | false, false, 0, 3 => 5
  | false, true, 0, 0 => 4
  | false, true, 0, 1 => 3
  | false, true, 0, 2 => 2
  | false, true, 0, 3 => 5
  | false, _, 1, 0 => 6
  | false, _, 1, 1 => 7
  | false, _, 1, 2 => 8
  | false, _, 1, 3 => 9
  | true, false, 0, 0 => 4
  | true, false, 0, 1 => 2
  | true, false, 0, 2 => 5
  | true, false, 0, 3 => 7
  | true, false, 1, 0 => 6
  | true, false, 1, 1 => 3
  | true, false, 1, 2 => 8
  | true, false, 1, 3 => 9
  | true, true, 0, 0 => 4
  | true, true, 0, 1 => 3
  | true, true, 0, 2 => 8
  | true, true, 0, 3 => 9
  | true, true, 1, 0 => 6
  | true, true, 1, 1 => 2
  | true, true, 1, 2 => 5
  | true, true, 1, 3 => 7
  | _, _, _, _ => 2

private def blkEndL0 (α β : Bool) (st : Fin 2) : ℕ :=
  8 + (if xor (α && β) (st.val = 1) then 1 else 0)

private def blkAlpha0 (α : Bool) : Finset (ℕ × ℕ) :=
  if !α then
    {(0, 4), (2, 4), (4, 2), (4, 3), (3, 5), (8, 5),
     (1, 6), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (9, 9)}
  else
    {(0, 4), (2, 4), (1, 6), (3, 6),
     (4, 2), (4, 5), (5, 5), (5, 7), (8, 7),
     (6, 3), (6, 8), (7, 8), (7, 9), (9, 9)}

private def blkBeta0 (β : Bool) : Finset (ℕ × ℕ) :=
  if !β then {(2, 2), (3, 3)} else {(2, 3), (3, 2)}

private def shiftEdge (k : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (8 * k + e.1, 8 * k + e.2)

private lemma shiftEdge_inj (k : ℕ) : Function.Injective (shiftEdge k) := by
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  simp only [shiftEdge, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private def blkL (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) : ℕ :=
  8 * k + blkL0 α β st pos

private def blkR (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) : ℕ :=
  8 * k + blkR0 α β st pos

private def blkEndL (k : ℕ) (α β : Bool) (st : Fin 2) : ℕ :=
  8 * k + blkEndL0 α β st

private def blkAlphaEdges (k : ℕ) (α : Bool) : Finset (ℕ × ℕ) :=
  (blkAlpha0 α).image (shiftEdge k)

private def blkBetaEdges (k : ℕ) (β : Bool) : Finset (ℕ × ℕ) :=
  (blkBeta0 β).image (shiftEdge k)

private lemma blkL0_bounds : ∀ (α β : Bool) (st : Fin 2) (pos : Fin 4),
    blkL0 α β st pos < 8 := by decide

private lemma blkR0_bounds : ∀ (α β : Bool) (st : Fin 2) (pos : Fin 4),
    2 ≤ blkR0 α β st pos ∧ blkR0 α β st pos < 10 := by decide

private lemma blkL0_inj : ∀ (α β : Bool) (p1 p2 : Fin 2 × Fin 4),
    blkL0 α β p1.1 p1.2 = blkL0 α β p2.1 p2.2 → p1 = p2 := by decide

private lemma blkR0_inj : ∀ (α β : Bool) (p1 p2 : Fin 2 × Fin 4),
    blkR0 α β p1.1 p1.2 = blkR0 α β p2.1 p2.2 → p1 = p2 := by decide

private lemma blk0_step_even : ∀ (α β : Bool) (st : Fin 2) (pos : Fin 4),
    (blkL0 α β st pos, blkR0 α β st pos) ∈ blkAlpha0 α ∪ blkBeta0 β := by decide

private lemma blk0_step_odd : ∀ (α β : Bool) (st : Fin 2) (pos : Fin 4),
    (if h : pos.val + 1 < 4 then blkL0 α β st ⟨pos.val + 1, h⟩ else blkEndL0 α β st,
      blkR0 α β st pos) ∈ blkAlpha0 α ∪ blkBeta0 β := by decide

private lemma blkAlpha0_card : ∀ α : Bool, (blkAlpha0 α).card = 14 := by decide

private lemma blkBeta0_card : ∀ β : Bool, (blkBeta0 β).card = 2 := by decide

private lemma blk0_disj : ∀ α β : Bool, Disjoint (blkAlpha0 α) (blkBeta0 β) := by decide

private lemma blkAlpha0_in_box : ∀ α : Bool, ∀ e ∈ blkAlpha0 α,
    e.1 ≤ 9 ∧ 2 ≤ e.2 ∧ e.2 < 10 ∧
    ¬ ((e.1 = 2 ∨ e.1 = 3) ∧ (e.2 = 2 ∨ e.2 = 3)) := by decide

private lemma blkBeta0_in_box : ∀ β : Bool, ∀ e ∈ blkBeta0 β,
    (e.1 = 2 ∨ e.1 = 3) ∧ (e.2 = 2 ∨ e.2 = 3) := by decide

private lemma blkAlpha0_distinguish : ∀ α : Bool, ((4, 3) ∈ blkAlpha0 α) ↔ α = false := by decide

private lemma blkBeta0_distinguish : ∀ β : Bool, ((2, 2) ∈ blkBeta0 β) ↔ β = false := by decide

private lemma blkL0_zero : ∀ (α β : Bool) (st : Fin 2),
    blkL0 α β st 0 = st.val := by decide

private lemma congr_blkL {k1 k2 : ℕ} {a1 a2 b1 b2 : Bool} {s1 s2 : Fin 2} {p1 p2 : Fin 4}
    (hk : k1 = k2) (ha : a1 = a2) (hb : b1 = b2) (hs : s1 = s2) (hp : p1 = p2) :
    blkL k1 a1 b1 s1 p1 = blkL k2 a2 b2 s2 p2 := by
  subst hk ha hb hs hp; rfl

private lemma congr_blkR {k1 k2 : ℕ} {a1 a2 b1 b2 : Bool} {s1 s2 : Fin 2} {p1 p2 : Fin 4}
    (hk : k1 = k2) (ha : a1 = a2) (hb : b1 = b2) (hs : s1 = s2) (hp : p1 = p2) :
    blkR k1 a1 b1 s1 p1 = blkR k2 a2 b2 s2 p2 := by
  subst hk ha hb hs hp; rfl

private lemma blkL_bounds (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) :
    8 * k ≤ blkL k α β st pos ∧ blkL k α β st pos < 8 * k + 8 := by
  have := blkL0_bounds α β st pos
  dsimp only [blkL]; omega

private lemma blkR_bounds (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) :
    8 * k + 2 ≤ blkR k α β st pos ∧ blkR k α β st pos < 8 * k + 10 := by
  have := blkR0_bounds α β st pos
  dsimp only [blkR]; omega

private lemma blkL_inj (k : ℕ) (α β : Bool) {s1 s2 : Fin 2} {p1 p2 : Fin 4}
    (h : blkL k α β s1 p1 = blkL k α β s2 p2) : s1 = s2 ∧ p1 = p2 := by
  dsimp only [blkL] at h
  have hp := blkL0_inj α β (s1, p1) (s2, p2) (Nat.add_left_cancel h)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma blkR_inj (k : ℕ) (α β : Bool) {s1 s2 : Fin 2} {p1 p2 : Fin 4}
    (h : blkR k α β s1 p1 = blkR k α β s2 p2) : s1 = s2 ∧ p1 = p2 := by
  dsimp only [blkR] at h
  have hp := blkR0_inj α β (s1, p1) (s2, p2) (Nat.add_left_cancel h)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private lemma blk_step_even_mem (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) :
    (blkL k α β st pos, blkR k α β st pos) ∈ blkAlphaEdges k α ∪ blkBetaEdges k β := by
  have h0 := blk0_step_even α β st pos
  rw [blkAlphaEdges, blkBetaEdges, ← Finset.image_union]
  exact Finset.mem_image.mpr ⟨(blkL0 α β st pos, blkR0 α β st pos), h0, rfl⟩

private lemma blk_step_odd_mem (k : ℕ) (α β : Bool) (st : Fin 2) (pos : Fin 4) :
    (if h : pos.val + 1 < 4 then blkL k α β st ⟨pos.val + 1, h⟩ else blkEndL k α β st,
      blkR k α β st pos) ∈ blkAlphaEdges k α ∪ blkBetaEdges k β := by
  have h0 := blk0_step_odd α β st pos
  rw [blkAlphaEdges, blkBetaEdges, ← Finset.image_union]
  refine Finset.mem_image.mpr ⟨_, h0, ?_⟩
  dsimp only [shiftEdge, blkL, blkR, blkEndL]
  split_ifs <;> rfl

private lemma blkAlpha_card (k : ℕ) (α : Bool) : (blkAlphaEdges k α).card = 14 := by
  rw [blkAlphaEdges, Finset.card_image_of_injective _ (shiftEdge_inj k), blkAlpha0_card]

private lemma blkBeta_card (k : ℕ) (β : Bool) : (blkBetaEdges k β).card = 2 := by
  rw [blkBetaEdges, Finset.card_image_of_injective _ (shiftEdge_inj k), blkBeta0_card]

private lemma blk_disj_alpha_beta (k : ℕ) (α β : Bool) :
    Disjoint (blkAlphaEdges k α) (blkBetaEdges k β) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨e2, he2, heq⟩ := Finset.mem_image.mp hb
  have h12 := shiftEdge_inj k heq
  subst h12
  exact Finset.disjoint_left.mp (blk0_disj α β) he1 he2

private lemma blkAlpha_in_box (k : ℕ) (α : Bool) {e : ℕ × ℕ} (he : e ∈ blkAlphaEdges k α) :
    8 * k ≤ e.1 ∧ e.1 ≤ 8 * k + 9 ∧ 8 * k + 2 ≤ e.2 ∧ e.2 < 8 * k + 10 ∧
    ¬ ((e.1 = 8 * k + 2 ∨ e.1 = 8 * k + 3) ∧ (e.2 = 8 * k + 2 ∨ e.2 = 8 * k + 3)) := by
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
  have hb := blkAlpha0_in_box α e0 he0
  dsimp only [shiftEdge]
  omega

private lemma blkBeta_in_box (k : ℕ) (β : Bool) {e : ℕ × ℕ} (he : e ∈ blkBetaEdges k β) :
    (e.1 = 8 * k + 2 ∨ e.1 = 8 * k + 3) ∧ (e.2 = 8 * k + 2 ∨ e.2 = 8 * k + 3) := by
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
  have hb := blkBeta0_in_box β e0 he0
  dsimp only [shiftEdge]
  omega

private lemma blkAlpha_distinguish (k : ℕ) (α : Bool) :
    ((8 * k + 4, 8 * k + 3) ∈ blkAlphaEdges k α) ↔ α = false := by
  rw [blkAlphaEdges, ← blkAlpha0_distinguish α]
  constructor
  · intro h
    obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp h
    have : e0 = (4, 3) := shiftEdge_inj k heq
    rwa [← this]
  · intro h
    exact Finset.mem_image.mpr ⟨(4, 3), h, rfl⟩

private lemma blkBeta_distinguish (k : ℕ) (β : Bool) :
    ((8 * k + 2, 8 * k + 2) ∈ blkBetaEdges k β) ↔ β = false := by
  rw [blkBetaEdges, ← blkBeta0_distinguish β]
  constructor
  · intro h
    obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp h
    have : e0 = (2, 2) := shiftEdge_inj k heq
    rwa [← this]
  · intro h
    exact Finset.mem_image.mpr ⟨(2, 2), h, rfl⟩

private def cumPar {q : ℕ} (cfg : Fin (2 * q) → Bool × Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if h : k < 2 * q then xor (cumPar cfg k) ((cfg ⟨k, h⟩).1 && (cfg ⟨k, h⟩).2)
    else cumPar cfg k

private def pathNodeIdx {m q : ℕ} (cfg : Fin (2 * q) → Bool × Bool)
    (j : Fin 2) (t : Fin (2 * m + 2)) : ℕ ⊕ ℕ :=
  if hblk : t.val < 16 * q then
    let k := t.val / 8
    have hk : k < 2 * q := by omega
    let st : Fin 2 := ⟨if xor (cumPar cfg k) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
    let r8 := t.val % 8
    if r8 % 2 = 0 then
      Sum.inl (blkL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩)
    else
      Sum.inr (blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩)
  else
    let stBit : ℕ := if xor (cumPar cfg (2 * q)) (j.val = 1) then 1 else 0
    let rem := t.val - 16 * q
    if t.val = 2 * m + 1 then
      Sum.inr stBit
    else if rem % 2 = 0 then
      Sum.inl (16 * q + stBit + rem)
    else
      Sum.inr (16 * q + 2 + stBit + (rem - 1))

private def tailEdges (m q : ℕ) : Finset (ℕ × ℕ) :=
  let rem := (2 * m + 2 - (16 * q + 2)) / 2
  ((Finset.range rem).biUnion (fun j =>
    {(16*q + 2*j, 16*q + 2 + 2*j), (16*q + 2 + 2*j, 16*q + 2 + 2*j),
     (16*q + 1 + 2*j, 16*q + 3 + 2*j), (16*q + 3 + 2*j, 16*q + 3 + 2*j)})) ∪
  {(16*q + 2*rem, 0), (16*q + 1 + 2*rem, 1)}

private lemma tailEdges_card {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2) :
    (tailEdges m q).card ≤ 2 * (2 * m + 1 - 16 * q) := by
  let rem := (2 * m + 2 - (16 * q + 2)) / 2
  have hrem : 2 * rem = 2 * m + 2 - (16 * q + 2) := by omega
  have h1 : ((Finset.range rem).biUnion (fun j =>
      ({(16*q + 2*j, 16*q + 2 + 2*j), (16*q + 2 + 2*j, 16*q + 2 + 2*j),
        (16*q + 1 + 2*j, 16*q + 3 + 2*j), (16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ)))).card ≤
      4 * rem := by
    calc _ ≤ ∑ _j ∈ Finset.range rem, 4 := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
          have hle1 := Finset.card_insert_le (16*q + 2*j, 16*q + 2 + 2*j)
            ({(16*q + 2 + 2*j, 16*q + 2 + 2*j), (16*q + 1 + 2*j, 16*q + 3 + 2*j),
              (16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ))
          have hle2 := Finset.card_insert_le (16*q + 2 + 2*j, 16*q + 2 + 2*j)
            ({(16*q + 1 + 2*j, 16*q + 3 + 2*j), (16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ))
          have hle3 := Finset.card_insert_le (16*q + 1 + 2*j, 16*q + 3 + 2*j)
            ({(16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ))
          rw [Finset.card_singleton] at hle3; omega
      _ = 4 * rem := by simp [mul_comm]
  have h2 : ({(16*q + 2*rem, 0), (16*q + 1 + 2*rem, 1)} : Finset (ℕ × ℕ)).card ≤ 2 := by
    have := Finset.card_insert_le (16*q + 2*rem, 0) ({(16*q + 1 + 2*rem, 1)} : Finset (ℕ × ℕ))
    rw [Finset.card_singleton] at this; omega
  have h3 := Finset.card_union_le
    ((Finset.range rem).biUnion (fun j =>
      ({(16*q + 2*j, 16*q + 2 + 2*j), (16*q + 2 + 2*j, 16*q + 2 + 2*j),
        (16*q + 1 + 2*j, 16*q + 3 + 2*j), (16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ))))
    ({(16*q + 2*rem, 0), (16*q + 1 + 2*rem, 1)} : Finset (ℕ × ℕ))
  change (((Finset.range rem).biUnion (fun j =>
      ({(16*q + 2*j, 16*q + 2 + 2*j), (16*q + 2 + 2*j, 16*q + 2 + 2*j),
        (16*q + 1 + 2*j, 16*q + 3 + 2*j), (16*q + 3 + 2*j, 16*q + 3 + 2*j)} : Finset (ℕ × ℕ)))) ∪
    ({(16*q + 2*rem, 0), (16*q + 1 + 2*rem, 1)} : Finset (ℕ × ℕ))).card ≤ 2 * (2 * m + 1 - 16 * q)
  omega

private lemma tailEdges_bounds {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    {e : ℕ × ℕ} (he : e ∈ tailEdges m q) :
    e.1 < 2 * m + 2 ∧ e.2 < 2 * m + 2 ∧ (e.2 < 2 ∨ 16 * q + 2 ≤ e.2) := by
  let rem := (2 * m + 2 - (16 * q + 2)) / 2
  have hrem : 2 * rem = 2 * m + 2 - (16 * q + 2) := by omega
  simp only [tailEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with ⟨j, hj, rfl | rfl | rfl | rfl⟩ | (rfl | rfl) <;> dsimp only <;> omega

private def rawEdges {m q : ℕ} (cfg : Fin (2 * q) → Bool × Bool) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin (2 * q))).biUnion (fun k =>
    blkAlphaEdges k.val (cfg k).1 ∪ blkBetaEdges k.val (cfg k).2)) ∪ tailEdges m q

private lemma rawEdges_bounds {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) {e : ℕ × ℕ} (he : e ∈ rawEdges (m := m) cfg) :
    e.1 < 2 * m + 2 ∧ e.2 < 2 * m + 2 := by
  simp only [rawEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
  rcases he with ⟨k, ha | hb⟩ | ht
  · have := blkAlpha_in_box k.val (cfg k).1 ha
    have hk := k.isLt; omega
  · have := blkBeta_in_box k.val (cfg k).2 hb
    have hk := k.isLt; omega
  · have := tailEdges_bounds hn ht; omega

private lemma rawEdges_card_le {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) :
    (rawEdges (m := m) cfg).card ≤ 2 * (2 * m + 1) := by
  have h1 : ((Finset.univ : Finset (Fin (2 * q))).biUnion (fun k =>
      blkAlphaEdges k.val (cfg k).1 ∪ blkBetaEdges k.val (cfg k).2)).card ≤ 32 * q := by
    calc _ ≤ ∑ k : Fin (2 * q), (blkAlphaEdges k.val (cfg k).1 ∪ blkBetaEdges k.val (cfg k).2).card :=
          Finset.card_biUnion_le
      _ = ∑ k : Fin (2 * q), 16 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_union_of_disjoint (blk_disj_alpha_beta k.val _ _),
              blkAlpha_card, blkBeta_card]
      _ = 32 * q := by simp; ring
  have h2 := tailEdges_card hn
  have h3 := Finset.card_union_le
    ((Finset.univ : Finset (Fin (2 * q))).biUnion (fun k =>
      blkAlphaEdges k.val (cfg k).1 ∪ blkBetaEdges k.val (cfg k).2))
    (tailEdges m q)
  dsimp only [rawEdges]
  omega

private lemma pathNodeIdx_bounds {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) (j : Fin 2) (t : Fin (2 * m + 2)) :
    match pathNodeIdx cfg j t with
    | Sum.inl u => u < 2 * m + 2
    | Sum.inr v => v < 2 * m + 2 := by
  have ht := t.isLt
  by_cases hblk : t.val < 16 * q
  · by_cases hmod : t.val % 8 % 2 = 0
    · simp only [pathNodeIdx, hblk, ↓reduceDIte, hmod, ↓reduceIte]
      have := blkL_bounds (t.val / 8) (cfg ⟨t.val / 8, by omega⟩).1 (cfg ⟨t.val / 8, by omega⟩).2
        ⟨if xor (cumPar cfg (t.val / 8)) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
        ⟨t.val % 8 / 2, by omega⟩
      omega
    · simp only [pathNodeIdx, hblk, ↓reduceDIte, hmod, ↓reduceIte]
      have := blkR_bounds (t.val / 8) (cfg ⟨t.val / 8, by omega⟩).1 (cfg ⟨t.val / 8, by omega⟩).2
        ⟨if xor (cumPar cfg (t.val / 8)) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
        ⟨t.val % 8 / 2, by omega⟩
      omega
  · by_cases hlast : t.val = 2 * m + 1
    · simp only [pathNodeIdx, hblk, ↓reduceDIte, hlast, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hrem : (t.val - 16 * q) % 2 = 0
      · simp only [pathNodeIdx, hblk, ↓reduceDIte, hlast, ↓reduceIte, hrem]
        split_ifs <;> omega
      · simp only [pathNodeIdx, hblk, ↓reduceDIte, hlast, ↓reduceIte, hrem]
        split_ifs <;> omega

private lemma pathNodeIdx_inj {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) :
    Function.Injective (fun p : Fin 2 × Fin (2 * m + 2) => pathNodeIdx cfg p.1 p.2) := by
  rintro ⟨j1, t1⟩ ⟨j2, t2⟩ heq
  have h1lt := t1.isLt
  have h2lt := t2.isLt
  have hst_inj : ∀ (p : Bool) (a b : Fin 2),
      (if xor p (a.val = 1) then (1 : ℕ) else 0) = (if xor p (b.val = 1) then 1 else 0) → a = b := by
    intro p a b h
    fin_cases a <;> fin_cases b <;> cases p <;> simp at h ⊢
  have hst1_le : (if xor (cumPar cfg (2 * q)) (j1.val = 1) then (1 : ℕ) else 0) ≤ 1 := by
    split_ifs <;> omega
  have hst2_le : (if xor (cumPar cfg (2 * q)) (j2.val = 1) then (1 : ℕ) else 0) ≤ 1 := by
    split_ifs <;> omega
  by_cases h1 : t1.val < 16 * q
  · by_cases h1e : t1.val % 8 % 2 = 0
    · simp only [pathNodeIdx, h1, ↓reduceDIte, h1e, ↓reduceIte] at heq
      have hb1 := blkL_bounds (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
        ⟨if xor (cumPar cfg (t1.val / 8)) (j1.val = 1) then 1 else 0, by split_ifs <;> omega⟩
        ⟨t1.val % 8 / 2, by omega⟩
      by_cases h2 : t2.val < 16 * q
      · by_cases h2e : t2.val % 8 % 2 = 0
        · simp only [pathNodeIdx, h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          have hu := Sum.inl.inj heq
          have hb2 := blkL_bounds (t2.val / 8) (cfg ⟨t2.val / 8, by omega⟩).1 (cfg ⟨t2.val / 8, by omega⟩).2
            ⟨if xor (cumPar cfg (t2.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
            ⟨t2.val % 8 / 2, by omega⟩
          have hk : t1.val / 8 = t2.val / 8 := by omega
          have hu' : blkL (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t1.val / 8)) (j1.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t1.val % 8 / 2, by omega⟩ =
            blkL (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t1.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t2.val % 8 / 2, by omega⟩ := by
            rw [hu]
            exact congr_blkL hk.symm (congrArg (fun k => (cfg k).1) (Fin.ext hk.symm))
              (congrArg (fun k => (cfg k).2) (Fin.ext hk.symm))
              (Fin.ext (by dsimp only; simp only [hk])) rfl
          obtain ⟨hst_eq, hpos_eq⟩ := blkL_inj (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2 hu'
          have hst := congrArg Fin.val hst_eq
          have hpos := congrArg Fin.val hpos_eq
          dsimp only at hst hpos
          exact Prod.ext (hst_inj _ j1 j2 hst) (Fin.ext (by change t1.val = t2.val; omega))
        · simp only [pathNodeIdx, h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          exact absurd heq (by simp)
      · simp only [pathNodeIdx, h2, ↓reduceDIte] at heq
        by_cases h2l : t2.val = 2 * m + 1
        · simp only [h2l, ↓reduceIte] at heq
          exact absurd heq (by simp)
        · by_cases h2r : (t2.val - 16 * q) % 2 = 0
          · simp only [h2l, ↓reduceIte, h2r] at heq
            have hu := Sum.inl.inj heq
            omega
          · simp only [h2l, ↓reduceIte, h2r] at heq
            exact absurd heq (by simp)
    · simp only [pathNodeIdx, h1, ↓reduceDIte, h1e, ↓reduceIte] at heq
      have hb1 := blkR_bounds (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
        ⟨if xor (cumPar cfg (t1.val / 8)) (j1.val = 1) then 1 else 0, by split_ifs <;> omega⟩
        ⟨t1.val % 8 / 2, by omega⟩
      by_cases h2 : t2.val < 16 * q
      · by_cases h2e : t2.val % 8 % 2 = 0
        · simp only [pathNodeIdx, h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          exact absurd heq (by simp)
        · simp only [pathNodeIdx, h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          have hv := Sum.inr.inj heq
          have hb2 := blkR_bounds (t2.val / 8) (cfg ⟨t2.val / 8, by omega⟩).1 (cfg ⟨t2.val / 8, by omega⟩).2
            ⟨if xor (cumPar cfg (t2.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
            ⟨t2.val % 8 / 2, by omega⟩
          have hk : t1.val / 8 = t2.val / 8 := by omega
          have hv' : blkR (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t1.val / 8)) (j1.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t1.val % 8 / 2, by omega⟩ =
            blkR (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t1.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t2.val % 8 / 2, by omega⟩ := by
            rw [hv]
            exact congr_blkR hk.symm (congrArg (fun k => (cfg k).1) (Fin.ext hk.symm))
              (congrArg (fun k => (cfg k).2) (Fin.ext hk.symm))
              (Fin.ext (by dsimp only; simp only [hk])) rfl
          obtain ⟨hst_eq, hpos_eq⟩ := blkR_inj (t1.val / 8) (cfg ⟨t1.val / 8, by omega⟩).1 (cfg ⟨t1.val / 8, by omega⟩).2 hv'
          have hst := congrArg Fin.val hst_eq
          have hpos := congrArg Fin.val hpos_eq
          dsimp only at hst hpos
          exact Prod.ext (hst_inj _ j1 j2 hst) (Fin.ext (by change t1.val = t2.val; omega))
      · simp only [pathNodeIdx, h2, ↓reduceDIte] at heq
        by_cases h2l : t2.val = 2 * m + 1
        · simp only [h2l, ↓reduceIte] at heq
          have hv := Sum.inr.inj heq
          omega
        · by_cases h2r : (t2.val - 16 * q) % 2 = 0
          · simp only [h2l, ↓reduceIte, h2r] at heq
            exact absurd heq (by simp)
          · simp only [h2l, ↓reduceIte, h2r] at heq
            have hv := Sum.inr.inj heq
            omega
  · simp only [pathNodeIdx, h1, ↓reduceDIte] at heq
    by_cases h1l : t1.val = 2 * m + 1
    · simp only [h1l, ↓reduceIte] at heq
      by_cases h2 : t2.val < 16 * q
      · by_cases h2e : t2.val % 8 % 2 = 0
        · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          exact absurd heq (by simp)
        · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
          have hv := Sum.inr.inj heq
          have hb2 := blkR_bounds (t2.val / 8) (cfg ⟨t2.val / 8, by omega⟩).1 (cfg ⟨t2.val / 8, by omega⟩).2
            ⟨if xor (cumPar cfg (t2.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
            ⟨t2.val % 8 / 2, by omega⟩
          omega
      · simp only [h2, ↓reduceDIte] at heq
        by_cases h2l : t2.val = 2 * m + 1
        · simp only [h2l, ↓reduceIte] at heq
          have hv := Sum.inr.inj heq
          exact Prod.ext (hst_inj _ j1 j2 hv) (Fin.ext (by change t1.val = t2.val; omega))
        · by_cases h2r : (t2.val - 16 * q) % 2 = 0
          · simp only [h2l, ↓reduceIte, h2r] at heq
            exact absurd heq (by simp)
          · simp only [h2l, ↓reduceIte, h2r] at heq
            have hv := Sum.inr.inj heq
            omega
    · by_cases h1r : (t1.val - 16 * q) % 2 = 0
      · simp only [h1l, ↓reduceIte, h1r] at heq
        by_cases h2 : t2.val < 16 * q
        · by_cases h2e : t2.val % 8 % 2 = 0
          · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
            have hu := Sum.inl.inj heq
            have hb2 := blkL_bounds (t2.val / 8) (cfg ⟨t2.val / 8, by omega⟩).1 (cfg ⟨t2.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t2.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t2.val % 8 / 2, by omega⟩
            omega
          · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
            exact absurd heq (by simp)
        · simp only [h2, ↓reduceDIte] at heq
          by_cases h2l : t2.val = 2 * m + 1
          · simp only [h2l, ↓reduceIte] at heq
            exact absurd heq (by simp)
          · by_cases h2r : (t2.val - 16 * q) % 2 = 0
            · simp only [h2l, ↓reduceIte, h2r] at heq
              have hu := Sum.inl.inj heq
              have hst : (if xor (cumPar cfg (2 * q)) (j1.val = 1) then (1 : ℕ) else 0) =
                  (if xor (cumPar cfg (2 * q)) (j2.val = 1) then 1 else 0) := by omega
              rw [hst] at hu
              exact Prod.ext (hst_inj _ j1 j2 hst) (Fin.ext (by change t1.val = t2.val; omega))
            · simp only [h2l, ↓reduceIte, h2r] at heq
              exact absurd heq (by simp)
      · simp only [h1l, ↓reduceIte, h1r] at heq
        by_cases h2 : t2.val < 16 * q
        · by_cases h2e : t2.val % 8 % 2 = 0
          · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
            exact absurd heq (by simp)
          · simp only [h2, ↓reduceDIte, h2e, ↓reduceIte] at heq
            have hv := Sum.inr.inj heq
            have hb2 := blkR_bounds (t2.val / 8) (cfg ⟨t2.val / 8, by omega⟩).1 (cfg ⟨t2.val / 8, by omega⟩).2
              ⟨if xor (cumPar cfg (t2.val / 8)) (j2.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              ⟨t2.val % 8 / 2, by omega⟩
            omega
        · simp only [h2, ↓reduceDIte] at heq
          by_cases h2l : t2.val = 2 * m + 1
          · simp only [h2l, ↓reduceIte] at heq
            have hv := Sum.inr.inj heq
            omega
          · by_cases h2r : (t2.val - 16 * q) % 2 = 0
            · simp only [h2l, ↓reduceIte, h2r] at heq
              exact absurd heq (by simp)
            · simp only [h2l, ↓reduceIte, h2r] at heq
              have hv := Sum.inr.inj heq
              have hst : (if xor (cumPar cfg (2 * q)) (j1.val = 1) then (1 : ℕ) else 0) =
                  (if xor (cumPar cfg (2 * q)) (j2.val = 1) then 1 else 0) := by omega
              rw [hst] at hv
              exact Prod.ext (hst_inj _ j1 j2 hst) (Fin.ext (by change t1.val = t2.val; omega))

private lemma pathNodeIdx_step {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) (j : Fin 2) (i : Fin (2 * m + 1)) :
    ∃ e ∈ rawEdges (m := m) cfg,
      (pathNodeIdx cfg j i.castSucc = Sum.inl e.1 ∧ pathNodeIdx cfg j i.succ = Sum.inr e.2) ∨
      (pathNodeIdx cfg j i.castSucc = Sum.inr e.2 ∧ pathNodeIdx cfg j i.succ = Sum.inl e.1) := by
  have hi := i.isLt
  by_cases hblk : i.val < 16 * q
  · let k := i.val / 8
    have hk : k < 2 * q := by omega
    let st : Fin 2 := ⟨if xor (cumPar cfg k) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
    let r8 := i.val % 8
    by_cases hev : r8 % 2 = 0
    · have hi1 : i.val + 1 < 16 * q := by omega
      have hk1 : (i.val + 1) / 8 = k := by omega
      have hr1 : (i.val + 1) % 8 = r8 + 1 := by omega
      have hpos1 : (r8 + 1) / 2 = r8 / 2 := by omega
      have hL : pathNodeIdx cfg j i.castSucc =
          Sum.inl (blkL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩) := by
        simp [pathNodeIdx, hblk, k, st, r8, hev]
      have hR : pathNodeIdx cfg j i.succ =
          Sum.inr (blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩) := by
        have hm1 : (i.val + 1) % 8 % 2 ≠ 0 := by omega
        simp only [pathNodeIdx, Fin.val_succ, hi1, ↓reduceDIte, hm1, ↓reduceIte]
        exact congrArg Sum.inr (congr_blkR hk1
          (congrArg (fun x => (cfg x).1) (Fin.ext hk1))
          (congrArg (fun x => (cfg x).2) (Fin.ext hk1))
          (Fin.ext (by dsimp only [st]; simp only [hk1]))
          (Fin.ext (by dsimp only; omega)))
      refine ⟨(blkL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩,
               blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩), ?_, Or.inl ⟨hL, hR⟩⟩
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩)
      exact blk_step_even_mem k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩
    · have hR : pathNodeIdx cfg j i.castSucc =
          Sum.inr (blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩) := by
        have hev' : i.val % 8 % 2 ≠ 0 := hev
        simp only [pathNodeIdx, Fin.val_castSucc, hblk, ↓reduceDIte, hev', ↓reduceIte, k, st, r8]
      by_cases hlast8 : r8 = 7
      · have hnxt_val : i.val + 1 = 8 * (k + 1) := by omega
        have hpar_step : cumPar cfg (k + 1) = xor (cumPar cfg k) ((cfg ⟨k, hk⟩).1 && (cfg ⟨k, hk⟩).2) := by
          simp [cumPar, hk]
        have hxor_eq : (if xor (cumPar cfg (k + 1)) (j.val = 1) then (1 : ℕ) else 0) =
            (if xor ((cfg ⟨k, hk⟩).1 && (cfg ⟨k, hk⟩).2) (st.val = 1) then 1 else 0) := by
          have hbool : ∀ (c a b : Bool) (jj : Fin 2),
              (if xor (xor c (a && b)) (jj.val = 1) then (1 : ℕ) else 0) =
              (if xor (a && b) ((if xor c (jj.val = 1) then (1 : ℕ) else 0) = 1) then 1 else 0) := by
            decide
          rw [hpar_step]
          exact hbool (cumPar cfg k) (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 j
        have hL : pathNodeIdx cfg j i.succ = Sum.inl (blkEndL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st) := by
          by_cases hlt16 : i.val + 1 < 16 * q
          · have hk1 : (i.val + 1) / 8 = k + 1 := by omega
            have hr1 : (i.val + 1) % 8 = 0 := by omega
            simp only [pathNodeIdx, Fin.val_succ, hlt16, ↓reduceDIte, hr1, Nat.zero_mod, ↓reduceIte]
            congr 1
            have h0 : ∀ α' β' (s' : Fin 2), blkL (k + 1) α' β' s' ⟨0, by omega⟩ = 8 * (k + 1) + s'.val := by
              intro α' β' s'; simp [blkL, blkL0_zero]
            have hstep : blkL ((i.val + 1) / 8) (cfg ⟨(i.val + 1) / 8, by omega⟩).1
                (cfg ⟨(i.val + 1) / 8, by omega⟩).2
                ⟨if xor (cumPar cfg ((i.val + 1) / 8)) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
                ⟨0 / 2, by omega⟩ =
              8 * (k + 1) + (if xor (cumPar cfg (k + 1)) (j.val = 1) then 1 else 0) := by
              have := h0 (cfg ⟨(i.val + 1) / 8, by omega⟩).1 (cfg ⟨(i.val + 1) / 8, by omega⟩).2
                ⟨if xor (cumPar cfg ((i.val + 1) / 8)) (j.val = 1) then 1 else 0, by split_ifs <;> omega⟩
              simp only [hk1] at this ⊢
              exact this
            rw [hstep, hxor_eq]
            dsimp only [blkEndL, blkEndL0]
            omega
          · have hk_eq : k + 1 = 2 * q := by omega
            have hnotlast : i.val + 1 ≠ 2 * m + 1 := by omega
            have hrem0 : (i.val + 1 - 16 * q) % 2 = 0 := by omega
            simp only [pathNodeIdx, Fin.val_succ, hlt16, ↓reduceDIte, hnotlast, ↓reduceIte, hrem0]
            congr 1
            have hpar2q : cumPar cfg (2 * q) = cumPar cfg (k + 1) := congrArg (cumPar cfg) hk_eq.symm
            rw [hpar2q, hxor_eq]
            dsimp only [blkEndL, blkEndL0]
            omega
        refine ⟨(blkEndL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st,
                 blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨3, by omega⟩), ?_, ?_⟩
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩)
          have := blk_step_odd_mem k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨3, by omega⟩
          simpa using this
        · right
          refine ⟨?_, hL⟩
          rw [hR]
          congr 2; apply Fin.ext; dsimp only; omega
      · have hlt16 : i.val + 1 < 16 * q := by omega
        have hk1 : (i.val + 1) / 8 = k := by omega
        have hr1 : (i.val + 1) % 8 = r8 + 1 := by omega
        have hm1 : (i.val + 1) % 8 % 2 = 0 := by omega
        have hpos_lt : r8 / 2 + 1 < 4 := by omega
        have hL : pathNodeIdx cfg j i.succ =
            Sum.inl (blkL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2 + 1, hpos_lt⟩) := by
          simp only [pathNodeIdx, Fin.val_succ, hlt16, ↓reduceDIte, hm1, ↓reduceIte]
          exact congrArg Sum.inl (congr_blkL hk1
            (congrArg (fun x => (cfg x).1) (Fin.ext hk1))
            (congrArg (fun x => (cfg x).2) (Fin.ext hk1))
            (Fin.ext (by dsimp only [st]; simp only [hk1]))
            (Fin.ext (by dsimp only; omega)))
        refine ⟨(blkL k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2 + 1, hpos_lt⟩,
                 blkR k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩), ?_, Or.inr ⟨hR, hL⟩⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, ?_⟩)
        have := blk_step_odd_mem k (cfg ⟨k, hk⟩).1 (cfg ⟨k, hk⟩).2 st ⟨r8 / 2, by omega⟩
        simpa [hpos_lt] using this
  · let stBit : ℕ := if xor (cumPar cfg (2 * q)) (j.val = 1) then 1 else 0
    have hst01 : stBit = 0 ∨ stBit = 1 := by dsimp only [stBit]; split_ifs <;> omega
    let rem := (2 * m + 2 - (16 * q + 2)) / 2
    have hrem_eq : 2 * rem = 2 * m + 2 - (16 * q + 2) := by omega
    have hi1_nblk : ¬ (i.val + 1 < 16 * q) := by omega
    by_cases hlast : i.val + 1 = 2 * m + 1
    · have h1 : pathNodeIdx cfg j i.castSucc = Sum.inl (16 * q + stBit + 2 * rem) := by
        have hne : i.val ≠ 2 * m + 1 := by omega
        have hev : (i.val - 16 * q) % 2 = 0 := by omega
        simp only [pathNodeIdx, Fin.val_castSucc, hblk, ↓reduceDIte, hne, ↓reduceIte, hev]
        congr 1; dsimp only [stBit]; omega
      have h2 : pathNodeIdx cfg j i.succ = Sum.inr stBit := by
        simp only [pathNodeIdx, Fin.val_succ, hi1_nblk, ↓reduceDIte]
        simp only [hlast, ↓reduceIte, stBit]
      refine ⟨(16 * q + stBit + 2 * rem, stBit), ?_, Or.inl ⟨h1, h2⟩⟩
      refine Finset.mem_union_right _ ?_
      dsimp only [tailEdges]
      refine Finset.mem_union_right _ ?_
      rcases hst01 with h0 | h1'
      · rw [h0]; simp; omega
      · rw [h1']; simp; omega
    · by_cases hev : (i.val - 16 * q) % 2 = 0
      · let t := (i.val - 16 * q) / 2
        have ht_lt : t < rem := by omega
        have h1 : pathNodeIdx cfg j i.castSucc = Sum.inl (16 * q + stBit + 2 * t) := by
          have hne : i.val ≠ 2 * m + 1 := by omega
          simp only [pathNodeIdx, Fin.val_castSucc, hblk, ↓reduceDIte, hne, ↓reduceIte, hev]
          congr 1; dsimp only [stBit]; omega
        have h2 : pathNodeIdx cfg j i.succ = Sum.inr (16 * q + 2 + stBit + 2 * t) := by
          have hne : i.val + 1 ≠ 2 * m + 1 := hlast
          have hodd : (i.val + 1 - 16 * q) % 2 ≠ 0 := by omega
          simp only [pathNodeIdx, Fin.val_succ, hi1_nblk, ↓reduceDIte, hne, ↓reduceIte, hodd]
          congr 1; dsimp only [stBit]; omega
        refine ⟨(16 * q + stBit + 2 * t, 16 * q + 2 + stBit + 2 * t), ?_, Or.inl ⟨h1, h2⟩⟩
        refine Finset.mem_union_right _ ?_
        dsimp only [tailEdges]
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩)
        rcases hst01 with h0 | h1'
        · rw [h0]; simp
        · rw [h1']; simp
      · let t := (i.val - 16 * q - 1) / 2
        have ht_lt : t < rem := by omega
        have h1 : pathNodeIdx cfg j i.castSucc = Sum.inr (16 * q + 2 + stBit + 2 * t) := by
          have hne : i.val ≠ 2 * m + 1 := by omega
          simp only [pathNodeIdx, Fin.val_castSucc, hblk, ↓reduceDIte, hne, ↓reduceIte, hev]
          congr 1; dsimp only [stBit]; omega
        have h2 : pathNodeIdx cfg j i.succ = Sum.inl (16 * q + 2 + stBit + 2 * t) := by
          have hne : i.val + 1 ≠ 2 * m + 1 := hlast
          have hev1 : (i.val + 1 - 16 * q) % 2 = 0 := by omega
          simp only [pathNodeIdx, Fin.val_succ, hi1_nblk, ↓reduceDIte, hne, ↓reduceIte, hev1]
          congr 1; dsimp only [stBit]; omega
        refine ⟨(16 * q + 2 + stBit + 2 * t, 16 * q + 2 + stBit + 2 * t), ?_, Or.inr ⟨h1, h2⟩⟩
        refine Finset.mem_union_right _ ?_
        dsimp only [tailEdges]
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩)
        rcases hst01 with h0 | h1'
        · rw [h0]; simp
        · rw [h1']; simp

private lemma rawEdges_card_eq {m q : ℕ} (hn : 48 * q + 8 ≤ 2 * m + 2)
    (cfg : Fin (2 * q) → Bool × Bool) :
    (rawEdges (m := m) cfg).card = 2 * (2 * m + 1) := by
  have hle := rawEdges_card_le hn cfg
  have hge : 2 * (2 * m + 1) ≤ (rawEdges (m := m) cfg).card := by
    have hstep := fun (p : Fin 2 × Fin (2 * m + 1)) => pathNodeIdx_step hn cfg p.1 p.2
    choose edgeOf hedge_mem hedge_eq using hstep
    have hinj : Function.Injective edgeOf := by
      intro p1 p2 heq
      have h1 := hedge_eq p1
      have h2 := hedge_eq p2
      rw [heq] at h1
      have hinjN := pathNodeIdx_inj hn cfg
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · have hpeq := @hinjN (p1.1, p1.2.castSucc) (p2.1, p2.2.castSucc) (h1a.trans h2a.symm)
        have hj : p1.1 = p2.1 := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.1) hpeq
        have hi : p1.2.castSucc = p2.2.castSucc := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.2) hpeq
        exact Prod.ext hj (Fin.ext (by simpa using congrArg Fin.val hi))
      · have hA := @hinjN (p1.1, p1.2.castSucc) (p2.1, p2.2.succ) (h1a.trans h2b.symm)
        have hB := @hinjN (p1.1, p1.2.succ) (p2.1, p2.2.castSucc) (h1b.trans h2a.symm)
        have hi1 := congrArg (fun x => x.2.val) hA
        have hi2 := congrArg (fun x => x.2.val) hB
        simp at hi1 hi2; omega
      · have hA := @hinjN (p1.1, p1.2.castSucc) (p2.1, p2.2.succ) (h1a.trans h2b.symm)
        have hB := @hinjN (p1.1, p1.2.succ) (p2.1, p2.2.castSucc) (h1b.trans h2a.symm)
        have hi1 := congrArg (fun x => x.2.val) hA
        have hi2 := congrArg (fun x => x.2.val) hB
        simp at hi1 hi2; omega
      · have hpeq := @hinjN (p1.1, p1.2.castSucc) (p2.1, p2.2.castSucc) (h1a.trans h2a.symm)
        have hj : p1.1 = p2.1 := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.1) hpeq
        have hi : p1.2.castSucc = p2.2.castSucc := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.2) hpeq
        exact Prod.ext hj (Fin.ext (by simpa using congrArg Fin.val hi))
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))))
      edgeOf (fun p _ => hedge_mem p) (fun a _ b _ h => hinj h)
    simpa [Fintype.card_prod] using hcard
  omega

private lemma good_iff_crossed {m : ℕ} {s l t r : Fin (2 * m + 2)}
    {D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))}
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)))
    (hs0 : f (0, 0) = Sum.inl s) (hl0 : f (1, 0) = Sum.inl l)
    (hstep : ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1))
    (hcard : D.card = 2 * (2 * m + 1))
    (hend : (f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
            (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t))
    (htr : t ≠ r) :
    (∃ (c p : Fin 3) (left right : Fin (2 * m + 2) → Fin 3),
      c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2) ↔
    f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hcol⟩
    rcases hend with ⟨h0t, _⟩ | ⟨h0r, _⟩
    · exfalso
      let col : Fin (2 * m + 2) ⊕ Fin (2 * m + 2) → Fin 3 := Sum.elim left right
      have hcol_nc : ∀ x, col x ≠ c := by
        intro x; rcases x with u | v <;> [exact (hnc u).1; exact (hnc v).2]
      have hcol_step : ∀ i : Fin (2 * m + 1), col (f (0, i.castSucc)) ≠ col (f (0, i.succ)) := by
        intro i
        obtain ⟨e, heD, heq⟩ := hstep 0 i
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hcol e heD
        · rw [h1, h2]; exact (hcol e heD).symm
      have hparity : ∀ k : ℕ, (hk : k < 2 * m + 2) → (col (f (0, ⟨k, hk⟩)) = p ↔ k % 2 = 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          have h0 : (⟨0, by omega⟩ : Fin (2 * m + 2)) = 0 := rfl
          rw [h0, hs0]
          simp [col, hls]
        | succ k ih =>
          intro hk
          have hk' : k < 2 * m + 2 := by omega
          have hprev := ih hk'
          have hne := hcol_step ⟨k, by omega⟩
          have hc1 := hcol_nc (f (0, ⟨k, hk'⟩))
          have hc2 := hcol_nc (f (0, ⟨k + 1, hk⟩))
          have hflip : ∀ c p a b : Fin 3, c ≠ p → a ≠ c → b ≠ c → a ≠ b → (b = p ↔ a ≠ p) := by
            decide
          have hfl := hflip c p _ _ hcp hc1 hc2 hne
          rw [hfl, ne_eq, hprev]
          omega
      have hlast := (hparity (2 * m + 1) (by omega)).mpr (by omega)
      have hflast : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) := rfl
      rw [hflast, h0t] at hlast
      exact hrt hlast
    · exact h0r
  · intro h0r
    have h1t : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
      rcases hend with ⟨h0t, _⟩ | ⟨_, h1t⟩
      · exact absurd (Sum.inr.inj (h0t.symm.trans h0r)) htr
      · exact h1t
    let colIdx : Fin 2 × Fin (2 * m + 2) → Fin 3 := fun p =>
      if p.1 = 0 then (if p.2.val % 2 = 0 then 2 else 1)
      else (if p.2.val % 2 = 0 then 1 else 2)
    let col : Fin (2 * m + 2) ⊕ Fin (2 * m + 2) → Fin 3 := fun x => colIdx (f.symm x)
    refine ⟨0, 1, fun u => col (Sum.inl u), fun v => col (Sum.inr v), by decide, ?_, ?_, ?_, ?_⟩
    · have : f.symm (Sum.inl s) = (0, 0) := by rw [← hs0, Equiv.symm_apply_apply]
      simp [col, this, colIdx]
    · have : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by
        rw [← h1t, Equiv.symm_apply_apply]
      simp only [col, this, colIdx]
      simp
    · intro i
      constructor <;>
        · dsimp only [col, colIdx]
          split_ifs <;> decide
    · have hstep' := fun (p : Fin 2 × Fin (2 * m + 1)) => hstep p.1 p.2
      choose edgeOf hedge_mem hedge_eq using hstep'
      have hinj : Function.Injective edgeOf := by
        intro p1 p2 heq
        have h1 := hedge_eq p1
        have h2 := hedge_eq p2
        rw [heq] at h1
        rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · have hfeq := f.injective (h1a.trans h2a.symm)
          have hfst : p1.1 = p2.1 := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.1) hfeq
          have hsnd := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.2.val) hfeq
          exact Prod.ext hfst (Fin.ext (by simpa using hsnd))
        · have hA := f.injective (h1a.trans h2b.symm)
          have hB := f.injective (h1b.trans h2a.symm)
          have hi1 := congrArg (fun x => x.2.val) hA
          have hi2 := congrArg (fun x => x.2.val) hB
          simp at hi1 hi2; omega
        · have hA := f.injective (h1a.trans h2b.symm)
          have hB := f.injective (h1b.trans h2a.symm)
          have hi1 := congrArg (fun x => x.2.val) hA
          have hi2 := congrArg (fun x => x.2.val) hB
          simp at hi1 hi2; omega
        · have hfeq := f.injective (h1a.trans h2a.symm)
          have hfst : p1.1 = p2.1 := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.1) hfeq
          have hsnd := congrArg (fun x : Fin 2 × Fin (2 * m + 2) => x.2.val) hfeq
          exact Prod.ext hfst (Fin.ext (by simpa using hsnd))
      have himg : Finset.univ.image edgeOf = D := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro e he
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
          exact hedge_mem p
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, hcard]
      intro e heD
      rw [← himg] at heD
      obtain ⟨⟨j, i⟩, _, rfl⟩ := Finset.mem_image.mp heD
      have hne_col : col (f (j, i.castSucc)) ≠ col (f (j, i.succ)) := by
        simp only [col, Equiv.symm_apply_apply, colIdx, Fin.val_castSucc, Fin.val_succ]
        have hmod : (i.val + 1) % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
        fin_cases j <;> (by_cases hm : i.val % 2 = 0 <;> simp [hm, hmod])
      dsimp only
      rcases hedge_eq (j, i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hne_col
      · rw [← h1, ← h2]; exact hne_col.symm

end Gadget

private def pack3 (par first prev : Bool) : Fin 8 :=
  ⟨(if par then 1 else 0) + (if first then 2 else 0) + (if prev then 4 else 0), by
    split_ifs <;> omega⟩

private def getPar (s : Fin 8) : Bool := decide (s.val % 2 = 1)
private def getFirst (s : Fin 8) : Bool := decide ((s.val / 2) % 2 = 1)
private def getPrev (s : Fin 8) : Bool := decide ((s.val / 4) % 2 = 1)

private lemma get_pack3 (a b c : Bool) :
    getPar (pack3 a b c) = a ∧ getFirst (pack3 a b c) = b ∧ getPrev (pack3 a b c) = c := by
  cases a <;> cases b <;> cases c <;> decide

private lemma pack3_zero : pack3 false false false = 0 := by decide

private lemma sweep_circle {q : ℕ} (hq : 2 ≤ q) (x y : Fin q → Bool) (p0 : Bool)
    (st : ℕ → Fin 8)
    (h0 : getPar (st 0) = p0)
    (hstep : ∀ i : Fin q, st (i.val + 1) =
      if i.val = 0 then pack3 (getPar (st i.val)) (y i) (x i)
      else if i.val + 1 < q then
        pack3 (xor (getPar (st i.val)) (getPrev (st i.val) && y i)) (getFirst (st i.val)) (x i)
      else
        pack3 (xor (xor (getPar (st i.val)) (getPrev (st i.val) && y i)) (x i && getFirst (st i.val)))
          false false) :
    getPar (st q) =
      (Finset.univ : Finset (Fin q)).fold xor p0
        (fun i => x i && y (nxt (by omega) i)) := by
  have hinv : ∀ t : ℕ, 1 ≤ t → (htq : t < q) →
      getPar (st t) =
        ((Finset.range (t - 1)).fold xor p0
          (fun j => if h : j + 1 < q then x ⟨j, by omega⟩ && y ⟨j + 1, h⟩ else false)) ∧
      getFirst (st t) = y ⟨0, by omega⟩ ∧
      getPrev (st t) = x ⟨t - 1, by omega⟩ := by
    intro t
    induction t with
    | zero => intro ht1 _; omega
    | succ k ih =>
      intro ht1 htq
      cases k with
      | zero =>
        have hs := hstep ⟨0, by omega⟩
        simp only [↓reduceIte] at hs
        rw [hs]
        obtain ⟨hp, hf, hpr⟩ := get_pack3 (getPar (st 0)) (y ⟨0, by omega⟩) (x ⟨0, by omega⟩)
        refine ⟨?_, hf, hpr⟩
        rw [hp, h0]; simp
      | succ k' =>
        obtain ⟨ihp, ihf, ihpr⟩ := ih (by omega) (by omega)
        have hs := hstep ⟨k' + 1, by omega⟩
        have hne0 : (k' + 1 : ℕ) ≠ 0 := by omega
        have hltq : k' + 1 + 1 < q := by omega
        simp only [hne0, ↓reduceIte, hltq] at hs
        rw [hs]
        obtain ⟨hp, hf, hpr⟩ := get_pack3 _ _ _
        refine ⟨?_, ?_, hpr⟩
        · rw [hp, ihp, ihpr]
          have hr : k' + 1 + 1 - 1 = k' + 1 := by omega
          have hr' : k' + 1 - 1 = k' := by omega
          have hxe : x ⟨k' + 1 - 1, by omega⟩ = x ⟨k', by omega⟩ :=
            congrArg x (Fin.ext (by dsimp only; omega))
          have hrange : Finset.range (k' + 1 + 1 - 1) = insert k' (Finset.range (k' + 1 - 1)) := by
            rw [hr, hr', Finset.range_add_one]
          rw [hrange, Finset.fold_insert (by rw [hr']; exact Finset.notMem_range_self), hxe]
          have hlt' : k' + 1 < q := by omega
          simp only [hlt', ↓reduceDIte]
          exact Bool.xor_comm _ _
        · rw [hf, ihf]
  obtain ⟨hp1, hf1, hpr1⟩ := hinv (q - 1) (by omega) (by omega)
  have hlast := hstep ⟨q - 1, by omega⟩
  have hne0 : q - 1 ≠ 0 := by omega
  have hnotlt : ¬ (q - 1 + 1 < q) := by omega
  have hqeq : q - 1 + 1 = q := by omega
  simp only [hne0, ↓reduceIte, hnotlt] at hlast
  rw [hqeq] at hlast
  rw [hlast]
  obtain ⟨hp, _, _⟩ := get_pack3 _ _ _
  rw [hp, hp1, hf1, hpr1]
  have hfold_eq :
      (Finset.univ : Finset (Fin q)).fold xor p0
        (fun i => x i && y (nxt (by omega) i)) =
      (Finset.range q).fold xor p0
        (fun j => if h : j < q then x ⟨j, h⟩ && y (nxt (by omega) ⟨j, h⟩) else false) := by
    have himg : (Finset.univ : Finset (Fin q)).image Fin.val = Finset.range q := by
      ext j; simp [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
    rw [← himg, Finset.fold_image (fun a _ b _ h => Fin.ext h)]
    refine Finset.fold_congr fun i _ => ?_
    simp [i.isLt]
  rw [hfold_eq]
  have hsplit1 : Finset.range q = insert (q - 1) (Finset.range (q - 1)) := by
    conv_lhs => rw [← hqeq]
    exact Finset.range_add_one
  have hsplit2 : Finset.range (q - 1) = insert (q - 2) (Finset.range (q - 2)) := by
    have : q - 1 = (q - 2) + 1 := by omega
    conv_lhs => rw [this]
    exact Finset.range_add_one
  rw [hsplit1, Finset.fold_insert Finset.notMem_range_self]
  rw [hsplit2, Finset.fold_insert Finset.notMem_range_self]
  have hq1 : q - 1 < q := by omega
  have hq2 : q - 2 < q := by omega
  have hnxt1 : nxt (by omega) ⟨q - 1, hq1⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; simp only [nxt]
    have : q - 1 + 1 = q := by omega
    rw [this, Nat.mod_self]
  have hnxt2 : nxt (by omega) ⟨q - 2, hq2⟩ = ⟨q - 1, hq1⟩ := by
    apply Fin.ext; simp only [nxt]
    have : q - 2 + 1 = q - 1 := by omega
    rw [this, Nat.mod_eq_of_lt hq1]
  simp only [hq1, hq2, ↓reduceDIte, hnxt1, hnxt2]
  have hcongr : (Finset.range (q - 1 - 1)).fold xor p0
      (fun j => if h : j + 1 < q then x ⟨j, by omega⟩ && y ⟨j + 1, h⟩ else false) =
    (Finset.range (q - 2)).fold xor p0
      (fun j => if h : j < q then x ⟨j, h⟩ && y (nxt (by omega) ⟨j, h⟩) else false) := by
    have heq : q - 1 - 1 = q - 2 := by omega
    rw [heq]
    refine Finset.fold_congr fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < q := by omega
    have hj0 : j < q := by omega
    simp only [hj1, hj0, ↓reduceDIte]
    congr 2
    apply Fin.ext; simp only [nxt]; exact (Nat.mod_eq_of_lt hj1).symm
  rw [hcongr]
  have hq12 : q - 1 - 1 = q - 2 := by omega
  have hx2 : x ⟨q - 1 - 1, by omega⟩ = x ⟨q - 2, hq2⟩ := congrArg x (Fin.ext hq12)
  rw [hx2]
  cases x ⟨q - 1, hq1⟩ && y ⟨0, by omega⟩ <;>
    cases x ⟨q - 2, hq2⟩ && y ⟨q - 1, hq1⟩ <;>
    cases (Finset.range (q - 2)).fold xor p0
      (fun j => if h : j < q then x ⟨j, h⟩ && y (nxt (by omega) ⟨j, h⟩) else false) <;> rfl

private lemma cumPar_eq_fold {q : ℕ} (cfg : Fin (2 * q) → Bool × Bool) :
    cumPar cfg (2 * q) =
      (Finset.univ : Finset (Fin (2 * q))).fold xor false
        (fun k => (cfg k).1 && (cfg k).2) := by
  have hgen : ∀ t : ℕ, t ≤ 2 * q →
      cumPar cfg t = (Finset.range t).fold xor false
        (fun k => if h : k < 2 * q then (cfg ⟨k, h⟩).1 && (cfg ⟨k, h⟩).2 else false) := by
    intro t
    induction t with
    | zero => intro _; simp [cumPar]
    | succ k ih =>
      intro hk
      have hlt : k < 2 * q := by omega
      simp only [cumPar, hlt, ↓reduceDIte]
      rw [ih (by omega), Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
      simp only [hlt, ↓reduceDIte]
      exact Bool.xor_comm _ _
  rw [hgen (2 * q) le_rfl]
  have himg : (Finset.univ : Finset (Fin (2 * q))).image Fin.val = Finset.range (2 * q) := by
    ext j; simp [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
  rw [← himg, Finset.fold_image (fun a _ b _ h => Fin.ext h)]
  refine Finset.fold_congr fun k _ => ?_
  simp [k.isLt]

private lemma bank_balance_aux {n q : ℕ} (hq : 64 ≤ q) (hn : 48 * q + 8 ≤ n)
    (bad : Finset (Fin n × Fin n)) (hbad : bad.card ≤ 160 * q) (b : Fin q) :
    n * n ≤ 2 * q * ((Finset.univ.filter (fun z : Fin n × Fin n =>
      z ∉ bad ∧ (z.1.val * n + z.2.val) % q = b.val)).card) := by
  let S := Finset.univ.filter (fun z : Fin n × Fin n => (z.1.val * n + z.2.val) % q = b.val)
  have hS_ge : n * n / q ≤ S.card := by
    let e : Fin (n * n) → Fin n × Fin n :=
      fun idx => (⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩,
                  ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩)
    have he_val : ∀ idx : Fin (n * n), (e idx).1.val * n + (e idx).2.val = idx.val := by
      intro idx
      dsimp only [e]
      have := Nat.div_add_mod idx.val n
      linarith
    have he_inj : Function.Injective e := by
      intro a b' h
      have h1 := congrArg (fun p => p.1.val * n + p.2.val) h
      rw [he_val a, he_val b'] at h1
      exact Fin.ext h1
    let g : Fin (n * n / q) → Fin n × Fin n := fun t =>
      e ⟨t.val * q + b.val, by
        have ht := t.isLt
        have hb := b.isLt
        have hmul : (t.val + 1) * q ≤ (n * n / q) * q := Nat.mul_le_mul_right q ht
        have hdiv : (n * n / q) * q ≤ n * n := Nat.div_mul_le_self (n * n) q
        nlinarith⟩
    have hg_inj : Function.Injective g := by
      intro a1 a2 h
      have h1 := congrArg Fin.val (he_inj h)
      dsimp only at h1
      have : a1.val * q = a2.val * q := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) this)
    have hg_mem : ∀ t ∈ (Finset.univ : Finset (Fin (n * n / q))), g t ∈ S := by
      intro t _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, g]
      rw [he_val]
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    have hle := Finset.card_le_card_of_injOn g hg_mem (fun a _ b' _ h => hg_inj h)
    simpa using hle
  have hsub : S \ bad ⊆ Finset.univ.filter (fun z : Fin n × Fin n =>
      z ∉ bad ∧ (z.1.val * n + z.2.val) % q = b.val) := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzS, hznb⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hznb, (Finset.mem_filter.mp hzS).2⟩
  have hcard_ge : S.card - bad.card ≤
      (Finset.univ.filter (fun z : Fin n × Fin n =>
        z ∉ bad ∧ (z.1.val * n + z.2.val) % q = b.val)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 : S.card - bad.card ≤ (S \ bad).card := by
      have := Finset.card_sdiff_add_card_inter S bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := bad))
      omega
    omega
  have hdiv : n * n ≤ (n * n / q) * q + q := by
    have := Nat.div_add_mod (n * n) q
    have := Nat.mod_lt (n * n) (by omega : 0 < q)
    nlinarith
  have hnn : 322 * q * q ≤ n * n := by nlinarith
  have h1 : n * n / q ≥ 160 * q := by
    have : 160 * q * q ≤ n * n := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have h2 : (n * n / q - 160 * q) ≤
      (Finset.univ.filter (fun z : Fin n × Fin n =>
        z ∉ bad ∧ (z.1.val * n + z.2.val) % q = b.val)).card := by omega
  have h3 : 2 * q * (n * n / q - 160 * q) ≤
      2 * q * (Finset.univ.filter (fun z : Fin n × Fin n =>
        z ∉ bad ∧ (z.1.val * n + z.2.val) % q = b.val)).card :=
    Nat.mul_le_mul_left (2 * q) h2
  have h4 : 2 * q * (n * n / q - 160 * q) + 320 * q * q = 2 * ((n * n / q) * q) := by
    rw [Nat.mul_sub_left_distrib]
    have : 320 * q * q = 2 * q * (160 * q) := by ring
    have hge2 : 2 * q * (160 * q) ≤ 2 * q * (n * n / q) := Nat.mul_le_mul_left (2 * q) h1
    rw [this, Nat.sub_add_cancel hge2]
    ring
  nlinarith

private lemma single_seed_bias_bound
    {q r h : ℕ} (hh : 0 < h)
    (Cfg : Type*) [Fintype Cfg]
    (D_of : Cfg → Finset (ℕ × ℕ))
    (goodP : Cfg → Bool)
    (evalS : Cfg → Fin h)
    (evalOut : Cfg → Bool)
    (cR : Cfg ≃ (Fin (4 * q - 2 * r) → Bool) × (Fin r → Bool) × (Fin r → Bool))
    (hgood : ∀ z a b, goodP (cR.symm (z, a, b)) = xor (goodP (cR.symm (z, fun _ => false, fun _ => false))) (ipBool a b))
    (hsub : ∀ z a b1 b2, evalS (cR.symm (z, a, b1)) = evalS (cR.symm (z, a, b2)))
    (hout : ∀ z a1 a2 b, evalS (cR.symm (z, a1, b)) = evalS (cR.symm (z, a2, b)) →
      evalOut (cR.symm (z, a1, b)) = evalOut (cR.symm (z, a2, b))) :
    let hits := (Finset.univ.filter (fun c : Cfg => evalOut c = goodP c)).card
    let p : ℝ := (hits : ℝ) / ((Fintype.card Cfg : ℕ) : ℝ)
    (2 * p - 1) ^ 2 * (2 : ℝ) ^ r ≤ (h : ℝ) := by
  classical
  intro hits p
  let Z := Fin (4 * q - 2 * r) → Bool
  let A := Fin r → Bool
  let hitsZ : Z → ℕ := fun z =>
    (Finset.univ.filter (fun ab : A × A =>
      evalOut (cR.symm (z, ab.1, ab.2)) = goodP (cR.symm (z, ab.1, ab.2)))).card
  let pZ : Z → ℝ := fun z => (hitsZ z : ℝ) / ((2 : ℝ) ^ (2 * r))
  have hcard_Cfg : (Fintype.card Cfg : ℝ) = (Fintype.card Z : ℝ) * (2 : ℝ) ^ (2 * r) := by
    have h1 : Fintype.card Cfg = Fintype.card Z * (2 ^ (2 * r)) := by
      rw [Fintype.card_congr cR, Fintype.card_prod, Fintype.card_prod]
      have hA : Fintype.card A = 2 ^ r := by simp [A]
      rw [hA, ← pow_add, ← two_mul]
    exact_mod_cast h1
  have hhits_sum : (hits : ℝ) = ∑ z : Z, (hitsZ z : ℝ) := by
    have hnat : hits = ∑ z : Z, hitsZ z := by
      have hbij : hits = (Finset.univ.filter (fun t : Z × A × A =>
          evalOut (cR.symm t) = goodP (cR.symm t))).card := by
        refine Finset.card_bij (fun c _ => cR c) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hc ⊢
          exact hc
        · intro c1 _ c2 _ h; exact cR.injective h
        · intro t ht
          refine ⟨cR.symm t, ?_, cR.apply_symm_apply t⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht
      rw [hbij]
      have hfib := Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ.filter (fun t : Z × A × A =>
          evalOut (cR.symm t) = goodP (cR.symm t)))
        (t := (Finset.univ : Finset Z)) (g := Prod.fst)
      simp only [Finset.mem_univ, Finset.filter_true] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun z _ => ?_
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases t with ⟨z', ab⟩
        dsimp only at ht
        rw [ht.2] at ht
        exact ht.1
      · intro t1 ht1 t2 ht2 h
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        exact Prod.ext (h1.trans h2.symm) h
      · intro ab hab
        refine ⟨(z, ab), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        exact ⟨hab, trivial⟩
    exact_mod_cast hnat
  have hpZ_bound : ∀ z : Z, (2 * pZ z - 1) ^ 2 * (2 : ℝ) ^ r ≤ (h : ℝ) := by
    intro z
    let fz : A → Fin h := fun a => evalS (cR.symm (z, a, fun _ => false))
    let gz : Fin h → A → Bool := fun y b =>
      if hex : ∃ a : A, fz a = y then evalOut (cR.symm (z, Classical.choose hex, b)) else false
    have hmatch : ∀ a b : A, gz (fz a) b = evalOut (cR.symm (z, a, b)) := by
      intro a b
      have hex : ∃ a' : A, fz a' = fz a := ⟨a, rfl⟩
      simp only [gz, hex, ↓reduceDIte]
      have hfeq : fz (Classical.choose hex) = fz a := Classical.choose_spec hex
      have hseq : evalS (cR.symm (z, Classical.choose hex, b)) = evalS (cR.symm (z, a, b)) := by
        rw [hsub z (Classical.choose hex) b (fun _ => false), hsub z a b (fun _ => false)]
        exact hfeq
      exact hout z (Classical.choose hex) a b hseq
    let cz := goodP (cR.symm (z, fun _ => false, fun _ => false))
    have hhits_eq : hitsZ z = (Finset.univ.filter (fun ab : A × A =>
        gz (fz ab.1) ab.2 = xor cz (ipBool ab.1 ab.2))).card := by
      dsimp only [hitsZ]
      congr 1; ext ab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmatch ab.1 ab.2, hgood z ab.1 ab.2]
    have hip := ip_bias_bound (r := r) hh cz fz gz
    dsimp only at hip
    rw [← hhits_eq] at hip
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * r) := by positivity
    have h2p : 2 * pZ z - 1 = (2 * (hitsZ z : ℝ) - (2 : ℝ) ^ (2 * r)) / (2 : ℝ) ^ (2 * r) := by
      dsimp only [pZ]; field_simp
    rw [h2p, div_pow]
    have hden : ((2 : ℝ) ^ (2 * r)) ^ 2 = (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ r := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [hden]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := by positivity
  have hp_avg : 2 * p - 1 = (∑ z : Z, (2 * pZ z - 1)) / (Fintype.card Z : ℝ) := by
    have hp_eq : p = (∑ z : Z, pZ z) / (Fintype.card Z : ℝ) := by
      dsimp only [p, pZ]
      rw [hhits_sum, hcard_Cfg, ← Finset.sum_div, div_div,
          mul_comm (Fintype.card Z : ℝ) ((2 : ℝ) ^ (2 * r))]
    rw [hp_eq]
    have h1 : (∑ z : Z, (2 * pZ z - 1)) = 2 * (∑ z : Z, pZ z) - (Fintype.card Z : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [h1]
    field_simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Z)) (f := fun z => 2 * pZ z - 1)
  rw [Finset.card_univ] at hcs
  have hsq : (2 * p - 1) ^ 2 ≤ (∑ z : Z, (2 * pZ z - 1) ^ 2) / (Fintype.card Z : ℝ) := by
    rw [hp_avg, div_pow, div_le_div_iff₀ (by positivity) hZpos]
    nlinarith
  calc (2 * p - 1) ^ 2 * (2 : ℝ) ^ r
      ≤ ((∑ z : Z, (2 * pZ z - 1) ^ 2) / (Fintype.card Z : ℝ)) * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (∑ z : Z, (2 * pZ z - 1) ^ 2 * (2 : ℝ) ^ r) / (Fintype.card Z : ℝ) := by
        rw [div_mul_eq_mul_div, Finset.sum_mul]
    _ ≤ (∑ _z : Z, (h : ℝ)) / (Fintype.card Z : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => hpZ_bound z) (le_of_lt hZpos)
    _ = (h : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end PEqualNP.Outside.L_lib_3112

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_3112 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    ∃ (bank : E → B) (H : Finset (Finset E)),
      (∀ b, n*n ≤ 2*q*(Finset.univ.filter (fun z : E => bank z = b)).card) ∧
      H ⊆ F ∧ H.card = 16^q ∧
      let localMask := fun (b : B) (D : Finset E) => D.filter (fun z => bank z = b)
      (∀ b, (H.image (localMask b)).card = 16) ∧
      (∃ (orderA orderB : Equiv.Perm B) (state : ℕ → Finset E → Fin 8)
        (stepA stepB : B → Fin 8 → Finset E → Fin 8) (read : Fin 8 → Bool),
        (∀ D ∈ H, state 0 D = 0) ∧
        (∀ i : B, ∀ D ∈ H,
          state (i.val+1) D = stepA i (state i.val D) (localMask (orderA i) D) ∧
          state (q+i.val+1) D = stepB i (state (q+i.val) D) (localMask (orderB i) D)) ∧
        ∀ D ∈ H, read (state (2*q) D) = true ↔ good D) ∧
      ∀ h e seeds : ℕ, 0 < h → 0 < seeds →
        let U := Fin seeds
        ∀ nodes : U → ℕ, let G := fun u : U => Fin (nodes u+1)
        ∀ (op : (u : U) → G u → B ⊕ (G u × G u))
          (leaf : (u : U) → G u → Finset E → Fin h)
          (join : (u : U) → G u → Fin h → Fin h → Fin h)
          (out : U → Fin h → Bool) (val : (u : U) → Finset E → G u → Fin h),
          (∀ u j a b, op u j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) →
          (∀ u i, (Finset.univ.filter (fun j : G u => ∃ a b,
            op u j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
              (if i = Fin.last (nodes u) then 0 else 1)) →
          (∀ u, (Finset.univ.filter (fun b : B =>
            1 < (Finset.univ.filter (fun j : G u => op u j = Sum.inl b)).card)).card ≤ e) →
          (∀ u, ∀ D ∈ H, ∀ j, val u D j = (op u j).elim
            (fun b => leaf u j (localMask b D)) (fun z => join u j (val u D z.1) (val u D z.2))) →
          let hits := ∑ u : U, (H.filter (fun D =>
            out u (val u D (Fin.last (nodes u))) = true ↔ good D)).card
          let p : ℝ := (hits : ℝ)/((seeds*H.card : ℕ) : ℝ)
          (2*p-1)^2 * (2:ℝ)^(q/32+1-4*e) ≤ h) := by
  classical
  intro m len n V E s l t r hsl htr F good q hq hn B
  have hq0 : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  have hn2 : 2 ≤ n := by dsimp only [n, len]; omega
  obtain ⟨eL, heL0, heL1⟩ := PEqualNP.Outside.L_lib_3112.exists_perm_two hn2 s l hsl
  obtain ⟨eR, heR0, heR1⟩ := PEqualNP.Outside.L_lib_3112.exists_perm_two hn2 t r htr
  obtain ⟨πB, hπB⟩ := PEqualNP.Outside.L_lib_3112.exists_good_perm hq
  let orderA : Equiv.Perm B := Equiv.refl B
  let orderB : Equiv.Perm B := πB
  let endU : Fin (2 * q) → B := fun k =>
    if h : k.val < q then orderA ⟨k.val, h⟩ else orderB ⟨k.val - q, by omega⟩
  let endV : Fin (2 * q) → B := fun k =>
    if h : k.val < q then orderA (PEqualNP.Outside.L_lib_3112.nxt hq0 ⟨k.val, h⟩)
    else orderB (PEqualNP.Outside.L_lib_3112.nxt hq0 ⟨k.val - q, by omega⟩)
  let mkE : ℕ × ℕ → E := fun p =>
    (eL ⟨p.1 % n, Nat.mod_lt _ (by omega)⟩, eR ⟨p.2 % n, Nat.mod_lt _ (by omega)⟩)
  let bank : E → B := fun z =>
    let u := (eL.symm z.1).val
    let v := (eR.symm z.2).val
    if hv : 2 ≤ v ∧ v < 16 * q + 2 then
      let k := (v - 2) / 8
      have hk : k < 2 * q := by omega
      if 8 * k ≤ u ∧ u ≤ 8 * k + 9 then
        if (u = 8 * k + 2 ∨ u = 8 * k + 3) ∧ (v = 8 * k + 2 ∨ v = 8 * k + 3) then
          endV ⟨k, hk⟩
        else
          endU ⟨k, hk⟩
      else ⟨(u * n + v) % q, Nat.mod_lt _ hq0⟩
    else ⟨(u * n + v) % q, Nat.mod_lt _ hq0⟩
  let Cfg := Fin (2 * q) → Bool × Bool
  let encode : Cfg → Finset E := fun cfg =>
    (PEqualNP.Outside.L_lib_3112.rawEdges (m := m) cfg).image mkE
  let H : Finset (Finset E) := Finset.univ.image encode
  have hmkE_inj : ∀ {e1 e2 : ℕ × ℕ}, e1.1 < n → e1.2 < n → e2.1 < n → e2.2 < n →
      mkE e1 = mkE e2 → e1 = e2 := by
    intro e1 e2 h11 h12 h21 h22 h
    have hfst := eL.injective (congrArg Prod.fst h)
    have hsnd := eR.injective (congrArg Prod.snd h)
    have hv1 := congrArg Fin.val hfst
    have hv2 := congrArg Fin.val hsnd
    dsimp only at hv1 hv2
    rw [Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h21] at hv1
    rw [Nat.mod_eq_of_lt h12, Nat.mod_eq_of_lt h22] at hv2
    exact Prod.ext hv1 hv2
  have hmkE_bank_alpha : ∀ (k : Fin (2 * q)) (α : Bool) (e : ℕ × ℕ),
      e ∈ PEqualNP.Outside.L_lib_3112.blkAlphaEdges k.val α → bank (mkE e) = endU k := by
    intro k α e he
    have hb := PEqualNP.Outside.L_lib_3112.blkAlpha_in_box k.val α he
    have hk := k.isLt
    have he1 : e.1 < n := by dsimp only [n, len]; omega
    have he2 : e.2 < n := by dsimp only [n, len]; omega
    dsimp only [bank, mkE]
    simp only [Equiv.symm_apply_apply, Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2]
    have hv : 2 ≤ e.2 ∧ e.2 < 16 * q + 2 := by omega
    have hk_eq : (e.2 - 2) / 8 = k.val := by omega
    simp only [hv, ↓reduceDIte, hk_eq]
    have hu : 8 * k.val ≤ e.1 ∧ e.1 ≤ 8 * k.val + 9 := by omega
    have hnot : ¬ ((e.1 = 8 * k.val + 2 ∨ e.1 = 8 * k.val + 3) ∧
                   (e.2 = 8 * k.val + 2 ∨ e.2 = 8 * k.val + 3)) := hb.2.2.2.2
    simp only [hu, hnot, ↓reduceIte]
    rfl
  have hmkE_bank_beta : ∀ (k : Fin (2 * q)) (β : Bool) (e : ℕ × ℕ),
      e ∈ PEqualNP.Outside.L_lib_3112.blkBetaEdges k.val β → bank (mkE e) = endV k := by
    intro k β e he
    have hb := PEqualNP.Outside.L_lib_3112.blkBeta_in_box k.val β he
    have hk := k.isLt
    have he1 : e.1 < n := by dsimp only [n, len]; omega
    have he2 : e.2 < n := by dsimp only [n, len]; omega
    dsimp only [bank, mkE]
    simp only [Equiv.symm_apply_apply, Nat.mod_eq_of_lt he1, Nat.mod_eq_of_lt he2]
    have hv : 2 ≤ e.2 ∧ e.2 < 16 * q + 2 := by omega
    have hk_eq : (e.2 - 2) / 8 = k.val := by omega
    simp only [hv, ↓reduceDIte, hk_eq]
    have hu : 8 * k.val ≤ e.1 ∧ e.1 ≤ 8 * k.val + 9 := by omega
    simp only [hu, hb, ↓reduceIte]
    rfl
  have hmem_encode : ∀ (cfg : Cfg) (e : ℕ × ℕ), e.1 < n → e.2 < n →
      (mkE e ∈ encode cfg ↔ e ∈ PEqualNP.Outside.L_lib_3112.rawEdges (m := m) cfg) := by
    intro cfg e h1 h2
    simp only [encode, Finset.mem_image]
    constructor
    · rintro ⟨e', he', heq⟩
      have hb := PEqualNP.Outside.L_lib_3112.rawEdges_bounds (m := m) (q := q) hn cfg he'
      have := hmkE_inj hb.1 hb.2 h1 h2 heq
      rw [← this]; exact he'
    · intro he; exact ⟨e, he, rfl⟩
  have hdist_alpha : ∀ (cfg : Cfg) (k : Fin (2 * q)),
      (mkE (8 * k.val + 4, 8 * k.val + 3) ∈ encode cfg) ↔ (cfg k).1 = false := by
    intro cfg k
    have hk := k.isLt
    have h1 : 8 * k.val + 4 < n := by dsimp only [n, len]; omega
    have h2 : 8 * k.val + 3 < n := by dsimp only [n, len]; omega
    rw [hmem_encode cfg _ h1 h2]
    simp only [PEqualNP.Outside.L_lib_3112.rawEdges, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k', ha | hb⟩ | ht)
      · have hbox := PEqualNP.Outside.L_lib_3112.blkAlpha_in_box k'.val (cfg k').1 ha
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq
        exact (PEqualNP.Outside.L_lib_3112.blkAlpha_distinguish k'.val (cfg k').1).mp ha
      · have hbox := PEqualNP.Outside.L_lib_3112.blkBeta_in_box k'.val (cfg k').2 hb
        omega
      · have htb := PEqualNP.Outside.L_lib_3112.tailEdges_bounds (m := m) (q := q) hn ht
        omega
    · intro hfalse
      left
      refine ⟨k, Or.inl ?_⟩
      exact (PEqualNP.Outside.L_lib_3112.blkAlpha_distinguish k.val (cfg k).1).mpr hfalse
  have hdist_beta : ∀ (cfg : Cfg) (k : Fin (2 * q)),
      (mkE (8 * k.val + 2, 8 * k.val + 2) ∈ encode cfg) ↔ (cfg k).2 = false := by
    intro cfg k
    have hk := k.isLt
    have h1 : 8 * k.val + 2 < n := by dsimp only [n, len]; omega
    have h2 : 8 * k.val + 2 < n := by dsimp only [n, len]; omega
    rw [hmem_encode cfg _ h1 h2]
    simp only [PEqualNP.Outside.L_lib_3112.rawEdges, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k', ha | hb⟩ | ht)
      · have hbox := PEqualNP.Outside.L_lib_3112.blkAlpha_in_box k'.val (cfg k').1 ha
        have hkeq : k'.val = k.val := by omega
        rw [hkeq] at hbox
        omega
      · have hbox := PEqualNP.Outside.L_lib_3112.blkBeta_in_box k'.val (cfg k').2 hb
        have hkeq : k' = k := Fin.ext (by omega)
        subst hkeq
        exact (PEqualNP.Outside.L_lib_3112.blkBeta_distinguish k'.val (cfg k').2).mp hb
      · have htb := PEqualNP.Outside.L_lib_3112.tailEdges_bounds (m := m) (q := q) hn ht
        omega
    · intro hfalse
      left
      refine ⟨k, Or.inr ?_⟩
      exact (PEqualNP.Outside.L_lib_3112.blkBeta_distinguish k.val (cfg k).2).mpr hfalse
  have bool_eq_of_iff_false : ∀ {a b : Bool}, (a = false ↔ b = false) → a = b := by decide
  have bool_eq_of_iff_true : ∀ {a b : Bool}, (a = true ↔ b = true) → a = b := by decide
  have henc_inj : Function.Injective encode := by
    intro c1 c2 heq
    funext k
    apply Prod.ext
    · have h1 := hdist_alpha c1 k
      have h2 := hdist_alpha c2 k
      rw [heq] at h1
      exact bool_eq_of_iff_false (h1.symm.trans h2)
    · have h1 := hdist_beta c1 k
      have h2 := hdist_beta c2 k
      rw [heq] at h1
      exact bool_eq_of_iff_false (h1.symm.trans h2)
  have hbank_dist_alpha : ∀ k : Fin (2 * q), bank (mkE (8 * k.val + 4, 8 * k.val + 3)) = endU k := by
    intro k
    exact hmkE_bank_alpha k false (8 * k.val + 4, 8 * k.val + 3)
      ((PEqualNP.Outside.L_lib_3112.blkAlpha_distinguish k.val false).mpr rfl)
  have hbank_dist_beta : ∀ k : Fin (2 * q), bank (mkE (8 * k.val + 2, 8 * k.val + 2)) = endV k := by
    intro k
    exact hmkE_bank_beta k false (8 * k.val + 2, 8 * k.val + 2)
      ((PEqualNP.Outside.L_lib_3112.blkBeta_distinguish k.val false).mpr rfl)
  let localMask : B → Finset E → Finset E := fun b D =>
    @Finset.filter E (fun z => bank z = b) (fun _ => Classical.propDecidable _) D
  let kA_out : B → Fin (2 * q) := fun b => ⟨(orderA.symm b).val, by have := (orderA.symm b).isLt; omega⟩
  let kA_in : B → Fin (2 * q) := fun b =>
    ⟨(PEqualNP.Outside.L_lib_3112.prv hq0 (orderA.symm b)).val,
      by have := (PEqualNP.Outside.L_lib_3112.prv hq0 (orderA.symm b)).isLt; omega⟩
  let kB_out : B → Fin (2 * q) := fun b =>
    ⟨q + (orderB.symm b).val, by have := (orderB.symm b).isLt; omega⟩
  let kB_in : B → Fin (2 * q) := fun b =>
    ⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b)).val,
      by have := (PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b)).isLt; omega⟩
  have hendU_A : ∀ b : B, endU (kA_out b) = b := by
    intro b; simp [endU, kA_out, (orderA.symm b).isLt]
  have hendV_A : ∀ b : B, endV (kA_in b) = b := by
    intro b
    have hlt := (PEqualNP.Outside.L_lib_3112.prv hq0 (orderA.symm b)).isLt
    simp only [endV, kA_in, hlt, ↓reduceDIte, Fin.eta]
    rw [PEqualNP.Outside.L_lib_3112.nxt_prv, Equiv.apply_symm_apply]
  have hendU_B : ∀ b : B, endU (kB_out b) = b := by
    intro b
    have hnot : ¬ (q + (orderB.symm b).val < q) := by omega
    simp only [endU, kB_out, hnot, ↓reduceDIte]
    have heq : (⟨q + (orderB.symm b).val - q, by have := (orderB.symm b).isLt; omega⟩ : B) = orderB.symm b :=
      Fin.ext (by dsimp only; omega)
    rw [heq, Equiv.apply_symm_apply]
  have hendV_B : ∀ b : B, endV (kB_in b) = b := by
    intro b
    have hnot : ¬ (q + (PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b)).val < q) := by omega
    simp only [endV, kB_in, hnot, ↓reduceDIte]
    have heq : (⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b)).val - q,
        by have := (PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b)).isLt; omega⟩ : B) =
        PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b) :=
      Fin.ext (by dsimp only; omega)
    rw [heq, PEqualNP.Outside.L_lib_3112.nxt_prv, Equiv.apply_symm_apply]
  have hendU_iff : ∀ (k : Fin (2 * q)) (b : B), endU k = b ↔ (k = kA_out b ∨ k = kB_out b) := by
    intro k b
    constructor
    · intro h
      by_cases hlt : k.val < q
      · left
        simp only [endU, hlt, ↓reduceDIte] at h
        apply Fin.ext
        have : orderA.symm b = ⟨k.val, hlt⟩ := by rw [← h, Equiv.symm_apply_apply]
        simp [kA_out, this]
      · right
        simp only [endU, hlt, ↓reduceDIte] at h
        apply Fin.ext
        have : orderB.symm b = ⟨k.val - q, by omega⟩ := by rw [← h, Equiv.symm_apply_apply]
        simp only [kB_out, this]; omega
    · rintro (rfl | rfl)
      · exact hendU_A b
      · exact hendU_B b
  have hendV_iff : ∀ (k : Fin (2 * q)) (b : B), endV k = b ↔ (k = kA_in b ∨ k = kB_in b) := by
    intro k b
    constructor
    · intro h
      by_cases hlt : k.val < q
      · left
        simp only [endV, hlt, ↓reduceDIte] at h
        apply Fin.ext
        have h1 : PEqualNP.Outside.L_lib_3112.nxt hq0 ⟨k.val, hlt⟩ = orderA.symm b := by
          rw [← h, Equiv.symm_apply_apply]
        have h2 : PEqualNP.Outside.L_lib_3112.prv hq0 (orderA.symm b) = ⟨k.val, hlt⟩ := by
          rw [← h1, PEqualNP.Outside.L_lib_3112.prv_nxt]
        simp [kA_in, h2]
      · right
        simp only [endV, hlt, ↓reduceDIte] at h
        apply Fin.ext
        have h1 : PEqualNP.Outside.L_lib_3112.nxt hq0 ⟨k.val - q, by omega⟩ = orderB.symm b := by
          rw [← h, Equiv.symm_apply_apply]
        have h2 : PEqualNP.Outside.L_lib_3112.prv hq0 (orderB.symm b) = ⟨k.val - q, by omega⟩ := by
          rw [← h1, PEqualNP.Outside.L_lib_3112.prv_nxt]
        simp only [kB_in, h2]; omega
    · rintro (rfl | rfl)
      · exact hendV_A b
      · exact hendV_B b
  let bankBits : B → Cfg → Bool × Bool × Bool × Bool := fun b cfg =>
    ((cfg (kA_out b)).1, (cfg (kA_in b)).2, (cfg (kB_out b)).1, (cfg (kB_in b)).2)
  have hlocal_eq_iff : ∀ (b : B) (c1 c2 : Cfg),
      localMask b (encode c1) = localMask b (encode c2) ↔ bankBits b c1 = bankBits b c2 := by
    intro b c1 c2
    constructor
    · intro heq
      have hA1 : (c1 (kA_out b)).1 = (c2 (kA_out b)).1 := by
        have h1 : mkE (8 * (kA_out b).val + 4, 8 * (kA_out b).val + 3) ∈ localMask b (encode c1) ↔
            mkE (8 * (kA_out b).val + 4, 8 * (kA_out b).val + 3) ∈ localMask b (encode c2) := by rw [heq]
        simp only [localMask, Finset.mem_filter, hbank_dist_alpha, hendU_A, and_true] at h1
        rw [hdist_alpha c1, hdist_alpha c2] at h1
        exact bool_eq_of_iff_false h1
      have hA2 : (c1 (kA_in b)).2 = (c2 (kA_in b)).2 := by
        have h1 : mkE (8 * (kA_in b).val + 2, 8 * (kA_in b).val + 2) ∈ localMask b (encode c1) ↔
            mkE (8 * (kA_in b).val + 2, 8 * (kA_in b).val + 2) ∈ localMask b (encode c2) := by rw [heq]
        simp only [localMask, Finset.mem_filter, hbank_dist_beta, hendV_A, and_true] at h1
        rw [hdist_beta c1, hdist_beta c2] at h1
        exact bool_eq_of_iff_false h1
      have hB1 : (c1 (kB_out b)).1 = (c2 (kB_out b)).1 := by
        have h1 : mkE (8 * (kB_out b).val + 4, 8 * (kB_out b).val + 3) ∈ localMask b (encode c1) ↔
            mkE (8 * (kB_out b).val + 4, 8 * (kB_out b).val + 3) ∈ localMask b (encode c2) := by rw [heq]
        simp only [localMask, Finset.mem_filter, hbank_dist_alpha, hendU_B, and_true] at h1
        rw [hdist_alpha c1, hdist_alpha c2] at h1
        exact bool_eq_of_iff_false h1
      have hB2 : (c1 (kB_in b)).2 = (c2 (kB_in b)).2 := by
        have h1 : mkE (8 * (kB_in b).val + 2, 8 * (kB_in b).val + 2) ∈ localMask b (encode c1) ↔
            mkE (8 * (kB_in b).val + 2, 8 * (kB_in b).val + 2) ∈ localMask b (encode c2) := by rw [heq]
        simp only [localMask, Finset.mem_filter, hbank_dist_beta, hendV_B, and_true] at h1
        rw [hdist_beta c1, hdist_beta c2] at h1
        exact bool_eq_of_iff_false h1
      simp only [bankBits, hA1, hA2, hB1, hB2]
    · intro hbits
      simp only [bankBits, Prod.mk.injEq] at hbits
      obtain ⟨hA1, hA2, hB1, hB2⟩ := hbits
      ext z
      simp only [localMask, Finset.mem_filter, encode, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hbz⟩
        refine ⟨⟨e, ?_, rfl⟩, hbz⟩
        simp only [PEqualNP.Outside.L_lib_3112.rawEdges, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and] at he ⊢
        rcases he with ⟨k, ha | hb⟩ | ht
        · have hu : endU k = b := (hmkE_bank_alpha k (c1 k).1 e ha).symm.trans hbz
          left; refine ⟨k, Or.inl ?_⟩
          rcases (hendU_iff k b).mp hu with rfl | rfl
          · rw [← hA1]; exact ha
          · rw [← hB1]; exact ha
        · have hv : endV k = b := (hmkE_bank_beta k (c1 k).2 e hb).symm.trans hbz
          left; refine ⟨k, Or.inr ?_⟩
          rcases (hendV_iff k b).mp hv with rfl | rfl
          · rw [← hA2]; exact hb
          · rw [← hB2]; exact hb
        · exact Or.inr ht
      · rintro ⟨⟨e, he, rfl⟩, hbz⟩
        refine ⟨⟨e, ?_, rfl⟩, hbz⟩
        simp only [PEqualNP.Outside.L_lib_3112.rawEdges, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and] at he ⊢
        rcases he with ⟨k, ha | hb⟩ | ht
        · have hu : endU k = b := (hmkE_bank_alpha k (c2 k).1 e ha).symm.trans hbz
          left; refine ⟨k, Or.inl ?_⟩
          rcases (hendU_iff k b).mp hu with rfl | rfl
          · rw [hA1]; exact ha
          · rw [hB1]; exact ha
        · have hv : endV k = b := (hmkE_bank_beta k (c2 k).2 e hb).symm.trans hbz
          left; refine ⟨k, Or.inr ?_⟩
          rcases (hendV_iff k b).mp hv with rfl | rfl
          · rw [hA2]; exact hb
          · rw [hB2]; exact hb
        · exact Or.inr ht
  have hD_in_F_and_good : ∀ cfg : Cfg,
      encode cfg ∈ F ∧ (good (encode cfg) ↔ PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) = true) := by
    intro cfg
    have hcard_D : (encode cfg).card = 2 * len := by
      rw [Finset.card_image_of_injOn]
      · exact PEqualNP.Outside.L_lib_3112.rawEdges_card_eq hn cfg
      · intro e1 he1 e2 he2 heq
        have hb1 := PEqualNP.Outside.L_lib_3112.rawEdges_bounds (m := m) (q := q) hn cfg he1
        have hb2 := PEqualNP.Outside.L_lib_3112.rawEdges_bounds (m := m) (q := q) hn cfg he2
        exact hmkE_inj hb1.1 hb1.2 hb2.1 hb2.2 heq
    let mapNode : Fin 2 × Fin (len + 1) → V ⊕ V := fun p =>
      match PEqualNP.Outside.L_lib_3112.pathNodeIdx cfg p.1 p.2 with
      | Sum.inl u => Sum.inl (eL ⟨u % n, Nat.mod_lt _ (by omega)⟩)
      | Sum.inr v => Sum.inr (eR ⟨v % n, Nat.mod_lt _ (by omega)⟩)
    have hmap_inj : Function.Injective mapNode := by
      intro p1 p2 heq
      have hb1 := PEqualNP.Outside.L_lib_3112.pathNodeIdx_bounds (m := m) (q := q) hn cfg p1.1 p1.2
      have hb2 := PEqualNP.Outside.L_lib_3112.pathNodeIdx_bounds (m := m) (q := q) hn cfg p2.1 p2.2
      apply PEqualNP.Outside.L_lib_3112.pathNodeIdx_inj (m := m) (q := q) hn cfg
      dsimp only [mapNode] at heq
      cases h1 : PEqualNP.Outside.L_lib_3112.pathNodeIdx cfg p1.1 p1.2 with
      | inl u1 =>
        cases h2 : PEqualNP.Outside.L_lib_3112.pathNodeIdx cfg p2.1 p2.2 with
        | inl u2 =>
          rw [h1] at hb1 heq; rw [h2] at hb2 heq
          have hu := eL.injective (Sum.inl.inj heq)
          have huv := congrArg Fin.val hu
          dsimp only at huv
          rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at huv
          dsimp only
          rw [h1, h2, huv]
        | inr v2 => rw [h1, h2] at heq; exact absurd heq (by simp)
      | inr v1 =>
        cases h2 : PEqualNP.Outside.L_lib_3112.pathNodeIdx cfg p2.1 p2.2 with
        | inl u2 => rw [h1, h2] at heq; exact absurd heq (by simp)
        | inr v2 =>
          rw [h1] at hb1 heq; rw [h2] at hb2 heq
          have hv := eR.injective (Sum.inr.inj heq)
          have hvv := congrArg Fin.val hv
          dsimp only at hvv
          rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hvv
          dsimp only
          rw [h1, h2, hvv]
    have hcard_eq : Fintype.card (Fin 2 × Fin (len + 1)) = Fintype.card (V ⊕ V) := by
      simp [V, n, len]; omega
    let f : (Fin 2 × Fin (len + 1)) ≃ (V ⊕ V) :=
      Equiv.ofBijective mapNode ((Fintype.bijective_iff_injective_and_card mapNode).mpr ⟨hmap_inj, hcard_eq⟩)
    have hf00 : f (0, 0) = Sum.inl s := by
      change mapNode (0, 0) = Sum.inl s
      have h0 : PEqualNP.Outside.L_lib_3112.pathNodeIdx (m := m) cfg 0 0 = Sum.inl 0 := by
        simp [PEqualNP.Outside.L_lib_3112.pathNodeIdx, show 0 < 16 * q by omega,
              PEqualNP.Outside.L_lib_3112.cumPar, PEqualNP.Outside.L_lib_3112.blkL,
              PEqualNP.Outside.L_lib_3112.blkL0_zero]
      simp only [mapNode, h0, Nat.zero_mod]
      exact congrArg Sum.inl heL0
    have hf10 : f (1, 0) = Sum.inl l := by
      change mapNode (1, 0) = Sum.inl l
      have h0 : PEqualNP.Outside.L_lib_3112.pathNodeIdx (m := m) cfg 1 0 = Sum.inl 1 := by
        simp [PEqualNP.Outside.L_lib_3112.pathNodeIdx, show 0 < 16 * q by omega,
              PEqualNP.Outside.L_lib_3112.cumPar, PEqualNP.Outside.L_lib_3112.blkL,
              PEqualNP.Outside.L_lib_3112.blkL0_zero]
      simp only [mapNode, h0, Nat.mod_eq_of_lt (show 1 < n by dsimp only [n, len]; omega)]
      exact congrArg Sum.inl heL1
    have hflast0 : f (0, Fin.last len) = Sum.inr (if PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) then r else t) := by
      change mapNode (0, Fin.last len) = _
      have hnot : ¬ (2 * m + 1 < 16 * q) := by dsimp only [n, len] at hn; omega
      have hlast : PEqualNP.Outside.L_lib_3112.pathNodeIdx (m := m) cfg 0 (Fin.last len) =
          Sum.inr (if PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) then 1 else 0) := by
        cases hcp : PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) <;>
          simp [PEqualNP.Outside.L_lib_3112.pathNodeIdx, len, hnot, hcp]
      simp only [mapNode, hlast]
      cases PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
        exact congrArg Sum.inr heR0
      · simp only [↓reduceIte, Nat.mod_eq_of_lt (show 1 < n by dsimp only [n, len]; omega)]
        exact congrArg Sum.inr heR1
    have hflast1 : f (1, Fin.last len) = Sum.inr (if PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) then t else r) := by
      change mapNode (1, Fin.last len) = _
      have hnot : ¬ (2 * m + 1 < 16 * q) := by dsimp only [n, len] at hn; omega
      have hlast : PEqualNP.Outside.L_lib_3112.pathNodeIdx (m := m) cfg 1 (Fin.last len) =
          Sum.inr (if PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) then 0 else 1) := by
        cases hcp : PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) <;>
          simp [PEqualNP.Outside.L_lib_3112.pathNodeIdx, len, hnot, hcp]
      simp only [mapNode, hlast]
      cases PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (show 1 < n by dsimp only [n, len]; omega)]
        exact congrArg Sum.inr heR1
      · simp only [↓reduceIte, Nat.zero_mod]
        exact congrArg Sum.inr heR0
    have hend : (f (0, Fin.last len) = Sum.inr t ∧ f (1, Fin.last len) = Sum.inr r) ∨
                (f (0, Fin.last len) = Sum.inr r ∧ f (1, Fin.last len) = Sum.inr t) := by
      rw [hflast0, hflast1]
      cases PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) <;> simp
    have hstep : ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ encode cfg,
        (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
        (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1) := by
      intro j i
      obtain ⟨e, he, hor⟩ := PEqualNP.Outside.L_lib_3112.pathNodeIdx_step hn cfg j i
      refine ⟨mkE e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
      change (mapNode (j, i.castSucc) = Sum.inl (mkE e).1 ∧ mapNode (j, i.succ) = Sum.inr (mkE e).2) ∨
             (mapNode (j, i.castSucc) = Sum.inr (mkE e).2 ∧ mapNode (j, i.succ) = Sum.inl (mkE e).1)
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [mapNode, h1, h2, mkE]
      · right; simp [mapNode, h1, h2, mkE]
    refine ⟨by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hcard_D, f, hf00, hf10, hend, hstep⟩, ?_⟩
    dsimp only [good]
    rw [PEqualNP.Outside.L_lib_3112.good_iff_crossed f hf00 hf10 hstep hcard_D hend htr]
    rw [hflast0]
    cases PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q)
    · simp [htr]
    · simp
  refine ⟨bank, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    let badBox : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n =>
        2 ≤ p.2.val ∧ p.2.val < 16 * q + 2 ∧
        8 * ((p.2.val - 2) / 8) ≤ p.1.val ∧ p.1.val ≤ 8 * ((p.2.val - 2) / 8) + 9)
    let mapBad : ℕ × ℕ → Fin n × Fin n := fun p =>
      (⟨p.1 % n, Nat.mod_lt _ (by omega)⟩, ⟨p.2 % n, Nat.mod_lt _ (by omega)⟩)
    have hbad_card : badBox.card ≤ 160 * q := by
      have hsub : badBox ⊆ (Finset.univ : Finset (Fin (2 * q))).biUnion (fun k =>
          (Finset.Icc (8 * k.val) (8 * k.val + 9) ×ˢ Finset.Ico (8 * k.val + 2) (8 * k.val + 10)).image mapBad) := by
        intro p hp
        simp only [badBox, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine Finset.mem_biUnion.mpr ⟨⟨(p.2.val - 2) / 8, by omega⟩, Finset.mem_univ _, ?_⟩
        refine Finset.mem_image.mpr ⟨(p.1.val, p.2.val), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
          omega
        · apply Prod.ext <;> apply Fin.ext <;> simp [mapBad, Nat.mod_eq_of_lt]
      calc badBox.card
          ≤ ∑ k : Fin (2 * q), ((Finset.Icc (8 * k.val) (8 * k.val + 9) ×ˢ
              Finset.Ico (8 * k.val + 2) (8 * k.val + 10)).image mapBad).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ k : Fin (2 * q), (Finset.Icc (8 * k.val) (8 * k.val + 9) ×ˢ
              Finset.Ico (8 * k.val + 2) (8 * k.val + 10)).card :=
            Finset.sum_le_sum fun k _ => Finset.card_image_le
        _ = ∑ _k : Fin (2 * q), 80 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hc1 : 8 * k.val + 9 + 1 - 8 * k.val = 10 := by omega
            have hc2 : 8 * k.val + 10 - (8 * k.val + 2) = 8 := by omega
            rw [Finset.card_product, Nat.card_Icc, Nat.card_Ico, hc1, hc2]
        _ = 160 * q := by simp; ring
    have hbal := PEqualNP.Outside.L_lib_3112.bank_balance_aux hq hn badBox hbad_card b
    have hle_bank : (Finset.univ.filter (fun z : Fin n × Fin n =>
        z ∉ badBox ∧ (z.1.val * n + z.2.val) % q = b.val)).card ≤
        (Finset.univ.filter (fun z : E => bank z = b)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (eL p.1, eR p.2)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨hnotbad, hmod⟩ := hp
        simp only [badBox, Finset.mem_filter, Finset.mem_univ, true_and] at hnotbad
        dsimp only [bank]
        simp only [Equiv.symm_apply_apply]
        by_cases hv : 2 ≤ p.2.val ∧ p.2.val < 16 * q + 2
        · simp only [hv, ↓reduceDIte]
          have hnotu : ¬ (8 * ((p.2.val - 2) / 8) ≤ p.1.val ∧ p.1.val ≤ 8 * ((p.2.val - 2) / 8) + 9) :=
            fun hu => hnotbad ⟨hv.1, hv.2, hu.1, hu.2⟩
          simp only [hnotu, ↓reduceIte]
          exact Fin.ext hmod
        · simp only [hv, ↓reduceDIte]
          exact Fin.ext hmod
      · intro p1 _ p2 _ heq
        exact Prod.ext (eL.injective (congrArg Prod.fst heq)) (eR.injective (congrArg Prod.snd heq))
    convert le_trans hbal (Nat.mul_le_mul_left (2 * q) hle_bank)
  · intro D hD
    obtain ⟨cfg, _, rfl⟩ := Finset.mem_image.mp hD
    exact (hD_in_F_and_good cfg).1
  · rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ]
    simp only [Cfg, Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h16 : (16 : ℕ) = (2 * 2) ^ 2 := by norm_num
    rw [h16, ← pow_mul, mul_comm 2 q]
  · intro b
    let maskOfBits : Bool × Bool × Bool × Bool → Finset E := fun bits =>
      localMask b (encode (fun k =>
        (if k = kA_out b then bits.1 else if k = kB_out b then bits.2.2.1 else false,
         if k = kA_in b then bits.2.1 else if k = kB_in b then bits.2.2.2 else false)))
    have hne_out : kA_out b ≠ kB_out b := by
      intro h; have := congrArg Fin.val h; dsimp only [kA_out, kB_out] at this
      have := (orderA.symm b).isLt; omega
    have hne_in : kA_in b ≠ kB_in b := by
      intro h; have := congrArg Fin.val h; dsimp only [kA_in, kB_in] at this
      have := (PEqualNP.Outside.L_lib_3112.prv hq0 (orderA.symm b)).isLt; omega
    have hbits_round : ∀ bits : Bool × Bool × Bool × Bool,
        bankBits b (fun k =>
          (if k = kA_out b then bits.1 else if k = kB_out b then bits.2.2.1 else false,
           if k = kA_in b then bits.2.1 else if k = kB_in b then bits.2.2.2 else false)) = bits := by
      rintro ⟨b1, b2, b3, b4⟩
      simp [bankBits, hne_out.symm, hne_in.symm]
    have himg : H.image (localMask b) = Finset.univ.image maskOfBits := by
      ext M
      simp only [Finset.mem_image, H, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨D, ⟨cfg, rfl⟩, rfl⟩
        refine ⟨bankBits b cfg, ?_⟩
        exact ((hlocal_eq_iff b _ cfg).mpr (hbits_round (bankBits b cfg)))
      · rintro ⟨bits, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
    have hinjM : Function.Injective maskOfBits := by
      intro x1 x2 h
      have := (hlocal_eq_iff b _ _).mp h
      rw [hbits_round x1, hbits_round x2] at this
      exact this
    have hcard16 : (H.image (localMask b)).card = 16 := by
      rw [himg, Finset.card_image_of_injective _ hinjM, Finset.card_univ]
      decide
    convert hcard16
  · let stepA : B → Fin 8 → Finset E → Fin 8 := fun i s mask =>
      let b := orderA i
      let xA := !decide (mkE (8 * (kA_out b).val + 4, 8 * (kA_out b).val + 3) ∈ mask)
      let yA := !decide (mkE (8 * (kA_in b).val + 2, 8 * (kA_in b).val + 2) ∈ mask)
      if i.val = 0 then
        PEqualNP.Outside.L_lib_3112.pack3 (PEqualNP.Outside.L_lib_3112.getPar s) yA xA
      else if i.val + 1 < q then
        PEqualNP.Outside.L_lib_3112.pack3
          (xor (PEqualNP.Outside.L_lib_3112.getPar s) (PEqualNP.Outside.L_lib_3112.getPrev s && yA))
          (PEqualNP.Outside.L_lib_3112.getFirst s) xA
      else
        PEqualNP.Outside.L_lib_3112.pack3
          (xor (xor (PEqualNP.Outside.L_lib_3112.getPar s) (PEqualNP.Outside.L_lib_3112.getPrev s && yA))
               (xA && PEqualNP.Outside.L_lib_3112.getFirst s))
          false false
    let stepB : B → Fin 8 → Finset E → Fin 8 := fun i s mask =>
      let b := orderB i
      let xB := !decide (mkE (8 * (kB_out b).val + 4, 8 * (kB_out b).val + 3) ∈ mask)
      let yB := !decide (mkE (8 * (kB_in b).val + 2, 8 * (kB_in b).val + 2) ∈ mask)
      if i.val = 0 then
        PEqualNP.Outside.L_lib_3112.pack3 (PEqualNP.Outside.L_lib_3112.getPar s) yB xB
      else if i.val + 1 < q then
        PEqualNP.Outside.L_lib_3112.pack3
          (xor (PEqualNP.Outside.L_lib_3112.getPar s) (PEqualNP.Outside.L_lib_3112.getPrev s && yB))
          (PEqualNP.Outside.L_lib_3112.getFirst s) xB
      else
        PEqualNP.Outside.L_lib_3112.pack3
          (xor (xor (PEqualNP.Outside.L_lib_3112.getPar s) (PEqualNP.Outside.L_lib_3112.getPrev s && yB))
               (xB && PEqualNP.Outside.L_lib_3112.getFirst s))
          false false
    let state : ℕ → Finset E → Fin 8 := fun t D =>
      Nat.rec (0 : Fin 8) (fun step prev =>
        if h1 : step < q then stepA ⟨step, h1⟩ prev (localMask (orderA ⟨step, h1⟩) D)
        else if h2 : step < 2 * q then stepB ⟨step - q, by omega⟩ prev (localMask (orderB ⟨step - q, by omega⟩) D)
        else prev) t
    let read : Fin 8 → Bool := PEqualNP.Outside.L_lib_3112.getPar
    refine ⟨orderA, orderB, state, stepA, stepB, read, ?_, ?_, ?_⟩
    · intro D _; rfl
    · intro i D _
      constructor
      · dsimp only [state]
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
        rfl
      · dsimp only [state]
        have hnot : ¬ (q + i.val < q) := by omega
        have hlt2 : q + i.val < 2 * q := by have := i.isLt; omega
        simp only [hnot, hlt2, ↓reduceDIte]
        have hi : (⟨q + i.val - q, by have := i.isLt; omega⟩ : B) = i := Fin.ext (by dsimp only; omega)
        rw [hi]
    · intro D hD
      obtain ⟨cfg, _, rfl⟩ := Finset.mem_image.mp hD
      rw [(hD_in_F_and_good cfg).2, PEqualNP.Outside.L_lib_3112.cumPar_eq_fold]
      let xA : B → Bool := fun i => (cfg ⟨i.val, by have := i.isLt; omega⟩).1
      let yA : B → Bool := fun i =>
        (cfg ⟨(PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
          by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩).2
      let xB : B → Bool := fun i => (cfg ⟨q + i.val, by have := i.isLt; omega⟩).1
      let yB : B → Bool := fun i =>
        (cfg ⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
          by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩).2
      have hnot_dec : ∀ (x : Bool) [Decidable (x = false)], (!decide (x = false)) = x :=
        fun x _ => by cases x <;> simp
      have hxA_eq : ∀ i : B,
          (!decide (mkE (8 * (kA_out (orderA i)).val + 4, 8 * (kA_out (orderA i)).val + 3) ∈
            localMask (orderA i) (encode cfg))) = xA i := by
        intro i
        have hiff : (mkE (8 * (kA_out (orderA i)).val + 4, 8 * (kA_out (orderA i)).val + 3) ∈
            localMask (orderA i) (encode cfg)) ↔ (cfg ⟨i.val, by have := i.isLt; omega⟩).1 = false := by
          simp only [localMask, Finset.mem_filter, hbank_dist_alpha, hendU_A, and_true]
          rw [hdist_alpha cfg (kA_out (orderA i))]
          have hk : kA_out (orderA i) = ⟨i.val, by have := i.isLt; omega⟩ := by
            apply Fin.ext; simp [kA_out]
          rw [hk]
        rw [decide_eq_decide.mpr hiff]
        exact hnot_dec _
      have hyA_eq : ∀ i : B,
          (!decide (mkE (8 * (kA_in (orderA i)).val + 2, 8 * (kA_in (orderA i)).val + 2) ∈
            localMask (orderA i) (encode cfg))) = yA i := by
        intro i
        have hiff : (mkE (8 * (kA_in (orderA i)).val + 2, 8 * (kA_in (orderA i)).val + 2) ∈
            localMask (orderA i) (encode cfg)) ↔
            (cfg ⟨(PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩).2 = false := by
          simp only [localMask, Finset.mem_filter, hbank_dist_beta, hendV_A, and_true]
          rw [hdist_beta cfg (kA_in (orderA i))]
          have hk : kA_in (orderA i) = ⟨(PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩ := by
            apply Fin.ext; simp [kA_in]
          rw [hk]
        rw [decide_eq_decide.mpr hiff]
        exact hnot_dec _
      have hxB_eq : ∀ i : B,
          (!decide (mkE (8 * (kB_out (orderB i)).val + 4, 8 * (kB_out (orderB i)).val + 3) ∈
            localMask (orderB i) (encode cfg))) = xB i := by
        intro i
        have hiff : (mkE (8 * (kB_out (orderB i)).val + 4, 8 * (kB_out (orderB i)).val + 3) ∈
            localMask (orderB i) (encode cfg)) ↔ (cfg ⟨q + i.val, by have := i.isLt; omega⟩).1 = false := by
          simp only [localMask, Finset.mem_filter, hbank_dist_alpha, hendU_B, and_true]
          rw [hdist_alpha cfg (kB_out (orderB i))]
          have hk : kB_out (orderB i) = ⟨q + i.val, by have := i.isLt; omega⟩ := by
            apply Fin.ext; simp [kB_out]
          rw [hk]
        rw [decide_eq_decide.mpr hiff]
        exact hnot_dec _
      have hyB_eq : ∀ i : B,
          (!decide (mkE (8 * (kB_in (orderB i)).val + 2, 8 * (kB_in (orderB i)).val + 2) ∈
            localMask (orderB i) (encode cfg))) = yB i := by
        intro i
        have hiff : (mkE (8 * (kB_in (orderB i)).val + 2, 8 * (kB_in (orderB i)).val + 2) ∈
            localMask (orderB i) (encode cfg)) ↔
            (cfg ⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩).2 = false := by
          simp only [localMask, Finset.mem_filter, hbank_dist_beta, hendV_B, and_true]
          rw [hdist_beta cfg (kB_in (orderB i))]
          have hk : kB_in (orderB i) = ⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 i).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 i).isLt; omega⟩ := by
            apply Fin.ext; simp [kB_in]
          rw [hk]
        rw [decide_eq_decide.mpr hiff]
        exact hnot_dec _
      have hswA := PEqualNP.Outside.L_lib_3112.sweep_circle hq2 xA yA false
        (fun t => state t (encode cfg))
        (by change PEqualNP.Outside.L_lib_3112.getPar 0 = false; decide) (fun i => by
          change (if h1 : i.val < q then stepA ⟨i.val, h1⟩ (state i.val (encode cfg))
            (localMask (orderA ⟨i.val, h1⟩) (encode cfg)) else _) = _
          simp only [i.isLt, ↓reduceDIte, Fin.eta]
          dsimp only [stepA]
          rw [hxA_eq i, hyA_eq i])
      have hswB := PEqualNP.Outside.L_lib_3112.sweep_circle hq2 xB yB
        (PEqualNP.Outside.L_lib_3112.getPar (state q (encode cfg)))
        (fun t => state (q + t) (encode cfg)) rfl (fun i => by
          have hqeq : q + (i.val + 1) = (q + i.val) + 1 := by omega
          rw [hqeq]
          change (if h1 : q + i.val < q then _ else if h2 : q + i.val < 2 * q then
            stepB ⟨q + i.val - q, by omega⟩ (state (q + i.val) (encode cfg))
              (localMask (orderB ⟨q + i.val - q, by omega⟩) (encode cfg)) else _) = _
          have hnot : ¬ (q + i.val < q) := by omega
          have hlt2 : q + i.val < 2 * q := by have := i.isLt; omega
          simp only [hnot, hlt2, ↓reduceDIte]
          have hi : (⟨q + i.val - q, by have := i.isLt; omega⟩ : B) = i := Fin.ext (by dsimp only; omega)
          rw [hi]
          dsimp only [stepB]
          rw [hxB_eq i, hyB_eq i])
      have h2q : q + q = 2 * q := by omega
      rw [h2q] at hswB
      have hread : read (state (2 * q) (encode cfg)) =
          (Finset.univ : Finset (Fin (2 * q))).fold xor false
            (fun k => (cfg k).1 && (cfg k).2) := by
        change PEqualNP.Outside.L_lib_3112.getPar (state (2 * q) (encode cfg)) = _
        rw [hswB, hswA]
        have hA_term : ∀ i : B, (xA i && yA (PEqualNP.Outside.L_lib_3112.nxt hq0 i)) =
            ((cfg ⟨i.val, by have := i.isLt; omega⟩).1 && (cfg ⟨i.val, by have := i.isLt; omega⟩).2) := by
          intro i
          dsimp only [xA, yA]
          have hfin : (⟨(PEqualNP.Outside.L_lib_3112.prv hq0 (PEqualNP.Outside.L_lib_3112.nxt hq0 i)).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 (PEqualNP.Outside.L_lib_3112.nxt hq0 i)).isLt; omega⟩ : Fin (2 * q)) =
              ⟨i.val, by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp only; rw [PEqualNP.Outside.L_lib_3112.prv_nxt])
          rw [hfin]
        have hB_term : ∀ i : B, (xB i && yB (PEqualNP.Outside.L_lib_3112.nxt hq0 i)) =
            ((cfg ⟨q + i.val, by have := i.isLt; omega⟩).1 && (cfg ⟨q + i.val, by have := i.isLt; omega⟩).2) := by
          intro i
          dsimp only [xB, yB]
          have hfin : (⟨q + (PEqualNP.Outside.L_lib_3112.prv hq0 (PEqualNP.Outside.L_lib_3112.nxt hq0 i)).val,
              by have := (PEqualNP.Outside.L_lib_3112.prv hq0 (PEqualNP.Outside.L_lib_3112.nxt hq0 i)).isLt; omega⟩ : Fin (2 * q)) =
              ⟨q + i.val, by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp only; rw [PEqualNP.Outside.L_lib_3112.prv_nxt])
          rw [hfin]
        have hfold_A := Finset.fold_congr (s := (Finset.univ : Finset B))
          (op := xor) (b := false) (fun i _ => hA_term i)
        have hfold_B := Finset.fold_congr (s := (Finset.univ : Finset B))
          (op := xor) (b := (Finset.univ : Finset B).fold xor false
            (fun i => (cfg ⟨i.val, by have := i.isLt; omega⟩).1 && (cfg ⟨i.val, by have := i.isLt; omega⟩).2))
          (fun i _ => hB_term i)
        rw [hfold_A, hfold_B]
        let S1 : Finset (Fin (2 * q)) := Finset.univ.filter (fun k => k.val < q)
        let S2 : Finset (Fin (2 * q)) := Finset.univ.filter (fun k => q ≤ k.val)
        have hun : S1 ∪ S2 = Finset.univ := by
          ext k; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
        have hS1 : S1 = (Finset.univ : Finset B).image (fun i => ⟨i.val, by have := i.isLt; omega⟩) := by
          ext k; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨i, rfl⟩; exact i.isLt
        have hS2 : S2 = (Finset.univ : Finset B).image (fun i => ⟨q + i.val, by have := i.isLt; omega⟩) := by
          ext k; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; refine ⟨⟨k.val - q, by have := k.isLt; omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨i, rfl⟩; dsimp only; omega
        have hfold_union : ∀ (A' B' : Finset (Fin (2 * q))) (f' : Fin (2 * q) → Bool),
            Disjoint A' B' →
            (A' ∪ B').fold xor false f' =
              B'.fold xor (A'.fold xor false f') f' := by
          intro A' B' f' hdj
          induction B' using Finset.induction_on with
          | empty => simp
          | @insert x B' hx ih =>
            have hxA : x ∉ A' := fun h => Finset.disjoint_left.mp hdj h (Finset.mem_insert_self x B')
            have hdj' : Disjoint A' B' :=
              Finset.disjoint_of_subset_right (Finset.subset_insert x B') hdj
            rw [Finset.union_insert, Finset.fold_insert (by simp [hxA, hx]),
                Finset.fold_insert hx, ih hdj']
        rw [← hun, hfold_union S1 S2 _ hdisj, hS1, hS2,
            Finset.fold_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)),
            Finset.fold_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
        rfl
      rw [hread]
  · intro h e seeds hh hseeds U nodes G op leaf join out val hord hpar hreread hval hits p
    let d := q / 32 + 1 - 4 * e
    have hHcard : H.card = Fintype.card Cfg := by
      rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ]
    have hHpos : (0 : ℝ) < (H.card : ℝ) := by
      rw [hHcard]; positivity
    let hitsU : U → ℕ := fun u =>
      (@Finset.filter (Finset E) (fun D => out u (val u D (Fin.last (nodes u))) = true ↔ good D)
        (fun _ => Classical.propDecidable _) H).card
    let pU : U → ℝ := fun u => (hitsU u : ℝ) / (H.card : ℝ)
    have hper_seed : ∀ u : U, (2 * pU u - 1) ^ 2 * (2 : ℝ) ^ d ≤ (h : ℝ) := by
      intro u
      by_cases hd0 : d = 0
      · rw [hd0, pow_zero, mul_one]
        have hle : hitsU u ≤ H.card := @Finset.card_filter_le _ H _ (fun _ => Classical.propDecidable _)
        have hp0 : 0 ≤ pU u := div_nonneg (Nat.cast_nonneg _) (le_of_lt hHpos)
        have hp1 : pU u ≤ 1 := (div_le_one hHpos).mpr (by exact_mod_cast hle)
        have hsq : (2 * pU u - 1) ^ 2 ≤ 1 := by nlinarith
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      · have hdpos : 0 < d := by omega
        have hpar_u : ∀ i : G u,
            (Finset.univ.filter (fun j : G u =>
              ∃ a b, op u j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
            if i = Fin.last (nodes u) then 0 else 1 := fun i => by
          convert hpar u i
        obtain ⟨vstar, S, hSlo, hShi, hSin, hSout⟩ :=
          PEqualNP.Outside.L_lib_3112.tree_balanced_cut hq (op u) (hord u) hpar_u
        let Bad : Finset B := Finset.univ.filter (fun b : B =>
          1 < (Finset.univ.filter (fun j : G u => op u j = Sum.inl b)).card)
        have hBad_le : Bad.card ≤ e := by
          convert hreread u using 2
          ext b
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Iff.of_eq (congrArg (fun s : Finset (G u) => 1 < s.card)
            (@Finset.filter_congr_decidable (G u) Finset.univ (fun j => op u j = Sum.inl b)
              (fun _ => inferInstance) (fun _ => Classical.propDecidable _)))
        let CutAll : Finset (Fin (2 * q)) := Finset.univ.filter (fun k : Fin (2 * q) =>
          decide (endU k ∈ S) ≠ decide (endV k ∈ S))
        have hCutAll_gt : q / 32 < CutAll.card := by
          have h1 : (PEqualNP.Outside.L_lib_3112.cutEdges hq0 orderA S).card +
              (PEqualNP.Outside.L_lib_3112.cutEdges hq0 orderB S).card = CutAll.card := by
            let C1 := (PEqualNP.Outside.L_lib_3112.cutEdges hq0 orderA S).image
              (fun i : B => (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * q)))
            let C2 := (PEqualNP.Outside.L_lib_3112.cutEdges hq0 orderB S).image
              (fun i : B => (⟨q + i.val, by have := i.isLt; omega⟩ : Fin (2 * q)))
            have hdisj : Disjoint C1 C2 := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hk1
              obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hk2
              have := congrArg Fin.val heq; dsimp only at this
              have := i1.isLt; omega
            have hun : C1 ∪ C2 = CutAll := by
              ext k
              simp only [C1, C2, CutAll, PEqualNP.Outside.L_lib_3112.cutEdges,
                Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
                · simp only [endU, endV, i.isLt, ↓reduceDIte, Fin.eta]; exact hi
                · have hnot : ¬ (q + i.val < q) := by omega
                  simp only [endU, endV, hnot, ↓reduceDIte]
                  have heq : (⟨q + i.val - q, by have := i.isLt; omega⟩ : B) = i :=
                    Fin.ext (by dsimp only; omega)
                  rw [heq]; exact hi
              · intro hk
                by_cases hlt : k.val < q
                · left
                  refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩
                  simp only [endU, endV, hlt, ↓reduceDIte] at hk; exact hk
                · right
                  refine ⟨⟨k.val - q, by have := k.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                  simp only [endU, endV, hlt, ↓reduceDIte] at hk; exact hk
            rw [← hun, Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
                Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
          rw [← h1]
          exact hπB S hSlo hShi
        let TouchBad : Finset (Fin (2 * q)) := Finset.univ.filter (fun k => endU k ∈ Bad ∨ endV k ∈ Bad)
        have hTouch_le : TouchBad.card ≤ 4 * e := by
          have hsub : TouchBad ⊆ Bad.biUnion (fun b => {kA_out b, kA_in b, kB_out b, kB_in b}) := by
            intro k hk
            rcases (Finset.mem_filter.mp hk).2 with hu | hv
            · refine Finset.mem_biUnion.mpr ⟨endU k, hu, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases (hendU_iff k (endU k)).mp rfl with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inl h))
            · refine Finset.mem_biUnion.mpr ⟨endV k, hv, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases (hendV_iff k (endV k)).mp rfl with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr h))
          calc TouchBad.card
              ≤ ∑ b ∈ Bad, ({kA_out b, kA_in b, kB_out b, kB_in b} : Finset (Fin (2 * q))).card :=
                le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
            _ ≤ ∑ _b ∈ Bad, 4 := by
                refine Finset.sum_le_sum fun b _ => ?_
                have h1 := Finset.card_insert_le (kA_out b) {kA_in b, kB_out b, kB_in b}
                have h2 := Finset.card_insert_le (kA_in b) {kB_out b, kB_in b}
                have h3 := Finset.card_insert_le (kB_out b) {kB_in b}
                rw [Finset.card_singleton] at h3; omega
            _ = 4 * Bad.card := by simp [mul_comm]
            _ ≤ 4 * e := Nat.mul_le_mul_left 4 hBad_le
        let Rset : Finset (Fin (2 * q)) := CutAll \ TouchBad
        let r_cnt := Rset.card
        have hr_ge : d ≤ r_cnt := by
          have h1 : CutAll.card - TouchBad.card ≤ Rset.card := by
            have := Finset.card_sdiff_add_card_inter CutAll TouchBad
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := CutAll) (s₂ := TouchBad))
            dsimp only [Rset]
            omega
          dsimp only [r_cnt, d]
          omega
        have hr_le : 2 * r_cnt ≤ 4 * q := by
          have : r_cnt ≤ 2 * q := by
            have := Finset.card_le_univ Rset
            simpa using this
          omega
        let eRset : Fin r_cnt ≃ {k : Fin (2 * q) // k ∈ Rset} :=
          (Fintype.equivFinOfCardEq (by simp [r_cnt])).symm
        let eRest : Fin (4 * q - 2 * r_cnt) ≃ {p : Fin (2 * q) × Bool // p.1 ∉ Rset} :=
          (Fintype.equivFinOfCardEq (by
            have h1 : Fintype.card {p : Fin (2 * q) × Bool // p.1 ∉ Rset} =
                (Finset.univ.filter (fun p : Fin (2 * q) × Bool => p.1 ∉ Rset)).card := by
              rw [Fintype.card_subtype]
            rw [h1]
            have hprod : Finset.univ.filter (fun p : Fin (2 * q) × Bool => p.1 ∉ Rset) =
                (Finset.univ \ Rset) ×ˢ (Finset.univ : Finset Bool) := by
              ext p; simp
            rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
            have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Rset)
            simp only [Finset.card_univ, Fintype.card_fin] at hcs
            dsimp only [r_cnt]; omega)).symm
        let isUIn : Fin r_cnt → Bool := fun idx => decide (endU (eRset idx).1 ∈ S)
        have hR_prop : ∀ idx : Fin r_cnt,
            let k := (eRset idx).1
            endU k ∉ Bad ∧ endV k ∉ Bad ∧
            ((endU k ∈ S ∧ endV k ∉ S) ∨ (endU k ∉ S ∧ endV k ∈ S)) := by
          intro idx
          have hmem := (eRset idx).2
          rcases Finset.mem_sdiff.mp hmem with ⟨hcut, hnt⟩
          have hcut' := (Finset.mem_filter.mp hcut).2
          have hnb : ¬ (endU (eRset idx).1 ∈ Bad ∨ endV (eRset idx).1 ∈ Bad) := by
            intro h; exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          refine ⟨fun h => hnb (Or.inl h), fun h => hnb (Or.inr h), ?_⟩
          by_cases h1 : endU (eRset idx).1 ∈ S <;> by_cases h2 : endV (eRset idx).1 ∈ S
          · exfalso; simp [h1, h2] at hcut'
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exfalso; simp [h1, h2] at hcut'
        let toTuple : Cfg → (Fin (4 * q - 2 * r_cnt) → Bool) × (Fin r_cnt → Bool) × (Fin r_cnt → Bool) :=
          fun cfg =>
            (fun i => let p := (eRest i).1; if p.2 then (cfg p.1).2 else (cfg p.1).1,
             fun idx => let k := (eRset idx).1; if isUIn idx then (cfg k).1 else (cfg k).2,
             fun idx => let k := (eRset idx).1; if isUIn idx then (cfg k).2 else (cfg k).1)
        let fromTuple : (Fin (4 * q - 2 * r_cnt) → Bool) × (Fin r_cnt → Bool) × (Fin r_cnt → Bool) → Cfg :=
          fun ⟨z, a, b⟩ k =>
            if hk : k ∈ Rset then
              let idx := eRset.symm ⟨k, hk⟩
              if isUIn idx then (a idx, b idx) else (b idx, a idx)
            else
              (z (eRest.symm ⟨(k, false), hk⟩), z (eRest.symm ⟨(k, true), hk⟩))
        have hleft : Function.LeftInverse fromTuple toTuple := by
          intro cfg; funext k
          dsimp only [fromTuple, toTuple]
          by_cases hk : k ∈ Rset
          · simp only [hk, ↓reduceDIte]
            have hkeq : (eRset (eRset.symm ⟨k, hk⟩)).1 = k := by
              simpa using congrArg Subtype.val (eRset.apply_symm_apply ⟨k, hk⟩)
            cases his : isUIn (eRset.symm ⟨k, hk⟩) <;> simp [hkeq, his]
          · simp only [hk, ↓reduceDIte]
            have hf : (eRest (eRest.symm ⟨(k, false), hk⟩)).1 = (k, false) := by
              simpa using congrArg Subtype.val (eRest.apply_symm_apply ⟨(k, false), hk⟩)
            have ht : (eRest (eRest.symm ⟨(k, true), hk⟩)).1 = (k, true) := by
              simpa using congrArg Subtype.val (eRest.apply_symm_apply ⟨(k, true), hk⟩)
            simp [hf, ht]
        have hright : Function.RightInverse fromTuple toTuple := by
          rintro ⟨z, a, b⟩
          apply Prod.ext
          · funext i
            dsimp only [toTuple, fromTuple]
            have hni : (eRest i).1.1 ∉ Rset := (eRest i).2
            simp only [hni, ↓reduceDIte]
            cases hb : (eRest i).1.2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have : eRest.symm ⟨((eRest i).1.1, false), hni⟩ = i := by
                apply eRest.injective
                rw [eRest.apply_symm_apply]
                exact Subtype.ext (Prod.ext rfl hb.symm)
              rw [this]
            · simp only [↓reduceIte]
              have : eRest.symm ⟨((eRest i).1.1, true), hni⟩ = i := by
                apply eRest.injective
                rw [eRest.apply_symm_apply]
                exact Subtype.ext (Prod.ext rfl hb.symm)
              rw [this]
          · apply Prod.ext
            · funext idx
              dsimp only [toTuple, fromTuple]
              have hin : (eRset idx).1 ∈ Rset := (eRset idx).2
              simp only [hin, ↓reduceDIte]
              have hidx : eRset.symm ⟨(eRset idx).1, hin⟩ = idx := by
                apply eRset.injective
                rw [eRset.apply_symm_apply]
              rw [hidx]
              cases isUIn idx <;> simp
            · funext idx
              dsimp only [toTuple, fromTuple]
              have hin : (eRset idx).1 ∈ Rset := (eRset idx).2
              simp only [hin, ↓reduceDIte]
              have hidx : eRset.symm ⟨(eRset idx).1, hin⟩ = idx := by
                apply eRset.injective
                rw [eRset.apply_symm_apply]
              rw [hidx]
              cases isUIn idx <;> simp
        let cR : Cfg ≃ (Fin (4 * q - 2 * r_cnt) → Bool) × (Fin r_cnt → Bool) × (Fin r_cnt → Bool) :=
          ⟨toTuple, fromTuple, hleft, hright⟩
        have hgood_split : ∀ z a b,
            PEqualNP.Outside.L_lib_3112.cumPar (cR.symm (z, a, b)) (2 * q) =
            xor (PEqualNP.Outside.L_lib_3112.cumPar (cR.symm (z, fun _ => false, fun _ => false)) (2 * q))
              (PEqualNP.Outside.L_lib_3112.ipBool a b) := by
          intro z a b
          rw [PEqualNP.Outside.L_lib_3112.cumPar_eq_fold, PEqualNP.Outside.L_lib_3112.cumPar_eq_fold]
          let Rcomp : Finset (Fin (2 * q)) := Finset.univ \ Rset
          have hun : Rcomp ∪ Rset = Finset.univ := by
            ext k; simp only [Rcomp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto
          have hdisj : Disjoint Rcomp Rset := Finset.sdiff_disjoint
          have hfold_split : ∀ (f' : Fin (2 * q) → Bool),
              (Finset.univ : Finset (Fin (2 * q))).fold xor false f' =
              xor (Rcomp.fold xor false f') (Rset.fold xor false f') := by
            intro f'
            rw [← hun]
            have hgen : ∀ (A' B' : Finset (Fin (2 * q))), Disjoint A' B' →
                (A' ∪ B').fold xor false f' =
                xor (A'.fold xor false f') (B'.fold xor false f') := by
              intro A' B' hdj
              induction B' using Finset.induction_on with
              | empty => simp
              | @insert x B' hx ih =>
                have hxA : x ∉ A' := fun h => Finset.disjoint_left.mp hdj h (Finset.mem_insert_self x B')
                have hdj' : Disjoint A' B' :=
                  Finset.disjoint_of_subset_right (Finset.subset_insert x B') hdj
                rw [Finset.union_insert, Finset.fold_insert (by simp [hxA, hx]),
                    Finset.fold_insert hx, ih hdj']
                cases f' x <;> cases A'.fold xor false f' <;>
                  cases B'.fold xor false f' <;> rfl
            exact hgen Rcomp Rset hdisj
          rw [hfold_split, hfold_split]
          have hcomp_eq : Rcomp.fold xor false (fun k => (cR.symm (z, a, b) k).1 && (cR.symm (z, a, b) k).2) =
              Rcomp.fold xor false (fun k => (cR.symm (z, fun _ => false, fun _ => false) k).1 && (cR.symm (z, fun _ => false, fun _ => false) k).2) := by
            refine Finset.fold_congr fun k hk => ?_
            have hnk : k ∉ Rset := (Finset.mem_sdiff.mp hk).2
            simp [cR, fromTuple, hnk]
          have hR_zero : Rset.fold xor false
              (fun k => (cR.symm (z, fun _ => false, fun _ => false) k).1 &&
                        (cR.symm (z, fun _ => false, fun _ => false) k).2) = false := by
            have hterm0 : ∀ k ∈ Rset,
                ((cR.symm (z, fun _ => false, fun _ => false) k).1 &&
                 (cR.symm (z, fun _ => false, fun _ => false) k).2) = false := by
              intro k hk
              change ((fromTuple (z, fun _ => false, fun _ => false) k).1 &&
                (fromTuple (z, fun _ => false, fun _ => false) k).2) = false
              simp only [fromTuple, hk, ↓reduceDIte]
              cases isUIn (eRset.symm ⟨k, hk⟩) <;> rfl
            rw [Finset.fold_congr hterm0]
            have hfold_false : ∀ s : Finset (Fin (2 * q)), s.fold xor false (fun _ => false) = false := by
              intro s
              induction s using Finset.induction_on with
              | empty => rfl
              | @insert x s hx ih => rw [Finset.fold_insert hx, ih]; rfl
            exact hfold_false Rset
          have hR_ip : Rset.fold xor false
              (fun k => (cR.symm (z, a, b) k).1 && (cR.symm (z, a, b) k).2) =
              PEqualNP.Outside.L_lib_3112.ipBool a b := by
            have himg : Rset = (Finset.univ : Finset (Fin r_cnt)).image (fun idx => (eRset idx).1) := by
              ext k
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · intro hk; refine ⟨eRset.symm ⟨k, hk⟩, ?_⟩
                exact congrArg Subtype.val (eRset.apply_symm_apply ⟨k, hk⟩)
              · rintro ⟨idx, rfl⟩; exact (eRset idx).2
            rw [himg, Finset.fold_image (fun x _ y _ h => eRset.injective (Subtype.ext h))]
            dsimp only [PEqualNP.Outside.L_lib_3112.ipBool]
            refine Finset.fold_congr fun idx _ => ?_
            have hk : (eRset idx).1 ∈ Rset := (eRset idx).2
            change ((fromTuple (z, a, b) (eRset idx).1).1 &&
              (fromTuple (z, a, b) (eRset idx).1).2) = (a idx && b idx)
            simp only [fromTuple, hk, ↓reduceDIte]
            have hidx : eRset.symm ⟨(eRset idx).1, hk⟩ = idx := by
              apply eRset.injective; rw [eRset.apply_symm_apply]
            rw [hidx]
            cases isUIn idx <;> [exact Bool.and_comm _ _; rfl]
          rw [hcomp_eq, hR_zero, hR_ip, Bool.xor_false]
        have hsub_indep : ∀ z a b1 b2,
            val u (encode (cR.symm (z, a, b1))) vstar = val u (encode (cR.symm (z, a, b2))) vstar := by
          intro z a b1 b2
          refine PEqualNP.Outside.L_lib_3112.val_eq_of_sub (op u) (hord u) (leaf u) (join u)
            (fun b => localMask b (encode (cR.symm (z, a, b1))))
            (fun b => localMask b (encode (cR.symm (z, a, b2))))
            (val u (encode (cR.symm (z, a, b1))))
            (val u (encode (cR.symm (z, a, b2))))
            (hval u _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
            (hval u _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
            vstar ?_
          intro j hj b hjb
          rw [hlocal_eq_iff]
          have hbit_eq : ∀ (k : Fin (2 * q)), (endU k = b → (cR.symm (z, a, b1) k).1 = (cR.symm (z, a, b2) k).1) ∧
              (endV k = b → (cR.symm (z, a, b1) k).2 = (cR.symm (z, a, b2) k).2) := by
            intro k
            by_cases hk : k ∈ Rset
            · let idx := eRset.symm ⟨k, hk⟩
              have hkeq : (eRset idx).1 = k :=
                congrArg Subtype.val (eRset.apply_symm_apply ⟨k, hk⟩)
              have hrp := hR_prop idx
              rw [hkeq] at hrp
              constructor
              · intro hu
                have hbS : b ∈ S := hSin j hj b hjb (hu ▸ hrp.1)
                have his : isUIn idx = true := by
                  dsimp only [isUIn]; rw [hkeq, hu]; simp [hbS]
                simp [cR, fromTuple, hk, idx, his]
              · intro hv
                have hbS : b ∈ S := hSin j hj b hjb (hv ▸ hrp.2.1)
                have hnotU : endU k ∉ S := by
                  rcases hrp.2.2 with ⟨_, hnv⟩ | ⟨hnu, _⟩
                  · exact absurd (hv.symm ▸ hbS) hnv
                  · exact hnu
                have his : isUIn idx = false := by
                  dsimp only [isUIn]; rw [hkeq]; simp [hnotU]
                simp [cR, fromTuple, hk, idx, his]
            · constructor <;> intro _ <;> simp [cR, fromTuple, hk]
          simp only [bankBits, (hbit_eq (kA_out b)).1 (hendU_A b), (hbit_eq (kA_in b)).2 (hendV_A b),
            (hbit_eq (kB_out b)).1 (hendU_B b), (hbit_eq (kB_in b)).2 (hendV_B b)]
        have hout_dep : ∀ z a1 a2 b,
            val u (encode (cR.symm (z, a1, b))) vstar = val u (encode (cR.symm (z, a2, b))) vstar →
            out u (val u (encode (cR.symm (z, a1, b))) (Fin.last (nodes u))) =
            out u (val u (encode (cR.symm (z, a2, b))) (Fin.last (nodes u))) := by
          intro z a1 a2 b hvs
          congr 1
          by_cases hroot : Fin.last (nodes u) ∈ PEqualNP.Outside.L_lib_3112.subNodes (op u) (hord u) vstar
          · have hv_eq : vstar = Fin.last (nodes u) := by
              have hle := PEqualNP.Outside.L_lib_3112.subNodes_le (op u) (hord u) vstar (Fin.last (nodes u)) hroot
              have hlt := vstar.isLt
              exact Fin.ext (by simp only [Fin.val_last] at hle ⊢; omega)
            rw [← hv_eq]; exact hvs
          · exact PEqualNP.Outside.L_lib_3112.val_eq_outside (op u) (hord u) hpar_u (leaf u) (join u)
              (fun b' => localMask b' (encode (cR.symm (z, a1, b))))
              (fun b' => localMask b' (encode (cR.symm (z, a2, b))))
              (val u (encode (cR.symm (z, a1, b))))
              (val u (encode (cR.symm (z, a2, b))))
              (hval u _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
              (hval u _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
              vstar hvs (fun j hj b' hjb => by
                rw [hlocal_eq_iff]
                have hbit_eq : ∀ (k : Fin (2 * q)),
                    (endU k = b' → (cR.symm (z, a1, b) k).1 = (cR.symm (z, a2, b) k).1) ∧
                    (endV k = b' → (cR.symm (z, a1, b) k).2 = (cR.symm (z, a2, b) k).2) := by
                  intro k
                  by_cases hk : k ∈ Rset
                  · let idx := eRset.symm ⟨k, hk⟩
                    have hkeq : (eRset idx).1 = k :=
                      congrArg Subtype.val (eRset.apply_symm_apply ⟨k, hk⟩)
                    have hrp := hR_prop idx
                    rw [hkeq] at hrp
                    constructor
                    · intro hu
                      have hbnotS : b' ∉ S := hSout j hj b' hjb (hu ▸ hrp.1)
                      have his : isUIn idx = false := by
                        dsimp only [isUIn]; rw [hkeq, hu]; simp [hbnotS]
                      simp [cR, fromTuple, hk, idx, his]
                    · intro hv
                      have hbnotS : b' ∉ S := hSout j hj b' hjb (hv ▸ hrp.2.1)
                      have hUinS : endU k ∈ S := by
                        rcases hrp.2.2 with ⟨huS, _⟩ | ⟨_, hvS⟩
                        · exact huS
                        · exact absurd (hv ▸ hvS) hbnotS
                      have his : isUIn idx = true := by
                        dsimp only [isUIn]; rw [hkeq]; simp [hUinS]
                      simp [cR, fromTuple, hk, idx, his]
                  · constructor <;> intro _ <;> simp [cR, fromTuple, hk]
                simp only [bankBits, (hbit_eq (kA_out b')).1 (hendU_A b'),
                  (hbit_eq (kA_in b')).2 (hendV_A b'), (hbit_eq (kB_out b')).1 (hendU_B b'),
                  (hbit_eq (kB_in b')).2 (hendV_B b')])
              (Fin.last (nodes u)) hroot
        have hsb := PEqualNP.Outside.L_lib_3112.single_seed_bias_bound (q := q) (r := r_cnt) hh Cfg
          (fun cfg => PEqualNP.Outside.L_lib_3112.rawEdges (m := m) cfg)
          (fun cfg => PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q))
          (fun cfg => val u (encode cfg) vstar)
          (fun cfg => out u (val u (encode cfg) (Fin.last (nodes u))))
          cR hgood_split hsub_indep hout_dep
        have hhits_eq : hitsU u = (Finset.univ.filter (fun cfg : Cfg =>
            out u (val u (encode cfg) (Fin.last (nodes u))) =
            PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q))).card := by
          have hhits_congr : hitsU u = (H.filter (fun D =>
              out u (val u D (Fin.last (nodes u))) = true ↔ good D)).card := by
            dsimp only [hitsU]
            exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
          rw [hhits_congr]
          refine Finset.card_bij (fun D hD => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hD).1))
            ?_ ?_ ?_
          · intro D hD
            have hDH := (Finset.mem_filter.mp hD).1
            have hcond := (Finset.mem_filter.mp hD).2
            have hcfg : encode (Classical.choose (Finset.mem_image.mp hDH)) = D :=
              (Classical.choose_spec (Finset.mem_image.mp hDH)).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hcfg, (hD_in_F_and_good _).2] at hcond
            exact bool_eq_of_iff_true (by convert hcond <;> simp)
          · intro D1 hD1 D2 hD2 heq
            have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hD1).1)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hD2).1)).2
            rw [← h1, ← h2, heq]
          · intro cfg hcfg
            have heq : out u (val u (encode cfg) (Fin.last (nodes u))) =
                PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q) := (Finset.mem_filter.mp hcfg).2
            refine ⟨encode cfg, ?_, ?_⟩
            · simp only [Finset.mem_filter]
              exact ⟨Finset.mem_image.mpr ⟨cfg, Finset.mem_univ _, rfl⟩, by rw [(hD_in_F_and_good cfg).2, heq]⟩
            · apply henc_inj
              exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨cfg, Finset.mem_univ _, rfl⟩))).2
        have hpU_eq : pU u = ((Finset.univ.filter (fun cfg : Cfg =>
            out u (val u (encode cfg) (Fin.last (nodes u))) =
            PEqualNP.Outside.L_lib_3112.cumPar cfg (2 * q))).card : ℝ) / ((Fintype.card Cfg : ℕ) : ℝ) := by
          dsimp only [pU]
          rw [hhits_eq, hHcard]
        rw [hpU_eq]
        have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ r_cnt := by
          exact pow_le_pow_right₀ (by norm_num) hr_ge
        calc _ ≤ _ * (2 : ℝ) ^ r_cnt := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
          _ ≤ (h : ℝ) := hsb
    have hSpos : (0 : ℝ) < (seeds : ℝ) := by exact_mod_cast hseeds
    have hp_avg : 2 * p - 1 = (∑ u : U, (2 * pU u - 1)) / (seeds : ℝ) := by
      have hp_eq : p = (∑ u : U, pU u) / (seeds : ℝ) := by
        dsimp only [p, pU, hits, hitsU]
        push_cast
        rw [← Finset.sum_div, div_div, mul_comm]
      rw [hp_eq]
      have h1 : (∑ u : U, (2 * pU u - 1)) = 2 * (∑ u : U, pU u) - (seeds : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [h1]
      field_simp
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset U)) (f := fun u => 2 * pU u - 1)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq : (2 * p - 1) ^ 2 ≤ (∑ u : U, (2 * pU u - 1) ^ 2) / (seeds : ℝ) := by
      rw [hp_avg, div_pow, div_le_div_iff₀ (by positivity) hSpos]
      nlinarith
    calc (2 * p - 1) ^ 2 * (2 : ℝ) ^ d
        ≤ ((∑ u : U, (2 * pU u - 1) ^ 2) / (seeds : ℝ)) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (∑ u : U, (2 * pU u - 1) ^ 2 * (2 : ℝ) ^ d) / (seeds : ℝ) := by
          rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ ≤ (∑ _u : U, (h : ℝ)) / (seeds : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hper_seed u) (le_of_lt hSpos)
      _ = (h : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
