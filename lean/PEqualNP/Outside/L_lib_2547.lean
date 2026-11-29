import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2547_aux

open Classical

-- =====================================================================
-- Section 1: Dirichlet Approximation & Unimodular Bezout Hit Lemma
-- =====================================================================

private lemma dirichlet_approx (θ : ℝ) (M : Nat) (hM : 0 < M) :
    ∃ (q : Nat) (p : ℤ), 1 ≤ q ∧ q ≤ M ∧ |(q : ℝ) * θ - (p : ℝ)| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f : Fin (M + 1) → Fin M := fun j =>
    ⟨⌊(M : ℝ) * Int.fract ((j.val : ℝ) * θ)⌋₊, by
      have hfr : Int.fract ((j.val : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hmul : (M : ℝ) * Int.fract ((j.val : ℝ) * θ) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by
    rw [Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ a b : Fin (M + 1), a.val < b.val ∧ f a = f b := by
    by_cases hlt : i.val < j.val
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  let q : Nat := b.val - a.val
  let p : ℤ := ⌊(b.val : ℝ) * θ⌋ - ⌊(a.val : ℝ) * θ⌋
  have hq1 : 1 ≤ q := by omega
  have hqM : q ≤ M := by have := b.isLt; omega
  have hfl_eq : ⌊(M : ℝ) * Int.fract ((a.val : ℝ) * θ)⌋₊ = ⌊(M : ℝ) * Int.fract ((b.val : ℝ) * θ)⌋₊ :=
    congrArg Fin.val hfab
  set c : Nat := ⌊(M : ℝ) * Int.fract ((a.val : ℝ) * θ)⌋₊
  have ha_lo : (c : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * θ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
  have ha_hi : (M : ℝ) * Int.fract ((a.val : ℝ) * θ) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb_lo : (c : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * θ) := by
    rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
  have hb_hi : (M : ℝ) * Int.fract ((b.val : ℝ) * θ) < (c : ℝ) + 1 := by
    rw [hfl_eq]; exact Nat.lt_floor_add_one _
  have hdiff_M : |(M : ℝ) * Int.fract ((b.val : ℝ) * θ) - (M : ℝ) * Int.fract ((a.val : ℝ) * θ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hq_cast : (q : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
    dsimp only [q]; rw [Nat.cast_sub (le_of_lt hab)]
  have hp_cast : (p : ℝ) = (⌊(b.val : ℝ) * θ⌋ : ℝ) - (⌊(a.val : ℝ) * θ⌋ : ℝ) := by
    dsimp only [p]; push_cast; rfl
  have hid : (q : ℝ) * θ - (p : ℝ) = Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ) := by
    rw [hq_cast, hp_cast, Int.fract, Int.fract]; ring
  refine ⟨q, p, hq1, hqM, ?_⟩
  rw [hid]
  have hmul_le : (M : ℝ) * |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| ≤ 1 := by
    rw [← abs_of_pos hMpos, ← abs_mul, mul_sub]
    exact hdiff_M
  exact (le_div_iff₀ hMpos).mpr (by rw [mul_comm]; exact hmul_le)

private lemma inhom_hit (θ κ : ℝ) (hκ : 0 < κ)
    (hbad : ∀ (q : Nat) (p : ℤ), 0 < q → κ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|)
    (M : Nat) (hM : 0 < M) (A : ℝ) :
    ∃ k z : ℤ, |(k : ℝ) - A| ≤ (M : ℝ) ∧ |θ * (k : ℝ) - (z : ℝ)| ≤ (1 / 2 + 1 / κ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨q0, p0, hq0_1, hq0_M, hq0_err⟩ := dirichlet_approx θ M hM
  let g : Nat := Nat.gcd q0 p0.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_q : g ∣ q0 := Nat.gcd_dvd_left _ _
  have hg_dvd_p : (g : ℤ) ∣ p0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let q1 : Nat := q0 / g
  let p1 : ℤ := p0 / (g : ℤ)
  have hq0_eq : g * q1 = q0 := Nat.mul_div_cancel' hg_dvd_q
  have hp0_eq : (g : ℤ) * p1 = p0 := Int.mul_ediv_cancel' hg_dvd_p
  have hq1_pos : 0 < q1 := Nat.pos_of_ne_zero fun h => by
    have hmul0 : g * q1 = 0 := by rw [h, Nat.mul_zero]
    rw [hq0_eq] at hmul0; omega
  have hq1_M : q1 ≤ M := le_trans (Nat.div_le_self q0 g) hq0_M
  have hq1_err : |(q1 : ℝ) * θ - (p1 : ℝ)| ≤ 1 / (M : ℝ) := by
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hmul : (g : ℝ) * |(q1 : ℝ) * θ - (p1 : ℝ)| = |(q0 : ℝ) * θ - (p0 : ℝ)| := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ)), ← abs_mul]
      congr 1
      have hqr : (g : ℝ) * (q1 : ℝ) = (q0 : ℝ) := by exact_mod_cast hq0_eq
      have hpr : (g : ℝ) * (p1 : ℝ) = (p0 : ℝ) := by exact_mod_cast hp0_eq
      linear_combination hqr * θ - hpr
    nlinarith [abs_nonneg ((q1 : ℝ) * θ - (p1 : ℝ))]
  have hq1_lb : κ * (M : ℝ) ≤ (q1 : ℝ) := by
    have hb1 := hbad q1 p1 hq1_pos
    have h1 : κ ≤ (q1 : ℝ) * (1 / (M : ℝ)) :=
      le_trans hb1 (mul_le_mul_of_nonneg_left hq1_err (Nat.cast_nonneg q1))
    have h2 : κ * (M : ℝ) ≤ (q1 : ℝ) * (1 / (M : ℝ)) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hMpos)
    have h3 : (q1 : ℝ) * (1 / (M : ℝ)) * (M : ℝ) = (q1 : ℝ) := by field_simp
    linarith
  have hcop : Int.gcd (q1 : ℤ) p1 = 1 := by
    change Nat.gcd (q1 : ℤ).natAbs p1.natAbs = 1
    rw [Int.natAbs_natCast]
    set d := Nat.gcd q1 p1.natAbs
    have hd1 : d ∣ q1 := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ p1.natAbs := Nat.gcd_dvd_right _ _
    have hgd1 : g * d ∣ q0 := hq0_eq ▸ Nat.mul_dvd_mul_left g hd1
    have hgd2 : g * d ∣ p0.natAbs := by
      have hp0a : g * p1.natAbs = p0.natAbs := by
        have := congrArg Int.natAbs hp0_eq
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact hp0a ▸ Nat.mul_dvd_mul_left g hd2
    have hgd : g * d ∣ g := Nat.dvd_gcd hgd1 hgd2
    have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hq1_pos
    nlinarith
  have hbez := Int.gcd_eq_gcd_ab (q1 : ℤ) p1
  rw [hcop] at hbez
  let q2_raw : ℤ := Int.gcdB (q1 : ℤ) p1
  let p2_raw : ℤ := -Int.gcdA (q1 : ℤ) p1
  have hdet_raw : p1 * q2_raw - (q1 : ℤ) * p2_raw = 1 := by
    dsimp only [q2_raw, p2_raw]; push_cast at hbez; linarith
  let t : ℤ := q2_raw / (q1 : ℤ)
  let q2 : ℤ := q2_raw - t * (q1 : ℤ)
  let p2 : ℤ := p2_raw - t * p1
  have hq1_zpos : (0 : ℤ) < (q1 : ℤ) := Int.natCast_pos.mpr hq1_pos
  have hq2_eq_mod : q2 = q2_raw % (q1 : ℤ) := by
    dsimp only [q2, t]
    have hdiv := Int.mul_ediv_add_emod q2_raw (q1 : ℤ)
    linarith
  have hq2_nonneg : (0 : ℤ) ≤ q2 := by rw [hq2_eq_mod]; exact Int.emod_nonneg _ (ne_of_gt hq1_zpos)
  have hq2_lt : q2 < (q1 : ℤ) := by rw [hq2_eq_mod]; exact Int.emod_lt_of_pos _ hq1_zpos
  have hdet : p1 * q2 - (q1 : ℤ) * p2 = 1 := by dsimp only [q2, p2]; linear_combination hdet_raw
  have hdet_r : (p1 : ℝ) * (q2 : ℝ) - (q1 : ℝ) * (p2 : ℝ) = 1 := by exact_mod_cast hdet
  have hq2_r0 : (0 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hq2_nonneg
  have hq2_rM : (q2 : ℝ) ≤ (M : ℝ) := by
    have h1 : (q2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast le_of_lt hq2_lt
    have h2 : (q1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hq1_M
    linarith
  have hq2_err : |(q2 : ℝ) * θ - (p2 : ℝ)| ≤ 2 / (κ * (M : ℝ)) := by
    have hid2 : (q1 : ℝ) * ((q2 : ℝ) * θ - (p2 : ℝ)) = (q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ)) + 1 := by
      linear_combination hdet_r
    have hq1_rpos : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr hq1_pos
    have hbound : (q1 : ℝ) * |(q2 : ℝ) * θ - (p2 : ℝ)| ≤ 2 := by
      rw [← abs_of_pos hq1_rpos, ← abs_mul, hid2]
      have htri : |(q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ)) + 1| ≤
          |(q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ))| + |(1 : ℝ)| :=
        abs_add_le ((q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ))) 1
      have habs1 : |(q2 : ℝ) * ((q1 : ℝ) * θ - (p1 : ℝ))| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hq2_r0]
        calc (q2 : ℝ) * |(q1 : ℝ) * θ - (p1 : ℝ)|
            ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul hq2_rM hq1_err (abs_nonneg _) (le_of_lt hMpos)
          _ = 1 := by field_simp
      have h1abs : |(1 : ℝ)| = 1 := abs_one
      linarith
    have hkM_pos : (0 : ℝ) < κ * (M : ℝ) := mul_pos hκ hMpos
    have hbound2 : κ * (M : ℝ) * |(q2 : ℝ) * θ - (p2 : ℝ)| ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hq1_lb (abs_nonneg _)) hbound
    exact (le_div_iff₀ hkM_pos).mpr (by rw [mul_comm]; exact hbound2)
  -- Unimodular coordinates for (A, A * θ)
  let x1 : ℝ := (q2 : ℝ) * (A * θ) - (p2 : ℝ) * A
  let x2 : ℝ := (p1 : ℝ) * A - (q1 : ℝ) * (A * θ)
  let n1 : ℤ := round x1
  let n2 : ℤ := round x2
  have hn1 : |(n1 : ℝ) - x1| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x1
  have hn2 : |(n2 : ℝ) - x2| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x2
  let k : ℤ := n1 * (q1 : ℤ) + n2 * q2
  let z : ℤ := n1 * p1 + n2 * p2
  refine ⟨k, z, ?_, ?_⟩
  · have hk_sub : (k : ℝ) - A = ((n1 : ℝ) - x1) * (q1 : ℝ) + ((n2 : ℝ) - x2) * (q2 : ℝ) := by
      dsimp only [k, x1, x2]; push_cast; linear_combination A * hdet_r
    rw [hk_sub]
    have hq1_rM : (q1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hq1_M
    have hq1_abs : |(q1 : ℝ)| = (q1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg q1)
    have hq2_abs : |(q2 : ℝ)| = (q2 : ℝ) := abs_of_nonneg hq2_r0
    calc |((n1 : ℝ) - x1) * (q1 : ℝ) + ((n2 : ℝ) - x2) * (q2 : ℝ)|
        ≤ |((n1 : ℝ) - x1) * (q1 : ℝ)| + |((n2 : ℝ) - x2) * (q2 : ℝ)| := abs_add_le _ _
      _ = |(n1 : ℝ) - x1| * (q1 : ℝ) + |(n2 : ℝ) - x2| * (q2 : ℝ) := by
          rw [abs_mul, abs_mul, hq1_abs, hq2_abs]
      _ ≤ (1 / 2) * (M : ℝ) + (1 / 2) * (M : ℝ) := by
          gcongr
      _ = (M : ℝ) := by ring
  · have hphase : θ * (k : ℝ) - (z : ℝ) =
        ((n1 : ℝ) - x1) * ((q1 : ℝ) * θ - (p1 : ℝ)) + ((n2 : ℝ) - x2) * ((q2 : ℝ) * θ - (p2 : ℝ)) := by
      dsimp only [k, z, x1, x2]; push_cast; ring
    rw [hphase]
    calc |((n1 : ℝ) - x1) * ((q1 : ℝ) * θ - (p1 : ℝ)) + ((n2 : ℝ) - x2) * ((q2 : ℝ) * θ - (p2 : ℝ))|
        ≤ |((n1 : ℝ) - x1) * ((q1 : ℝ) * θ - (p1 : ℝ))| + |((n2 : ℝ) - x2) * ((q2 : ℝ) * θ - (p2 : ℝ))| :=
          abs_add_le _ _
      _ = |(n1 : ℝ) - x1| * |(q1 : ℝ) * θ - (p1 : ℝ)| + |(n2 : ℝ) - x2| * |(q2 : ℝ) * θ - (p2 : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1 / 2) * (1 / (M : ℝ)) + (1 / 2) * (2 / (κ * (M : ℝ))) := by
          gcongr
      _ = (1 / 2 + 1 / κ) / (M : ℝ) := by field_simp

-- =====================================================================
-- Section 2: Separated Integer Counting & Interval Counting
-- =====================================================================

private lemma card_separated_int (Δ : ℝ) (hΔ : 0 < Δ) :
    ∀ n (s : Finset ℤ) (a b : ℝ), s.card = n → a ≤ b →
      (∀ x ∈ s, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Δ ≤ |(x : ℝ) - (y : ℝ)|) →
      (s.card : ℝ) ≤ (b - a) / Δ + 1 := by
  intro n
  induction n with
  | zero =>
    intro s a b hcard hab _ _
    rw [hcard]; simp only [Nat.cast_zero]
    have hnn : 0 ≤ (b - a) / Δ := div_nonneg (by linarith) (le_of_lt hΔ)
    linarith
  | succ n ih =>
    intro s a b hcard hab hbd hsep
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' hne
    have hm_mem : m ∈ s := Finset.min'_mem s hne
    let s' := s.erase m
    have hs'_card : s'.card = n := by rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    by_cases hn0 : n = 0
    · rw [hcard, hn0]; simp only [Nat.reduceAdd, Nat.cast_one]
      have hnn : 0 ≤ (b - a) / Δ := div_nonneg (by linarith) (le_of_lt hΔ)
      linarith
    · have hne' : s'.Nonempty := Finset.card_pos.mp (by omega)
      let m' := s'.min' hne'
      have hm'_mem' : m' ∈ s' := Finset.min'_mem s' hne'
      have hm'_mem : m' ∈ s := (Finset.mem_erase.mp hm'_mem').2
      have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'_mem').1
      have hlt : m < m' := lt_of_le_of_ne (Finset.min'_le s m' hm'_mem) hm'_ne.symm
      have hgap : Δ ≤ (m' : ℝ) - (m : ℝ) := by
        have h1 := hsep m' hm'_mem m hm_mem hm'_ne
        have hpos : (0 : ℝ) < (m' : ℝ) - (m : ℝ) := by
          have : (m : ℝ) < (m' : ℝ) := by exact_mod_cast hlt
          linarith
        rwa [abs_of_pos hpos] at h1
      have hm'_le_b : (m' : ℝ) ≤ b := (hbd m' hm'_mem).2
      have ha_le_m : a ≤ (m : ℝ) := (hbd m hm_mem).1
      have hih := ih s' (m' : ℝ) b hs'_card hm'_le_b
        (fun x hx => ⟨by exact_mod_cast Finset.min'_le s' x hx, (hbd x (Finset.mem_erase.mp hx).2).2⟩)
        (fun x hx y hy hxy => hsep x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy)
      rw [hcard]; rw [hs'_card] at hih
      have hdiv : (b - (m' : ℝ)) / Δ + 1 ≤ (b - a) / Δ := by
        have h1 : (b - (m' : ℝ)) + Δ ≤ b - a := by linarith
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hΔ)
        rw [add_div, div_self (ne_of_gt hΔ)] at h2
        exact h2
      push_cast
      linarith

private lemma card_nat_interval_le (s : Finset Nat) (a b : ℝ) (hab : a ≤ b)
    (hbd : ∀ x ∈ s, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b - a + 1 := by
  let sZ : Finset ℤ := s.image (fun x : Nat => (x : ℤ))
  have hinj : Function.Injective (fun x : Nat => (x : ℤ)) := fun x y h => Int.ofNat.inj h
  have hcard : sZ.card = s.card := Finset.card_image_of_injective s hinj
  have h1 := card_separated_int 1 (by norm_num) sZ.card sZ a b rfl hab
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      simpa using hbd x hx)
    (fun z1 h1 z2 h2 hne => by
      have hne' : z1 - z2 ≠ 0 := sub_ne_zero.mpr hne
      have habs : (1 : ℤ) ≤ |z1 - z2| := Int.one_le_abs hne'
      exact_mod_cast habs)
  rw [hcard, div_one] at h1
  exact h1

private lemma card_nat_interval_ge (a b : ℝ) (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    ∃ s : Finset Nat, (∀ x ∈ s, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) ∧ b - a - 1 ≤ (s.card : ℝ) := by
  let lo : Nat := ⌈a⌉₊
  let hi : Nat := ⌊b⌋₊
  have hlo_ge : a ≤ (lo : ℝ) := Nat.le_ceil a
  have hlo_lt : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hhi_le : (hi : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hhi_gt : b < (hi : ℝ) + 1 := Nat.lt_floor_add_one b
  have hle : lo ≤ hi := by
    have : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
    have hnat : lo < hi + 1 := by exact_mod_cast this
    omega
  refine ⟨Finset.Icc lo hi, fun x hx => ?_, ?_⟩
  · have hx1 : lo ≤ x := (Finset.mem_Icc.mp hx).1
    have hx2 : x ≤ hi := (Finset.mem_Icc.mp hx).2
    have hxr1 : (lo : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    have hxr2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hx2
    exact ⟨by linarith, by linarith⟩
  · rw [Nat.card_Icc]
    have hcast : ((hi + 1 - lo : Nat) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith

-- =====================================================================
-- Section 3: Main Theorem L_lib_2547
-- =====================================================================

private noncomputable def goodSet (scale θ : ℝ) (N : Nat) (L : ℝ) : Finset Nat :=
  (Finset.Ico N (2 * N)).filter (fun S =>
    ∃ k z : ℤ, |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L ∧
      |θ * (k : ℝ) - (z : ℝ)| ≤ L / (N : ℝ))

private lemma mem_goodSet (scale θ : ℝ) (N : Nat) (L : ℝ) (a : Nat) :
    a ∈ goodSet scale θ N L ↔ a ∈ Finset.Ico N (2 * N) ∧
      ∃ k z : ℤ, |(k : ℝ) - scale * (a : ℝ)| ≤ Real.sqrt L ∧
        |θ * (k : ℝ) - (z : ℝ)| ≤ L / (N : ℝ) := by
  simp [goodSet]

private lemma goodSet_mono (scale θ : ℝ) (N : Nat) {L1 L2 : ℝ} (h12 : L1 ≤ L2) :
    goodSet scale θ N L1 ⊆ goodSet scale θ N L2 := by
  intro S hS
  have h1 := Finset.mem_filter.mp hS
  refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
  obtain ⟨k, z, hk, hz⟩ := h1.2
  refine ⟨k, z, le_trans hk (Real.sqrt_le_sqrt h12), le_trans hz ?_⟩
  exact div_le_div_of_nonneg_right h12 (Nat.cast_nonneg N)

private lemma k_separation (θ κ : ℝ) (hκ : 0 < κ)
    (hbad : ∀ (q : Nat) (p : ℤ), 0 < q → κ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|)
    (N : Nat) (hN : 0 < N) (L : ℝ) (hL : 0 < L)
    (k1 k2 z1 z2 : ℤ) (hne : k1 ≠ k2)
    (h1 : |θ * (k1 : ℝ) - (z1 : ℝ)| ≤ L / (N : ℝ))
    (h2 : |θ * (k2 : ℝ) - (z2 : ℝ)| ≤ L / (N : ℝ)) :
    κ * (N : ℝ) / (2 * L) ≤ |(k1 : ℝ) - (k2 : ℝ)| := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff_ne : k1 - k2 ≠ 0 := sub_ne_zero.mpr hne
  let q : Nat := (k1 - k2).natAbs
  have hq_pos : 0 < q := Int.natAbs_pos.mpr hdiff_ne
  let p : ℤ := if 0 ≤ k1 - k2 then z1 - z2 else z2 - z1
  have hq_eq : (q : ℝ) = |(k1 : ℝ) - (k2 : ℝ)| := by
    dsimp only [q]
    have : ((k1 - k2).natAbs : ℝ) = |((k1 - k2 : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simpa using this
  have hphase : |(q : ℝ) * θ - (p : ℝ)| ≤ 2 * L / (N : ℝ) := by
    have hdiff_phase : |θ * ((k1 : ℝ) - (k2 : ℝ)) - ((z1 : ℝ) - (z2 : ℝ))| ≤ 2 * L / (N : ℝ) := by
      have hid : θ * ((k1 : ℝ) - (k2 : ℝ)) - ((z1 : ℝ) - (z2 : ℝ)) =
          (θ * (k1 : ℝ) - (z1 : ℝ)) - (θ * (k2 : ℝ) - (z2 : ℝ)) := by ring
      rw [hid]
      have htri : |(θ * (k1 : ℝ) - (z1 : ℝ)) - (θ * (k2 : ℝ) - (z2 : ℝ))| ≤
          |θ * (k1 : ℝ) - (z1 : ℝ)| + |θ * (k2 : ℝ) - (z2 : ℝ)| := abs_sub _ _
      linarith [show 2 * L / (N : ℝ) = L / (N : ℝ) + L / (N : ℝ) by ring]
    by_cases hs : 0 ≤ k1 - k2
    · have hq_z : (q : ℝ) = (k1 : ℝ) - (k2 : ℝ) := by
        rw [hq_eq, abs_of_nonneg (by exact_mod_cast hs)]
      have hp_z : (p : ℝ) = (z1 : ℝ) - (z2 : ℝ) := by dsimp only [p]; rw [if_pos hs]; push_cast; rfl
      rw [hq_z, hp_z, mul_comm]; exact hdiff_phase
    · have hlt : k1 - k2 < 0 := by omega
      have hq_z : (q : ℝ) = -((k1 : ℝ) - (k2 : ℝ)) := by
        rw [hq_eq, abs_of_neg (by exact_mod_cast hlt)]
      have hp_z : (p : ℝ) = -((z1 : ℝ) - (z2 : ℝ)) := by dsimp only [p]; rw [if_neg hs]; push_cast; ring
      rw [hq_z, hp_z]
      have hid : -((k1 : ℝ) - (k2 : ℝ)) * θ - -((z1 : ℝ) - (z2 : ℝ)) =
          -(θ * ((k1 : ℝ) - (k2 : ℝ)) - ((z1 : ℝ) - (z2 : ℝ))) := by ring
      rw [hid, abs_neg]; exact hdiff_phase
  have hbd := hbad q p hq_pos
  have hmul : κ ≤ (q : ℝ) * (2 * L / (N : ℝ)) :=
    le_trans hbd (mul_le_mul_of_nonneg_left hphase (Nat.cast_nonneg q))
  rw [← hq_eq]
  have h2L : (0 : ℝ) < 2 * L := by linarith
  rw [div_le_iff₀ h2L]
  have hmulN := mul_le_mul_of_nonneg_right hmul (le_of_lt hNpos)
  have hsimp : (q : ℝ) * (2 * L / (N : ℝ)) * (N : ℝ) = (q : ℝ) * (2 * L) := by field_simp
  linarith

private lemma lower_small (scale θ κ : ℝ) (hscale : 0 < scale) (hκ : 0 < κ)
    (hbad : ∀ (q : Nat) (p : ℤ), 0 < q → κ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|)
    (N : Nat) (hN1 : 0 < N) (L : ℝ)
    (hL1 : 1 ≤ L) (hL_sc2 : scale ^ 2 ≤ L)
    (hL_blk : 4 * (2 * (1 / 2 + 1 / κ) + 4) / scale ≤ L)
    (hsmall : L * Real.sqrt L ≤ min (κ / 8) (min (scale / 16) 1) * (N : ℝ)) :
    L * Real.sqrt L ≤ (4 * (2 * (1 / 2 + 1 / κ) + 4)) * ((goodSet scale θ N L).card : ℝ) := by
  let c₀ : ℝ := min (κ / 8) (min (scale / 16) 1)
  have hc₀_pos : 0 < c₀ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hc₀_κ : c₀ ≤ κ / 8 := min_le_left _ _
  have hc₀_sc : c₀ ≤ scale / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₀_1 : c₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  let Agap : ℝ := 1 / 2 + 1 / κ
  have hAgap_pos : 0 < Agap := by positivity
  let Cblk : ℝ := 2 * Agap + 4
  have hCblk_pos : 0 < Cblk := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hLpos : 0 < L := by linarith
  have hsq1 : 1 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hL1; simpa using this
  have hsq_pos : 0 < Real.sqrt L := by linarith
  have hsq_sc : scale ≤ Real.sqrt L := by
    have h1 : Real.sqrt (scale ^ 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_sc2
    rwa [Real.sqrt_sq (le_of_lt hscale)] at h1
  have hL₀_blk : 4 * Cblk / scale ≤ L := hL_blk
  have hLN_ge1 : 1 ≤ (N : ℝ) / L := by
    rw [le_div_iff₀ hLpos]
    have h1 : L ≤ L * Real.sqrt L := by nlinarith
    have h2 : c₀ * (N : ℝ) ≤ (N : ℝ) := by nlinarith
    linarith
  -- Block half-width M
  let M : Nat := ⌈Agap * ((N : ℝ) / L)⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : Agap * ((N : ℝ) / L) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < Agap * ((N : ℝ) / L) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_err : Agap / (M : ℝ) ≤ L / (N : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_le_div_iff₀ hMpos hNpos]
    have hmul := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hLpos)
    have hsimp : Agap * ((N : ℝ) / L) * L = Agap * (N : ℝ) := by field_simp
    linarith
  have hblk_le : 2 * ((M : ℝ) + 1) ≤ Cblk * ((N : ℝ) / L) := by
    dsimp only [Cblk]
    nlinarith
  let J : Nat := ⌊(0.5 * scale * (N : ℝ)) / (2 * ((M : ℝ) + 1))⌋₊
  have hJ_ge : (0.25 * scale / Cblk) * L ≤ (J : ℝ) := by
    have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    have hq1 : (0.5 * scale / Cblk) * L ≤ (0.5 * scale * (N : ℝ)) / (2 * ((M : ℝ) + 1)) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : (0.5 * scale / Cblk) * L * (2 * ((M : ℝ) + 1)) ≤
          (0.5 * scale / Cblk) * L * (Cblk * ((N : ℝ) / L)) :=
        mul_le_mul_of_nonneg_left hblk_le (by positivity)
      have h2 : (0.5 * scale / Cblk) * L * (Cblk * ((N : ℝ) / L)) = 0.5 * scale * (N : ℝ) := by
        field_simp
      linarith
    have hq2 : 2 ≤ (0.5 * scale / Cblk) * L := by
      have h1 := mul_le_mul_of_nonneg_left hL₀_blk (show (0 : ℝ) ≤ 0.5 * scale / Cblk by positivity)
      have h2 : (0.5 * scale / Cblk) * (4 * Cblk / scale) = 2 := by field_simp; ring
      linarith
    have hfl := Nat.lt_floor_add_one ((0.5 * scale * (N : ℝ)) / (2 * ((M : ℝ) + 1)))
    have hhalf : (0.5 * scale / Cblk) * L = 2 * ((0.25 * scale / Cblk) * L) := by ring
    dsimp only [J]; linarith
  -- For each j : Fin J, pick (k j, z j) via inhom_hit in block j
  let center : Fin J → ℝ := fun j =>
    1.25 * scale * (N : ℝ) + (2 * (j.val : ℝ) + 1) * ((M : ℝ) + 1)
  have hhit : ∀ j : Fin J, ∃ k z : ℤ,
      |(k : ℝ) - center j| ≤ (M : ℝ) ∧ |θ * (k : ℝ) - (z : ℝ)| ≤ L / (N : ℝ) := by
    intro j
    obtain ⟨k, z, hk, hz⟩ := inhom_hit θ κ hκ hbad M hM_pos (center j)
    exact ⟨k, z, hk, le_trans hz hM_err⟩
  let kOf : Fin J → ℤ := fun j => Classical.choose (hhit j)
  let zOf : Fin J → ℤ := fun j => Classical.choose (Classical.choose_spec (hhit j))
  have hk_blk : ∀ j : Fin J, |(kOf j : ℝ) - center j| ≤ (M : ℝ) := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hhit j))).1
  have hz_err : ∀ j : Fin J, |θ * (kOf j : ℝ) - (zOf j : ℝ)| ≤ L / (N : ℝ) := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hhit j))).2
  have hk_inj : Function.Injective kOf := by
    intro j1 j2 heq
    by_contra hne
    have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
    have h1 := abs_le.mp (hk_blk j1)
    have h2 := abs_le.mp (hk_blk j2)
    have heq_r : (kOf j1 : ℝ) = (kOf j2 : ℝ) := congrArg Int.cast heq
    have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    by_cases hlt : j1.val < j2.val
    · have hle : (j1.val : ℝ) + 1 ≤ (j2.val : ℝ) := by exact_mod_cast hlt
      have hstep : (2 * (j1.val : ℝ) + 3) * ((M : ℝ) + 1) ≤ (2 * (j2.val : ℝ) + 1) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM1
      have hc : center j1 + 2 * ((M : ℝ) + 1) ≤ center j2 := by dsimp only [center]; linarith
      linarith
    · have hgt : j2.val < j1.val := by omega
      have hle : (j2.val : ℝ) + 1 ≤ (j1.val : ℝ) := by exact_mod_cast hgt
      have hstep : (2 * (j2.val : ℝ) + 3) * ((M : ℝ) + 1) ≤ (2 * (j1.val : ℝ) + 1) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM1
      have hc : center j2 + 2 * ((M : ℝ) + 1) ≤ center j1 := by dsimp only [center]; linarith
      linarith
  have hk_range : ∀ j : Fin J,
      1.25 * scale * (N : ℝ) ≤ (kOf j : ℝ) ∧ (kOf j : ℝ) ≤ 1.75 * scale * (N : ℝ) := by
    intro j
    have h1 := abs_le.mp (hk_blk j)
    have hj_lt : (j.val : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast j.isLt
    have hJ_le : (J : ℝ) ≤ (0.5 * scale * (N : ℝ)) / (2 * ((M : ℝ) + 1)) :=
      Nat.floor_le (by positivity)
    have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    have hmul : (J : ℝ) * (2 * ((M : ℝ) + 1)) ≤ 0.5 * scale * (N : ℝ) :=
      (le_div_iff₀ hden_pos).mp hJ_le
    have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    have hcen_lo : 1.25 * scale * (N : ℝ) + (M : ℝ) ≤ center j := by
      dsimp only [center]
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have : (1 : ℝ) * ((M : ℝ) + 1) ≤ (2 * (j.val : ℝ) + 1) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM1
      linarith
    have hcen_hi : center j + (M : ℝ) ≤ 1.75 * scale * (N : ℝ) := by
      dsimp only [center]
      have h2j : (2 * (j.val : ℝ) + 2) * ((M : ℝ) + 1) ≤ (2 * (J : ℝ)) * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hM1
      have h2J : (2 * (J : ℝ)) * ((M : ℝ) + 1) = (J : ℝ) * (2 * ((M : ℝ) + 1)) := by ring
      linarith
    exact ⟨by linarith, by linarith⟩
  -- For each j : Fin J, build a Finset of S in goodSet of size ≥ √L / scale
  have hbucket_ex : ∀ j : Fin J, ∃ s : Finset Nat,
      (∀ S ∈ s, S ∈ goodSet scale θ N L ∧ |(kOf j : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L) ∧
      Real.sqrt L / scale ≤ (s.card : ℝ) := by
    intro j
    let aI : ℝ := ((kOf j : ℝ) - Real.sqrt L) / scale
    let bI : ℝ := ((kOf j : ℝ) + Real.sqrt L) / scale
    have hsq_small : Real.sqrt L ≤ 0.1 * scale * (N : ℝ) := by
      have h1 : Real.sqrt L ≤ L * Real.sqrt L := by
        have := mul_le_mul_of_nonneg_right hL1 (le_of_lt hsq_pos); linarith
      have h2 : c₀ * (N : ℝ) ≤ (scale / 16) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hc₀_sc (le_of_lt hNpos)
      linarith
    have ha_geN : (N : ℝ) ≤ aI := by
      rw [le_div_iff₀ hscale]; linarith [(hk_range j).1]
    have hb_lt2N : bI < 2 * (N : ℝ) := by
      rw [div_lt_iff₀ hscale]; linarith [(hk_range j).2]
    have hgap_ge1 : aI + 1 ≤ bI := by
      have h1 : bI - aI = 2 * (Real.sqrt L / scale) := by dsimp only [aI, bI]; ring
      have h2 : 1 ≤ Real.sqrt L / scale := (one_le_div hscale).mpr hsq_sc
      linarith
    obtain ⟨s, hs_bd, hs_card⟩ := card_nat_interval_ge aI bI (by linarith) hgap_ge1
    refine ⟨s, fun S hS => ?_, ?_⟩
    · have hSbd := hs_bd S hS
      have hSN : N ≤ S := by exact_mod_cast le_trans ha_geN hSbd.1
      have hS2N : S < 2 * N := by
        have : (S : ℝ) < ((2 * N : Nat) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hkS : |(kOf j : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L := by
        rw [abs_le]
        have h1 : (kOf j : ℝ) - Real.sqrt L ≤ scale * (S : ℝ) := by
          have := (div_le_iff₀ hscale).mp hSbd.1; linarith
        have h2 : scale * (S : ℝ) ≤ (kOf j : ℝ) + Real.sqrt L := by
          have := (le_div_iff₀ hscale).mp hSbd.2; linarith
        exact ⟨by linarith, by linarith⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hSN, hS2N⟩, kOf j, zOf j, hkS, hz_err j⟩, hkS⟩
    · have h1 : bI - aI = 2 * (Real.sqrt L / scale) := by dsimp only [aI, bI]; ring
      have h2 : 1 ≤ Real.sqrt L / scale := (one_le_div hscale).mpr hsq_sc
      linarith
  let bucket : Fin J → Finset Nat := fun j => Classical.choose (hbucket_ex j)
  have hbucket_mem : ∀ j S, S ∈ bucket j →
      S ∈ goodSet scale θ N L ∧ |(kOf j : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L :=
    fun j => (Classical.choose_spec (hbucket_ex j)).1
  have hbucket_card : ∀ j, Real.sqrt L / scale ≤ ((bucket j).card : ℝ) :=
    fun j => (Classical.choose_spec (hbucket_ex j)).2
  -- Buckets are pairwise disjoint because distinct kOf are separated by ≥ κ N / (2 L) > 2 √L!
  have hbucket_disj : ∀ j1 j2 : Fin J, j1 ≠ j2 → Disjoint (bucket j1) (bucket j2) := by
    intro j1 j2 hne
    rw [Finset.disjoint_left]; intro S hS1 hS2
    have hk_ne : kOf j1 ≠ kOf j2 := fun h => hne (hk_inj h)
    have hsep := k_separation θ κ hκ hbad N hN1 L hLpos (kOf j1) (kOf j2) (zOf j1) (zOf j2) hk_ne
      (hz_err j1) (hz_err j2)
    have hb1 := (hbucket_mem j1 S hS1).2
    have hb2 := (hbucket_mem j2 S hS2).2
    have htri : |(kOf j1 : ℝ) - (kOf j2 : ℝ)| ≤ 2 * Real.sqrt L := by
      have hid : (kOf j1 : ℝ) - (kOf j2 : ℝ) =
          ((kOf j1 : ℝ) - scale * (S : ℝ)) - ((kOf j2 : ℝ) - scale * (S : ℝ)) := by ring
      rw [hid]; linarith [abs_sub ((kOf j1 : ℝ) - scale * (S : ℝ)) ((kOf j2 : ℝ) - scale * (S : ℝ))]
    have h2L_pos : (0 : ℝ) < 2 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_right (le_trans hsep htri) (le_of_lt h2L_pos)
    have hsimp : κ * (N : ℝ) / (2 * L) * (2 * L) = κ * (N : ℝ) := by field_simp
    have h4L : 4 * (L * Real.sqrt L) ≤ 4 * (c₀ * (N : ℝ)) := by linarith
    have h4c : 4 * (c₀ * (N : ℝ)) ≤ (κ / 2) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hc₀_κ (le_of_lt hNpos); linarith
    have h2Lsq : 2 * Real.sqrt L * (2 * L) = 4 * (L * Real.sqrt L) := by ring
    have hκN : (0 : ℝ) < κ * (N : ℝ) := mul_pos hκ hNpos
    linarith
  have hunion_sub : (Finset.univ : Finset (Fin J)).biUnion bucket ⊆ goodSet scale θ N L := by
    intro S hS
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hS
    exact (hbucket_mem j S hj).1
  have hcard_ge : (∑ j : Fin J, ((bucket j).card : ℝ)) ≤ ((goodSet scale θ N L).card : ℝ) := by
    have hnat : (∑ j : Fin J, (bucket j).card) ≤ (goodSet scale θ N L).card := by
      rw [← Finset.card_biUnion (fun j1 _ j2 _ hne => hbucket_disj j1 j2 hne)]
      exact Finset.card_le_card hunion_sub
    exact_mod_cast hnat
  have hsum_ge : (J : ℝ) * (Real.sqrt L / scale) ≤ ∑ j : Fin J, ((bucket j).card : ℝ) := by
    calc (J : ℝ) * (Real.sqrt L / scale)
        = ∑ _j : Fin J, (Real.sqrt L / scale) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin J, ((bucket j).card : ℝ) := Finset.sum_le_sum fun j _ => hbucket_card j
  have hprod_ge : (0.25 / Cblk) * (L * Real.sqrt L) ≤ ((goodSet scale θ N L).card : ℝ) := by
    calc (0.25 / Cblk) * (L * Real.sqrt L)
        = ((0.25 * scale / Cblk) * L) * (Real.sqrt L / scale) := by field_simp
      _ ≤ (J : ℝ) * (Real.sqrt L / scale) := mul_le_mul_of_nonneg_right hJ_ge (by positivity)
      _ ≤ ((goodSet scale θ N L).card : ℝ) := le_trans hsum_ge hcard_ge
  have hmul4 := mul_le_mul_of_nonneg_left hprod_ge (show (0 : ℝ) ≤ 4 * Cblk by positivity)
  have hsimp : 4 * Cblk * (0.25 / Cblk * (L * Real.sqrt L)) = L * Real.sqrt L := by field_simp; ring
  change L * Real.sqrt L ≤ (4 * Cblk) * ((goodSet scale θ N L).card : ℝ)
  linarith

private lemma main_2547 (scale θ : ℝ) (hscale : 0 < scale)
    (hbadEx : ∃ κ : ℝ, 0 < κ ∧ ∀ (q : Nat) (p : ℤ), 0 < q →
      κ ≤ (q : ℝ) * |(q : ℝ) * θ - (p : ℝ)|) :
    ∃ K L₀ : ℝ, 1 ≤ K ∧ 1 ≤ L₀ ∧ ∃ N₀ : Nat, 1 ≤ N₀ ∧
      ∀ N : Nat, N₀ ≤ N → ∀ L : ℝ, L₀ ≤ L →
        let good := goodSet scale θ N L
        let volume := min (N : ℝ) (L * Real.sqrt L)
        volume ≤ K * (good.card : ℝ) ∧ (good.card : ℝ) ≤ K * volume := by
  obtain ⟨κ, hκ, hbad⟩ := hbadEx
  let c₀ : ℝ := min (κ / 8) (min (scale / 16) 1)
  have hc₀_pos : 0 < c₀ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hc₀_1 : c₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  let Agap : ℝ := 1 / 2 + 1 / κ
  have hAgap_pos : 0 < Agap := by positivity
  let Cblk : ℝ := 2 * Agap + 4
  have hCblk_pos : 0 < Cblk := by linarith
  let L₀ : ℝ := max 1 (max (scale ^ 2) (4 * Cblk / scale))
  have hL₀_1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_sc2 : scale ^ 2 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_blk : 4 * Cblk / scale ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL₀_pos : 0 < L₀ := by linarith
  let N₀ : Nat := max 2 (⌈(L₀ * Real.sqrt L₀) / c₀⌉₊ + 1)
  have hN₀_1 : 1 ≤ N₀ := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hN₀_2 : 2 ≤ N₀ := le_max_left _ _
  let K_lo : ℝ := 4 * Cblk / c₀
  let K_hi : ℝ := (1 + 2 * (scale + 3) / κ) * (2 / scale + 1)
  let K : ℝ := max 1 (max K_lo K_hi)
  have hK_1 : 1 ≤ K := le_max_left _ _
  have hK_lo : K_lo ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_hi : K_hi ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlower_small : ∀ (N : Nat) (L : ℝ), N₀ ≤ N → L₀ ≤ L → L * Real.sqrt L ≤ c₀ * (N : ℝ) →
      L * Real.sqrt L ≤ (4 * Cblk) * ((goodSet scale θ N L).card : ℝ) := fun N L hN hL hsmall =>
    lower_small scale θ κ hscale hκ hbad N (by omega) L (le_trans hL₀_1 hL)
      (le_trans hL₀_sc2 hL) (le_trans hL₀_blk hL) hsmall
  -- Assemble K, L₀, N₀ and prove both bounds for all N ≥ N₀, L ≥ L₀
  refine ⟨K, L₀, hK_1, hL₀_1, N₀, hN₀_1, fun N hN L hL => ?_⟩
  have hN1 : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hL1 : 1 ≤ L := le_trans hL₀_1 hL
  have hLpos : 0 < L := by linarith
  have hsq1 : 1 ≤ Real.sqrt L := by have := Real.sqrt_le_sqrt hL1; simpa using this
  have hsq_pos : 0 < Real.sqrt L := by linarith
  constructor
  · -- Lower bound: min N (L * √L) ≤ K * good.card
    by_cases hsmall : L * Real.sqrt L ≤ c₀ * (N : ℝ)
    · have h1 := hlower_small N L hN hL hsmall
      have h4le : 4 * Cblk ≤ K := by
        have : 4 * Cblk ≤ K_lo := by
          dsimp only [K_lo]
          rw [le_div_iff₀ hc₀_pos]
          exact mul_le_of_le_one_right (by positivity) hc₀_1
        exact le_trans this hK_lo
      calc min (N : ℝ) (L * Real.sqrt L)
          ≤ L * Real.sqrt L := min_le_right _ _
        _ ≤ (4 * Cblk) * ((goodSet scale θ N L).card : ℝ) := h1
        _ ≤ K * ((goodSet scale θ N L).card : ℝ) := mul_le_mul_of_nonneg_right h4le (Nat.cast_nonneg _)
    · push_neg at hsmall
      -- Construct L' with L' * √L' = c₀ * N and L₀ ≤ L' ≤ L
      let u : ℝ := (c₀ * (N : ℝ)) ^ (1 / 3 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (mul_pos hc₀_pos hNpos) _
      let L' : ℝ := u ^ 2
      have hL'_pos : 0 < L' := sq_pos_of_pos hu_pos
      have hL'_vol : L' * Real.sqrt L' = c₀ * (N : ℝ) := by
        dsimp only [L']
        rw [Real.sqrt_sq (le_of_lt hu_pos)]
        have hpow : u ^ 2 * u = u ^ (3 : Nat) := by ring
        rw [hpow]
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (mul_pos hc₀_pos hNpos))]
        norm_num
      have hN₀_vol : L₀ * Real.sqrt L₀ ≤ c₀ * (N : ℝ) := by
        have h1 : (⌈(L₀ * Real.sqrt L₀) / c₀⌉₊ : ℝ) ≤ (N : ℝ) := by
          have : ⌈(L₀ * Real.sqrt L₀) / c₀⌉₊ ≤ N := by
            have : ⌈(L₀ * Real.sqrt L₀) / c₀⌉₊ + 1 ≤ N₀ := le_max_right _ _
            omega
          exact_mod_cast this
        have h2 : (L₀ * Real.sqrt L₀) / c₀ ≤ (N : ℝ) := le_trans (Nat.le_ceil _) h1
        have h3 := (div_le_iff₀ hc₀_pos).mp h2
        linarith
      have hvol_mono_inv : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x * Real.sqrt x ≤ y * Real.sqrt y → x ≤ y := by
        intro x y hx hy hxy
        by_contra hlt; push_neg at hlt
        have hsq : Real.sqrt y < Real.sqrt x := Real.sqrt_lt_sqrt hy hlt
        have h1 : y * Real.sqrt y ≤ y * Real.sqrt x := mul_le_mul_of_nonneg_left (le_of_lt hsq) hy
        have h2 : y * Real.sqrt x < x * Real.sqrt x := mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr (by linarith))
        linarith
      have hL₀_le_L' : L₀ ≤ L' := hvol_mono_inv L₀ L' (le_of_lt hL₀_pos) (le_of_lt hL'_pos) (by linarith)
      have hL'_le_L : L' ≤ L := hvol_mono_inv L' L (le_of_lt hL'_pos) (le_of_lt hLpos) (by linarith)
      have h1 := hlower_small N L' hN hL₀_le_L' (le_of_eq hL'_vol)
      rw [hL'_vol] at h1
      have hmono : ((goodSet scale θ N L').card : ℝ) ≤ ((goodSet scale θ N L).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (goodSet_mono scale θ N hL'_le_L)
      have h2 : (N : ℝ) ≤ K_lo * ((goodSet scale θ N L).card : ℝ) := by
        dsimp only [K_lo]
        have h4C : (0 : ℝ) ≤ 4 * Cblk := by linarith
        have h3 := le_trans h1 (mul_le_mul_of_nonneg_left hmono h4C)
        have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hc₀_pos)
        have h5 : c₀ * (N : ℝ) / c₀ = (N : ℝ) := mul_div_cancel_left₀ (N : ℝ) (ne_of_gt hc₀_pos)
        have h6 : 4 * Cblk * ((goodSet scale θ N L).card : ℝ) / c₀ =
            (4 * Cblk / c₀) * ((goodSet scale θ N L).card : ℝ) := by ring
        linarith
      calc min (N : ℝ) (L * Real.sqrt L)
          ≤ (N : ℝ) := min_le_left _ _
        _ ≤ K_lo * ((goodSet scale θ N L).card : ℝ) := h2
        _ ≤ K * ((goodSet scale θ N L).card : ℝ) := mul_le_mul_of_nonneg_right hK_lo (Nat.cast_nonneg _)
  · -- Upper bound: good.card ≤ K * min N (L * √L)
    have hle_N : ((goodSet scale θ N L).card : ℝ) ≤ (N : ℝ) := by
      have h1 : (goodSet scale θ N L).card ≤ N := by
        calc (goodSet scale θ N L).card
            ≤ (Finset.Ico N (2 * N)).card := Finset.card_filter_le _ _
          _ = N := by rw [Nat.card_Ico]; omega
      exact_mod_cast h1
    rw [mul_min_of_nonneg _ _ (by linarith)]
    refine le_min (le_trans hle_N (le_mul_of_one_le_left (le_of_lt hNpos) hK_1)) ?_
    by_cases hbig : (N : ℝ) ≤ L * Real.sqrt L
    · exact le_trans (le_trans hle_N hbig) (le_mul_of_one_le_left (by positivity) hK_1)
    · push_neg at hbig
      have hsq_lt_N : Real.sqrt L ≤ (N : ℝ) := by
        have h1 : Real.sqrt L ≤ L * Real.sqrt L := le_mul_of_one_le_left (le_of_lt hsq_pos) hL1
        linarith
      let kLo : ℤ := ⌊scale * (N : ℝ) - (N : ℝ)⌋
      let kHi : ℤ := ⌈2 * scale * (N : ℝ) + (N : ℝ)⌉
      let GoodK : Finset ℤ := (Finset.Icc kLo kHi).filter (fun k =>
        ∃ z : ℤ, |θ * (k : ℝ) - (z : ℝ)| ≤ L / (N : ℝ))
      have hGoodK_bd : ∀ k ∈ GoodK,
          scale * (N : ℝ) - (N : ℝ) - 1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * scale * (N : ℝ) + (N : ℝ) + 1 := by
        intro k hk
        have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have h1 : (kLo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hIcc.1
        have h2 : (k : ℝ) ≤ (kHi : ℝ) := by exact_mod_cast hIcc.2
        have h3 : scale * (N : ℝ) - (N : ℝ) - 1 < (kLo : ℝ) := by
          have := Int.sub_one_lt_floor (scale * (N : ℝ) - (N : ℝ)); linarith
        have h4 : (kHi : ℝ) < 2 * scale * (N : ℝ) + (N : ℝ) + 1 :=
          Int.ceil_lt_add_one (2 * scale * (N : ℝ) + (N : ℝ))
        exact ⟨by linarith, by linarith⟩
      have hGoodK_card : (GoodK.card : ℝ) ≤ (1 + 2 * (scale + 3) / κ) * L := by
        let Δ : ℝ := κ * (N : ℝ) / (2 * L)
        have hΔ_pos : 0 < Δ := by positivity
        have hscN : 0 ≤ scale * (N : ℝ) := by positivity
        have hsep := card_separated_int Δ hΔ_pos GoodK.card GoodK
          (scale * (N : ℝ) - (N : ℝ) - 1) (2 * scale * (N : ℝ) + (N : ℝ) + 1) rfl
          (by linarith) hGoodK_bd
          (fun k1 h1 k2 h2 hne => by
            obtain ⟨z1, hz1⟩ := (Finset.mem_filter.mp h1).2
            obtain ⟨z2, hz2⟩ := (Finset.mem_filter.mp h2).2
            exact k_separation θ κ hκ hbad N hN1 L hLpos k1 k2 z1 z2 hne hz1 hz2)
        have hwidth : (2 * scale * (N : ℝ) + (N : ℝ) + 1) - (scale * (N : ℝ) - (N : ℝ) - 1) ≤
            (scale + 3) * (N : ℝ) := by
          have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_2 hN
          linarith
        have hdiv : ((2 * scale * (N : ℝ) + (N : ℝ) + 1) - (scale * (N : ℝ) - (N : ℝ) - 1)) / Δ ≤
            (2 * (scale + 3) / κ) * L := by
          have h1 := div_le_div_of_nonneg_right hwidth (le_of_lt hΔ_pos)
          have h2 : (scale + 3) * (N : ℝ) / (κ * (N : ℝ) / (2 * L)) = (2 * (scale + 3) / κ) * L := by
            rw [div_div_eq_mul_div]
            have hneN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
            have : (scale + 3) * (N : ℝ) * (2 * L) / (κ * (N : ℝ)) =
                ((scale + 3) * (2 * L)) * (N : ℝ) / (κ * (N : ℝ)) := by ring
            rw [this, mul_div_mul_right _ _ hneN]
            ring
          dsimp only [Δ] at h1 ⊢
          linarith
        have hfac : (1 + 2 * (scale + 3) / κ) * L = L + (2 * (scale + 3) / κ) * L := by ring
        linarith
      have hcov : goodSet scale θ N L ⊆ GoodK.biUnion (fun k =>
          (Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L)) := by
        intro S hS
        have hSm := Finset.mem_filter.mp hS
        have hS1 : (N : ℝ) ≤ (S : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hSm.1).1
        have hS2 : (S : ℝ) ≤ 2 * (N : ℝ) := by
          have := le_of_lt (Finset.mem_Ico.mp hSm.1).2; exact_mod_cast this
        obtain ⟨k, z, hk, hz⟩ := hSm.2
        have hkab := abs_le.mp hk
        have hsc1 : scale * (N : ℝ) ≤ scale * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 (le_of_lt hscale)
        have hsc2 : scale * (S : ℝ) ≤ scale * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hS2 (le_of_lt hscale)
        have hk_lo : kLo ≤ k := by
          have h1 : (kLo : ℝ) ≤ (k : ℝ) := le_trans (Int.floor_le _) (by linarith)
          exact_mod_cast h1
        have hk_hi : k ≤ kHi := by
          have h1 : (k : ℝ) ≤ (kHi : ℝ) := le_trans (by linarith) (Int.le_ceil _)
          exact_mod_cast h1
        exact Finset.mem_biUnion.mpr ⟨k,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, z, hz⟩,
          Finset.mem_filter.mpr ⟨hSm.1, hk⟩⟩
      have hfib_card : ∀ k : ℤ,
          (((Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L)).card : ℝ) ≤
            (2 / scale + 1) * Real.sqrt L := by
        intro k
        have h1 := card_nat_interval_le
          ((Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L))
          (((k : ℝ) - Real.sqrt L) / scale) (((k : ℝ) + Real.sqrt L) / scale)
          (div_le_div_of_nonneg_right (by linarith) (le_of_lt hscale))
          (fun S hS => by
            have hkS := abs_le.mp (Finset.mem_filter.mp hS).2
            exact ⟨(div_le_iff₀ hscale).mpr (by linarith), (le_div_iff₀ hscale).mpr (by linarith)⟩)
        have h2 : ((k : ℝ) + Real.sqrt L) / scale - ((k : ℝ) - Real.sqrt L) / scale =
            (2 / scale) * Real.sqrt L := by ring
        have h3 : (2 / scale + 1) * Real.sqrt L = (2 / scale) * Real.sqrt L + Real.sqrt L := by ring
        linarith
      have hcard_le : ((goodSet scale θ N L).card : ℝ) ≤
          (GoodK.card : ℝ) * ((2 / scale + 1) * Real.sqrt L) := by
        have hnat : (goodSet scale θ N L).card ≤
            ∑ k ∈ GoodK, ((Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L)).card :=
          le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
        have hcast : ((goodSet scale θ N L).card : ℝ) ≤
            ∑ k ∈ GoodK, (((Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L)).card : ℝ) := by
          exact_mod_cast hnat
        calc ((goodSet scale θ N L).card : ℝ)
            ≤ ∑ k ∈ GoodK, (((Finset.Ico N (2 * N)).filter (fun S : Nat => |(k : ℝ) - scale * (S : ℝ)| ≤ Real.sqrt L)).card : ℝ) := hcast
          _ ≤ ∑ _k ∈ GoodK, ((2 / scale + 1) * Real.sqrt L) := Finset.sum_le_sum fun k _ => hfib_card k
          _ = (GoodK.card : ℝ) * ((2 / scale + 1) * Real.sqrt L) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc ((goodSet scale θ N L).card : ℝ)
          ≤ (GoodK.card : ℝ) * ((2 / scale + 1) * Real.sqrt L) := hcard_le
        _ ≤ ((1 + 2 * (scale + 3) / κ) * L) * ((2 / scale + 1) * Real.sqrt L) :=
            mul_le_mul_of_nonneg_right hGoodK_card (by positivity)
        _ = K_hi * (L * Real.sqrt L) := by dsimp only [K_hi]; ring
        _ ≤ K * (L * Real.sqrt L) := mul_le_mul_of_nonneg_right hK_hi (by positivity)

end PEqualNP.Outside.L_lib_2547_aux

theorem PEqualNP.Outside.L_lib_2547 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ scale θ : ℝ, 0 < scale →
  (∃ κ : ℝ, 0 < κ ∧ ∀ (q : Nat) (p : ℤ), 0 < q →
    κ ≤ (q : ℝ) * |(q : ℝ)*θ-(p : ℝ)|) →
  ∃ K L₀ : ℝ, 1 ≤ K ∧ 1 ≤ L₀ ∧ ∃ N₀ : Nat, 1 ≤ N₀ ∧
    ∀ N : Nat, N₀ ≤ N → ∀ L : ℝ, L₀ ≤ L →
      let good := (Finset.Ico N (2*N)).filter (fun S =>
        ∃ k z : ℤ, |(k : ℝ)-scale*(S : ℝ)| ≤ Real.sqrt L ∧
          |θ*(k : ℝ)-(z : ℝ)| ≤ L/(N : ℝ))
      let volume := min (N : ℝ) (L*Real.sqrt L)
      volume ≤ K*(good.card : ℝ) ∧ (good.card : ℝ) ≤ K*volume := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro scale θ hscale hbad
  obtain ⟨K, L₀, hK, hL₀, N₀, hN₀, hmain⟩ :=
    PEqualNP.Outside.L_lib_2547_aux.main_2547 scale θ hscale hbad
  refine ⟨K, L₀, hK, hL₀, N₀, hN₀, fun N hN L hL => ?_⟩
  intro good volume
  have hmem_do : ∀ S : ℝ,
      S ∈ (do let a ← Finset.Ico N (2 * N); pure (a : ℝ) : Finset ℝ) ↔
      ∃ a ∈ Finset.Ico N (2 * N), (a : ℝ) = S := by
    intro S; simp
  have hcard_eq : (PEqualNP.Outside.L_lib_2547_aux.goodSet scale θ N L).card = good.card := by
    refine Finset.card_bij (fun (a : Nat) _ => (a : ℝ)) ?_ ?_ ?_
    · intro a ha
      have ham := (PEqualNP.Outside.L_lib_2547_aux.mem_goodSet scale θ N L a).mp ha
      dsimp only [good]
      rw [Finset.mem_filter]
      exact ⟨(hmem_do (a : ℝ)).mpr ⟨a, ham.1, rfl⟩, ham.2⟩
    · intro a1 _ a2 _ h
      exact Nat.cast_injective h
    · intro S hS
      dsimp only [good] at hS
      rw [Finset.mem_filter] at hS
      obtain ⟨a, haIco, haS⟩ := (hmem_do S).mp hS.1
      subst haS
      exact ⟨a, (PEqualNP.Outside.L_lib_2547_aux.mem_goodSet scale θ N L a).mpr ⟨haIco, hS.2⟩, rfl⟩
  have hres := hmain N hN L hL
  dsimp only at hres
  dsimp only [volume]
  rwa [hcard_eq] at hres
