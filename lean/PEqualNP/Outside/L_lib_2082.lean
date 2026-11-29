import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2082_aux

private def goodF : Nat → Nat → Nat → Nat → Prop
  | 0, m, z, n => m * (z + 1) ≤ n
  | k + 1, m, z, n =>
    ∃ p ≤ n, ∀ h ≤ m,
      let spent := h * (p / m) + (h - (m - (p % m)))
      spent ≤ z → goodF k h (z - spent) (n - p)

private lemma goodF_eq_rec :
    goodF = Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
      (fun m z n => m * (z + 1) ≤ n)
      (fun _ prev m z n => ∃ p ≤ n, ∀ h ≤ m,
        let spent := h * (p / m) + (h - (m - (p % m)))
        spent ≤ z → prev h (z - spent) (n - p)) := by
  funext k m z n
  induction k generalizing m z n with
  | zero => rfl
  | succ k ih =>
    simp only [goodF]
    apply propext
    refine exists_congr fun p => and_congr_right fun _ =>
      forall_congr' fun h => forall_congr' fun _ => imp_congr_right fun _ => ?_
    rw [ih]

private lemma goodF_zero_m : ∀ k z n, goodF k 0 z n := by
  intro k
  induction k with
  | zero => intro z n; simp [goodF]
  | succ k ih =>
    intro z n
    refine ⟨0, Nat.zero_le n, fun h hh _ => ?_⟩
    have h0 : h = 0 := by omega
    subst h0
    exact ih _ _

private lemma goodF_mono_n : ∀ k m z n₁ n₂, n₁ ≤ n₂ → goodF k m z n₁ → goodF k m z n₂ := by
  intro k
  induction k with
  | zero => intro m z n₁ n₂ hle hg; simp only [goodF] at hg ⊢; omega
  | succ k ih =>
    intro m z n₁ n₂ hle ⟨p, hp, hstep⟩
    refine ⟨p, by omega, fun h hh hs => ?_⟩
    exact ih h (z - _) (n₁ - p) (n₂ - p) (by omega) (hstep h hh hs)

private lemma goodF_one_iff : ∀ k z n, goodF k 1 z n ↔ z + 1 ≤ n := by
  intro k
  induction k with
  | zero => intro z n; simp [goodF]
  | succ k ih =>
    intro z n
    constructor
    · rintro ⟨p, hp, hstep⟩
      by_cases hpz : p ≤ z
      · have hs : 1 * (p / 1) + (1 - (1 - (p % 1))) = p := by simp [Nat.mod_one]
        have h1 := hstep 1 (le_refl 1) (by omega)
        rw [hs, ih] at h1
        omega
      · omega
    · intro hle
      refine ⟨0, Nat.zero_le n, fun h hh _ => ?_⟩
      by_cases h0 : h = 0
      · subst h0; exact goodF_zero_m k _ _
      · have h1 : h = 1 := by omega
        subst h1
        simp only [Nat.zero_div, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.sub_self,
          Nat.add_zero, ih]
        omega

private lemma goodF_ge_m : ∀ k m z n, goodF k m z n → m ≤ n := by
  intro k
  induction k with
  | zero =>
    intro m z n hg
    simp only [goodF] at hg
    nlinarith
  | succ k ih =>
    intro m z n ⟨p, hp, hstep⟩
    by_cases hpm : m ≤ p
    · omega
    · have hq : p / m = 0 := Nat.div_eq_of_lt (by omega)
      have hr : p % m = p := Nat.mod_eq_of_lt (by omega)
      have h1 := hstep (m - p) (by omega) (by rw [hq, hr]; omega)
      have hs : (m - p) * (p / m) + ((m - p) - (m - (p % m))) = 0 := by rw [hq, hr]; omega
      have hle := ih (m - p) _ (n - p) h1
      omega

private lemma spent_eq_of_div {m p m' h : Nat} (hm' : 1 ≤ m') (hmm : m' ≤ m) (hh : h ≤ m') :
    let p' := m' * (p / m) + (m' - (m - (p % m)))
    h * (p' / m') + (h - (m' - (p' % m'))) = h * (p / m) + (h - (m - (p % m))) := by
  dsimp only
  have hm : 0 < m := by omega
  have hrm : p % m < m := Nat.mod_lt p hm
  by_cases hcase : m' ≤ m - p % m
  · have hsub0 : m' - (m - p % m) = 0 := by omega
    rw [hsub0, Nat.add_zero]
    have hdiv : (m' * (p / m)) / m' = p / m := Nat.mul_div_cancel_left (p / m) (by omega)
    have hmod : (m' * (p / m)) % m' = 0 := Nat.mul_mod_right m' (p / m)
    rw [hdiv, hmod]
    omega
  · have hlt : m' - (m - p % m) < m' := by omega
    have hdiv : (m' * (p / m) + (m' - (m - p % m))) / m' = p / m := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (m' * (p / m) + (m' - (m - p % m))) % m' = m' - (m - p % m) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, hmod]
    omega

private lemma goodF_reduce_m : ∀ k m m' z n,
    1 ≤ m' → m' ≤ m → goodF k m z (n + (m - m')) → goodF k m' z n := by
  intro k
  induction k with
  | zero =>
    intro m m' z n _ hmm hg
    simp only [goodF] at hg ⊢
    have hmul : m' * z ≤ m * z := Nat.mul_le_mul_right z hmm
    have h1 : m * (z + 1) = m * z + m := by ring
    have h2 : m' * (z + 1) = m' * z + m' := by ring
    omega
  | succ k ih =>
    intro m m' z n hm' hmm ⟨p, hp, hstep⟩
    have hm : 0 < m := by omega
    have hdivmod := Nat.div_add_mod p m
    have hrm : p % m < m := Nat.mod_lt p hm
    by_cases hpm : m ≤ p
    · have hqpos : 1 ≤ p / m := by
        have := Nat.div_le_div_right (c := m) hpm
        rw [Nat.div_self hm] at this
        exact this
      let p' := m' * (p / m) + (m' - (m - (p % m)))
      have hp_diff : p' + (m - m') ≤ p := by
        have h1 : m * (p / m) = m' * (p / m) + (m - m') * (p / m) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hmm]
        have h2 : m - m' ≤ (m - m') * (p / m) := Nat.le_mul_of_pos_right (m - m') hqpos
        have h3 : m' - (m - p % m) ≤ p % m := by omega
        omega
      refine ⟨p', by omega, fun h hh hs => ?_⟩
      have hseq : h * (p' / m') + (h - (m' - p' % m')) = h * (p / m) + (h - (m - p % m)) :=
        spent_eq_of_div hm' hmm hh
      rw [hseq] at hs ⊢
      have hsub := hstep h (by omega) hs
      exact goodF_mono_n k h _ _ _ (by omega) hsub
    · have hq : p / m = 0 := Nat.div_eq_of_lt (by omega)
      have hr : p % m = p := Nat.mod_eq_of_lt (by omega)
      let p' := m' - (m - p)
      have hp'_le : p' ≤ n := by omega
      have hpm'_lt : p' < m' := by omega
      refine ⟨p', hp'_le, fun h hh hs => ?_⟩
      have hq' : p' / m' = 0 := Nat.div_eq_of_lt hpm'_lt
      have hr' : p' % m' = p' := Nat.mod_eq_of_lt hpm'_lt
      have hs' : h * (p' / m') + (h - (m' - p' % m')) = h - (m' - p') := by rw [hq', hr']; omega
      by_cases h0 : h = 0
      · subst h0; exact goodF_zero_m k _ _
      · by_cases hcase : m' ≤ m - p
        · have hp'0 : p' = 0 := by omega
          have hs0 : h * (p' / m') + (h - (m' - p' % m')) = 0 := by rw [hs', hp'0]; omega
          rw [hs0, Nat.sub_zero]
          let f0 := (m - p) - m'
          let hb := h + f0
          have hble : hb ≤ m := by omega
          have hsb : hb * (p / m) + (hb - (m - p % m)) = 0 := by rw [hq, hr]; omega
          have hres := hstep hb hble (by omega)
          rw [hsb, Nat.sub_zero] at hres
          have hn_eq : n + (m - m') - p = (n - p') + (hb - h) := by omega
          rw [hn_eq] at hres
          exact ih hb h z (n - p') (by omega) (by omega) hres
        · have hs_eq : h * (p / m) + (h - (m - p % m)) = h * (p' / m') + (h - (m' - p' % m')) := by
            rw [hq, hr, hs']; omega
          have hres := hstep h (by omega) (by omega)
          rw [hs_eq] at hres
          have hn_eq : n + (m - m') - p = n - p' := by omega
          rw [hn_eq] at hres
          exact hres

private lemma div_le_iff_lt_mul_succ {a b d : Nat} (hb : 0 < b) :
    a / b ≤ d ↔ a < b * (d + 1) := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  constructor
  · intro hle
    have hmul : b * (a / b) ≤ b * d := Nat.mul_le_mul_left b hle
    have : b * (d + 1) = b * d + b := by ring
    omega
  · intro hlt
    by_contra hgt
    push Not at hgt
    have hmul : b * (d + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hgt
    omega

private lemma goodF_two_iff : ∀ k z n, goodF k 2 z n ↔ 2 + z + z / (2 * k + 1) ≤ n := by
  intro k
  induction k with
  | zero =>
    intro z n
    simp only [goodF, Nat.mul_zero, Nat.zero_add, Nat.div_one]
    omega
  | succ k ih =>
    intro z n
    constructor
    · rintro ⟨p, hp, hstep⟩
      let q := p / 2
      let r := p % 2
      have hpqr : 2 * q + r = p := Nat.div_add_mod p 2
      have hr2 : r < 2 := Nat.mod_lt p (by decide)
      have hs1 : 1 * (p / 2) + (1 - (2 - p % 2)) = q := by omega
      have hs2 : 2 * (p / 2) + (2 - (2 - p % 2)) = p := by omega
      have hbase : 2 + z ≤ n := by
        by_cases hpz : p ≤ z
        · have h2 := hstep 2 (le_refl 2) (by omega)
          rw [hs2, ih] at h2
          have _ := Nat.zero_le ((z - p) / (2 * k + 1))
          omega
        · by_cases hqz : q ≤ z
          · have h1 := hstep 1 (by decide) (by omega)
            rw [hs1, goodF_one_iff] at h1
            omega
          · omega
      let d := n - (2 + z)
      have hnd : n = 2 + z + d := by omega
      suffices hlt : z < (2 * (k + 1) + 1) * (d + 1) by
        have hdiv := (div_le_iff_lt_mul_succ (a := z) (b := 2 * (k + 1) + 1) (d := d) (by omega)).mpr hlt
        omega
      by_cases hzd : z ≤ d
      · have : 3 * (d + 1) ≤ (2 * (k + 1) + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega)
        omega
      · have hqz : q ≤ z := by omega
        have h1 := hstep 1 (by decide) (by omega)
        rw [hs1, goodF_one_iff] at h1
        have hqr : q + r ≤ d + 1 := by omega
        have hp_le : p ≤ 2 * (d + 1) := by omega
        by_cases hpz : p ≤ z
        · have h2 := hstep 2 (le_refl 2) (by omega)
          rw [hs2, ih] at h2
          have hdiv' : (z - p) / (2 * k + 1) ≤ d := by omega
          have hlt' := (div_le_iff_lt_mul_succ (a := z - p) (b := 2 * k + 1) (d := d) (by omega)).mp hdiv'
          have hmul_eq : (2 * (k + 1) + 1) * (d + 1) = (2 * k + 1) * (d + 1) + 2 * (d + 1) := by ring
          omega
        · have : 2 * (d + 1) ≤ (2 * (k + 1) + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) (by omega)
          omega
    · intro hle
      have _ := Nat.zero_le (z / (2 * (k + 1) + 1))
      let d := n - (2 + z)
      have hnd : n = 2 + z + d := by omega
      have hdiv : z / (2 * (k + 1) + 1) ≤ d := by omega
      have hlt := (div_le_iff_lt_mul_succ (a := z) (b := 2 * (k + 1) + 1) (d := d) (by omega)).mp hdiv
      by_cases hzd : z ≤ d
      · refine ⟨0, Nat.zero_le n, fun h hh _ => ?_⟩
        have h0 : h = 0 ∨ h = 1 ∨ h = 2 := by omega
        rcases h0 with rfl | rfl | rfl
        · exact goodF_zero_m k _ _
        · rw [goodF_one_iff]; omega
        · rw [ih]
          have hdz : z / (2 * k + 1) ≤ z := Nat.div_le_self z _
          simp only [Nat.zero_div, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.sub_self,
            Nat.add_zero]
          omega
      · let p := 2 * (d + 1)
        have hpn : p ≤ n := by omega
        refine ⟨p, hpn, fun h hh hs => ?_⟩
        have hq : p / 2 = d + 1 := by omega
        have hr : p % 2 = 0 := by omega
        have h0 : h = 0 ∨ h = 1 ∨ h = 2 := by omega
        rcases h0 with rfl | rfl | rfl
        · exact goodF_zero_m k _ _
        · have hs1 : 1 * (p / 2) + (1 - (2 - p % 2)) = d + 1 := by omega
          rw [hs1, goodF_one_iff]
          omega
        · have hs2 : 2 * (p / 2) + (2 - (2 - p % 2)) = 2 * (d + 1) := by omega
          rw [hs2] at hs ⊢
          rw [ih]
          have hmul_eq : (2 * (k + 1) + 1) * (d + 1) = (2 * k + 1) * (d + 1) + 2 * (d + 1) := by ring
          have hlt' : z - 2 * (d + 1) < (2 * k + 1) * (d + 1) := by omega
          have hdiv' := (div_le_iff_lt_mul_succ (a := z - 2 * (d + 1)) (b := 2 * k + 1) (d := d) (by omega)).mpr hlt'
          omega

private lemma goodF_tight : ∀ k m z, z ≤ 2 * k → goodF k m z (m + z) := by
  intro k
  induction k with
  | zero =>
    intro m z hz
    have hz0 : z = 0 := by omega
    subst hz0
    simp [goodF]
  | succ k ih =>
    intro m z hz
    by_cases hm0 : m = 0
    · subst hm0; exact goodF_zero_m (k + 1) z _
    · refine ⟨m, by omega, fun h hh hs => ?_⟩
      have hq : m / m = 1 := Nat.div_self (by omega)
      have hr : m % m = 0 := Nat.mod_self m
      have hsh : h * (m / m) + (h - (m - m % m)) = h := by rw [hq, hr]; omega
      rw [hsh] at hs ⊢
      have hrem : m + z - m = z := by omega
      rw [hrem]
      by_cases h0 : h = 0
      · subst h0; exact goodF_zero_m k _ _
      · by_cases h1 : h = 1
        · subst h1; rw [goodF_one_iff]; omega
        · have hge2 : 2 ≤ h := by omega
          have hz' : z - h ≤ 2 * k := by omega
          have hres := ih h (z - h) hz'
          have heq : h + (z - h) = z := by omega
          rw [heq] at hres
          exact hres

private lemma main_res (k z : Nat) :
    (∀ n : Nat, goodF k 2 z n ↔ 2 + z + z / (2 * k + 1) ≤ n) ∧
    ∀ m : Nat, 2 ≤ m →
      (∀ n : Nat, goodF k m z n → m + z + z / (2 * k + 1) ≤ n) ∧
      (goodF k m z (m + z) ↔ z ≤ 2 * k) := by
  refine ⟨fun n => goodF_two_iff k z n, fun m hm => ?_⟩
  have hlb : ∀ n : Nat, goodF k m z n → m + z + z / (2 * k + 1) ≤ n := by
    intro n hg
    have hmn : m ≤ n := goodF_ge_m k m z n hg
    have hn_eq : n = (n - (m - 2)) + (m - 2) := by omega
    have hg2 : goodF k 2 z (n - (m - 2)) :=
      goodF_reduce_m k m 2 z (n - (m - 2)) (by decide) hm (hn_eq ▸ hg)
    have h2 := (goodF_two_iff k z (n - (m - 2))).mp hg2
    omega
  refine ⟨hlb, ?_⟩
  constructor
  · intro hg
    have h1 := hlb (m + z) hg
    have _ := Nat.zero_le (z / (2 * k + 1))
    have hdiv0 : z / (2 * k + 1) = 0 := by omega
    have hlt := (div_le_iff_lt_mul_succ (a := z) (b := 2 * k + 1) (d := 0) (by omega)).mp (by omega)
    omega
  · exact goodF_tight k m z

end PEqualNP.Outside.L_lib_2082_aux

theorem PEqualNP.Outside.L_lib_2082 :
  let good : Nat → Nat → Nat → Nat → Prop :=
    Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
      (fun m z n => m*(z+1) ≤ n)
      (fun _ prev m z n => ∃ p ≤ n, ∀ h ≤ m,
        let spent := h*(p/m)+(h-(m-(p % m)))
        spent ≤ z → prev h (z-spent) (n-p))
  ∀ k z : Nat,
  (∀ n : Nat, good k 2 z n ↔ 2+z+z/(2*k+1) ≤ n) ∧
  ∀ m : Nat, 2 ≤ m →
    (∀ n : Nat, good k m z n → m+z+z/(2*k+1) ≤ n) ∧
    (good k m z (m+z) ↔ z ≤ 2*k) := by
  intro good k z
  have hgood : good = PEqualNP.Outside.L_lib_2082_aux.goodF :=
    PEqualNP.Outside.L_lib_2082_aux.goodF_eq_rec.symm
  rw [hgood]
  exact PEqualNP.Outside.L_lib_2082_aux.main_res k z
