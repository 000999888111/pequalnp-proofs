import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_492

private def third (a b : Fin 3) : Fin 3 :=
  ⟨(6 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩

private def nextColor (cur w : Fin 3) : Fin 3 :=
  if cur = w then ⟨(w.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ else third cur w

private lemma third_ne_left : ∀ a b : Fin 3, a ≠ b → third a b ≠ a := by decide
private lemma third_ne_right : ∀ a b : Fin 3, a ≠ b → third a b ≠ b := by decide
private lemma eq_third_of_ne : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → c = third a b := by decide
private lemma third_invol : ∀ a b : Fin 3, a ≠ b → third (third a b) b = a := by decide
private lemma nextColor_ne_cur : ∀ cur w : Fin 3, nextColor cur w ≠ cur := by decide
private lemma nextColor_ne_w : ∀ cur w : Fin 3, nextColor cur w ≠ w := by decide
private lemma fin3_ne_zero_third : ∀ b : Fin 3, b ≠ 0 → third 0 b ≠ 0 ∧ third 0 b ≠ b := by decide

private lemma third_left_invol : ∀ a b : Fin 3, a ≠ b → third a (third a b) = b := by decide

private lemma fin3_ne_pair : ∀ (x c1 c2 : Fin 3), c1 ≠ c2 → c1 ≠ x ∨ c2 ≠ x := by decide

private lemma fin3_two_other : ∀ c : Fin 3, ∃ e1 e2 : Fin 3, e1 ≠ e2 ∧ e1 ≠ c ∧ e2 ≠ c := by decide

private lemma fin3_lift_trans :
    ∀ (t c1 c2 : Fin 3), c1 ≠ c2 →
      ∃ e1 e2 : Fin 3, e1 ≠ e2 ∧
        ((e1 ≠ c1 ∧ e1 ≠ t) ∨ (e1 ≠ c2 ∧ e1 ≠ t)) ∧
        ((e2 ≠ c1 ∧ e2 ≠ t) ∨ (e2 ≠ c2 ∧ e2 ≠ t)) := by
  intro t c1 c2 hne
  by_cases h1 : c1 = t
  · subst h1
    rcases fin3_two_other c1 with ⟨e1, e2, h12, he1, he2⟩
    exact ⟨e1, e2, h12, Or.inl ⟨he1, he1⟩, Or.inl ⟨he2, he2⟩⟩
  · by_cases h2 : c2 = t
    · subst h2
      rcases fin3_two_other c2 with ⟨e1, e2, h12, he1, he2⟩
      exact ⟨e1, e2, h12, Or.inr ⟨he1, he1⟩, Or.inr ⟨he2, he2⟩⟩
    · exact ⟨c2, c1, hne.symm, Or.inl ⟨hne.symm, h2⟩, Or.inr ⟨hne, h1⟩⟩

private lemma fin3_step_two :
    ∀ cur w wx c1 c2 : Fin 3, c1 ≠ c2 →
      ((∃ e p : Fin 3,
        e ≠ c1 ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ nextColor cur w ≠ p ∧ nextColor cur w ≠ w) ∨
       (∃ e p : Fin 3,
        e ≠ c2 ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ nextColor cur w ≠ p ∧ nextColor cur w ≠ w)) ∧
      ((∃ e p : Fin 3,
        e ≠ c1 ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ third (nextColor cur w) w ≠ p ∧ third (nextColor cur w) w ≠ w) ∨
       (∃ e p : Fin 3,
        e ≠ c2 ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ third (nextColor cur w) w ≠ p ∧ third (nextColor cur w) w ≠ w)) := by
  intro cur w wx c1 c2 hne
  set a := nextColor cur w
  set t := third cur a
  have haw : a ≠ w := nextColor_ne_w cur w
  have hbw : third a w ≠ w := third_ne_right a w haw
  rcases fin3_lift_trans t c1 c2 hne with ⟨e1, e2, he12, hE1, hE2⟩
  have hq_ok : ∀ q : Fin 3, q ≠ w →
      (∃ e p : Fin 3, e ≠ c1 ∧ e ≠ t ∧ p ≠ e ∧ p ≠ wx ∧ q ≠ p ∧ q ≠ w) ∨
      (∃ e p : Fin 3, e ≠ c2 ∧ e ≠ t ∧ p ≠ e ∧ p ≠ wx ∧ q ≠ p ∧ q ≠ w) := by
    intro q hqw
    by_cases hwx : wx = w
    · subst hwx
      set p0 := third wx q
      have hp0_w : p0 ≠ wx := third_ne_left wx q hqw.symm
      have hp0_q : q ≠ p0 := (third_ne_right wx q hqw.symm).symm
      rcases fin3_ne_pair p0 e1 e2 he12 with he | he
      · rcases hE1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e1, p0, h1, h2, he.symm, hp0_w, hp0_q, hqw⟩
        · exact Or.inr ⟨e1, p0, h1, h2, he.symm, hp0_w, hp0_q, hqw⟩
      · rcases hE2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e2, p0, h1, h2, he.symm, hp0_w, hp0_q, hqw⟩
        · exact Or.inr ⟨e2, p0, h1, h2, he.symm, hp0_w, hp0_q, hqw⟩
    · rcases fin3_ne_pair w e1 e2 he12 with he | he
      · rcases hE1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e1, w, h1, h2, he.symm, Ne.symm hwx, hqw, hqw⟩
        · exact Or.inr ⟨e1, w, h1, h2, he.symm, Ne.symm hwx, hqw, hqw⟩
      · rcases hE2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e2, w, h1, h2, he.symm, Ne.symm hwx, hqw, hqw⟩
        · exact Or.inr ⟨e2, w, h1, h2, he.symm, Ne.symm hwx, hqw, hqw⟩
  exact ⟨hq_ok a haw, hq_ok (third a w) hbw⟩

private lemma fin3_step_mismatch :
    ∀ cur w wx : Fin 3, wx ≠ w →
      (∃ e p : Fin 3,
        e ≠ cur ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ nextColor cur w ≠ p ∧ nextColor cur w ≠ w) ∧
      (∃ e p : Fin 3,
        e ≠ cur ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ wx ∧ third (nextColor cur w) w ≠ p ∧ third (nextColor cur w) w ≠ w) := by
  decide

private lemma fin3_step_match :
    ∀ cur w : Fin 3,
      ∃ e p : Fin 3,
        e ≠ cur ∧ e ≠ third cur (nextColor cur w) ∧
        p ≠ e ∧ p ≠ w ∧ nextColor cur w ≠ p ∧ nextColor cur w ≠ w := by
  decide

private lemma fin3_base_diff :
    ∀ b f : Fin 3, b ≠ 0 → f ≠ 0 → f ≠ b →
      ∃ p q1 q2 : Fin 3, q1 ≠ q2 ∧
        p ≠ 0 ∧ p ≠ f ∧ q1 ≠ p ∧ q1 ≠ b ∧ q2 ≠ p ∧ q2 ≠ b := by
  decide

private lemma fin3_base_same :
    ∀ b : Fin 3, b ≠ 0 →
      ∃ p : Fin 3, p ≠ 0 ∧ p ≠ b ∧ (0 : Fin 3) ≠ p ∧ (0 : Fin 3) ≠ b := by
  decide

private lemma fin3_bij_of_inj (π : Fin 3 → Fin 3) (hinj : Function.Injective π) :
    Function.Surjective π :=
  Finite.surjective_of_injective hinj

private lemma fin3_eq_zero_of_ne (π : Fin 3 → Fin 3) (hinj : Function.Injective π) (y : Fin 3)
    (h1 : y ≠ π 1) (h2 : y ≠ π 2) : y = π 0 := by
  rcases fin3_bij_of_inj π hinj y with ⟨c, rfl⟩
  fin_cases c
  · rfl
  · exact absurd rfl h1
  · exact absurd rfl h2

private lemma fin3_eq_third_of_ne_π (π : Fin 3 → Fin 3) (hinj : Function.Injective π)
    (a b y : Fin 3) (hab : a ≠ b) (ha : y ≠ π a) (hb : y ≠ π b) :
    y = π (third a b) := by
  rcases fin3_bij_of_inj π hinj y with ⟨c, rfl⟩
  have hca : c ≠ a := fun h => ha (by rw [h])
  have hcb : c ≠ b := fun h => hb (by rw [h])
  rw [eq_third_of_ne a b c hab hca hcb]

private def digit (r t : Nat) : Fin 3 :=
  ⟨(r / 3 ^ t) % 3, Nat.mod_lt _ (by decide)⟩

private lemma digits_inj : ∀ (d r1 r2 : Nat), r1 < 3 ^ d → r2 < 3 ^ d →
    (∀ t < d, digit r1 t = digit r2 t) → r1 = r2 := by
  intro d
  induction d with
  | zero =>
    intro r1 r2 h1 h2 _
    simp at h1 h2
    omega
  | succ d ih =>
    intro r1 r2 h1 h2 hdig
    have h0 : r1 % 3 = r2 % 3 := by
      have := congrArg Fin.val (hdig 0 (Nat.zero_lt_succ d))
      simpa [digit] using this
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hq1 : r1 / 3 < 3 ^ d := by omega
    have hq2 : r2 / 3 < 3 ^ d := by omega
    have hq : r1 / 3 = r2 / 3 := by
      apply ih _ _ hq1 hq2
      intro t ht
      have := hdig (t + 1) (Nat.succ_lt_succ ht)
      apply Fin.ext
      have hv := congrArg Fin.val this
      simp only [digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hv ⊢
      exact hv
    omega

private def encodeDigits : (d : Nat) → (Fin d → Fin 3) → Fin (3 ^ d)
  | 0, _ => ⟨0, by simp⟩
  | d + 1, w =>
    let r' := encodeDigits d (fun t => w t.succ)
    ⟨(w 0).val + 3 * r'.val, by
      have h1 : (w 0).val < 3 := (w 0).isLt
      have h2 : r'.val < 3 ^ d := r'.isLt
      have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega⟩

private lemma digit_encodeDigits : ∀ (d : Nat) (w : Fin d → Fin 3) (t : Fin d),
    digit (encodeDigits d w).val t.val = w t := by
  intro d
  induction d with
  | zero => intro w t; exact Fin.elim0 t
  | succ d ih =>
    intro w t
    refine Fin.cases ?_ ?_ t
    · apply Fin.ext
      simp only [encodeDigits, digit, Fin.val_zero, Nat.pow_zero, Nat.div_one]
      have h1 : (w 0).val < 3 := (w 0).isLt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · intro t'
      have hrec := ih (fun s => w s.succ) t'
      apply Fin.ext
      have hv := congrArg Fin.val hrec
      simp only [encodeDigits, digit, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hv ⊢
      have h1 : (w 0).val < 3 := (w 0).isLt
      have hdiv : ((w 0).val + 3 * (encodeDigits d (fun s => w s.succ)).val) / 3 =
          (encodeDigits d (fun s => w s.succ)).val := by
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, Nat.zero_add]
      rw [hdiv]
      exact hv

private def stageColor (r : Nat) : Nat → Fin 3
  | 0 => 0
  | t + 1 => nextColor (stageColor r t) (digit r t)

private inductive Term (m d : Nat) where
  | pal : Fin 3 → Term m d
  | sel : Fin d → Term m d
  | flag : Fin m → Term m d
  | path : Fin m → Fin (3 ^ d) → Fin (3 * d + 3) → Term m d
  deriving DecidableEq

private def pathLen (d : Nat) : Nat := 3 * d + 3
private def blockSize (d : Nat) : Nat := 1 + 3 ^ d * pathLen d
private def totalK (m d : Nat) : Nat := d + 3 + m * blockSize d

private lemma totalK_le (m d : Nat) :
    totalK m d ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) := by
  unfold totalK blockSize pathLen
  have h1 : 3 * d + 3 ≤ 3 * d + 4 := by omega
  have h2 : 3 ^ d * (3 * d + 3) ≤ 3 ^ d * (3 * d + 4) := Nat.mul_le_mul_left _ h1
  have h3 : 1 + 3 ^ d * (3 * d + 3) ≤ 1 + 3 ^ d * (3 * d + 4) := Nat.add_le_add_left h2 1
  have h4 : m * (1 + 3 ^ d * (3 * d + 3)) ≤ m * (1 + 3 ^ d * (3 * d + 4)) := Nat.mul_le_mul_left _ h3
  omega

private def toIdx {m d : Nat} : Term m d → Fin (totalK m d)
  | .pal c => ⟨c.val, by unfold totalK; omega⟩
  | .sel t => ⟨3 + t.val, by unfold totalK; omega⟩
  | .flag j => ⟨d + 3 + j.val * blockSize d, by
      unfold totalK
      have hpos : 0 < blockSize d := by unfold blockSize; omega
      have hmul : (j.val + 1) * blockSize d ≤ m * blockSize d := Nat.mul_le_mul_right _ j.isLt
      have hmul2 : j.val * blockSize d + blockSize d ≤ m * blockSize d := by
        simpa [Nat.add_mul, Nat.one_mul] using hmul
      omega⟩
  | .path j r s => ⟨d + 3 + j.val * blockSize d + 1 + r.val * pathLen d + s.val, by
      unfold totalK
      have hp : pathLen d = 3 * d + 3 := rfl
      have h1 : (r.val + 1) * pathLen d ≤ 3 ^ d * pathLen d := Nat.mul_le_mul_right _ r.isLt
      have h2 : r.val * pathLen d + pathLen d ≤ 3 ^ d * pathLen d := by
        simpa [Nat.add_mul, Nat.one_mul] using h1
      have h3 : 1 + r.val * pathLen d + s.val < blockSize d := by
        unfold blockSize; omega
      have h4 : (j.val + 1) * blockSize d ≤ m * blockSize d := Nat.mul_le_mul_right _ j.isLt
      have h5 : j.val * blockSize d + blockSize d ≤ m * blockSize d := by
        simpa [Nat.add_mul, Nat.one_mul] using h4
      omega⟩

private def fromIdx {m d : Nat} (x : Fin (totalK m d)) : Term m d :=
  if h1 : x.val < 3 then
    .pal ⟨x.val, h1⟩
  else if h2 : x.val < d + 3 then
    .sel ⟨x.val - 3, by omega⟩
  else
    let q := x.val - (d + 3)
    let j := q / blockSize d
    let rem := q % blockSize d
    have hbs : 0 < blockSize d := by unfold blockSize; omega
    have hq_lt : q < m * blockSize d := by
      have := x.isLt; unfold totalK at this; omega
    have hj_lt : j < m := (Nat.div_lt_iff_lt_mul hbs).mpr hq_lt
    if hrem : rem = 0 then
      .flag ⟨j, hj_lt⟩
    else
      let rem1 := rem - 1
      let r := rem1 / pathLen d
      let s := rem1 % pathLen d
      have hpl : 0 < pathLen d := by unfold pathLen; omega
      have hrem_lt : rem < blockSize d := Nat.mod_lt q hbs
      have hrem1_lt : rem1 < 3 ^ d * pathLen d := by
        unfold blockSize at hrem_lt; omega
      have hr_lt : r < 3 ^ d := (Nat.div_lt_iff_lt_mul hpl).mpr hrem1_lt
      have hs_lt : s < 3 * d + 3 := Nat.mod_lt rem1 hpl
      .path ⟨j, hj_lt⟩ ⟨r, hr_lt⟩ ⟨s, hs_lt⟩

private lemma fromIdx_toIdx {m d : Nat} (v : Term m d) : fromIdx (toIdx v) = v := by
  have hbs : 0 < blockSize d := by unfold blockSize; omega
  have hpl : 0 < pathLen d := by unfold pathLen; omega
  cases v with
  | pal c =>
    have hc : c.val < 3 := c.isLt
    simp [fromIdx, toIdx, hc]
  | sel t =>
    have ht1 : ¬ (3 + t.val < 3) := by omega
    have ht2 : 3 + t.val < d + 3 := by omega
    simp [fromIdx, toIdx, ht1, ht2]
  | flag j =>
    have h1 : ¬ (d + 3 + j.val * blockSize d < 3) := by omega
    have h2 : ¬ (d + 3 + j.val * blockSize d < d + 3) := by omega
    simp only [fromIdx, toIdx, h1, h2, ↓reduceDIte]
    have hq : d + 3 + j.val * blockSize d - (d + 3) = j.val * blockSize d := by omega
    simp only [hq, Nat.mul_mod_left, ↓reduceDIte, Nat.mul_div_cancel _ hbs]
  | path j r s =>
    have h1 : ¬ (d + 3 + j.val * blockSize d + 1 + r.val * pathLen d + s.val < 3) := by omega
    have h2 : ¬ (d + 3 + j.val * blockSize d + 1 + r.val * pathLen d + s.val < d + 3) := by omega
    simp only [fromIdx, toIdx, h1, h2, ↓reduceDIte]
    have hrem_lt : 1 + r.val * pathLen d + s.val < blockSize d := by
      have hm : (r.val + 1) * pathLen d ≤ 3 ^ d * pathLen d := Nat.mul_le_mul_right _ r.isLt
      have hm2 : r.val * pathLen d + pathLen d ≤ 3 ^ d * pathLen d := by
        simpa [Nat.add_mul, Nat.one_mul] using hm
      unfold blockSize pathLen at *; omega
    have hq : d + 3 + j.val * blockSize d + 1 + r.val * pathLen d + s.val - (d + 3) =
        (1 + r.val * pathLen d + s.val) + j.val * blockSize d := by omega
    have hdiv_j : ((1 + r.val * pathLen d + s.val) + j.val * blockSize d) / blockSize d = j.val := by
      rw [Nat.add_mul_div_right _ _ hbs, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hmod_j : ((1 + r.val * pathLen d + s.val) + j.val * blockSize d) % blockSize d =
        1 + r.val * pathLen d + s.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hne0 : 1 + r.val * pathLen d + s.val ≠ 0 := by omega
    simp only [hq, hmod_j, hdiv_j, hne0, ↓reduceDIte]
    have hrem1 : 1 + r.val * pathLen d + s.val - 1 = s.val + r.val * pathLen d := by omega
    have hs_lt : s.val < pathLen d := s.isLt
    have hdiv_r : (s.val + r.val * pathLen d) / pathLen d = r.val := by
      rw [Nat.add_mul_div_right _ _ hpl, Nat.div_eq_of_lt hs_lt, Nat.zero_add]
    have hmod_r : (s.val + r.val * pathLen d) % pathLen d = s.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs_lt]
    simp [hrem1, hdiv_r, hmod_r]

private lemma toIdx_fromIdx {m d : Nat} (x : Fin (totalK m d)) : toIdx (fromIdx x) = x := by
  have hbs : 0 < blockSize d := by unfold blockSize; omega
  have hpl : 0 < pathLen d := by unfold pathLen; omega
  apply Fin.ext
  by_cases h1 : x.val < 3
  · simp only [fromIdx, h1, ↓reduceDIte, toIdx]
  · by_cases h2 : x.val < d + 3
    · simp only [fromIdx, h1, h2, ↓reduceDIte, toIdx]
      omega
    · simp only [fromIdx, h1, h2, ↓reduceDIte]
      by_cases hrem : (x.val - (d + 3)) % blockSize d = 0
      · simp only [hrem, ↓reduceDIte, toIdx]
        have hdm := Nat.div_add_mod (x.val - (d + 3)) (blockSize d)
        rw [Nat.mul_comm] at hdm
        omega
      · simp only [hrem, ↓reduceDIte, toIdx]
        have hdm1 := Nat.div_add_mod (x.val - (d + 3)) (blockSize d)
        have hdm2 := Nat.div_add_mod ((x.val - (d + 3)) % blockSize d - 1) (pathLen d)
        rw [Nat.mul_comm] at hdm1 hdm2
        omega

private def eTerm (m d : Nat) : Term m d ≃ Fin (totalK m d) where
  toFun := toIdx
  invFun := fromIdx
  left_inv := fromIdx_toIdx
  right_inv := toIdx_fromIdx

private def targetFlag {u m d : Nat} (A : Fin u → Fin m → Bool) (r : Fin (3 ^ d)) (j : Fin m) : Bool :=
  if hr : r.val < u then A ⟨r.val, hr⟩ j else false

private def badFlagOf {u m d : Nat} (A : Fin u → Fin m → Bool) (r : Fin (3 ^ d)) (j : Fin m) : Fin 3 :=
  if targetFlag A r j then 1 else 2

private lemma badFlagOf_ne_zero {u m d : Nat} (A : Fin u → Fin m → Bool) (r : Fin (3 ^ d)) (j : Fin m) :
    badFlagOf A r j ≠ 0 := by
  unfold badFlagOf
  cases targetFlag A r j <;> decide

private def AdjDir {u m d : Nat} (A : Fin u → Fin m → Bool) :
    (Term m d ⊕ Fin m) → (Term m d ⊕ Fin m) → Prop
  | .inl (.pal c1), .inl (.pal c2) => c1 < c2
  | .inl (.flag _), .inl (.pal c) => c = 0
  | .inr j, .inl (.pal c) => c = 0 ∨ c = 1
  | .inr j, .inl (.flag j') => j = j'
  | .inl (.path j r s), .inl (.path j' r' s') => j = j' ∧ r = r' ∧ s.val + 1 = s'.val
  | .inl (.path j r s), .inl (.pal c) =>
      (s.val = 0 ∧ (c = 1 ∨ c = 2)) ∨
      (s.val = 2 ∧ c = badFlagOf A r j) ∨
      (∃ t : Fin d, s.val = 3 * t.val + 3 ∧
        c = third (stageColor r.val t.val) (nextColor (stageColor r.val t.val) (digit r.val t.val))) ∨
      (∃ t : Fin d, s.val = 3 * t.val + 5 ∧ c = digit r.val t.val) ∨
      (s.val = 3 * d + 2 ∧ c = stageColor r.val d)
  | .inl (.path j _ s), .inl (.flag j') => s.val = 1 ∧ j = j'
  | .inl (.path _ r s), .inl (.sel t) => s.val = 3 * t.val + 4
  | _, _ => False

private def G0 {u m : Nat} (d : Nat) (A : Fin u → Fin m → Bool) : SimpleGraph (Term m d ⊕ Fin m) where
  Adj v w := AdjDir (d := d) A v w ∨ AdjDir (d := d) A w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    have hdir : AdjDir (d := d) A v v := h.elim id id
    cases v with
    | inr j => simp [AdjDir] at hdir
    | inl v =>
      cases v with
      | pal c => exact lt_irrefl c hdir
      | sel t => simp [AdjDir] at hdir
      | flag j => simp [AdjDir] at hdir
      | path j r s =>
        simp only [AdjDir] at hdir
        omega⟩

private def inD {m d : Nat} : Term m d → Prop
  | .pal _ => True
  | .sel _ => True
  | .flag _ => False
  | .path _ _ _ => False

private def keepV {m d : Nat} : (Term m d ⊕ Fin m) → Prop
  | .inl v => ¬ inD v
  | .inr _ => True

private def parent0 {m d : Nat} : (Term m d ⊕ Fin m) → Option (Term m d ⊕ Fin m)
  | .inr j => some (.inl (.flag j))
  | .inl (.flag _) => none
  | .inl (.path j r s) =>
      if s.val = 1 then some (.inl (.flag j))
      else if s.val = 0 then some (.inl (.path j r ⟨1, by omega⟩))
      else some (.inl (.path j r ⟨s.val - 1, by omega⟩))
  | .inl (.pal _) => none
  | .inl (.sel _) => none

private def depth0 {m d : Nat} : (Term m d ⊕ Fin m) → Nat
  | .inr _ => 1
  | .inl (.flag _) => 0
  | .inl (.path _ _ s) =>
      if s.val = 1 then 1
      else if s.val = 0 then 2
      else s.val
  | .inl (.pal _) => 0
  | .inl (.sel _) => 0

private lemma depth0_parent0 {m d : Nat} (v w : Term m d ⊕ Fin m)
    (hp : parent0 v = some w) : depth0 w < depth0 v := by
  cases v with
  | inr j =>
    simp only [parent0, Option.some.injEq] at hp
    subst hp
    simp [depth0]
  | inl v =>
    cases v with
    | pal _ => simp [parent0] at hp
    | sel _ => simp [parent0] at hp
    | flag _ => simp [parent0] at hp
    | path j r s =>
      by_cases h1 : s.val = 1
      · simp only [parent0, h1, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        simp [depth0, h1]
      · by_cases h0 : s.val = 0
        · simp [parent0, h1, h0] at hp
          subst hp
          simp [depth0, h1, h0]
        · simp [parent0, h1, h0] at hp
          subst hp
          simp only [depth0, h1, h0, ↓reduceIte]
          by_cases hs2 : s.val - 1 = 1
          · simp only [hs2, ↓reduceIte]; omega
          · have hne0 : s.val - 1 ≠ 0 := by omega
            simp only [hs2, hne0, ↓reduceIte]; omega

private lemma adj_parent0 {u m d : Nat} (A : Fin u → Fin m → Bool)
    (v w : Term m d ⊕ Fin m) (hv : keepV v) (hw : keepV w) (hadj : (G0 d A).Adj v w) :
    parent0 v = some w ∨ parent0 w = some v := by
  have hdir : ∀ a b : Term m d ⊕ Fin m, keepV a → keepV b → AdjDir A a b →
      parent0 a = some b ∨ parent0 b = some a := by
    intro a b ha hb h
    cases a with
    | inr j =>
      cases b with
      | inr _ => simp [AdjDir] at h
      | inl b =>
        cases b with
        | pal _ => exact absurd trivial hb
        | sel _ => exact absurd trivial hb
        | flag j' =>
          simp only [AdjDir] at h
          subst h
          exact Or.inl rfl
        | path _ _ _ => simp [AdjDir] at h
    | inl a =>
      cases a with
      | pal _ => exact absurd trivial ha
      | sel _ => exact absurd trivial ha
      | flag j =>
        cases b with
        | inr _ => simp [AdjDir] at h
        | inl b =>
          cases b with
          | pal _ => exact absurd trivial hb
          | sel _ => exact absurd trivial hb
          | flag _ => simp [AdjDir] at h
          | path _ _ _ => simp [AdjDir] at h
      | path j r s =>
        cases b with
        | inr _ => simp [AdjDir] at h
        | inl b =>
          cases b with
          | pal _ => exact absurd trivial hb
          | sel _ => exact absurd trivial hb
          | flag j' =>
            simp only [AdjDir] at h
            rcases h with ⟨hs1, rfl⟩
            exact Or.inl (by simp [parent0, hs1])
          | path j' r' s' =>
            simp only [AdjDir] at h
            rcases h with ⟨rfl, rfl, hs⟩
            by_cases hs0 : s.val = 0
            · left
              have hs'1 : s' = ⟨1, by omega⟩ := Fin.ext (by change s'.val = 1; omega)
              rw [hs'1]
              simp [parent0, hs0]
            · right
              have hs_lt : s.val < 3 * d + 3 := s.isLt
              have hs'_lt : s'.val < 3 * d + 3 := s'.isLt
              have hs'ne1 : s'.val ≠ 1 := by omega
              have hs'ne0 : s'.val ≠ 0 := by omega
              have hseq : (⟨s'.val - 1, by omega⟩ : Fin (3 * d + 3)) = s := Fin.ext (by dsimp; omega)
              simp [parent0, hs'ne1, hs'ne0, hseq]
  rcases hadj with h | h
  · exact hdir v w hv hw h
  · exact (hdir w v hw hv h).symm

open Classical

private lemma three_le_length_of_isCycle {V : Type*} {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons h1 p1 =>
    cases p1 with
    | nil => exact absurd rfl (G.ne_of_adj h1)
    | cons h2 p2 =>
      cases p2 with
      | nil =>
        have hnd := hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hnd
        exact absurd (Sym2.eq_swap) hnd.1
      | cons _ _ => simp

private lemma isAcyclic_of_parent {V : Type*} (H : SimpleGraph V)
    (par : V → Option V) (dep : V → Nat)
    (hdep : ∀ v w, par v = some w → dep w < dep v)
    (hedge : ∀ v w, H.Adj v w → par v = some w ∨ par w = some v) :
    H.IsAcyclic := by
  intro v c hc
  have hsup_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr (c.start_mem_support)⟩
  rcases Finset.exists_max_image c.support.toFinset dep hsup_ne with ⟨u, hu_mem, hu_max⟩
  have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let q : H.Walk u u := c.rotate u hu_sup
  have hq : q.IsCycle := hc.rotate hu_sup
  have hlen : 3 ≤ q.length := three_le_length_of_isCycle hq
  have hq_max : ∀ w ∈ q.support, dep w ≤ dep u := by
    intro w hw
    have hw_c : w ∈ c.support := by
      have hperm := (SimpleGraph.Walk.support_rotate c u hu_sup).perm
      have hw' : w ∈ q.support.tail ∨ w = u := by
        cases hqs : q.support with
        | nil => rw [hqs] at hw; simp at hw
        | cons x xs =>
          rw [hqs] at hw
          have hx : x = u := by
            have h0 := q.getVert_zero
            rw [q.getVert_eq_support_getElem (Nat.zero_le _)] at h0
            simpa [hqs] using h0
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact Or.inr hx
          · exact Or.inl (by simp [hmem])
      rcases hw' with htail | rfl
      · have : w ∈ c.support.tail := (hperm.mem_iff).mp htail
        exact List.mem_of_mem_tail this
      · exact hu_sup
    exact hu_max w (List.mem_toFinset.mpr hw_c)
  set a : V := q.getVert 1
  set b : V := q.getVert (q.length - 1)
  have hadj_a : H.Adj u a := by
    have h0 : q.getVert 0 = u := q.getVert_zero
    rw [← h0]
    exact q.adj_getVert_succ (by omega)
  have hadj_b : H.Adj b u := by
    have hl : q.getVert q.length = u := q.getVert_length
    have hsucc : q.length - 1 + 1 = q.length := by omega
    rw [← hl, ← hsucc]
    exact q.adj_getVert_succ (by omega)
  have ha_le : dep a ≤ dep u := hq_max a (q.getVert_mem_support 1)
  have hb_le : dep b ≤ dep u := hq_max b (q.getVert_mem_support (q.length - 1))
  have hpa : par u = some a := by
    rcases hedge u a hadj_a with h | h
    · exact h
    · have := hdep a u h; omega
  have hpb : par u = some b := by
    rcases hedge b u hadj_b with h | h
    · have := hdep b u h; omega
    · exact h
  have hab : a = b := Option.some.inj (hpa.symm.trans hpb)
  have hnd : q.support.tail.Nodup := hq.support_nodup
  have hqlen_sup : q.support.length = q.length + 1 := q.length_support
  have htail_len : q.support.tail.length = q.length := by
    rw [List.length_tail, hqlen_sup]; omega
  have ha_eq : q.support.tail[0]'(by omega) = a := by
    rw [List.getElem_tail]
    exact (q.getVert_eq_support_getElem (by omega)).symm
  have hb_eq : q.support.tail[q.length - 2]'(by omega) = b := by
    rw [List.getElem_tail]
    have hidx : q.length - 2 + 1 = q.length - 1 := by omega
    have h1 := q.getVert_eq_support_getElem (n := q.length - 1) (by omega)
    simpa [b, hidx] using h1.symm
  have hidx_eq : (0 : Nat) = q.length - 2 :=
    (List.Nodup.getElem_inj_iff hnd).mp (ha_eq.trans (hab.trans hb_eq.symm))
  omega

private lemma G0_induce_isAcyclic {u m d : Nat} (A : Fin u → Fin m → Bool) :
    ((G0 d A).induce {v : Term m d ⊕ Fin m | keepV v}).IsAcyclic := by
  let par : {v : Term m d ⊕ Fin m // keepV v} → Option {v : Term m d ⊕ Fin m // keepV v} := fun v =>
    match parent0 v.val with
    | none => none
    | some w =>
      if hw : keepV w then some ⟨w, hw⟩ else none
  let dep : {v : Term m d ⊕ Fin m // keepV v} → Nat := fun v => depth0 v.val
  apply isAcyclic_of_parent _ par dep
  · intro v w hp
    simp only [par] at hp
    cases h0 : parent0 v.val with
    | none => rw [h0] at hp; simp at hp
    | some w0 =>
      rw [h0] at hp
      by_cases hw0 : keepV w0
      · simp only [hw0, ↓reduceDIte, Option.some.injEq] at hp
        subst hp
        exact depth0_parent0 v.val w0 h0
      · simp only [hw0, ↓reduceDIte] at hp
        exact absurd hp (by simp)
  · intro v w hadj
    rcases adj_parent0 A v.val w.val v.property w.property hadj with h | h
    · left
      simp only [par, h, w.property, ↓reduceDIte]
    · right
      simp only [par, h, v.property, ↓reduceDIte]

private lemma path_blocks_bad {u m d : Nat} (A : Fin u → Fin m → Bool)
    (x : Term m d → Fin 3)
    (hproper : ∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x v ≠ x w)
    (j : Fin m) (r : Fin (3 ^ d))
    (hflag : x (.flag j) = x (.pal (badFlagOf A r j)))
    (hsel : ∀ t : Fin d, x (.sel t) = x (.pal (digit r.val t.val))) : False := by
  let π : Fin 3 → Fin 3 := fun c => x (.pal c)
  have hπ_inj : Function.Injective π := by
    intro c1 c2 heq
    by_contra hne
    have hadj : (G0 d A).Adj (.inl (.pal c1)) (.inl (.pal c2)) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact hproper _ _ hadj heq
  have hstep : ∀ k (hk : k ≤ d), x (.path j r ⟨3 * k + 2, by omega⟩) = π (stageColor r.val k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp0_1 : x (.path j r ⟨0, by omega⟩) ≠ π 1 :=
        hproper _ _ (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
      have hp0_2 : x (.path j r ⟨0, by omega⟩) ≠ π 2 :=
        hproper _ _ (Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩))
      have hp0 : x (.path j r ⟨0, by omega⟩) = π 0 :=
        fin3_eq_zero_of_ne π hπ_inj _ hp0_1 hp0_2
      have hp1_0 : x (.path j r ⟨1, by omega⟩) ≠ π 0 := by
        rw [← hp0]
        exact hproper _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
      have hp1_f : x (.path j r ⟨1, by omega⟩) ≠ π (badFlagOf A r j) := by
        change x (.path j r ⟨1, by omega⟩) ≠ x (.pal (badFlagOf A r j))
        rw [← hflag]
        exact hproper _ _ (Or.inl ⟨rfl, rfl⟩)
      have hbf_ne0 : (0 : Fin 3) ≠ badFlagOf A r j := (badFlagOf_ne_zero A r j).symm
      have hp1 : x (.path j r ⟨1, by omega⟩) = π (third 0 (badFlagOf A r j)) :=
        fin3_eq_third_of_ne_π π hπ_inj 0 (badFlagOf A r j) _ hbf_ne0 hp1_0 hp1_f
      have hp2_1 : x (.path j r ⟨2, by omega⟩) ≠ π (third 0 (badFlagOf A r j)) := by
        rw [← hp1]
        exact hproper _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
      have hp2_b : x (.path j r ⟨2, by omega⟩) ≠ π (badFlagOf A r j) :=
        hproper _ _ (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hth_ne : third 0 (badFlagOf A r j) ≠ badFlagOf A r j :=
        third_ne_right 0 (badFlagOf A r j) hbf_ne0
      have hp2 := fin3_eq_third_of_ne_π π hπ_inj _ _ _ hth_ne hp2_1 hp2_b
      rw [third_invol 0 (badFlagOf A r j) hbf_ne0] at hp2
      exact hp2
    | succ k ih =>
      intro hk
      have hkd : k < d := by omega
      have hprev := ih (by omega)
      set cur := stageColor r.val k
      set w := digit r.val k
      set a := nextColor cur w
      have hac : cur ≠ a := (nextColor_ne_cur cur w).symm
      have haw : a ≠ w := nextColor_ne_w cur w
      have ht_ne : cur ≠ third cur a := (third_ne_left cur a hac).symm
      have he_prev : x (.path j r ⟨3 * k + 3, by omega⟩) ≠ π cur := by
        rw [← hprev]
        exact hproper _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
      have he_pal : x (.path j r ⟨3 * k + 3, by omega⟩) ≠ π (third cur a) :=
        hproper _ _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨⟨k, hkd⟩, rfl, rfl⟩))))
      have he_eq : x (.path j r ⟨3 * k + 3, by omega⟩) = π a := by
        have h1 := fin3_eq_third_of_ne_π π hπ_inj cur (third cur a) _ ht_ne he_prev he_pal
        rw [third_left_invol cur a hac] at h1
        exact h1
      have hp_e : x (.path j r ⟨3 * k + 4, by omega⟩) ≠ π a := by
        rw [← he_eq]
        exact hproper _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
      have hp_sel : x (.path j r ⟨3 * k + 4, by omega⟩) ≠ π w := by
        have hs := hsel ⟨k, hkd⟩
        change x (.sel ⟨k, hkd⟩) = π w at hs
        rw [← hs]
        exact hproper _ _ (Or.inl rfl)
      have hp_eq : x (.path j r ⟨3 * k + 4, by omega⟩) = π (third a w) :=
        fin3_eq_third_of_ne_π π hπ_inj a w _ haw hp_e hp_sel
      have hq_p : x (.path j r ⟨3 * k + 5, by omega⟩) ≠ π (third a w) := by
        rw [← hp_eq]
        exact hproper _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
      have hq_w : x (.path j r ⟨3 * k + 5, by omega⟩) ≠ π w :=
        hproper _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨k, hkd⟩, rfl, rfl⟩)))))
      have hth_ne : third a w ≠ w := third_ne_right a w haw
      have hq_eq := fin3_eq_third_of_ne_π π hπ_inj _ _ _ hth_ne hq_p hq_w
      rw [third_invol a w haw] at hq_eq
      exact hq_eq
  have hfinal := hstep d (le_refl d)
  have hbad : x (.path j r ⟨3 * d + 2, by omega⟩) ≠ π (stageColor r.val d) :=
    hproper _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  exact hbad hfinal

private def ValidPrefix {d : Nat} (r : Fin (3 ^ d)) (badF flagC : Fin 3)
    (selC : Fin d → Fin 3) (k : Nat) (hk : k ≤ d) (col : Fin (3 * k + 3) → Fin 3) : Prop :=
  col ⟨0, by omega⟩ ≠ 1 ∧ col ⟨0, by omega⟩ ≠ 2 ∧
  col ⟨1, by omega⟩ ≠ flagC ∧
  col ⟨2, by omega⟩ ≠ badF ∧
  (∀ s (hs : s + 1 < 3 * k + 3), col ⟨s, by omega⟩ ≠ col ⟨s + 1, hs⟩) ∧
  (∀ t (ht : t < k),
    col ⟨3 * t + 3, by omega⟩ ≠ third (stageColor r.val t) (nextColor (stageColor r.val t) (digit r.val t)) ∧
    col ⟨3 * t + 4, by omega⟩ ≠ selC ⟨t, lt_of_lt_of_le ht hk⟩ ∧
    col ⟨3 * t + 5, by omega⟩ ≠ digit r.val t)

private def extend3 {k : Nat} (col : Fin (3 * k + 3) → Fin 3) (e p q : Fin 3) :
    Fin (3 * (k + 1) + 3) → Fin 3 := fun s =>
  if h : s.val < 3 * k + 3 then col ⟨s.val, h⟩
  else if s.val = 3 * k + 3 then e
  else if s.val = 3 * k + 4 then p
  else q

private lemma validPrefix_extend3 {d k : Nat} (r : Fin (3 ^ d)) (badF flagC : Fin 3)
    (selC : Fin d → Fin 3) (hk1 : k + 1 ≤ d)
    (col : Fin (3 * k + 3) → Fin 3) (hval : ValidPrefix r badF flagC selC k (by omega) col)
    (e p q : Fin 3)
    (he_c : e ≠ col ⟨3 * k + 2, by omega⟩)
    (he_t : e ≠ third (stageColor r.val k) (nextColor (stageColor r.val k) (digit r.val k)))
    (hp_e : p ≠ e)
    (hp_s : p ≠ selC ⟨k, by omega⟩)
    (hq_p : q ≠ p)
    (hq_w : q ≠ digit r.val k) :
    ValidPrefix r badF flagC selC (k + 1) hk1 (extend3 col e p q) ∧
      extend3 col e p q ⟨3 * (k + 1) + 2, by omega⟩ = q := by
  rcases hval with ⟨h01, h02, h1f, h2b, hchain, hst⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [extend3] using h01
  · simpa [extend3] using h02
  · simpa [extend3] using h1f
  · simpa [extend3] using h2b
  · intro s hs
    by_cases hs1 : s + 1 < 3 * k + 3
    · have hs0 : s < 3 * k + 3 := by omega
      simp only [extend3, hs0, hs1, ↓reduceDIte]
      exact hchain s hs1
    · by_cases hs2 : s = 3 * k + 2
      · subst hs2
        have hlt : 3 * k + 2 < 3 * k + 3 := by omega
        have hnlt : ¬ (3 * k + 3 < 3 * k + 3) := by omega
        simp only [extend3, hlt, hnlt, ↓reduceDIte, ↓reduceIte]
        exact he_c.symm
      · by_cases hs3 : s = 3 * k + 3
        · subst hs3
          have hn1 : ¬ (3 * k + 3 < 3 * k + 3) := by omega
          have hn2 : ¬ (3 * k + 4 < 3 * k + 3) := by omega
          have hne : 3 * k + 4 ≠ 3 * k + 3 := by omega
          simp only [extend3, hn1, hn2, hne, ↓reduceDIte, ↓reduceIte]
          exact hp_e.symm
        · have hs4 : s = 3 * k + 4 := by omega
          subst hs4
          have hn1 : ¬ (3 * k + 4 < 3 * k + 3) := by omega
          have hn2 : ¬ (3 * k + 5 < 3 * k + 3) := by omega
          have hne1 : 3 * k + 4 ≠ 3 * k + 3 := by omega
          have hne2 : 3 * k + 5 ≠ 3 * k + 3 := by omega
          have hne3 : 3 * k + 5 ≠ 3 * k + 4 := by omega
          simp only [extend3, hn1, hn2, hne1, hne2, hne3, ↓reduceDIte, ↓reduceIte]
          exact hq_p.symm
  · intro t ht
    by_cases htk : t < k
    · have h1 : 3 * t + 3 < 3 * k + 3 := by omega
      have h2 : 3 * t + 4 < 3 * k + 3 := by omega
      have h3 : 3 * t + 5 < 3 * k + 3 := by omega
      simp only [extend3, h1, h2, h3, ↓reduceDIte]
      exact hst t htk
    · have hteq : t = k := by omega
      subst hteq
      have hn1 : ¬ (3 * t + 3 < 3 * t + 3) := by omega
      have hn2 : ¬ (3 * t + 4 < 3 * t + 3) := by omega
      have hn3 : ¬ (3 * t + 5 < 3 * t + 3) := by omega
      have hne1 : 3 * t + 4 ≠ 3 * t + 3 := by omega
      have hne2 : 3 * t + 5 ≠ 3 * t + 3 := by omega
      have hne3 : 3 * t + 5 ≠ 3 * t + 4 := by omega
      simp only [extend3, hn1, hn2, hn3, hne1, hne2, hne3, ↓reduceDIte, ↓reduceIte]
      exact ⟨he_t, hp_s, hq_w⟩
  · have hn : ¬ (3 * (k + 1) + 2 < 3 * k + 3) := by omega
    have hne1 : 3 * (k + 1) + 2 ≠ 3 * k + 3 := by omega
    have hne2 : 3 * (k + 1) + 2 ≠ 3 * k + 4 := by omega
    simp only [extend3, hn, hne1, hne2, ↓reduceDIte, ↓reduceIte]

private lemma exists_path_coloring {d : Nat} (r : Fin (3 ^ d)) (badF flagC : Fin 3)
    (hbad : badF ≠ 0) (hflag : flagC ≠ 0) (selC : Fin d → Fin 3)
    (hdiff : flagC ≠ badF ∨ ∃ t : Fin d, selC t ≠ digit r.val t.val) :
    ∃ col : Fin (3 * d + 3) → Fin 3,
      ValidPrefix r badF flagC selC d (le_refl d) col ∧
      col ⟨3 * d + 2, by omega⟩ ≠ stageColor r.val d := by
  have hind : ∀ k (hk : k ≤ d),
      ((flagC ≠ badF ∨ ∃ t : Fin d, t.val < k ∧ selC t ≠ digit r.val t.val) →
        ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧
          (∃ col, ValidPrefix r badF flagC selC k hk col ∧ col ⟨3 * k + 2, by omega⟩ = c1) ∧
          (∃ col, ValidPrefix r badF flagC selC k hk col ∧ col ⟨3 * k + 2, by omega⟩ = c2)) ∧
      (∃ col, ValidPrefix r badF flagC selC k hk col ∧
        col ⟨3 * k + 2, by omega⟩ = stageColor r.val k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      constructor
      · intro hcond
        have hfb : flagC ≠ badF := by
          rcases hcond with h | ⟨t, ht, _⟩
          · exact h
          · omega
        rcases fin3_base_diff badF flagC hbad hflag hfb with ⟨p, q1, q2, hne, hp0, hpf, hq1p, hq1b, hq2p, hq2b⟩
        let col1 : Fin 3 → Fin 3 := fun s => if s.val = 0 then 0 else if s.val = 1 then p else q1
        let col2 : Fin 3 → Fin 3 := fun s => if s.val = 0 then 0 else if s.val = 1 then p else q2
        refine ⟨q1, q2, hne, ⟨col1, ?_, rfl⟩, ⟨col2, ?_, rfl⟩⟩
        · refine ⟨by simp [col1], by simp [col1], hpf, hq1b, ?_, fun t ht => by omega⟩
          intro s hs
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl
          · simpa [col1] using hp0.symm
          · simpa [col1] using hq1p.symm
        · refine ⟨by simp [col2], by simp [col2], hpf, hq2b, ?_, fun t ht => by omega⟩
          intro s hs
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl
          · simpa [col2] using hp0.symm
          · simpa [col2] using hq2p.symm
      · by_cases hfb : flagC = badF
        · subst hfb
          rcases fin3_base_same flagC hflag with ⟨p, hp0, hpf, h0p, h0f⟩
          let col0 : Fin 3 → Fin 3 := fun s => if s.val = 0 then 0 else if s.val = 1 then p else 0
          refine ⟨col0, ⟨by simp [col0], by simp [col0], hpf, h0f, ?_, fun t ht => by omega⟩, rfl⟩
          intro s hs
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl
          · simpa [col0] using hp0.symm
          · simpa [col0] using h0p.symm
        · rcases fin3_base_diff badF flagC hbad hflag hfb with ⟨p, q1, q2, hne, hp0, hpf, hq1p, hq1b, hq2p, hq2b⟩
          have h0_ne_p : (0 : Fin 3) ≠ p := hp0.symm
          let col0 : Fin 3 → Fin 3 := fun s => if s.val = 0 then 0 else if s.val = 1 then p else 0
          refine ⟨col0, ⟨by simp [col0], by simp [col0], hpf, hbad.symm, ?_, fun t ht => by omega⟩, rfl⟩
          intro s hs
          have : s = 0 ∨ s = 1 := by omega
          rcases this with rfl | rfl
          · simpa [col0] using hp0.symm
          · simpa [col0] using h0_ne_p.symm
    | succ k ih =>
      intro hk1
      rcases ih (by omega) with ⟨ih_two, ih_one⟩
      set cur := stageColor r.val k
      set w := digit r.val k
      set wx := selC ⟨k, by omega⟩
      set a := nextColor cur w
      set b := third a w
      have hab : a ≠ b := (third_ne_left a w (nextColor_ne_w cur w)).symm
      constructor
      · intro hcond
        by_cases hprev : flagC ≠ badF ∨ ∃ t : Fin d, t.val < k ∧ selC t ≠ digit r.val t.val
        · rcases ih_two hprev with ⟨c1, c2, hc12, ⟨col1, hval1, hend1⟩, ⟨col2, hval2, hend2⟩⟩
          rcases fin3_step_two cur w wx c1 c2 hc12 with ⟨hstepA, hstepB⟩
          refine ⟨a, b, hab, ?_, ?_⟩
          · rcases hstepA with ⟨ea, pa, hea1, hea2, hpa1, hpa2, hqa1, hqa2⟩ |
              ⟨ea, pa, hea1, hea2, hpa1, hpa2, hqa1, hqa2⟩
            · exact ⟨extend3 col1 ea pa a, validPrefix_extend3 r badF flagC selC hk1 col1 hval1 ea pa a
                (by rw [hend1]; exact hea1) hea2 hpa1 hpa2 hqa1 hqa2⟩
            · exact ⟨extend3 col2 ea pa a, validPrefix_extend3 r badF flagC selC hk1 col2 hval2 ea pa a
                (by rw [hend2]; exact hea1) hea2 hpa1 hpa2 hqa1 hqa2⟩
          · rcases hstepB with ⟨eb, pb, heb1, heb2, hpb1, hpb2, hqb1, hqb2⟩ |
              ⟨eb, pb, heb1, heb2, hpb1, hpb2, hqb1, hqb2⟩
            · exact ⟨extend3 col1 eb pb b, validPrefix_extend3 r badF flagC selC hk1 col1 hval1 eb pb b
                (by rw [hend1]; exact heb1) heb2 hpb1 hpb2 hqb1 hqb2⟩
            · exact ⟨extend3 col2 eb pb b, validPrefix_extend3 r badF flagC selC hk1 col2 hval2 eb pb b
                (by rw [hend2]; exact heb1) heb2 hpb1 hpb2 hqb1 hqb2⟩
        · have hne_here : wx ≠ w := by
            rcases hcond with hf | ⟨t, htk1, hne⟩
            · exact absurd (Or.inl hf) hprev
            · by_cases htk : t.val < k
              · exact absurd (Or.inr ⟨t, htk, hne⟩) hprev
              · have hteq : t = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hteq] at hne
                exact hne
          rcases ih_one with ⟨col0, hval0, hend0⟩
          rcases fin3_step_mismatch cur w wx hne_here with
            ⟨⟨ea, pa, hea1, hea2, hpa1, hpa2, hqa1, hqa2⟩,
             ⟨eb, pb, heb1, heb2, hpb1, hpb2, hqb1, hqb2⟩⟩
          refine ⟨a, b, hab, ?_, ?_⟩
          · exact ⟨extend3 col0 ea pa a, validPrefix_extend3 r badF flagC selC hk1 col0 hval0 ea pa a
              (by rw [hend0]; exact hea1) hea2 hpa1 hpa2 hqa1 hqa2⟩
          · exact ⟨extend3 col0 eb pb b, validPrefix_extend3 r badF flagC selC hk1 col0 hval0 eb pb b
              (by rw [hend0]; exact heb1) heb2 hpb1 hpb2 hqb1 hqb2⟩
      · rcases ih_one with ⟨col0, hval0, hend0⟩
        by_cases hwx : wx = w
        · rcases fin3_step_match cur w with ⟨ea, pa, hea1, hea2, hpa1, hpa2, hqa1, hqa2⟩
          exact ⟨extend3 col0 ea pa a, validPrefix_extend3 r badF flagC selC hk1 col0 hval0 ea pa a
            (by rw [hend0]; exact hea1) hea2 hpa1 (by change pa ≠ wx; rw [hwx]; exact hpa2) hqa1 hqa2⟩
        · rcases fin3_step_mismatch cur w wx hwx with ⟨⟨ea, pa, hea1, hea2, hpa1, hpa2, hqa1, hqa2⟩, _⟩
          exact ⟨extend3 col0 ea pa a, validPrefix_extend3 r badF flagC selC hk1 col0 hval0 ea pa a
            (by rw [hend0]; exact hea1) hea2 hpa1 hpa2 hqa1 hqa2⟩
  have hcond : flagC ≠ badF ∨ ∃ t : Fin d, t.val < d ∧ selC t ≠ digit r.val t.val := by
    rcases hdiff with h | ⟨t, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, t.isLt, ht⟩
  rcases (hind d (le_refl d)).1 hcond with ⟨c1, c2, hne, ⟨col1, hval1, hend1⟩, ⟨col2, hval2, hend2⟩⟩
  by_cases hc1 : c1 = stageColor r.val d
  · refine ⟨col2, hval2, ?_⟩
    rw [hend2]
    intro hc2
    exact hne (hc1.trans hc2.symm)
  · refine ⟨col1, hval1, ?_⟩
    rw [hend1]
    exact hc1

private lemma exists_terminal_coloring {u m d : Nat} (A : Fin u → Fin m → Bool) (r0 : Fin (3 ^ d)) :
    ∃ x : Term m d → Fin 3,
      (∀ c : Fin 3, x (.pal c) = c) ∧
      (∀ t : Fin d, x (.sel t) = digit r0.val t.val) ∧
      (∀ j : Fin m, x (.flag j) = if targetFlag A r0 j then 2 else 1) ∧
      (∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x v ≠ x w) := by
  let flagC : Fin m → Fin 3 := fun j => if targetFlag A r0 j then 2 else 1
  let selC : Fin d → Fin 3 := fun t => digit r0.val t.val
  have hpath : ∀ (j : Fin m) (r : Fin (3 ^ d)),
      ∃ col : Fin (3 * d + 3) → Fin 3,
        ValidPrefix r (badFlagOf A r j) (flagC j) selC d (le_refl d) col ∧
        col ⟨3 * d + 2, by omega⟩ ≠ stageColor r.val d := by
    intro j r
    have hfl0 : flagC j ≠ 0 := by simp only [flagC]; cases targetFlag A r0 j <;> decide
    have hdiff : flagC j ≠ badFlagOf A r j ∨ ∃ t : Fin d, selC t ≠ digit r.val t.val := by
      by_cases hrr : r = r0
      · left
        subst hrr
        simp only [flagC, badFlagOf]
        cases targetFlag A r j <;> decide
      · right
        by_contra hall
        push_neg at hall
        have heq : r0.val = r.val := digits_inj d r0.val r.val r0.isLt r.isLt (fun t ht => hall ⟨t, ht⟩)
        exact hrr (Fin.ext heq.symm)
    exact exists_path_coloring r (badFlagOf A r j) (flagC j) (badFlagOf_ne_zero A r j) hfl0 selC hdiff
  let pcol : Fin m → Fin (3 ^ d) → Fin (3 * d + 3) → Fin 3 := fun j r => Classical.choose (hpath j r)
  have hpval : ∀ j r, ValidPrefix r (badFlagOf A r j) (flagC j) selC d (le_refl d) (pcol j r) ∧
      pcol j r ⟨3 * d + 2, by omega⟩ ≠ stageColor r.val d :=
    fun j r => Classical.choose_spec (hpath j r)
  let x : Term m d → Fin 3
    | .pal c => c
    | .sel t => selC t
    | .flag j => flagC j
    | .path j r s => pcol j r s
  refine ⟨x, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  have hdir : ∀ v w : Term m d, AdjDir A (.inl v) (.inl w) → x v ≠ x w := by
    intro v w h
    cases v with
    | pal c1 =>
      cases w with
      | pal c2 => exact ne_of_lt h
      | _ => simp [AdjDir] at h
    | sel _ => simp [AdjDir] at h
    | flag j =>
      cases w with
      | pal c =>
        simp only [AdjDir] at h
        subst h
        change flagC j ≠ 0
        simp only [flagC]; cases targetFlag A r0 j <;> decide
      | _ => simp [AdjDir] at h
    | path j r s =>
      rcases hpval j r with ⟨⟨h01, h02, h1f, h2b, hchain, hst⟩, hlast⟩
      cases w with
      | path j' r' s' =>
        simp only [AdjDir] at h
        rcases h with ⟨rfl, rfl, hs⟩
        have hs' : s' = ⟨s.val + 1, by omega⟩ := Fin.ext hs.symm
        rw [hs']
        exact hchain s.val (by omega)
      | flag j' =>
        simp only [AdjDir] at h
        rcases h with ⟨hs1, rfl⟩
        have hseq : s = ⟨1, by omega⟩ := Fin.ext hs1
        rw [hseq]
        exact h1f
      | sel t =>
        simp only [AdjDir] at h
        have hseq : s = ⟨3 * t.val + 4, by omega⟩ := Fin.ext h
        rw [hseq]
        exact (hst t.val t.isLt).2.1
      | pal c =>
        simp only [AdjDir] at h
        rcases h with ⟨hs0, rfl | rfl⟩ | ⟨hs2, rfl⟩ | ⟨t, hst3, rfl⟩ | ⟨t, hst5, rfl⟩ | ⟨hsl, rfl⟩
        · have hseq : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [hseq]; exact h01
        · have hseq : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [hseq]; exact h02
        · have hseq : s = ⟨2, by omega⟩ := Fin.ext hs2; rw [hseq]; exact h2b
        · have hseq : s = ⟨3 * t.val + 3, by omega⟩ := Fin.ext hst3; rw [hseq]; exact (hst t.val t.isLt).1
        · have hseq : s = ⟨3 * t.val + 5, by omega⟩ := Fin.ext hst5; rw [hseq]; exact (hst t.val t.isLt).2.2
        · have hseq : s = ⟨3 * d + 2, by omega⟩ := Fin.ext hsl; rw [hseq]; exact hlast
  intro v w hadj
  rcases hadj with h | h
  · exact hdir v w h
  · exact (hdir w v h).symm

private lemma main_thm (u m d : Nat) (A : Fin u → Fin m → Bool) (hu : u + 1 ≤ 3 ^ d) :
    ∃ (k : Nat) (G : SimpleGraph (Fin k ⊕ Fin m)) (D : Finset (Fin k)),
      k ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) ∧
      D.card ≤ d + 3 ∧
      (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic ∧
      (∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j)) ∧
      (∀ j : Fin m, (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3) ∧
      let ext := fun (S : Finset (Fin m)) (x : Fin k → Fin 3) =>
        let keep : (Fin k ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
        ∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
          ∀ v w, keep v → keep w → G.Adj v w → c v ≠ c w
      (∃ x, ext Finset.univ x) ∧
      ∀ S T : Finset (Fin m),
        (∀ x, ext S x → ext T x) ↔
        ∀ i : Fin u, (∃ j ∈ T, A i j = true) → ∃ j ∈ S, A i j = true := by
  let k := totalK m d
  let e : (Fin k ⊕ Fin m) ≃ (Term m d ⊕ Fin m) := (eTerm m d).symm.sumCongr (Equiv.refl (Fin m))
  let G : SimpleGraph (Fin k ⊕ Fin m) := (G0 d A).comap e
  let D : Finset (Fin k) :=
    (Finset.univ.image (fun c : Fin 3 => toIdx (m := m) (d := d) (.pal c))) ∪
    (Finset.univ.image (fun t : Fin d => toIdx (m := m) (d := d) (.sel t)))
  have hD_mem : ∀ i : Fin k, i ∈ D ↔ inD (fromIdx i) := by
    intro i
    simp only [D, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨c, rfl⟩ | ⟨t, rfl⟩)
      · rw [fromIdx_toIdx]; trivial
      · rw [fromIdx_toIdx]; trivial
    · intro h
      cases hfi : fromIdx i with
      | pal c =>
        left
        refine ⟨c, ?_⟩
        rw [← hfi, toIdx_fromIdx]
      | sel t =>
        right
        refine ⟨t, ?_⟩
        rw [← hfi, toIdx_fromIdx]
      | flag _ => rw [hfi] at h; exact False.elim h
      | path _ _ _ => rw [hfi] at h; exact False.elim h
  have hD_card : D.card ≤ d + 3 := by
    have h1 : D.card ≤
        (Finset.univ.image (fun c : Fin 3 => toIdx (m := m) (d := d) (.pal c))).card +
        (Finset.univ.image (fun t : Fin d => toIdx (m := m) (d := d) (.sel t))).card :=
      Finset.card_union_le _ _
    have h2 : (Finset.univ.image (fun c : Fin 3 => toIdx (m := m) (d := d) (.pal c))).card ≤ 3 :=
      le_trans Finset.card_image_le (by simp)
    have h3 : (Finset.univ.image (fun t : Fin d => toIdx (m := m) (d := d) (.sel t))).card ≤ d :=
      le_trans Finset.card_image_le (by simp)
    omega
  have hAcyclic : (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic := by
    let φ : {v : Fin k ⊕ Fin m // Sum.elim (fun i => i ∉ D) (fun _ => True) v} →
        {v : Term m d ⊕ Fin m // keepV v} := fun v =>
      ⟨e v.val, by
        cases hv : v.val with
        | inl i =>
          have hnot : i ∉ D := by simpa [hv] using v.property
          simp only [e, Equiv.sumCongr_apply, Sum.map_inl, keepV]
          exact fun hin => hnot ((hD_mem i).mpr hin)
        | inr j => trivial⟩
    have hφ_inj : Function.Injective φ := by
      intro v w h
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val h)
    let fHom : (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}) →g
        ((G0 d A).induce {v : Term m d ⊕ Fin m | keepV v}) :=
      { toFun := φ, map_rel' := fun h => h }
    intro v c hc
    exact G0_induce_isAcyclic A (c.map fHom) (hc.map (fun _ _ h => hφ_inj h))
  have hindep : ∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j) := by
    intro i j h
    rcases h with h | h <;> simp [AdjDir, e] at h
  have hdeg3 : ∀ j : Fin m, (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3 := by
    intro j
    have heq : Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i)) =
        {toIdx (.pal 0), toIdx (.pal 1), toIdx (.flag j)} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        have h : (G0 d A).Adj (.inr j) (.inl (fromIdx i)) := hadj
        rcases h with h | h
        · cases hfi : fromIdx i with
          | pal c =>
            rw [hfi] at h
            rcases h with rfl | rfl
            · left; rw [← hfi, toIdx_fromIdx]
            · right; left; rw [← hfi, toIdx_fromIdx]
          | sel _ => rw [hfi] at h; simp [AdjDir] at h
          | flag j' =>
            rw [hfi] at h
            simp only [AdjDir] at h
            subst h
            right; right; rw [← hfi, toIdx_fromIdx]
          | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
        · cases hfi : fromIdx i with
          | pal _ => rw [hfi] at h; simp [AdjDir] at h
          | sel _ => rw [hfi] at h; simp [AdjDir] at h
          | flag _ => rw [hfi] at h; simp [AdjDir] at h
          | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir])
        · exact Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir])
        · exact Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir])
    rw [heq]
    have hne1 : toIdx (m := m) (d := d) (.pal 0) ≠ toIdx (.pal 1) :=
      fun h => by have := congrArg fromIdx h; simp [fromIdx_toIdx] at this
    have hne2 : toIdx (m := m) (d := d) (.pal 0) ≠ toIdx (.flag j) :=
      fun h => by have := congrArg fromIdx h; simp [fromIdx_toIdx] at this
    have hne3 : toIdx (m := m) (d := d) (.pal 1) ≠ toIdx (.flag j) :=
      fun h => by have := congrArg fromIdx h; simp [fromIdx_toIdx] at this
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  have hext_iff : ∀ (S : Finset (Fin m)) (x : Fin k → Fin 3),
      (∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ v w, Sum.elim (fun _ => True) (fun j => j ∈ S) v →
          Sum.elim (fun _ => True) (fun j => j ∈ S) w → G.Adj v w → c v ≠ c w) ↔
      ((∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x (toIdx v) ≠ x (toIdx w)) ∧
        ∀ j ∈ S, x (toIdx (.flag j)) = x (toIdx (.pal 1))) := by
    intro S x
    constructor
    · rintro ⟨c, hc_inl, hc_adj⟩
      have hprop : ∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x (toIdx v) ≠ x (toIdx w) := by
        intro v w hadj
        rw [← hc_inl (toIdx v), ← hc_inl (toIdx w)]
        apply hc_adj (.inl (toIdx v)) (.inl (toIdx w)) trivial trivial
        simpa [G, e, eTerm, fromIdx_toIdx] using hadj
      refine ⟨hprop, ?_⟩
      intro j hjS
      let π : Fin 3 → Fin 3 := fun a => x (toIdx (.pal a))
      have hπ_inj : Function.Injective π := by
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hprop (.pal a) (.pal b) (Or.inl h) hab
        · exact hprop (.pal a) (.pal b) (Or.inr h) hab
      have hflag_ne0 : x (toIdx (.flag j)) ≠ π 0 :=
        hprop (.flag j) (.pal 0) (Or.inl rfl)
      have hcj_ne0 : c (.inr j) ≠ π 0 := by
        change c (.inr j) ≠ x (toIdx (.pal 0))
        rw [← hc_inl (toIdx (.pal 0))]
        exact hc_adj (.inr j) (.inl (toIdx (.pal 0))) hjS trivial
          (Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir]))
      have hcj_ne1 : c (.inr j) ≠ π 1 := by
        change c (.inr j) ≠ x (toIdx (.pal 1))
        rw [← hc_inl (toIdx (.pal 1))]
        exact hc_adj (.inr j) (.inl (toIdx (.pal 1))) hjS trivial
          (Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir]))
      have hcj_neF : c (.inr j) ≠ x (toIdx (.flag j)) := by
        rw [← hc_inl (toIdx (.flag j))]
        exact hc_adj (.inr j) (.inl (toIdx (.flag j))) hjS trivial
          (Or.inl (by simp [e, eTerm, fromIdx_toIdx, AdjDir]))
      have hcj_eq2 : c (.inr j) = π 2 :=
        fin3_eq_third_of_ne_π π hπ_inj 0 1 _ (by decide) hcj_ne0 hcj_ne1
      rw [hcj_eq2] at hcj_neF
      exact fin3_eq_third_of_ne_π π hπ_inj 0 2 _ (by decide) hflag_ne0 hcj_neF.symm
    · rintro ⟨hprop, hflags⟩
      let c : (Fin k ⊕ Fin m) → Fin 3
        | .inl i => x i
        | .inr _ => x (toIdx (.pal 2))
      refine ⟨c, fun _ => rfl, ?_⟩
      intro v w hv hw hadj
      cases v with
      | inl iv =>
        cases w with
        | inl iw =>
          have h0 : (G0 d A).Adj (.inl (fromIdx iv)) (.inl (fromIdx iw)) := hadj
          have hne := hprop (fromIdx iv) (fromIdx iw) h0
          simpa [c, toIdx_fromIdx] using hne
        | inr jw =>
          have hjw : jw ∈ S := hw
          have h0 : (G0 d A).Adj (.inr jw) (.inl (fromIdx iv)) := hadj.symm
          have hmem : iv ∈ Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr jw) (Sum.inl i)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ iv, hadj.symm⟩
          have hcases : fromIdx iv = .pal 0 ∨ fromIdx iv = .pal 1 ∨ fromIdx iv = .flag jw := by
            rcases h0 with h | h
            · cases hfi : fromIdx iv with
              | pal a =>
                rw [hfi] at h
                rcases h with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              | sel _ => rw [hfi] at h; simp [AdjDir] at h
              | flag j' => rw [hfi] at h; simp only [AdjDir] at h; subst h; exact Or.inr (Or.inr rfl)
              | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
            · cases hfi : fromIdx iv with
              | pal _ => rw [hfi] at h; simp [AdjDir] at h
              | sel _ => rw [hfi] at h; simp [AdjDir] at h
              | flag _ => rw [hfi] at h; simp [AdjDir] at h
              | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
          rcases hcases with h | h | h
          · have hiv : iv = toIdx (.pal 0) := by rw [← h, toIdx_fromIdx]
            rw [hiv]
            exact hprop (.pal 0) (.pal 2) (Or.inl (show (0 : Fin 3) < 2 by decide))
          · have hiv : iv = toIdx (.pal 1) := by rw [← h, toIdx_fromIdx]
            rw [hiv]
            exact hprop (.pal 1) (.pal 2) (Or.inl (show (1 : Fin 3) < 2 by decide))
          · have hiv : iv = toIdx (.flag jw) := by rw [← h, toIdx_fromIdx]
            rw [hiv]
            change x (toIdx (.flag jw)) ≠ x (toIdx (.pal 2))
            rw [hflags jw hjw]
            exact hprop (.pal 1) (.pal 2) (Or.inl (show (1 : Fin 3) < 2 by decide))
      | inr jv =>
        cases w with
        | inr jw => exact absurd hadj (hindep jv jw)
        | inl iw =>
          have hjv : jv ∈ S := hv
          have h0 : (G0 d A).Adj (.inr jv) (.inl (fromIdx iw)) := hadj
          have hcases : fromIdx iw = .pal 0 ∨ fromIdx iw = .pal 1 ∨ fromIdx iw = .flag jv := by
            rcases h0 with h | h
            · cases hfi : fromIdx iw with
              | pal a =>
                rw [hfi] at h
                rcases h with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              | sel _ => rw [hfi] at h; simp [AdjDir] at h
              | flag j' => rw [hfi] at h; simp only [AdjDir] at h; subst h; exact Or.inr (Or.inr rfl)
              | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
            · cases hfi : fromIdx iw with
              | pal _ => rw [hfi] at h; simp [AdjDir] at h
              | sel _ => rw [hfi] at h; simp [AdjDir] at h
              | flag _ => rw [hfi] at h; simp [AdjDir] at h
              | path _ _ _ => rw [hfi] at h; simp [AdjDir] at h
          rcases hcases with h | h | h
          · have hiw : iw = toIdx (.pal 0) := by rw [← h, toIdx_fromIdx]
            rw [hiw]
            exact hprop (.pal 2) (.pal 0) (Or.inr (show (0 : Fin 3) < 2 by decide))
          · have hiw : iw = toIdx (.pal 1) := by rw [← h, toIdx_fromIdx]
            rw [hiw]
            exact hprop (.pal 2) (.pal 1) (Or.inr (show (1 : Fin 3) < 2 by decide))
          · have hiw : iw = toIdx (.flag jv) := by rw [← h, toIdx_fromIdx]
            rw [hiw]
            change x (toIdx (.pal 2)) ≠ x (toIdx (.flag jv))
            rw [hflags jv hjv]
            exact hprop (.pal 2) (.pal 1) (Or.inr (show (1 : Fin 3) < 2 by decide))
  have hcode_forces : ∀ (x : Fin k → Fin 3),
      (∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x (toIdx v) ≠ x (toIdx w)) →
      ∃ r : Fin (3 ^ d), ∀ j : Fin m,
        x (toIdx (.flag j)) = x (toIdx (.pal (if targetFlag A r j then 2 else 1))) := by
    intro x hprop
    let π : Fin 3 → Fin 3 := fun a => x (toIdx (.pal a))
    have hπ_inj : Function.Injective π := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hprop (.pal a) (.pal b) (Or.inl h) hab
      · exact hprop (.pal a) (.pal b) (Or.inr h) hab
    have hπ_surj := fin3_bij_of_inj π hπ_inj
    let wsel : Fin d → Fin 3 := fun t => Classical.choose (hπ_surj (x (toIdx (.sel t))))
    have hwsel : ∀ t : Fin d, π (wsel t) = x (toIdx (.sel t)) :=
      fun t => Classical.choose_spec (hπ_surj (x (toIdx (.sel t))))
    let r : Fin (3 ^ d) := encodeDigits d wsel
    have hsel_eq : ∀ t : Fin d, x (toIdx (.sel t)) = π (digit r.val t.val) := by
      intro t
      rw [digit_encodeDigits d wsel t, hwsel t]
    refine ⟨r, ?_⟩
    intro j
    have hne0 : x (toIdx (.flag j)) ≠ π 0 := hprop (.flag j) (.pal 0) (Or.inl rfl)
    have hne_bad : x (toIdx (.flag j)) ≠ π (badFlagOf A r j) := by
      intro hbad
      exact path_blocks_bad A (fun v => x (toIdx v)) hprop j r hbad hsel_eq
    have hbf_ne0 : (0 : Fin 3) ≠ badFlagOf A r j := (badFlagOf_ne_zero A r j).symm
    have heq := fin3_eq_third_of_ne_π π hπ_inj 0 (badFlagOf A r j) _ hbf_ne0 hne0 hne_bad
    have hth : third 0 (badFlagOf A r j) = if targetFlag A r j then 2 else 1 := by
      unfold badFlagOf
      cases targetFlag A r j <;> decide
    rw [hth] at heq
    exact heq
  refine ⟨k, G, D, totalK_le m d, hD_card, hAcyclic, hindep, hdeg3, ?_, ?_⟩
  · let rSpare : Fin (3 ^ d) := ⟨u, by omega⟩
    rcases exists_terminal_coloring A rSpare with ⟨x0, hpal, _, hflag, hprop⟩
    refine ⟨fun i => x0 (fromIdx i), (hext_iff Finset.univ _).mpr ⟨?_, ?_⟩⟩
    · intro v w hadj
      simpa [fromIdx_toIdx] using hprop v w hadj
    · intro j _
      simp only [fromIdx_toIdx, hflag, hpal, targetFlag, rSpare, lt_irrefl, ↓reduceDIte]
      rfl
  · intro S T
    constructor
    · intro hST i ⟨j0, hj0T, hAij0⟩
      by_contra hnoS
      push_neg at hnoS
      let ri : Fin (3 ^ d) := ⟨i.val, by omega⟩
      rcases exists_terminal_coloring A ri with ⟨x0, hpal, _, hflag, hprop⟩
      let x : Fin k → Fin 3 := fun idx => x0 (fromIdx idx)
      have hprop_x : ∀ v w : Term m d, (G0 d A).Adj (.inl v) (.inl w) → x (toIdx v) ≠ x (toIdx w) := by
        intro v w hadj
        simpa [x, fromIdx_toIdx] using hprop v w hadj
      have hS : ∀ j ∈ S, x (toIdx (.flag j)) = x (toIdx (.pal 1)) := by
        intro j hjS
        have hfalse : A i j = false := by
          cases hA : A i j
          · rfl
          · exact absurd hA (hnoS j hjS)
        simp only [x, fromIdx_toIdx, hflag, hpal, targetFlag, ri, i.isLt, ↓reduceDIte]
        have hi_eq : (⟨i.val, i.isLt⟩ : Fin u) = i := Fin.ext rfl
        rw [hi_eq, hfalse]
        rfl
      have hextS := (hext_iff S x).mpr ⟨hprop_x, hS⟩
      have hextT := (hext_iff T x).mp (hST x hextS)
      have hj0_eq := hextT.2 j0 hj0T
      simp only [x, fromIdx_toIdx, hflag, hpal, targetFlag, ri, i.isLt, ↓reduceDIte] at hj0_eq
      have hi_eq : (⟨i.val, i.isLt⟩ : Fin u) = i := Fin.ext rfl
      rw [hi_eq, hAij0] at hj0_eq
      exact absurd hj0_eq (by decide)
    · intro hcov x hextS
      rcases (hext_iff S x).mp hextS with ⟨hprop, hS⟩
      refine (hext_iff T x).mpr ⟨hprop, ?_⟩
      rcases hcode_forces x hprop with ⟨r, hr⟩
      intro j hjT
      by_cases hru : r.val < u
      · let i : Fin u := ⟨r.val, hru⟩
        by_cases hAij : A i j = true
        · rcases hcov i ⟨j, hjT, hAij⟩ with ⟨jS, hjS, hAijS⟩
          have h1 := hS jS hjS
          have h2 := hr jS
          simp only [targetFlag, hru, ↓reduceDIte] at h2
          rw [show (⟨r.val, hru⟩ : Fin u) = i from rfl, hAijS] at h2
          simp only [↓reduceIte] at h2
          have h12 : x (toIdx (.pal 1)) = x (toIdx (.pal 2)) := h1.symm.trans h2
          exact absurd h12 (hprop (.pal 1) (.pal 2) (Or.inl (show (1 : Fin 3) < 2 by decide)))
        · have hAfalse : A i j = false := by cases hA : A i j <;> simp_all
          have h2 := hr j
          simp only [targetFlag, hru, ↓reduceDIte] at h2
          rw [show (⟨r.val, hru⟩ : Fin u) = i from rfl, hAfalse] at h2
          exact h2
      · have h2 := hr j
        simp only [targetFlag, hru, ↓reduceDIte] at h2
        exact h2

private lemma filter_card_eq {α : Type*} [Fintype α] (P : α → Prop)
    (d1 d2 : DecidablePred P) :
    (@Finset.filter α P d1 Finset.univ).card = (@Finset.filter α P d2 Finset.univ).card := by
  congr 1
  ext x
  simp [Finset.mem_filter]

end PEqualNP.Outside.L_pcx_492

theorem PEqualNP.Outside.L_pcx_492 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (u m d : Nat) (A : Fin u → Fin m → Bool), u + 1 ≤ 3 ^ d →
  ∃ (k : Nat) (G : SimpleGraph (Fin k ⊕ Fin m)) (D : Finset (Fin k)),
    k ≤ d + 3 + m * (1 + 3 ^ d * (3 * d + 4)) ∧
    D.card ≤ d + 3 ∧
    (G.induce {v | Sum.elim (fun i => i ∉ D) (fun _ => True) v}).IsAcyclic ∧
    (∀ i j : Fin m, ¬ G.Adj (Sum.inr i) (Sum.inr j)) ∧
    (∀ j : Fin m, (Finset.univ.filter (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i))).card = 3) ∧
    let ext := fun (S : Finset (Fin m)) (x : Fin k → Fin 3) =>
      let keep : (Fin k ⊕ Fin m) → Prop := Sum.elim (fun _ => True) (fun j => j ∈ S)
      ∃ c : (Fin k ⊕ Fin m) → Fin 3, (∀ i, c (Sum.inl i) = x i) ∧
        ∀ v w, keep v → keep w → G.Adj v w → c v ≠ c w
    (∃ x, ext Finset.univ x) ∧
    ∀ S T : Finset (Fin m),
      (∀ x, ext S x → ext T x) ↔
      ∀ i : Fin u, (∃ j ∈ T, A i j = true) → ∃ j ∈ S, A i j = true) := by
  intro u m d A hu
  rcases PEqualNP.Outside.L_pcx_492.main_thm u m d A hu with
    ⟨k, G, D, hk, hD, hAc, hInd, hDeg, hExtAll, hEqv⟩
  refine ⟨k, G, D, hk, hD, hAc, hInd, ?_, hExtAll, hEqv⟩
  intro j
  rw [PEqualNP.Outside.L_pcx_492.filter_card_eq (fun i : Fin k => G.Adj (Sum.inr j) (Sum.inl i)) _ _]
  exact hDeg j
