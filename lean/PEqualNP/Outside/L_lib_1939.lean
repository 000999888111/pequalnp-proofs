import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1939_aux

def blockL : List Nat := [0, 2, 6, 5, 5, 4, 3, 3, 2, 1, 1, 0, 4, 6, 7, 7]

def mateBlock : List Nat := [11, 8, 13, 4, 3, 12, 7, 6, 1, 10, 9, 0, 5, 2, 15, 14]

def ownerBlock : List Nat := [0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9]

def wordVal (t x : Nat) : Nat :=
  if x < 16 * t then 8 * (x / 16) + blockL.getD (x % 16) 0 else 8 * t + (x - 16 * t) / 2

def mateNat (t x : Nat) : Nat :=
  if x < 16 * t then 16 * (x / 16) + mateBlock.getD (x % 16) 0
  else if (x - 16 * t) % 2 = 0 then x + 1 else x - 1

def repNat (t a : Nat) : Nat :=
  if a < 8 * t then
    16 * (a / 8) + [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0
  else 16 * t + 2 * (a - 8 * t)

def edgeNat (t a : Nat) : Nat :=
  if a < 8 * t then
    16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0
  else 16 * t + 2 * (a - 8 * t) + 1

lemma wordVal_lt {t s x : Nat} (hx : x < 2 * (8 * t + s)) : wordVal t x < 8 * t + s := by
  unfold wordVal
  split_ifs with h
  · have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : blockL.getD (x % 16) 0 < 8 := by
      interval_cases (x % 16) <;> decide
    omega
  · omega

lemma mateNat_lt {t s x : Nat} (hx : x < 2 * (8 * t + s)) : mateNat t x < 2 * (8 * t + s) := by
  unfold mateNat
  split_ifs with h1 h2
  · have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    omega
  · omega
  · omega

lemma mateNat_ne (t x : Nat) : mateNat t x ≠ x := by
  unfold mateNat
  split_ifs with h1 h2
  · have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hdiv : x = 16 * (x / 16) + x % 16 := (Nat.div_add_mod x 16).symm
    have hne : mateBlock.getD (x % 16) 0 ≠ x % 16 := by
      interval_cases (x % 16) <;> decide
    omega
  · omega
  · omega

lemma wordVal_mateNat (t x : Nat) : wordVal t (mateNat t x) = wordVal t x := by
  unfold wordVal mateNat
  split_ifs with h1 h2 h3 h4 h5
  · have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    have hq : (16 * (x / 16) + mateBlock.getD (x % 16) 0) / 16 = x / 16 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
    have hm : (16 * (x / 16) + mateBlock.getD (x % 16) 0) % 16 = mateBlock.getD (x % 16) 0 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hq, hm]
    have hblk : blockL.getD (mateBlock.getD (x % 16) 0) 0 = blockL.getD (x % 16) 0 := by
      interval_cases (x % 16) <;> decide
    rw [hblk]
  · exfalso
    have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    omega
  · omega
  · omega
  · omega
  · omega

lemma mateNat_mateNat (t x : Nat) : mateNat t (mateNat t x) = x := by
  unfold mateNat
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    have hq : (16 * (x / 16) + mateBlock.getD (x % 16) 0) / 16 = x / 16 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
    have hm : (16 * (x / 16) + mateBlock.getD (x % 16) 0) % 16 = mateBlock.getD (x % 16) 0 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hq, hm]
    have hblk : mateBlock.getD (mateBlock.getD (x % 16) 0) 0 = x % 16 := by
      interval_cases (x % 16) <;> decide
    rw [hblk]
    exact Nat.div_add_mod x 16
  · exfalso
    have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    omega
  · exfalso
    have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hb : mateBlock.getD (x % 16) 0 < 16 := by
      interval_cases (x % 16) <;> decide
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

lemma eq_or_eq_mateNat {t x y : Nat} (h : wordVal t y = wordVal t x) :
    y = x ∨ y = mateNat t x := by
  unfold wordVal at h
  unfold mateNat
  by_cases hx : x < 16 * t <;> by_cases hy : y < 16 * t
  · simp only [hx, hy, ite_true] at h ⊢
    have hyr : y % 16 < 16 := Nat.mod_lt y (by omega)
    have hxr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hby : blockL.getD (y % 16) 0 < 8 := by interval_cases (y % 16) <;> decide
    have hbx : blockL.getD (x % 16) 0 < 8 := by interval_cases (x % 16) <;> decide
    have hq : y / 16 = x / 16 := by omega
    have hb : blockL.getD (y % 16) 0 = blockL.getD (x % 16) 0 := by omega
    have hdiv_x : x = 16 * (x / 16) + x % 16 := (Nat.div_add_mod x 16).symm
    have hdiv_y : y = 16 * (y / 16) + y % 16 := (Nat.div_add_mod y 16).symm
    have hrem : y % 16 = x % 16 ∨ y % 16 = mateBlock.getD (x % 16) 0 := by
      have hall : ∀ i < 16, ∀ j < 16, blockL.getD j 0 = blockL.getD i 0 →
          j = i ∨ j = mateBlock.getD i 0 := by decide
      exact hall (x % 16) hxr (y % 16) hyr hb
    omega
  · simp only [hx, hy, ite_true, ite_false] at h
    exfalso
    have hqx : x / 16 < t := by omega
    have hxr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hbx : blockL.getD (x % 16) 0 < 8 := by interval_cases (x % 16) <;> decide
    omega
  · simp only [hx, hy, ite_true, ite_false] at h
    exfalso
    have hqy : y / 16 < t := by omega
    have hyr : y % 16 < 16 := Nat.mod_lt y (by omega)
    have hby : blockL.getD (y % 16) 0 < 8 := by interval_cases (y % 16) <;> decide
    omega
  · simp only [hx, hy, ite_false] at h ⊢
    split_ifs <;> omega

lemma repNat_lt {t s a : Nat} (ha : a < 8 * t + s) : repNat t a < 2 * (8 * t + s) := by
  unfold repNat
  split_ifs with h
  · have hq : a / 8 < t := by omega
    have hr : a % 8 < 8 := Nat.mod_lt a (by omega)
    have hb : [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0 < 16 := by
      interval_cases (a % 8) <;> decide
    omega
  · omega

lemma wordVal_repNat (t a : Nat) : wordVal t (repNat t a) = a := by
  unfold wordVal repNat
  split_ifs with h1 h2
  · have hr : a % 8 < 8 := Nat.mod_lt a (by omega)
    have hb : [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0 < 16 := by
      interval_cases (a % 8) <;> decide
    have hq : (16 * (a / 8) + [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0) / 16 = a / 8 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
    have hm : (16 * (a / 8) + [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0) % 16 =
        [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hq, hm]
    have hblk : blockL.getD ([0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0) 0 = a % 8 := by
      interval_cases (a % 8) <;> decide
    rw [hblk]
    exact Nat.div_add_mod a 8
  · exfalso
    have hq : a / 8 < t := by omega
    have hr : a % 8 < 8 := Nat.mod_lt a (by omega)
    have hb : [0, 9, 1, 6, 5, 3, 2, 14].getD (a % 8) 0 < 16 := by
      interval_cases (a % 8) <;> decide
    omega
  · omega
  · omega

lemma edgeNat_lt {t s a : Nat} (ha : a + 1 < 8 * t + s) : edgeNat t a + 1 < 2 * (8 * t + s) := by
  unfold edgeNat
  split_ifs with h
  · have hr : a % 8 < 8 := Nat.mod_lt a (by omega)
    have hdiv : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
    have hq : a / 8 < t := by omega
    by_cases hr7 : a % 8 = 7
    · rw [hr7]
      have hget : [10, 8, 7, 5, 4, 2, 13, 15].getD 7 0 = 15 := rfl
      rw [hget]
      omega
    · have hb : [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 < 14 := by
        have hall : ∀ r < 7, [10, 8, 7, 5, 4, 2, 13, 15].getD r 0 < 14 := by decide
        exact hall (a % 8) (by omega)
      omega
  · omega

lemma wordVal_edgeNat {t s a : Nat} (_ha : a + 1 < 8 * t + s) :
    (wordVal t (edgeNat t a) = a ∧ wordVal t (edgeNat t a + 1) = a + 1) ∨
      (wordVal t (edgeNat t a) = a + 1 ∧ wordVal t (edgeNat t a + 1) = a) := by
  unfold edgeNat
  split_ifs with h
  · have hr : a % 8 < 8 := Nat.mod_lt a (by omega)
    have hdiv : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
    have hq : a / 8 < t := by omega
    by_cases hr7 : a % 8 = 7
    · left
      rw [hr7]
      have hget : [10, 8, 7, 5, 4, 2, 13, 15].getD 7 0 = 15 := rfl
      rw [hget]
      constructor
      · unfold wordVal
        have hlt : 16 * (a / 8) + 15 < 16 * t := by omega
        simp only [hlt, ite_true]
        have h1 : (16 * (a / 8) + 15) / 16 = a / 8 := by
          rw [Nat.mul_add_div (by omega)]; simp
        have h2 : (16 * (a / 8) + 15) % 16 = 15 := by
          rw [Nat.mul_add_mod]
        rw [h1, h2]
        have h15 : blockL.getD 15 0 = 7 := rfl
        rw [h15]
        omega
      · unfold wordVal
        have hsum : 16 * (a / 8) + 15 + 1 = 16 * (a / 8 + 1) := by omega
        rw [hsum]
        split_ifs with hlt2
        · have h1 : (16 * (a / 8 + 1)) / 16 = a / 8 + 1 := Nat.mul_div_right _ (by omega)
          have h2 : (16 * (a / 8 + 1)) % 16 = 0 := Nat.mul_mod_right 16 _
          rw [h1, h2]
          have h0 : blockL.getD 0 0 = 0 := rfl
          rw [h0]
          omega
        · omega
    · have hb : [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1 < 16 := by
        have hall : ∀ r < 7, [10, 8, 7, 5, 4, 2, 13, 15].getD r 0 + 1 < 16 := by decide
        exact hall (a % 8) (by omega)
      have hb0 : [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 < 16 := by omega
      have hlt1 : 16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 < 16 * t := by omega
      have hlt2 : 16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1 < 16 * t := by omega
      have hsum : 16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1 =
          16 * (a / 8) + ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1) := by omega
      unfold wordVal
      simp only [hlt1, hlt2, ite_true]
      rw [hsum]
      have hd1 : (16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0) / 16 = a / 8 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb0, Nat.add_zero]
      have hm1 : (16 * (a / 8) + [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0) % 16 =
          [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb0]
      have hd2 : (16 * (a / 8) + ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1)) / 16 = a / 8 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hm2 : (16 * (a / 8) + ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1)) % 16 =
          [10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hd1, hm1, hd2, hm2]
      have hcases : (blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0) 0 = a % 8 ∧
          blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1) 0 = a % 8 + 1) ∨
        (blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0) 0 = a % 8 + 1 ∧
          blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD (a % 8) 0 + 1) 0 = a % 8) := by
        have hall : ∀ r < 7,
            (blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD r 0) 0 = r ∧
              blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD r 0 + 1) 0 = r + 1) ∨
            (blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD r 0) 0 = r + 1 ∧
              blockL.getD ([10, 8, 7, 5, 4, 2, 13, 15].getD r 0 + 1) 0 = r) := by decide
        exact hall (a % 8) (by omega)
      rcases hcases with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · left; omega
      · right; omega
  · left
    unfold wordVal
    have hge1 : ¬ (16 * t + 2 * (a - 8 * t) + 1 < 16 * t) := by omega
    have hge2 : ¬ (16 * t + 2 * (a - 8 * t) + 1 + 1 < 16 * t) := by omega
    simp only [hge1, hge2, ite_false]
    omega

abbrev N (t s : Nat) := 2 * (8 * t + s)

def tposBlock (t s q r : Nat) (hq : q < t) : Finset (Fin (N t s)) :=
  match r with
  | 0 => {⟨16 * q + 0, by unfold N; omega⟩, ⟨16 * q + 1, by unfold N; omega⟩}
  | 1 => {⟨16 * q + 2, by unfold N; omega⟩, ⟨16 * q + 3, by unfold N; omega⟩}
  | 2 => {⟨16 * q + 4, by unfold N; omega⟩, ⟨16 * q + 5, by unfold N; omega⟩}
  | 3 => {⟨16 * q + 6, by unfold N; omega⟩}
  | 4 => {⟨16 * q + 7, by unfold N; omega⟩, ⟨16 * q + 8, by unfold N; omega⟩}
  | 5 => {⟨16 * q + 9, by unfold N; omega⟩}
  | 6 => {⟨16 * q + 10, by unfold N; omega⟩, ⟨16 * q + 11, by unfold N; omega⟩}
  | 7 => {⟨16 * q + 12, by unfold N; omega⟩}
  | 8 => {⟨16 * q + 13, by unfold N; omega⟩, ⟨16 * q + 14, by unfold N; omega⟩}
  | _ =>
    if hlast : q + 1 < t ∨ s = 0 then {⟨16 * q + 15, by unfold N; omega⟩}
    else {⟨16 * q + 15, by unfold N; omega⟩, ⟨16 * t, by unfold N; omega⟩}

def tposSet (t s j : Nat) : Finset (Fin (N t s)) :=
  if hj1 : j < 10 * t then tposBlock t s (j / 10) (j % 10) (by omega)
  else if hj2 : j < 10 * t + s then
    let k := j - 10 * t
    if hk : k + 1 < s then
      {⟨16 * t + 2 * k + 1, by unfold N; omega⟩, ⟨16 * t + 2 * k + 2, by unfold N; omega⟩}
    else {⟨16 * t + 2 * s - 1, by unfold N; omega⟩}
  else ∅

def tposOwner (t x : Nat) : Nat :=
  if x < 16 * t then 10 * (x / 16) + ownerBlock.getD (x % 16) 0
  else if x = 16 * t then 10 * t - 1
  else 10 * t + (x - 16 * t - 1) / 2

lemma tposOwner_lt {t s x : Nat} (ht : 0 < t) (hx : x < N t s) :
    tposOwner t x < 10 * t + s := by
  unfold N at hx
  unfold tposOwner
  split_ifs with h1 h2
  · have hq : x / 16 < t := by omega
    have hr : x % 16 < 16 := Nat.mod_lt x (by omega)
    have hob : ownerBlock.getD (x % 16) 0 < 10 := by
      have hall : ∀ r < 16, ownerBlock.getD r 0 < 10 := by decide
      exact hall (x % 16) hr
    omega
  · omega
  · omega

lemma mem_tposSet_iff {t s : Nat} (ht : 0 < t) (x : Fin (N t s)) (j : Nat) :
    x ∈ tposSet t s j ↔ j = tposOwner t x.val := by
  have hx := x.isLt
  unfold N at hx
  constructor
  · intro hmem
    unfold tposSet at hmem
    by_cases hj1 : j < 10 * t
    · rw [dite_eq_left_of_eq_true (eq_true hj1)] at hmem
      have hdiv : j = 10 * (j / 10) + j % 10 := (Nat.div_add_mod j 10).symm
      have hr10 : j % 10 < 10 := Nat.mod_lt j (by omega)
      have hq : j / 10 < t := by omega
      unfold tposBlock at hmem
      interval_cases hrm : j % 10
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 0 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 0 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 1 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 1 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 2 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 2 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 3 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 3 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 4 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 4 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 5 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 5 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · have hv : x.val = 16 * (j / 10) + 6 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
        have hd : x.val / 16 = j / 10 := by omega
        have hm1 : x.val % 16 = 6 := by omega
        rw [hd, hm1]; simp [ownerBlock]; omega
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 7 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 7 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 8 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 8 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · have hv : x.val = 16 * (j / 10) + 9 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
        have hd : x.val / 16 = j / 10 := by omega
        have hm1 : x.val % 16 = 9 := by omega
        rw [hd, hm1]; simp [ownerBlock]; omega
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 10 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 10 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 11 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 11 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · have hv : x.val = 16 * (j / 10) + 12 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
        have hd : x.val / 16 = j / 10 := by omega
        have hm1 : x.val % 16 = 12 := by omega
        rw [hd, hm1]; simp [ownerBlock]; omega
      · rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv : x.val = 16 * (j / 10) + 13 := congrArg Fin.val h1
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 13 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · have hv : x.val = 16 * (j / 10) + 14 := congrArg Fin.val (Finset.mem_singleton.mp h2)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 14 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
      · by_cases hlast : j / 10 + 1 < t ∨ s = 0
        · rw [dite_eq_left_of_eq_true (eq_true hlast)] at hmem
          have hv : x.val = 16 * (j / 10) + 15 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
          have hd : x.val / 16 = j / 10 := by omega
          have hm1 : x.val % 16 = 15 := by omega
          rw [hd, hm1]; simp [ownerBlock]; omega
        · rw [dite_eq_right_of_eq_false (eq_false hlast)] at hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · have hv : x.val = 16 * (j / 10) + 15 := congrArg Fin.val h1
            unfold tposOwner; simp only [show x.val < 16 * t by omega, ite_true]
            have hd : x.val / 16 = j / 10 := by omega
            have hm1 : x.val % 16 = 15 := by omega
            rw [hd, hm1]; simp [ownerBlock]; omega
          · have hv : x.val = 16 * t := congrArg Fin.val (Finset.mem_singleton.mp h2)
            unfold tposOwner
            rw [hv]
            simp only [Nat.lt_irrefl, ite_false, ite_true]
            omega
    · rw [dite_eq_right_of_eq_false (eq_false hj1)] at hmem
      by_cases hj2 : j < 10 * t + s
      · rw [dite_eq_left_of_eq_true (eq_true hj2)] at hmem
        by_cases hk : j - 10 * t + 1 < s
        · rw [dite_eq_left_of_eq_true (eq_true hk)] at hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · have hv : x.val = 16 * t + 2 * (j - 10 * t) + 1 := congrArg Fin.val h1
            unfold tposOwner
            simp only [show ¬ (x.val < 16 * t) by omega, show ¬ (x.val = 16 * t) by omega, ite_false]
            omega
          · have hv : x.val = 16 * t + 2 * (j - 10 * t) + 2 := congrArg Fin.val (Finset.mem_singleton.mp h2)
            unfold tposOwner
            simp only [show ¬ (x.val < 16 * t) by omega, show ¬ (x.val = 16 * t) by omega, ite_false]
            omega
        · rw [dite_eq_right_of_eq_false (eq_false hk)] at hmem
          have hv : x.val = 16 * t + 2 * s - 1 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          unfold tposOwner
          simp only [show ¬ (x.val < 16 * t) by omega, show ¬ (x.val = 16 * t) by omega, ite_false]
          omega
      · rw [dite_eq_right_of_eq_false (eq_false hj2)] at hmem
        exact absurd hmem (Finset.notMem_empty _)
  · rintro rfl
    unfold tposOwner
    by_cases hx1 : x.val < 16 * t
    · simp only [hx1, ite_true]
      have hq : x.val / 16 < t := by omega
      have hdiv : x.val = 16 * (x.val / 16) + x.val % 16 := (Nat.div_add_mod x.val 16).symm
      have hr : x.val % 16 < 16 := Nat.mod_lt x.val (by omega)
      have hob : ownerBlock.getD (x.val % 16) 0 < 10 := by
        have hall : ∀ r < 16, ownerBlock.getD r 0 < 10 := by decide
        exact hall (x.val % 16) hr
      unfold tposSet
      rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      have hd : (10 * (x.val / 16) + ownerBlock.getD (x.val % 16) 0) / 10 = x.val / 16 := by omega
      have hm1 : (10 * (x.val / 16) + ownerBlock.getD (x.val % 16) 0) % 10 = ownerBlock.getD (x.val % 16) 0 := by omega
      simp only [hd, hm1]
      change x ∈ tposBlock t s (x.val / 16) (ownerBlock.getD (x.val % 16) 0) hq
      clear hob hd hm1
      interval_cases hrm : x.val % 16
      all_goals
        dsimp [ownerBlock, List.getD, tposBlock]
      all_goals
        first
        | (exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by omega))))
        | (exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega))))
        | (exact Finset.mem_singleton.mpr (Fin.ext (by omega)))
        | (by_cases hlast : x.val / 16 + 1 < t ∨ s = 0
           · rw [dite_eq_left_of_eq_true (eq_true hlast)]
             exact Finset.mem_singleton.mpr (Fin.ext (by omega))
           · rw [dite_eq_right_of_eq_false (eq_false hlast)]
             exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega))))
    · simp only [hx1, ite_false]
      by_cases hx2 : x.val = 16 * t
      · simp only [hx2, ite_true]
        unfold tposSet
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        have hd : (10 * t - 1) / 10 = t - 1 := by omega
        have hm1 : (10 * t - 1) % 10 = 9 := by omega
        simp only [hd, hm1, tposBlock]
        rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hx2))
      · simp only [hx2, ite_false]
        unfold tposSet
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega))]
        by_cases hk : 10 * t + (x.val - 16 * t - 1) / 2 - 10 * t + 1 < s
        · rw [dite_eq_left_of_eq_true (eq_true hk)]
          by_cases hp : (x.val - 16 * t - 1) % 2 = 0
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp only; omega)))
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega)))
        · rw [dite_eq_right_of_eq_false (eq_false hk)]
          exact Finset.mem_singleton.mpr (Fin.ext (by dsimp only; omega))

lemma tposSet_shape {t s : Nat} (j : Nat) :
    (tposSet t s j).card ≤ 1 ∨
      ∃ x y : Fin (N t s), y.val = (x.val + 1) % N t s ∧ tposSet t s j = {x, y} := by
  unfold tposSet
  by_cases hj1 : j < 10 * t
  · rw [dite_eq_left_of_eq_true (eq_true hj1)]
    unfold tposBlock
    have hr : j % 10 < 10 := Nat.mod_lt j (by omega)
    interval_cases hrm : j % 10
    all_goals
      first
      | (left; simp; done)
      | (right; refine ⟨_, _, (Nat.mod_eq_of_lt (by unfold N; omega)).symm, rfl⟩)
      | (by_cases hlast : j / 10 + 1 < t ∨ s = 0
         · rw [dite_eq_left_of_eq_true (eq_true hlast)]; left; simp
         · rw [dite_eq_right_of_eq_false (eq_false hlast)]
           right
           refine ⟨⟨16 * (j / 10) + 15, by unfold N; omega⟩, ⟨16 * t, by unfold N; omega⟩, ?_, rfl⟩
           have hsum : 16 * (j / 10) + 15 + 1 = 16 * t := by omega
           rw [hsum, Nat.mod_eq_of_lt (by unfold N; omega)])
  · rw [dite_eq_right_of_eq_false (eq_false hj1)]
    by_cases hj2 : j < 10 * t + s
    · rw [dite_eq_left_of_eq_true (eq_true hj2)]
      by_cases hk : j - 10 * t + 1 < s
      · rw [dite_eq_left_of_eq_true (eq_true hk)]
        right
        refine ⟨_, _, (Nat.mod_eq_of_lt (by unfold N; omega)).symm, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hk)]; left; simp
    · rw [dite_eq_right_of_eq_false (eq_false hj2)]; left; simp

lemma tposSet_blk_eq {t s q r : Nat} (hq : q < t) (hr : r < 9) :
    tposSet t s (10 * q + r) = tposBlock t s q r hq := by
  unfold tposSet
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  have hd : (10 * q + r) / 10 = q := by omega
  have hm1 : (10 * q + r) % 10 = r := by omega
  simp only [hd, hm1]

section Fixed

open scoped Classical

variable {t s : Nat} (hm : 0 < 8 * t + s)

def wordF (t s : Nat) (x : Fin (N t s)) : Nat := wordVal t x.val

def mateF (x : Fin (N t s)) : Fin (N t s) :=
  ⟨mateNat t x.val, mateNat_lt x.isLt⟩

def repF (a : Fin (8 * t + s)) : Fin (N t s) :=
  ⟨repNat t a.val, repNat_lt a.isLt⟩

def succF (x : Fin (N t s)) : Fin (N t s) :=
  ⟨(x.val + 1) % N t s, Nat.mod_lt _ (by unfold N; omega)⟩

lemma succF_ne_self (x : Fin (N t s)) : succF hm x ≠ x := by
  intro h
  have hv : (x.val + 1) % N t s = x.val := congrArg Fin.val h
  have hx := x.isLt
  unfold N at *
  by_cases hlt : x.val + 1 < 2 * (8 * t + s)
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : x.val + 1 = 2 * (8 * t + s) := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma succF_inj : Function.Injective (succF hm) := by
  intro x y h
  have hv : (x.val + 1) % N t s = (y.val + 1) % N t s := congrArg Fin.val h
  have hx := x.isLt
  have hy := y.isLt
  unfold N at *
  apply Fin.ext
  by_cases h1 : x.val + 1 < 2 * (8 * t + s) <;> by_cases h2 : y.val + 1 < 2 * (8 * t + s)
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · have hy_eq : y.val + 1 = 2 * (8 * t + s) := by omega
    rw [Nat.mod_eq_of_lt h1, hy_eq, Nat.mod_self] at hv; omega
  · have hx_eq : x.val + 1 = 2 * (8 * t + s) := by omega
    rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · omega

def liftF (t s : Nat) (F : Finset (Fin (8 * t + s))) : Finset (Fin (N t s)) :=
  Finset.univ.filter (fun x => ⟨wordVal t x.val, wordVal_lt x.isLt⟩ ∈ F)

lemma card_liftF (F : Finset (Fin (8 * t + s))) : (liftF t s F).card = 2 * F.card := by
  have hbi : liftF t s F = F.biUnion (fun a => ({repF a, mateF (repF a)} : Finset (Fin (N t s)))) := by
    ext x
    simp only [liftF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      refine ⟨⟨wordVal t x.val, wordVal_lt x.isLt⟩, hx, ?_⟩
      have hw : wordVal t x.val = wordVal t (repNat t (wordVal t x.val)) :=
        (wordVal_repNat t (wordVal t x.val)).symm
      rcases eq_or_eq_mateNat hw with h1 | h2
      · left; exact Fin.ext h1
      · right; exact Fin.ext h2
    · rintro ⟨a, ha, rfl | rfl⟩
      · have h1 : (⟨wordVal t (repF a).val, wordVal_lt (repF a).isLt⟩ : Fin (8 * t + s)) = a := by
          apply Fin.ext; exact wordVal_repNat t a.val
        rwa [h1]
      · have h1 : (⟨wordVal t (mateF (repF a)).val, wordVal_lt (mateF (repF a)).isLt⟩ : Fin (8 * t + s)) = a := by
          apply Fin.ext
          change wordVal t (mateNat t (repNat t a.val)) = a.val
          rw [wordVal_mateNat, wordVal_repNat]
        rwa [h1]
  rw [hbi, Finset.card_biUnion]
  · have hpair : ∀ a : Fin (8 * t + s),
        ({repF a, mateF (repF a)} : Finset (Fin (N t s))).card = 2 := by
      intro a
      apply Finset.card_pair
      intro heq
      exact mateNat_ne t (repNat t a.val) (congrArg Fin.val heq).symm
    simp [hpair, mul_comm]
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
    have hwa : wordVal t x.val = a.val := by
      rcases hxa with rfl | rfl
      · exact wordVal_repNat t a.val
      · change wordVal t (mateNat t (repNat t a.val)) = a.val
        rw [wordVal_mateNat, wordVal_repNat]
    have hwb : wordVal t x.val = b.val := by
      rcases hxb with rfl | rfl
      · exact wordVal_repNat t b.val
      · change wordVal t (mateNat t (repNat t b.val)) = b.val
        rw [wordVal_mateNat, wordVal_repNat]
    exact hab (Fin.ext (hwa.symm.trans hwb))

def worksF (t s h : Nat) (P : Fin h → Finset (Fin (N t s))) : Prop :=
  (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (N t s), y.val = (x.val + 1) % N t s ∧ P j = {x, y}) ∧
  ∀ (U : Finset (Fin (N t s))) (π ρ : Equiv.Perm (Fin (N t s))),
    (∀ i, wordF t s (π i) = wordF t s i) → (∀ i, wordF t s (ρ i) = wordF t s i) →
    let A := U.image (fun i => π i)
    let B := U.image (fun i => ρ i)
    A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
      (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card

def onceF (t s h : Nat) (P : Fin h → Finset (Fin (N t s))) : Prop :=
  ∀ x : Fin (N t s), (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1

lemma realize_liftF (F : Finset (Fin (8 * t + s))) (hF : F.Nonempty) :
    ∃ (U : Finset (Fin (N t s))) (π ρ : Equiv.Perm (Fin (N t s))),
      (∀ i, wordF t s (π i) = wordF t s i) ∧ (∀ i, wordF t s (ρ i) = wordF t s i) ∧
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) ∧
      ∀ C : Finset (Fin (N t s)),
        ((U.image (fun i => π i) ∩ C).card % 2 ≠ (U.image (fun i => ρ i) ∩ C).card % 2) ↔
          (liftF t s F ∩ C).card % 2 = 1 := by
  let U : Finset (Fin (N t s)) := F.image repF
  let π : Equiv.Perm (Fin (N t s)) := Equiv.refl _
  let fρ : Fin (N t s) → Fin (N t s) := fun x =>
    if (⟨wordVal t x.val, wordVal_lt x.isLt⟩ : Fin (8 * t + s)) ∈ F then mateF x else x
  have hfρ_inv : Function.Involutive fρ := by
    intro x
    simp only [fρ]
    by_cases hx : (⟨wordVal t x.val, wordVal_lt x.isLt⟩ : Fin (8 * t + s)) ∈ F
    · have hwm : (⟨wordVal t (mateF x).val, wordVal_lt (mateF x).isLt⟩ : Fin (8 * t + s)) =
          ⟨wordVal t x.val, wordVal_lt x.isLt⟩ := Fin.ext (wordVal_mateNat t x.val)
      simp only [hx, ite_true, hwm]
      exact Fin.ext (mateNat_mateNat t x.val)
    · simp only [hx, ite_false]
  let ρ : Equiv.Perm (Fin (N t s)) := hfρ_inv.toPerm fρ
  have hπ : ∀ i, wordF t s (π i) = wordF t s i := fun _ => rfl
  have hρ : ∀ i, wordF t s (ρ i) = wordF t s i := by
    intro i
    change wordVal t (fρ i).val = wordVal t i.val
    simp only [fρ]
    split_ifs
    · exact wordVal_mateNat t i.val
    · rfl
  have hA : U.image (fun i => π i) = U := by ext x; simp [π]
  have hB : U.image (fun i => ρ i) = F.image (fun a => mateF (repF a)) := by
    ext x
    simp only [Finset.mem_image, U]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      change mateF (repF a) = fρ (repF a)
      have hw : (⟨wordVal t (repF a).val, wordVal_lt (repF a).isLt⟩ : Fin (8 * t + s)) = a :=
        Fin.ext (wordVal_repNat t a.val)
      simp only [fρ, hw, ha, ite_true]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨repF a, ⟨a, ha, rfl⟩, ?_⟩
      change fρ (repF a) = mateF (repF a)
      have hw : (⟨wordVal t (repF a).val, wordVal_lt (repF a).isLt⟩ : Fin (8 * t + s)) = a :=
        Fin.ext (wordVal_repNat t a.val)
      simp only [fρ, hw, ha, ite_true]
  have hdisj : Disjoint (U.image (fun i => π i)) (U.image (fun i => ρ i)) := by
    rw [hA, hB, Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, _, hxb⟩ := Finset.mem_image.mp hxB
    have hab : b = a := by
      apply Fin.ext
      have := congrArg (wordF t s) hxb
      change wordVal t (mateNat t (repNat t b.val)) = wordVal t (repNat t a.val) at this
      rwa [wordVal_mateNat, wordVal_repNat, wordVal_repNat] at this
    subst hab
    exact mateNat_ne t (repNat t b.val) (congrArg Fin.val hxb)
  have hunion : U.image (fun i => π i) ∪ U.image (fun i => ρ i) = liftF t s F := by
    rw [hA, hB]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, liftF, Finset.mem_filter, Finset.mem_univ, true_and, U]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · have hw : (⟨wordVal t (repF a).val, wordVal_lt (repF a).isLt⟩ : Fin (8 * t + s)) = a :=
          Fin.ext (wordVal_repNat t a.val)
        rwa [hw]
      · have hw : (⟨wordVal t (mateF (repF a)).val, wordVal_lt (mateF (repF a)).isLt⟩ : Fin (8 * t + s)) = a := by
          apply Fin.ext; change wordVal t (mateNat t (repNat t a.val)) = a.val
          rw [wordVal_mateNat, wordVal_repNat]
        rwa [hw]
    · intro hxF
      let a : Fin (8 * t + s) := ⟨wordVal t x.val, wordVal_lt x.isLt⟩
      have hw : wordVal t x.val = wordVal t (repNat t a.val) := (wordVal_repNat t a.val).symm
      rcases eq_or_eq_mateNat hw with h1 | h2
      · exact Or.inl ⟨a, hxF, Fin.ext h1.symm⟩
      · exact Or.inr ⟨a, hxF, Fin.ext h2.symm⟩
  have hne : U.image (fun i => π i) ≠ U.image (fun i => ρ i) := by
    obtain ⟨a, ha⟩ := hF
    intro heq
    have hmem : repF a ∈ U.image (fun i => π i) := by
      rw [hA]; exact Finset.mem_image_of_mem _ ha
    exact Finset.disjoint_left.mp hdisj hmem (heq ▸ hmem)
  refine ⟨U, π, ρ, hπ, hρ, hne, ?_⟩
  intro C
  have hdC : Disjoint (U.image (fun i => π i) ∩ C) (U.image (fun i => ρ i) ∩ C) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have huC : (U.image (fun i => π i) ∩ C) ∪ (U.image (fun i => ρ i) ∩ C) = liftF t s F ∩ C := by
    rw [← Finset.union_inter_distrib_right, hunion]
  have hsum := Finset.card_union_of_disjoint hdC
  rw [huC] at hsum
  omega

lemma symmDiff_eq_liftF (U : Finset (Fin (N t s))) (π ρ : Equiv.Perm (Fin (N t s)))
    (hπ : ∀ i, wordF t s (π i) = wordF t s i) (hρ : ∀ i, wordF t s (ρ i) = wordF t s i)
    (hne : U.image (fun i => π i) ≠ U.image (fun i => ρ i)) :
    ∃ F : Finset (Fin (8 * t + s)), F.Nonempty ∧
      ∀ C : Finset (Fin (N t s)),
        ((U.image (fun i => π i) ∩ C).card % 2 ≠ (U.image (fun i => ρ i) ∩ C).card % 2) ↔
          (liftF t s F ∩ C).card % 2 = 1 := by
  let A := U.image (fun i => π i)
  let B := U.image (fun i => ρ i)
  let F := Finset.univ.filter (fun a : Fin (8 * t + s) =>
    ∃ x : Fin (N t s), wordVal t x.val = a.val ∧ ((x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)))
  have hpair_mem : ∀ x : Fin (N t s), (x ∈ A ∧ x ∉ B) → mateF x ∈ B ∧ mateF x ∉ A := by
    intro x ⟨hxA, hxB⟩
    obtain ⟨u, huU, huπ⟩ := Finset.mem_image.mp hxA
    have huw : wordVal t u.val = wordVal t x.val := by
      have := hπ u; rw [huπ] at this; exact this.symm
    have hnot_both : ¬ (x ∈ U ∧ mateF x ∈ U) := by
      rintro ⟨hxU, hmU⟩
      have hρinv : wordVal t (ρ.symm x).val = wordVal t x.val := by
        have := hρ (ρ.symm x); simpa [wordF] using this.symm
      rcases eq_or_eq_mateNat hρinv with h1 | h2
      · exact hxB (Finset.mem_image.mpr ⟨ρ.symm x, (Fin.ext h1 : ρ.symm x = x).symm ▸ hxU, by simp⟩)
      · exact hxB (Finset.mem_image.mpr ⟨ρ.symm x, (Fin.ext h2 : ρ.symm x = mateF x).symm ▸ hmU, by simp⟩)
    have hρu : ρ u = mateF x := by
      have hw : wordVal t (ρ u).val = wordVal t x.val := (hρ u).trans huw
      rcases eq_or_eq_mateNat hw with h1 | h2
      · exact absurd (Finset.mem_image.mpr ⟨u, huU, Fin.ext h1⟩) hxB
      · exact Fin.ext h2
    have hmB : mateF x ∈ B := Finset.mem_image.mpr ⟨u, huU, hρu⟩
    have hmA : mateF x ∉ A := by
      intro hmA
      obtain ⟨v, hvU, hvπ⟩ := Finset.mem_image.mp hmA
      have huv : u ≠ v := by
        intro heq; subst heq
        exact mateNat_ne t x.val (congrArg Fin.val (hvπ.symm.trans huπ))
      have hvw : wordVal t v.val = wordVal t x.val := by
        have := hπ v; rw [hvπ] at this; exact this.symm.trans (wordVal_mateNat t x.val)
      rcases eq_or_eq_mateNat huw with hu1 | hu2 <;> rcases eq_or_eq_mateNat hvw with hv1 | hv2
      · exact huv (Fin.ext (hu1.trans hv1.symm))
      · exact hnot_both ⟨(Fin.ext hu1 : u = x) ▸ huU, (Fin.ext hv2 : v = mateF x) ▸ hvU⟩
      · exact hnot_both ⟨(Fin.ext hv1 : v = x) ▸ hvU, (Fin.ext hu2 : u = mateF x) ▸ huU⟩
      · exact huv (Fin.ext (hu2.trans hv2.symm))
    exact ⟨hmB, hmA⟩
  have hpair_mem' : ∀ x : Fin (N t s), (x ∈ B ∧ x ∉ A) → mateF x ∈ A ∧ mateF x ∉ B := by
    intro x ⟨hxB, hxA⟩
    obtain ⟨u, huU, huρ⟩ := Finset.mem_image.mp hxB
    have huw : wordVal t u.val = wordVal t x.val := by
      have := hρ u; rw [huρ] at this; exact this.symm
    have hnot_both : ¬ (x ∈ U ∧ mateF x ∈ U) := by
      rintro ⟨hxU, hmU⟩
      have hπinv : wordVal t (π.symm x).val = wordVal t x.val := by
        have := hπ (π.symm x); simpa [wordF] using this.symm
      rcases eq_or_eq_mateNat hπinv with h1 | h2
      · exact hxA (Finset.mem_image.mpr ⟨π.symm x, (Fin.ext h1 : π.symm x = x).symm ▸ hxU, by simp⟩)
      · exact hxA (Finset.mem_image.mpr ⟨π.symm x, (Fin.ext h2 : π.symm x = mateF x).symm ▸ hmU, by simp⟩)
    have hπu : π u = mateF x := by
      have hw : wordVal t (π u).val = wordVal t x.val := (hπ u).trans huw
      rcases eq_or_eq_mateNat hw with h1 | h2
      · exact absurd (Finset.mem_image.mpr ⟨u, huU, Fin.ext h1⟩) hxA
      · exact Fin.ext h2
    have hmA : mateF x ∈ A := Finset.mem_image.mpr ⟨u, huU, hπu⟩
    have hmB : mateF x ∉ B := by
      intro hmB
      obtain ⟨v, hvU, hvρ⟩ := Finset.mem_image.mp hmB
      have huv : u ≠ v := by
        intro heq; subst heq
        exact mateNat_ne t x.val (congrArg Fin.val (hvρ.symm.trans huρ))
      have hvw : wordVal t v.val = wordVal t x.val := by
        have := hρ v; rw [hvρ] at this; exact this.symm.trans (wordVal_mateNat t x.val)
      rcases eq_or_eq_mateNat huw with hu1 | hu2 <;> rcases eq_or_eq_mateNat hvw with hv1 | hv2
      · exact huv (Fin.ext (hu1.trans hv1.symm))
      · exact hnot_both ⟨(Fin.ext hu1 : u = x) ▸ huU, (Fin.ext hv2 : v = mateF x) ▸ hvU⟩
      · exact hnot_both ⟨(Fin.ext hv1 : v = x) ▸ hvU, (Fin.ext hu2 : u = mateF x) ▸ huU⟩
      · exact huv (Fin.ext (hu2.trans hv2.symm))
    exact ⟨hmA, hmB⟩
  have hsd : (A \ B) ∪ (B \ A) = liftF t s F := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, liftF, Finset.mem_filter, Finset.mem_univ, true_and, F]
    constructor
    · intro h
      exact ⟨x, rfl, h⟩
    · rintro ⟨y, hyw, hy⟩
      rcases eq_or_eq_mateNat hyw.symm with h1 | h2
      · exact (Fin.ext h1 : x = y) ▸ hy
      · have hxm : x = mateF y := Fin.ext h2
        rw [hxm]
        rcases hy with h1 | h2'
        · exact Or.inr (hpair_mem y h1)
        · exact Or.inl (hpair_mem' y h2')
  have hFne : F.Nonempty := by
    by_contra hemp
    have hF0 : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsd0 : (A \ B) ∪ (B \ A) = ∅ := by
      rw [hsd, hF0]; ext x; simp [liftF]
    apply hne
    ext x
    constructor
    · intro hxA
      by_contra hxB
      have : x ∈ (A \ B) ∪ (B \ A) := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
      rw [hsd0] at this; exact Finset.notMem_empty _ this
    · intro hxB
      by_contra hxA
      have : x ∈ (A \ B) ∪ (B \ A) := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)
      rw [hsd0] at this; exact Finset.notMem_empty _ this
  refine ⟨F, hFne, ?_⟩
  intro C
  have hA_split : A ∩ C = ((A ∩ B) ∩ C) ∪ ((A \ B) ∩ C) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hB_split : B ∩ C = ((A ∩ B) ∩ C) ∪ ((B \ A) ∩ C) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdA : Disjoint ((A ∩ B) ∩ C) ((A \ B) ∩ C) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have hdB : Disjoint ((A ∩ B) ∩ C) ((B \ A) ∩ C) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have hdAB : Disjoint ((A \ B) ∩ C) ((B \ A) ∩ C) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2; tauto
  have huAB : ((A \ B) ∩ C) ∪ ((B \ A) ∩ C) = liftF t s F ∩ C := by
    rw [← Finset.union_inter_distrib_right, hsd]
  have hcA := congrArg Finset.card hA_split
  rw [Finset.card_union_of_disjoint hdA] at hcA
  have hcB := congrArg Finset.card hB_split
  rw [Finset.card_union_of_disjoint hdB] at hcB
  have hcU := Finset.card_union_of_disjoint hdAB
  rw [huAB] at hcU
  dsimp only [A, B] at hcA hcB hcU
  omega

lemma worksF_iff_lift (h : Nat) (P : Fin h → Finset (Fin (N t s))) :
    worksF t s h P ↔
      (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (N t s), y.val = (x.val + 1) % N t s ∧ P j = {x, y}) ∧
      ∀ F : Finset (Fin (8 * t + s)), F.Nonempty →
        2 ≤ (Finset.univ.filter (fun j => (liftF t s F ∩ P j).card % 2 = 1)).card := by
  constructor
  · rintro ⟨hshape, hsep⟩
    refine ⟨hshape, fun F hF => ?_⟩
    obtain ⟨U, π, ρ, hπ, hρ, hne, hiff⟩ := realize_liftF F hF
    have hle := hsep U π ρ hπ hρ hne
    have hfeq : Finset.univ.filter (fun j =>
        (U.image (fun i => π i) ∩ P j).card % 2 ≠ (U.image (fun i => ρ i) ∩ P j).card % 2) =
        Finset.univ.filter (fun j => (liftF t s F ∩ P j).card % 2 = 1) := by
      ext j; simp [hiff]
    rwa [← hfeq]
  · rintro ⟨hshape, hlift⟩
    refine ⟨hshape, fun U π ρ hπ hρ hne => ?_⟩
    obtain ⟨F, hF, hiff⟩ := symmDiff_eq_liftF U π ρ hπ hρ hne
    have hle := hlift F hF
    have hfeq : Finset.univ.filter (fun j =>
        (U.image (fun i => π i) ∩ P j).card % 2 ≠ (U.image (fun i => ρ i) ∩ P j).card % 2) =
        Finset.univ.filter (fun j => (liftF t s F ∩ P j).card % 2 = 1) := by
      ext j; simp [hiff]
    rwa [hfeq]

lemma onceF_unique_idx {h : Nat} {P : Fin h → Finset (Fin (N t s))} (honce : onceF t s h P)
    {x : Fin (N t s)} {j1 j2 : Fin h} (h1 : x ∈ P j1) (h2 : x ∈ P j2) : j1 = j2 := by
  have hle := honce x
  by_contra hne
  have hsub : ({j1, j2} : Finset (Fin h)) ⊆ Finset.univ.filter (fun j => x ∈ P j) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl <;> assumption
  have h2p : ({j1, j2} : Finset (Fin h)).card = 2 := Finset.card_pair hne
  have h2le := Finset.card_le_card hsub
  omega

include hm

lemma part1_iff (h : Nat) :
    (∃ P : Fin h → Finset (Fin (N t s)), worksF t s h P ∧ (∑ j, (P j).card) = 2 * (8 * t + s)) ↔
      8 * t + s + 1 ≤ h := by
  set m := 8 * t + s
  constructor
  · rintro ⟨P, hworks, hsum⟩
    obtain ⟨hshape, hlift⟩ := (worksF_iff_lift h P).mp hworks
    have hcard_le2 : ∀ j : Fin h, (P j).card ≤ 2 := by
      intro j
      rcases hshape j with h1 | ⟨x, y, _, hPj⟩
      · omega
      · rw [hPj]; exact Finset.card_le_two
    have hF : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have h2le := hlift Finset.univ hF
    have hX : liftF t s Finset.univ = Finset.univ := by ext x; simp [liftF]
    rw [hX] at h2le
    let S1 := Finset.univ.filter (fun j : Fin h => (P j).card = 1)
    let S2 := Finset.univ.filter (fun j : Fin h => (P j).card = 2)
    have hS1_eq : Finset.univ.filter (fun j : Fin h => (Finset.univ ∩ P j).card % 2 = 1) = S1 := by
      ext j
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_inter]
      have := hcard_le2 j
      omega
    rw [hS1_eq] at h2le
    have hsum_eq : ∑ j : Fin h, (P j).card = S1.card + 2 * S2.card := by
      have hsplit : ∑ j : Fin h, (P j).card =
          ∑ j : Fin h, ((if (P j).card = 1 then 1 else 0) + 2 * (if (P j).card = 2 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        have := hcard_le2 j
        split_ifs <;> omega
      rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hle_h : S1.card + S2.card ≤ h := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have := Finset.card_le_univ (S1 ∪ S2)
      simpa using this
    omega
  · intro hh
    let P : Fin h → Finset (Fin (N t s)) := fun j =>
      if h0 : j.val = 0 then {repF ⟨0, hm⟩}
      else if h1 : j.val = 1 then {repF ⟨m - 1, by omega⟩}
      else if hlt : j.val < m + 1 then
        let e := edgeNat t (j.val - 2)
        have he1 : e + 1 < N t s := edgeNat_lt (by omega : j.val - 2 + 1 < m)
        {⟨e, by omega⟩, ⟨e + 1, he1⟩}
      else ∅
    refine ⟨P, ?_, ?_⟩
    · rw [worksF_iff_lift]
      constructor
      · intro j
        simp only [P]
        split_ifs with h0 h1 hlt
        · left; simp
        · left; simp
        · right
          let e := edgeNat t (j.val - 2)
          have he1 : e + 1 < N t s := edgeNat_lt (by omega : j.val - 2 + 1 < m)
          refine ⟨⟨e, by omega⟩, ⟨e + 1, he1⟩, ?_, rfl⟩
          exact (Nat.mod_eq_of_lt he1).symm
        · left; simp
      · intro F hF
        let amin := F.min' hF
        let amax := F.max' hF
        have hmin_mem : amin ∈ F := Finset.min'_mem F hF
        have hmax_mem : amax ∈ F := Finset.max'_mem F hF
        have hmin_le : amin.val ≤ amax.val := Finset.min'_le F amax hmax_mem
        let jL : Fin h :=
          if h0 : amin.val = 0 then ⟨0, by omega⟩ else ⟨amin.val + 1, by omega⟩
        let jR : Fin h :=
          if h1 : amax.val + 1 = m then ⟨1, by omega⟩ else ⟨amax.val + 2, by omega⟩
        have hjne : jL ≠ jR := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [jL, jR] at hv
          split_ifs at hv <;> (dsimp only at hv; omega)
        have hodd_pair : ∀ (a : Nat) (ha : a + 1 < m),
            ((⟨a, by omega⟩ : Fin m) ∈ F ∧ (⟨a + 1, ha⟩ : Fin m) ∉ F) ∨
              ((⟨a, by omega⟩ : Fin m) ∉ F ∧ (⟨a + 1, ha⟩ : Fin m) ∈ F) →
            (liftF t s F ∩ P ⟨a + 2, by omega⟩).card % 2 = 1 := by
          intro a ha hxor
          have hPeq : P ⟨a + 2, by omega⟩ =
              {⟨edgeNat t a, by have := edgeNat_lt ha; unfold N; omega⟩, ⟨edgeNat t a + 1, edgeNat_lt ha⟩} := by
            simp only [P]
            have h1 : ¬ (a + 2 = 1) := by omega
            have hlt : a + 2 < m + 1 := by omega
            have hsub : a + 2 - 2 = a := by omega
            simp [h1, hlt, hsub]
          rw [hPeq]
          set x1 : Fin (N t s) := ⟨edgeNat t a, by have := edgeNat_lt ha; unfold N; omega⟩
          set x2 : Fin (N t s) := ⟨edgeNat t a + 1, edgeNat_lt ha⟩
          have hx12 : x1 ≠ x2 := fun h => by
            have hv := congrArg Fin.val h
            dsimp only [x1, x2] at hv
            omega
          have hw := wordVal_edgeNat ha
          have hmem_xor : (x1 ∈ liftF t s F ∧ x2 ∉ liftF t s F) ∨
              (x1 ∉ liftF t s F ∧ x2 ∈ liftF t s F) := by
            simp only [liftF, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
            · have hf1 : (⟨wordVal t x1.val, wordVal_lt x1.isLt⟩ : Fin m) = ⟨a, by omega⟩ := Fin.ext hw1
              have hf2 : (⟨wordVal t x2.val, wordVal_lt x2.isLt⟩ : Fin m) = ⟨a + 1, ha⟩ := Fin.ext hw2
              rw [hf1, hf2]; exact hxor
            · have hf1 : (⟨wordVal t x1.val, wordVal_lt x1.isLt⟩ : Fin m) = ⟨a + 1, ha⟩ := Fin.ext hw1
              have hf2 : (⟨wordVal t x2.val, wordVal_lt x2.isLt⟩ : Fin m) = ⟨a, by omega⟩ := Fin.ext hw2
              rw [hf1, hf2]; tauto
          rcases hmem_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hint : liftF t s F ∩ {x1, x2} = {x1} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl⟩; rfl; exact absurd hz h2
              · rintro rfl; exact ⟨h1, Or.inl rfl⟩
            rw [hint, Finset.card_singleton]
          · have hint : liftF t s F ∩ {x1, x2} = {x2} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz, rfl | rfl⟩; exact absurd hz h1; rfl
              · rintro rfl; exact ⟨h2, Or.inr rfl⟩
            rw [hint, Finset.card_singleton]
        have hjL_odd : (liftF t s F ∩ P jL).card % 2 = 1 := by
          simp only [jL]
          split_ifs with h0
          · have hP0 : P ⟨0, by omega⟩ = {repF ⟨0, hm⟩} := by simp [P]
            rw [hP0]
            have hmem : repF ⟨0, hm⟩ ∈ liftF t s F := by
              simp only [liftF, Finset.mem_filter, Finset.mem_univ, true_and]
              have : (⟨wordVal t (repF ⟨0, hm⟩).val, wordVal_lt (repF ⟨0, hm⟩).isLt⟩ : Fin m) = amin := by
                apply Fin.ext; exact (wordVal_repNat t 0).trans h0.symm
              rwa [this]
            have hint : liftF t s F ∩ {repF ⟨0, hm⟩} = {repF ⟨0, hm⟩} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
            rw [hint, Finset.card_singleton]
          · have ha : amin.val - 1 + 1 < m := by omega
            have heq_idx : (⟨amin.val + 1, by omega⟩ : Fin h) = ⟨amin.val - 1 + 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq_idx]
            apply hodd_pair (amin.val - 1) ha
            right
            refine ⟨?_, ?_⟩
            · intro hmem
              have := Finset.min'_le F ⟨amin.val - 1, by omega⟩ hmem
              change amin.val ≤ amin.val - 1 at this
              omega
            · have : (⟨amin.val - 1 + 1, ha⟩ : Fin m) = amin := Fin.ext (by dsimp only; omega)
              rwa [this]
        have hjR_odd : (liftF t s F ∩ P jR).card % 2 = 1 := by
          have hm_pos : 0 < m := hm
          simp only [jR]
          split_ifs with hm1
          · have hP1 : P ⟨1, by omega⟩ = {repF ⟨m - 1, by omega⟩} := by simp [P]
            rw [hP1]
            have hmem : repF ⟨m - 1, by omega⟩ ∈ liftF t s F := by
              simp only [liftF, Finset.mem_filter, Finset.mem_univ, true_and]
              have : (⟨wordVal t (repF ⟨m - 1, by omega⟩).val, wordVal_lt (repF ⟨m - 1, by omega⟩).isLt⟩ : Fin m) = amax := by
                apply Fin.ext
                change wordVal t (repNat t (m - 1)) = amax.val
                rw [wordVal_repNat]
                omega
              rwa [this]
            have hint : liftF t s F ∩ {repF ⟨m - 1, by omega⟩} = {repF ⟨m - 1, by omega⟩} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
            rw [hint, Finset.card_singleton]
          · have ha : amax.val + 1 < m := by omega
            apply hodd_pair amax.val ha
            left
            refine ⟨?_, ?_⟩
            · exact hmax_mem
            · intro hmem
              have := Finset.le_max' F ⟨amax.val + 1, ha⟩ hmem
              change amax.val + 1 ≤ amax.val at this
              omega
        have hsub : ({jL, jR} : Finset (Fin h)) ⊆
            Finset.univ.filter (fun j => (liftF t s F ∩ P j).card % 2 = 1) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl
          · exact hjL_odd
          · exact hjR_odd
        have hc2 : ({jL, jR} : Finset (Fin h)).card = 2 := Finset.card_pair hjne
        have hle := Finset.card_le_card hsub
        omega
    · have hcard_P : ∀ j : Fin h, (P j).card =
          if j.val = 0 then 1 else if j.val = 1 then 1 else if j.val < m + 1 then 2 else 0 := by
        intro j
        simp only [P]
        split_ifs with h0 h1 hlt
        · simp
        · simp
        · apply Finset.card_pair
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        · simp
      simp only [hcard_P]
      have hsum_fin : ∑ j : Fin h,
          (if j.val = 0 then 1 else if j.val = 1 then 1 else if j.val < m + 1 then 2 else 0) =
          ∑ k ∈ Finset.range h,
            (if k = 0 then 1 else if k = 1 then 1 else if k < m + 1 then 2 else 0) :=
        Fin.sum_univ_eq_sum_range
          (fun k => if k = 0 then 1 else if k = 1 then 1 else if k < m + 1 then 2 else 0) h
      rw [hsum_fin]
      have hsplit : ∑ k ∈ Finset.range h,
          (if k = 0 then 1 else if k = 1 then 1 else if k < m + 1 then 2 else 0) =
          ∑ k ∈ Finset.range (m + 1),
            (if k = 0 then 1 else if k = 1 then 1 else if k < m + 1 then 2 else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono hh)
        intro k hk hnot
        simp only [Finset.mem_range] at hk hnot
        have h0 : ¬ (k = 0) := by omega
        have h1 : ¬ (k = 1) := by omega
        simp [h0, h1, hnot]
      rw [hsplit]
      have hsimpl : ∑ k ∈ Finset.range (m + 1),
          (if k = 0 then 1 else if k = 1 then 1 else if k < m + 1 then 2 else 0) =
          ∑ k ∈ Finset.range (m + 1), (if k = 0 then 1 else if k = 1 then 1 else 2) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_range] at hk
        split_ifs <;> rfl
      rw [hsimpl]
      have hcalc : ∀ d : Nat,
          ∑ k ∈ Finset.range (2 + d), (if k = 0 then 1 else if k = 1 then 1 else 2) = 2 * (d + 1) := by
        intro d
        induction d with
        | zero => simp [Finset.sum_range_succ]
        | succ d ih =>
          rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Finset.sum_range_succ, ih]
          split_ifs <;> omega
      have hmeq : m + 1 = 2 + (m - 1) := by omega
      rw [hmeq, hcalc (m - 1)]
      omega

lemma odd_arc_has_singleton (S E A : Finset (Fin (N t s)))
    (hd1 : Disjoint S E) (hd2 : Disjoint S (E.image (succF hm)))
    (hd3 : Disjoint E (E.image (succF hm)))
    (hunion : S ∪ E ∪ E.image (succF hm) = Finset.univ)
    (hclosed : ∀ x ∈ E, x ∈ A ↔ succF hm x ∈ A)
    (hodd : A.card % 2 = 1) : (A ∩ S).Nonempty := by
  have hpart : A = (A ∩ S) ∪ (A ∩ E) ∪ (A ∩ E).image (succF hm) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
    constructor
    · intro hxA
      have hmem : x ∈ S ∪ E ∪ E.image (succF hm) := by rw [hunion]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_union.mp h1 with hxS | hxE
        · exact Or.inl (Or.inl ⟨hxA, hxS⟩)
        · exact Or.inl (Or.inr ⟨hxA, hxE⟩)
      · obtain ⟨u, huE, rfl⟩ := Finset.mem_image.mp h2
        exact Or.inr ⟨u, ⟨(hclosed u huE).mpr hxA, huE⟩, rfl⟩
    · rintro ((⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨u, ⟨huA, huE⟩, rfl⟩)
      · exact hxA
      · exact hxA
      · exact (hclosed u huE).mp huA
  have hd_1 : Disjoint (A ∩ S) (A ∩ E) := hd1.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_2 : Disjoint (A ∩ S) ((A ∩ E).image (succF hm)) :=
    hd2.mono Finset.inter_subset_right (Finset.image_subset_image Finset.inter_subset_right)
  have hd_3 : Disjoint (A ∩ E) ((A ∩ E).image (succF hm)) :=
    hd3.mono Finset.inter_subset_right (Finset.image_subset_image Finset.inter_subset_right)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_2, hd_3⟩),
    Finset.card_union_of_disjoint hd_1, Finset.card_image_of_injective _ (succF_inj hm)] at hcard
  have hpos : 0 < (A ∩ S).card := by omega
  exact Finset.card_pos.mp hpos

lemma part2_forward {h : Nat} (P : Fin h → Finset (Fin (N t s)))
    (hworks : worksF t s h P) (honce : onceF t s h P) :
    8 * t + s + max 1 (2 * t) ≤ h := by
  set m := 8 * t + s
  obtain ⟨hshape, hlift⟩ := (worksF_iff_lift h P).mp hworks
  have hcov_pair : ∀ x : Fin (N t s), ∃ j1, x ∈ P j1 ∧ mateF x ∉ P j1 := by
    intro x
    let a : Fin m := ⟨wordVal t x.val, wordVal_lt x.isLt⟩
    have h2le := hlift {a} (Finset.singleton_nonempty a)
    have hX : liftF t s {a} = {x, mateF x} := by
      ext y
      simp only [liftF, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · intro hy
        have hw : wordVal t y.val = wordVal t x.val := congrArg Fin.val hy
        rcases eq_or_eq_mateNat hw with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h2)
      · rintro (rfl | rfl)
        · rfl
        · exact Fin.ext (wordVal_mateNat t x.val)
    rw [hX] at h2le
    by_contra hno
    have hsub : Finset.univ.filter (fun j => (({x, mateF x} : Finset _) ∩ P j).card % 2 = 1) ⊆
        Finset.univ.filter (fun j => mateF x ∈ P j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hxm : mateF x ∈ P j
      · exact hxm
      · exfalso
        by_cases hx : x ∈ P j
        · exact hno ⟨j, hx, hxm⟩
        · have hemp : ({x, mateF x} : Finset _) ∩ P j = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false]; rintro ⟨rfl | rfl, hz⟩ <;> contradiction
          rw [hemp] at hj; simp at hj
    have hle1 : (Finset.univ.filter (fun j => mateF x ∈ P j)).card ≤ 1 := honce (mateF x)
    have hle2 := Finset.card_le_card hsub
    omega
  have hno_same_pair : ∀ j (x : Fin (N t s)), P j = {x, succF hm x} →
      wordVal t x.val ≠ wordVal t (succF hm x).val := by
    intro j x hPj hw
    have hmate : succF hm x = mateF x := by
      rcases eq_or_eq_mateNat hw.symm with h1 | h2
      · exact absurd (Fin.ext h1) (succF_ne_self hm x)
      · exact Fin.ext h2
    obtain ⟨j1, hx1, hmx1⟩ := hcov_pair x
    have hjeq : j1 = j := onceF_unique_idx honce hx1 (by rw [hPj]; simp)
    subst hjeq
    exact hmx1 (by rw [hPj, ← hmate]; simp)
  have hno_two_n : ∀ j (x : Fin (N t s)), P j = {x, succF hm x} → 2 ≤ m := by
    intro j x hPj
    by_contra hm1
    have hmeq : m = 1 := by omega
    have hw : wordVal t x.val = wordVal t (succF hm x).val := by
      have h1 := wordVal_lt x.isLt
      have h2 := wordVal_lt (succF hm x).isLt
      omega
    exact hno_same_pair j x hPj hw
  let S : Finset (Fin (N t s)) := Finset.univ.filter (fun x => ∃ j, P j = {x})
  let E : Finset (Fin (N t s)) := Finset.univ.filter (fun x => ∃ j, P j = {x, succF hm x})
  have hdisj_SE : Disjoint S E := by
    rw [Finset.disjoint_left]
    intro x hxS hxE
    simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxE
    obtain ⟨j1, hj1⟩ := hxS; obtain ⟨j2, hj2⟩ := hxE
    have hjeq : j1 = j2 := onceF_unique_idx honce (x := x) (by rw [hj1]; simp) (by rw [hj2]; simp)
    subst hjeq
    have h1 : (P j1).card = 1 := by rw [hj1]; simp
    have h2 : (P j1).card = 2 := by rw [hj2]; exact Finset.card_pair (succF_ne_self hm x).symm
    omega
  have hdisj_SEs : Disjoint S (E.image (succF hm)) := by
    rw [Finset.disjoint_left]
    intro y hyS hyEs
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hyEs
    simp only [S, E, Finset.mem_filter, Finset.mem_univ, true_and] at hyS hxE
    obtain ⟨j1, hj1⟩ := hyS; obtain ⟨j2, hj2⟩ := hxE
    have hjeq : j1 = j2 := onceF_unique_idx honce (x := succF hm x) (by rw [hj1]; simp) (by rw [hj2]; simp)
    subst hjeq
    have h1 : (P j1).card = 1 := by rw [hj1]; simp
    have h2 : (P j1).card = 2 := by rw [hj2]; exact Finset.card_pair (succF_ne_self hm x).symm
    omega
  have hdisj_EEs : Disjoint E (E.image (succF hm)) := by
    rw [Finset.disjoint_left]
    intro y hyE hyEs
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hyEs
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hyE hxE
    obtain ⟨j1, hj1⟩ := hyE; obtain ⟨j2, hj2⟩ := hxE
    have hjeq : j1 = j2 := onceF_unique_idx honce (x := succF hm x) (by rw [hj1]; simp) (by rw [hj2]; simp)
    subst hjeq
    have hset : ({succF hm x, succF hm (succF hm x)} : Finset _) = {x, succF hm x} := hj1.symm.trans hj2
    have hmem : succF hm (succF hm x) ∈ ({x, succF hm x} : Finset _) := by rw [← hset]; simp
    rcases Finset.mem_insert.mp hmem with hss | hss
    · have hm2 : 2 ≤ m := hno_two_n j1 x hj2
      have hv : ((x.val + 1) % (2 * m) + 1) % (2 * m) = x.val := congrArg Fin.val hss
      have hxlt : x.val < 2 * m := x.isLt
      by_cases h1 : x.val + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt h1] at hv
        by_cases h2 : x.val + 1 + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt h2] at hv; omega
        · have : x.val + 1 + 1 = 2 * m := by omega
          rw [this, Nat.mod_self] at hv; omega
      · have : x.val + 1 = 2 * m := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · exact succF_ne_self hm (succF hm x) (Finset.mem_singleton.mp hss)
  have hunion : S ∪ E ∪ E.image (succF hm) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨j, hxj, _⟩ := hcov_pair x
    rcases hshape j with hle1 | ⟨u, v, hfol, hPj⟩
    · have hc1 : (P j).card = 1 := by
        have hpos := Finset.card_pos.mpr ⟨x, hxj⟩; omega
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
      have hxz : x = z := Finset.mem_singleton.mp (hz ▸ hxj)
      subst hxz
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hz⟩))
    · have hv_eq : v = succF hm u := Fin.ext hfol
      subst hv_eq
      have huE : u ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hPj⟩
      rw [hPj] at hxj
      rcases Finset.mem_insert.mp hxj with rfl | hx2
      · exact Or.inl (Or.inr huE)
      · exact Or.inr (Finset.mem_image.mpr ⟨u, huE, (Finset.mem_singleton.mp hx2).symm⟩)
  have hsum_card : S.card + 2 * E.card = 2 * m := by
    have hu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_SEs, hdisj_EEs⟩),
      Finset.card_union_of_disjoint hdisj_SE, Finset.card_image_of_injective _ (succF_inj hm),
      Finset.card_univ, Fintype.card_fin] at hu
    unfold N at hu; omega
  have hSE_le_h : S.card + E.card ≤ h := by
    let f : {x // x ∈ S ∪ E} → Fin h := fun x =>
      if hx : x.1 ∈ S then Classical.choose (Finset.mem_filter.mp hx).2
      else
        have hxE : x.1 ∈ E := by
          rcases Finset.mem_union.mp x.2 with h1 | h2
          · exact absurd h1 hx
          · exact h2
        Classical.choose (Finset.mem_filter.mp hxE).2
    have hfinj : Function.Injective f := by
      intro x1 x2 heq
      apply Subtype.ext
      by_cases h1 : x1.1 ∈ S <;> by_cases h2 : x2.1 ∈ S
      · have hp1 : P (f x1) = {x1.1} := by
          simp only [f, dite_eq_left_of_eq_true (eq_true h1)]
          exact Classical.choose_spec (Finset.mem_filter.mp h1).2
        have hp2 : P (f x2) = {x2.1} := by
          simp only [f, dite_eq_left_of_eq_true (eq_true h2)]
          exact Classical.choose_spec (Finset.mem_filter.mp h2).2
        rw [heq] at hp1
        exact Finset.singleton_injective (hp1.symm.trans hp2)
      · exfalso
        have h2E : x2.1 ∈ E := by
          rcases Finset.mem_union.mp x2.2 with hs | he
          · exact absurd hs h2
          · exact he
        have hp1 : P (f x1) = {x1.1} := by
          simp only [f, dite_eq_left_of_eq_true (eq_true h1)]
          exact Classical.choose_spec (Finset.mem_filter.mp h1).2
        have hp2 : P (f x2) = {x2.1, succF hm x2.1} := by
          simp only [f, dite_eq_right_of_eq_false (eq_false h2)]
          exact Classical.choose_spec (Finset.mem_filter.mp h2E).2
        rw [heq] at hp1
        have c1 : (P (f x2)).card = 1 := by rw [hp1]; simp
        have c2 : (P (f x2)).card = 2 := by rw [hp2]; exact Finset.card_pair (succF_ne_self hm x2.1).symm
        omega
      · exfalso
        have h1E : x1.1 ∈ E := by
          rcases Finset.mem_union.mp x1.2 with hs | he
          · exact absurd hs h1
          · exact he
        have hp1 : P (f x1) = {x1.1, succF hm x1.1} := by
          simp only [f, dite_eq_right_of_eq_false (eq_false h1)]
          exact Classical.choose_spec (Finset.mem_filter.mp h1E).2
        have hp2 : P (f x2) = {x2.1} := by
          simp only [f, dite_eq_left_of_eq_true (eq_true h2)]
          exact Classical.choose_spec (Finset.mem_filter.mp h2).2
        rw [heq] at hp1
        have c1 : (P (f x2)).card = 2 := by rw [hp1]; exact Finset.card_pair (succF_ne_self hm x1.1).symm
        have c2 : (P (f x2)).card = 1 := by rw [hp2]; simp
        omega
      · have h1E : x1.1 ∈ E := by
          rcases Finset.mem_union.mp x1.2 with hs | he
          · exact absurd hs h1
          · exact he
        have h2E : x2.1 ∈ E := by
          rcases Finset.mem_union.mp x2.2 with hs | he
          · exact absurd hs h2
          · exact he
        have hp1 : P (f x1) = {x1.1, succF hm x1.1} := by
          simp only [f, dite_eq_right_of_eq_false (eq_false h1)]
          exact Classical.choose_spec (Finset.mem_filter.mp h1E).2
        have hp2 : P (f x2) = {x2.1, succF hm x2.1} := by
          simp only [f, dite_eq_right_of_eq_false (eq_false h2)]
          exact Classical.choose_spec (Finset.mem_filter.mp h2E).2
        rw [heq] at hp1
        have hset : ({x1.1, succF hm x1.1} : Finset _) = {x2.1, succF hm x2.1} := hp1.symm.trans hp2
        have hmem : x1.1 ∈ ({x2.1, succF hm x2.1} : Finset _) := by rw [← hset]; simp
        rcases Finset.mem_insert.mp hmem with heq' | hs2
        · exact heq'
        · exfalso
          have hxs : x1.1 = succF hm x2.1 := Finset.mem_singleton.mp hs2
          exact Finset.disjoint_left.mp hdisj_EEs h1E (Finset.mem_image.mpr ⟨x2.1, h2E, hxs.symm⟩)
    have hc := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj_SE, Fintype.card_fin] at hc
    exact hc
  have hS_ge2 : 2 ≤ S.card := by
    have hF : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have h2le := hlift Finset.univ hF
    have hX : liftF t s Finset.univ = Finset.univ := by ext x; simp [liftF]
    rw [hX] at h2le
    have hsub : (Finset.univ.filter (fun j => (Finset.univ ∩ P j).card % 2 = 1)).card ≤ S.card := by
      let g : {j : Fin h // j ∈ Finset.univ.filter (fun j => (Finset.univ ∩ P j).card % 2 = 1)} →
          {x // x ∈ S} := fun j =>
        let hj := (Finset.mem_filter.mp j.2).2
        have hc1 : (P j.1).card = 1 := by
          simp only [Finset.univ_inter] at hj
          rcases hshape j.1 with h1 | ⟨u, v, hfol, hPj⟩
          · omega
          · have : v = succF hm u := Fin.ext hfol
            rw [hPj, this, Finset.card_pair (succF_ne_self hm u).symm] at hj
            omega
        let hex := Finset.card_eq_one.mp hc1
        ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1, Classical.choose_spec hex⟩⟩
      have hginj : Function.Injective g := by
        intro j1 j2 heq
        apply Subtype.ext
        have hval := congrArg Subtype.val heq
        have hc1 : (P j1.1).card = 1 := by
          have hj := (Finset.mem_filter.mp j1.2).2; simp only [Finset.univ_inter] at hj
          rcases hshape j1.1 with h1 | ⟨u, v, hfol, hPj⟩
          · omega
          · have hv : v = succF hm u := Fin.ext hfol
            rw [hPj, hv, Finset.card_pair (succF_ne_self hm u).symm] at hj; omega
        have hc2 : (P j2.1).card = 1 := by
          have hj := (Finset.mem_filter.mp j2.2).2; simp only [Finset.univ_inter] at hj
          rcases hshape j2.1 with h1 | ⟨u, v, hfol, hPj⟩
          · omega
          · have hv : v = succF hm u := Fin.ext hfol
            rw [hPj, hv, Finset.card_pair (succF_ne_self hm u).symm] at hj; omega
        have hp1 : P j1.1 = {(g j1).1} := Classical.choose_spec (Finset.card_eq_one.mp hc1)
        have hp2 : P j2.1 = {(g j2).1} := Classical.choose_spec (Finset.card_eq_one.mp hc2)
        rw [hval] at hp1
        exact onceF_unique_idx honce (x := (g j2).1) (by rw [hp1]; simp) (by rw [hp2]; simp)
      have hc := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_coe, Fintype.card_coe] at hc
      exact hc
    omega
  have hS_ge4t : 4 * t ≤ S.card := by
    by_cases ht0 : t = 0
    · omega
    · have hnotE_bd : ∀ q < t, ∀ r ∈ ({3, 6, 9, 14} : Finset Nat),
          ∀ hlt_n : 16 * q + r < N t s, (⟨16 * q + r, hlt_n⟩ : Fin (N t s)) ∉ E := by
        intro q hq r hr hlt_n hmem
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨j, hj⟩ := hmem
        apply hno_same_pair j _ hj
        have hr14 : r ≤ 14 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> omega
        have hlt1 : 16 * q + r < 16 * t := by omega
        have hlt2 : 16 * q + r + 1 < 16 * t := by omega
        have hsucc_val : (succF hm ⟨16 * q + r, hlt_n⟩).val = 16 * q + r + 1 := by
          have hlt_n' : 16 * q + r + 1 < N t s := by unfold N; omega
          unfold succF
          exact Nat.mod_eq_of_lt hlt_n'
        rw [hsucc_val]
        unfold wordVal
        simp only [hlt1, hlt2, ite_true]
        have hr15 : r + 1 < 16 := by omega
        have hd1 : (16 * q + r) / 16 = q := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : r < 16), Nat.add_zero]
        have hm1 : (16 * q + r) % 16 = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < 16)]
        have hsum : 16 * q + r + 1 = 16 * q + (r + 1) := by omega
        rw [hsum]
        have hd2 : (16 * q + (r + 1)) / 16 = q := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr15, Nat.add_zero]
        have hm2 : (16 * q + (r + 1)) % 16 = r + 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr15]
        rw [hd1, hm1, hd2, hm2]
        congr 1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide
      let arc : Fin (4 * t) → Finset (Fin (N t s)) := fun idx =>
        let q := idx.val / 4
        let c := idx.val % 4
        if c = 0 then Finset.univ.filter (fun x => 16 * q + 4 ≤ x.val ∧ x.val ≤ 16 * q + 6)
        else if c = 1 then Finset.univ.filter (fun x => 16 * q + 7 ≤ x.val ∧ x.val ≤ 16 * q + 9)
        else if c = 2 then Finset.univ.filter (fun x => 16 * q + 10 ≤ x.val ∧ x.val ≤ 16 * q + 14)
        else if q + 1 < t then
          Finset.univ.filter (fun x => 16 * q + 15 ≤ x.val ∧ x.val ≤ 16 * (q + 1) + 3)
        else
          Finset.univ.filter (fun x => 16 * q + 15 ≤ x.val ∨ x.val ≤ 3)
      have harc_nonempty : ∀ idx : Fin (4 * t), (arc idx ∩ S).Nonempty := by
        intro idx
        apply odd_arc_has_singleton hm S E (arc idx) hdisj_SE hdisj_SEs hdisj_EEs hunion
        · intro x hxE
          have hq : idx.val / 4 < t := by omega
          have hnot_val : ∀ q < t, ∀ r ∈ ({3, 6, 9, 14} : Finset Nat), x.val ≠ 16 * q + r := by
            intro q hq' r hr heq
            have hlt_n : 16 * q + r < N t s := heq ▸ x.isLt
            apply hnotE_bd q hq' r hr hlt_n
            have hx_eq : (⟨16 * q + r, hlt_n⟩ : Fin (N t s)) = x := Fin.ext heq.symm
            rwa [hx_eq]
          simp only [arc]
          split_ifs with hc0 hc1 hc2 hqt
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hxlt := x.isLt
            have hsv : (succF hm x).val = (x.val + 1) % N t s := rfl
            constructor
            · rintro ⟨hlo, hhi⟩
              have hne6 := hnot_val (idx.val / 4) hq 6 (by simp)
              rw [hsv, Nat.mod_eq_of_lt (by unfold N; omega)]; omega
            · rintro ⟨hlo, hhi⟩
              have hne3 := hnot_val (idx.val / 4) hq 3 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap] at hlo hhi; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                rw [hsv, this, Nat.mod_self] at hlo; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hxlt := x.isLt
            have hsv : (succF hm x).val = (x.val + 1) % N t s := rfl
            constructor
            · rintro ⟨hlo, hhi⟩
              have hne9 := hnot_val (idx.val / 4) hq 9 (by simp)
              rw [hsv, Nat.mod_eq_of_lt (by unfold N; omega)]; omega
            · rintro ⟨hlo, hhi⟩
              have hne6 := hnot_val (idx.val / 4) hq 6 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap] at hlo hhi; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                rw [hsv, this, Nat.mod_self] at hlo; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hxlt := x.isLt
            have hsv : (succF hm x).val = (x.val + 1) % N t s := rfl
            constructor
            · rintro ⟨hlo, hhi⟩
              have hne14 := hnot_val (idx.val / 4) hq 14 (by simp)
              rw [hsv, Nat.mod_eq_of_lt (by unfold N; omega)]; omega
            · rintro ⟨hlo, hhi⟩
              have hne9 := hnot_val (idx.val / 4) hq 9 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap] at hlo hhi; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                rw [hsv, this, Nat.mod_self] at hlo; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hxlt := x.isLt
            have hsv : (succF hm x).val = (x.val + 1) % N t s := rfl
            constructor
            · rintro ⟨hlo, hhi⟩
              have hne3 := hnot_val (idx.val / 4 + 1) hqt 3 (by simp)
              rw [hsv, Nat.mod_eq_of_lt (by unfold N; omega)]; omega
            · rintro ⟨hlo, hhi⟩
              have hne14 := hnot_val (idx.val / 4) hq 14 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap] at hlo hhi; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                rw [hsv, this, Nat.mod_self] at hlo; omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hxlt := x.isLt
            have hsv : (succF hm x).val = (x.val + 1) % N t s := rfl
            constructor
            · intro h
              have hne3 := hnot_val 0 (by omega) 3 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap]; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                rw [hsv, this, Nat.mod_self]; omega
            · intro h
              have hne14 := hnot_val (idx.val / 4) hq 14 (by simp)
              by_cases hwrap : x.val + 1 < N t s
              · rw [hsv, Nat.mod_eq_of_lt hwrap] at h; omega
              · have : x.val + 1 = N t s := by unfold N at *; omega
                unfold N at this; omega
        · have hq : idx.val / 4 < t := by omega
          have hcard_Icc : ∀ a b : Nat, a ≤ b → b < N t s →
              (Finset.univ.filter (fun x : Fin (N t s) => a ≤ x.val ∧ x.val ≤ b)).card = b + 1 - a := by
            intro a b hab hb
            have heq : Finset.univ.filter (fun x : Fin (N t s) => a ≤ x.val ∧ x.val ≤ b) =
                (Finset.Icc a b).attach.image (fun k => ⟨k.1, by
                  have := (Finset.mem_Icc.mp k.2).2; omega⟩) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
              constructor
              · intro hx; exact ⟨x.val, hx, rfl⟩
              · rintro ⟨k, hk, hkx⟩; rw [← hkx]; exact hk
            rw [heq, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Nat.card_Icc]
            · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
          simp only [arc]
          split_ifs with hc0 hc1 hc2 hqt
          · rw [hcard_Icc _ _ (by omega) (by unfold N; omega)]; omega
          · rw [hcard_Icc _ _ (by omega) (by unfold N; omega)]; omega
          · rw [hcard_Icc _ _ (by omega) (by unfold N; omega)]; omega
          · rw [hcard_Icc _ _ (by omega) (by unfold N; omega)]; omega
          · have hqt_eq : idx.val / 4 + 1 = t := by omega
            have hsplit : Finset.univ.filter (fun x : Fin (N t s) => 16 * (idx.val / 4) + 15 ≤ x.val ∨ x.val ≤ 3) =
                Finset.univ.filter (fun x : Fin (N t s) => 16 * (idx.val / 4) + 15 ≤ x.val ∧ x.val ≤ N t s - 1) ∪
                Finset.univ.filter (fun x : Fin (N t s) => 0 ≤ x.val ∧ x.val ≤ 3) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              have hx := x.isLt; unfold N at *; omega
            have hd : Disjoint
                (Finset.univ.filter (fun x : Fin (N t s) => 16 * (idx.val / 4) + 15 ≤ x.val ∧ x.val ≤ N t s - 1))
                (Finset.univ.filter (fun x : Fin (N t s) => 0 ≤ x.val ∧ x.val ≤ 3)) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            rw [hsplit, Finset.card_union_of_disjoint hd,
              hcard_Icc _ _ (by unfold N; omega) (by unfold N; omega),
              hcard_Icc _ _ (by omega) (by unfold N; omega)]
            unfold N; omega
      have harc_disj : ∀ i j : Fin (4 * t), i ≠ j → Disjoint (arc i) (arc j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        have hiq : i.val / 4 < t := by omega
        have hjq : j.val / 4 < t := by omega
        have hidiv : i.val = 4 * (i.val / 4) + i.val % 4 := (Nat.div_add_mod i.val 4).symm
        have hjdiv : j.val = 4 * (j.val / 4) + j.val % 4 := (Nat.div_add_mod j.val 4).symm
        have hine : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [arc] at hxi hxj
        split_ifs at hxi <;> split_ifs at hxj <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj <;> omega
      let pick : Fin (4 * t) → {x // x ∈ S} := fun idx =>
        ⟨Classical.choose (harc_nonempty idx), (Finset.mem_inter.mp (Classical.choose_spec (harc_nonempty idx))).2⟩
      have hpinj : Function.Injective pick := by
        intro i j heq
        by_contra hne
        have hi : (pick i).1 ∈ arc i := (Finset.mem_inter.mp (Classical.choose_spec (harc_nonempty i))).1
        have hj : (pick j).1 ∈ arc j := (Finset.mem_inter.mp (Classical.choose_spec (harc_nonempty j))).1
        rw [congrArg Subtype.val heq] at hi
        exact Finset.disjoint_left.mp (harc_disj i j hne) hi hj
      have hc := Fintype.card_le_of_injective pick hpinj
      simpa using hc
  omega

lemma part2_backward_t0 {h : Nat} (ht : t = 0) (hh : 8 * t + s + max 1 (2 * t) ≤ h) :
    ∃ P : Fin h → Finset (Fin (N t s)), worksF t s h P ∧ onceF t s h P := by
  have hs_pos : 0 < s := by omega
  let P : Fin h → Finset (Fin (N t s)) := fun j =>
    if h0 : j.val = 0 then {⟨0, by unfold N; omega⟩}
    else if h1 : j.val = 1 then {⟨2 * s - 1, by unfold N; omega⟩}
    else if hlt : j.val < s + 1 then
      let k := j.val - 2
      {⟨2 * k + 1, by unfold N; omega⟩, ⟨2 * k + 2, by unfold N; omega⟩}
    else ∅
  let owner : Fin (N t s) → Fin h := fun x =>
    if hx0 : x.val = 0 then ⟨0, by omega⟩
    else if hx1 : x.val = 2 * s - 1 then ⟨1, by omega⟩
    else ⟨(x.val - 1) / 2 + 2, by have := x.isLt; unfold N at this; omega⟩
  have hown : ∀ x : Fin (N t s), ∀ j : Fin h, x ∈ P j ↔ j = owner x := by
    intro x j
    have hx := x.isLt
    unfold N at hx
    simp only [P, owner]
    constructor
    · intro hmem
      split_ifs at hmem with h0 h1 hlt
      · have hxv : x.val = 0 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        apply Fin.ext; simp [hxv, h0]
      · have hxv : x.val = 2 * s - 1 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
        apply Fin.ext; simp only [hxv, h1]; split_ifs
        · omega
        · rfl
      · rcases Finset.mem_insert.mp hmem with hx1 | hx2
        · have hxv : x.val = 2 * (j.val - 2) + 1 := congrArg Fin.val hx1
          apply Fin.ext; split_ifs <;> (dsimp only; omega)
        · have hxv : x.val = 2 * (j.val - 2) + 2 := congrArg Fin.val (Finset.mem_singleton.mp hx2)
          apply Fin.ext; split_ifs <;> (dsimp only; omega)
      · exact absurd hmem (Finset.notMem_empty _)
    · rintro rfl
      by_cases hx0 : x.val = 0
      · simp only [hx0, dite_true]
        exact Finset.mem_singleton.mpr (Fin.ext hx0)
      · simp only [hx0, dite_false]
        by_cases hx1 : x.val = 2 * s - 1
        · simp only [hx1, dite_true]
          have hne0 : ¬ (1 = 0) := by omega
          simp [hne0]
          exact Fin.ext hx1
        · simp only [hx1, dite_false]
          have hne0 : ¬ ((x.val - 1) / 2 + 2 = 0) := by omega
          have hne1 : ¬ ((x.val - 1) / 2 + 2 = 1) := by omega
          have hlt : (x.val - 1) / 2 + 2 < s + 1 := by omega
          simp only [hne0, hne1, hlt, dite_false, dite_true, Finset.mem_insert, Finset.mem_singleton]
          by_cases hp : (x.val - 1) % 2 = 0
          · left; exact Fin.ext (by dsimp only; omega)
          · right; exact Fin.ext (by dsimp only; omega)
  have honce : onceF t s h P := by
    intro x
    have hf : Finset.univ.filter (fun j => x ∈ P j) = {owner x} := by
      ext j; simp [hown]
    rw [hf, Finset.card_singleton]
  refine ⟨P, ?_, honce⟩
  rw [worksF_iff_lift]
  constructor
  · intro j
    simp only [P]
    split_ifs with h0 h1 hlt
    · left; simp
    · left; simp
    · right
      refine ⟨⟨2 * (j.val - 2) + 1, by unfold N; omega⟩, ⟨2 * (j.val - 2) + 2, by unfold N; omega⟩, ?_, rfl⟩
      exact (Nat.mod_eq_of_lt (by unfold N; omega)).symm
    · left; simp
  · intro F hF
    let X := liftF t s F
    have hX_sum : ∑ j : Fin h, (X ∩ P j).card = X.card := by
      have hbi : X = Finset.univ.biUnion (fun j : Fin h => X ∩ P j) := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hz => ⟨owner z, hz, (hown z (owner z)).mpr rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_inter] at hz1 hz2
      exact hne (((hown z j1).mp hz1.2).trans ((hown z j2).mp hz2.2).symm)
    have hodd_even : (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card % 2 = 0 := by
      have hmod : (∑ j : Fin h, (X ∩ P j).card) % 2 = (∑ j : Fin h, (X ∩ P j).card % 2) % 2 := by
        rw [Finset.sum_nat_mod]
      have hsf : ∑ j : Fin h, (X ∩ P j).card % 2 =
          (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card := by
        rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro j _
        have := Nat.mod_lt (X ∩ P j).card (by omega : 0 < 2); split_ifs <;> omega
      rw [hX_sum, card_liftF F, hsf] at hmod; omega
    have hex : ∃ j : Fin h, (X ∩ P j).card % 2 = 1 := by
      let amax := F.max' hF
      have hmax_mem : amax ∈ F := Finset.max'_mem F hF
      by_cases hlast : amax.val + 1 = s
      · refine ⟨⟨1, by omega⟩, ?_⟩
        have hP1 : P ⟨1, by omega⟩ = {⟨2 * s - 1, by unfold N; omega⟩} := by simp [P]
        rw [hP1]
        have hmem : (⟨2 * s - 1, by unfold N; omega⟩ : Fin (N t s)) ∈ X := by
          simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨wordVal t (2 * s - 1), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) = amax := by
            apply Fin.ext; unfold wordVal; simp [ht]; omega
          rwa [this]
        have hint : X ∩ {⟨2 * s - 1, by unfold N; omega⟩} = {⟨2 * s - 1, by unfold N; omega⟩} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [hint, Finset.card_singleton]
      · refine ⟨⟨amax.val + 2, by omega⟩, ?_⟩
        have hPk : P ⟨amax.val + 2, by omega⟩ =
            {⟨2 * amax.val + 1, by unfold N; omega⟩, ⟨2 * amax.val + 2, by unfold N; omega⟩} := by
          simp only [P]
          have h1 : ¬ (amax.val + 2 = 1) := by omega
          have hlt : amax.val + 2 < s + 1 := by omega
          have hsub : amax.val + 2 - 2 = amax.val := by omega
          simp [h1, hlt, hsub]
        rw [hPk]
        have h1 : (⟨2 * amax.val + 1, by unfold N; omega⟩ : Fin (N t s)) ∈ X := by
          simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨wordVal t (2 * amax.val + 1), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) = amax := by
            apply Fin.ext; unfold wordVal; simp [ht]; omega
          rwa [this]
        have h2 : (⟨2 * amax.val + 2, by unfold N; omega⟩ : Fin (N t s)) ∉ X := by
          simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hmem
          have hw : (⟨wordVal t (2 * amax.val + 2), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) =
              ⟨amax.val + 1, by omega⟩ := by
            apply Fin.ext; unfold wordVal; simp [ht]
          rw [hw] at hmem
          have := Finset.le_max' F ⟨amax.val + 1, by omega⟩ hmem
          change amax.val + 1 ≤ amax.val at this
          omega
        have hint : X ∩ {⟨2 * amax.val + 1, by unfold N; omega⟩, ⟨2 * amax.val + 2, by unfold N; omega⟩} =
            {⟨2 * amax.val + 1, by unfold N; omega⟩} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, rfl | rfl⟩; rfl; exact absurd hz h2
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [hint, Finset.card_singleton]
    obtain ⟨j0, hj0⟩ := hex
    have hpos : 0 < (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card :=
      Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
    dsimp only [X] at hodd_even hpos
    omega

lemma part2_backward_tpos {h : Nat} (ht : 0 < t) (hh : 8 * t + s + max 1 (2 * t) ≤ h) :
    ∃ P : Fin h → Finset (Fin (N t s)), worksF t s h P ∧ onceF t s h P := by
  have hh10 : 10 * t + s ≤ h := by omega
  let P : Fin h → Finset (Fin (N t s)) := fun j => tposSet t s j.val
  let owner : Fin (N t s) → Fin h := fun x => ⟨tposOwner t x.val, lt_of_lt_of_le (tposOwner_lt ht x.isLt) hh10⟩
  have hown : ∀ x : Fin (N t s), ∀ j : Fin h, x ∈ P j ↔ j = owner x := by
    intro x j
    change x ∈ tposSet t s j.val ↔ j = ⟨tposOwner t x.val, _⟩
    rw [mem_tposSet_iff ht x j.val]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have honce : onceF t s h P := by
    intro x
    have hf : Finset.univ.filter (fun j => x ∈ P j) = {owner x} := by
      ext j; simp [hown]
    rw [hf, Finset.card_singleton]
  refine ⟨P, ?_, honce⟩
  rw [worksF_iff_lift]
  constructor
  · intro j; exact tposSet_shape j.val
  · intro F hF
    let X := liftF t s F
    have hX_sum : ∑ j : Fin h, (X ∩ P j).card = X.card := by
      have hbi : X = Finset.univ.biUnion (fun j : Fin h => X ∩ P j) := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hz => ⟨owner z, hz, (hown z (owner z)).mpr rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_inter] at hz1 hz2
      exact hne (((hown z j1).mp hz1.2).trans ((hown z j2).mp hz2.2).symm)
    have hodd_even : (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card % 2 = 0 := by
      have hmod : (∑ j : Fin h, (X ∩ P j).card) % 2 = (∑ j : Fin h, (X ∩ P j).card % 2) % 2 := by
        rw [Finset.sum_nat_mod]
      have hsf : ∑ j : Fin h, (X ∩ P j).card % 2 =
          (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card := by
        rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro j _
        have := Nat.mod_lt (X ∩ P j).card (by omega : 0 < 2); split_ifs <;> omega
      rw [hX_sum, card_liftF F, hsf] at hmod; omega
    have hmem_blk : ∀ (q r : Nat) (hq : q < t) (hr : r < 16),
        (⟨16 * q + r, by unfold N; omega⟩ : Fin (N t s)) ∈ X ↔
          (⟨8 * q + blockL.getD r 0, by
            have : blockL.getD r 0 < 8 := by interval_cases r <;> decide
            omega⟩ : Fin (8 * t + s)) ∈ F := by
      intro q r hq hr
      simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : 16 * q + r < 16 * t := by omega
      have hd : (16 * q + r) / 16 = q := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
      have hm1 : (16 * q + r) % 16 = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have heq : (⟨wordVal t (16 * q + r), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) =
          ⟨8 * q + blockL.getD r 0, by
            have : blockL.getD r 0 < 8 := by interval_cases r <;> decide
            omega⟩ := by
        apply Fin.ext
        unfold wordVal
        simp only [hlt, ite_true, hd, hm1]
      rw [heq]
    have hsing_odd : ∀ (j : Fin h) (z : Fin (N t s)), P j = {z} → z ∈ X →
        (X ∩ P j).card % 2 = 1 := by
      intro j z hPj hz
      rw [hPj]
      have hint : X ∩ {z} = {z} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
      rw [hint, Finset.card_singleton]
    have hpair_odd : ∀ (j : Fin h) (z1 z2 : Fin (N t s)), P j = {z1, z2} →
        ((z1 ∈ X ∧ z2 ∉ X) ∨ (z1 ∉ X ∧ z2 ∈ X)) → (X ∩ P j).card % 2 = 1 := by
      intro j z1 z2 hPj hxor
      rw [hPj]
      rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hint : X ∩ {z1, z2} = {z1} := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, rfl | rfl⟩; rfl; exact absurd hu h2
          · rintro rfl; exact ⟨h1, Or.inl rfl⟩
        rw [hint, Finset.card_singleton]
      · have hint : X ∩ {z1, z2} = {z2} := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu, rfl | rfl⟩; exact absurd hu h1; rfl
          · rintro rfl; exact ⟨h2, Or.inr rfl⟩
        rw [hint, Finset.card_singleton]
    have hex : ∃ j : Fin h, (X ∩ P j).card % 2 = 1 := by
      let amax := F.max' hF
      have hmax_mem : amax ∈ F := Finset.max'_mem F hF
      by_cases htail : 8 * t ≤ amax.val
      · have hs_pos : 0 < s := by have := amax.isLt; omega
        let k := amax.val - 8 * t
        have hk_lt : k < s := by have := amax.isLt; omega
        by_cases hlast : k + 1 = s
        · refine ⟨⟨10 * t + k, by omega⟩, ?_⟩
          have hPk : P ⟨10 * t + k, by omega⟩ = {⟨16 * t + 2 * s - 1, by unfold N; omega⟩} := by
            change tposSet t s (10 * t + k) = _
            unfold tposSet
            rw [dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_left_of_eq_true (eq_true (by omega)),
              dite_eq_right_of_eq_false (eq_false (by omega))]
          apply hsing_odd _ _ hPk
          simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨wordVal t (16 * t + 2 * s - 1), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) = amax := by
            apply Fin.ext; unfold wordVal
            have : ¬ (16 * t + 2 * s - 1 < 16 * t) := by omega
            simp only [this, ite_false]; omega
          rwa [this]
        · refine ⟨⟨10 * t + k, by omega⟩, ?_⟩
          have hPk : P ⟨10 * t + k, by omega⟩ =
              {⟨16 * t + 2 * k + 1, by unfold N; omega⟩, ⟨16 * t + 2 * k + 2, by unfold N; omega⟩} := by
            change tposSet t s (10 * t + k) = _
            unfold tposSet
            rw [dite_eq_right_of_eq_false (eq_false (by omega)),
              dite_eq_left_of_eq_true (eq_true (by omega)),
              dite_eq_left_of_eq_true (eq_true (by omega))]
            have hsub : 10 * t + k - 10 * t = k := by omega
            simp [hsub]
          apply hpair_odd _ _ _ hPk
          left
          constructor
          · simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (⟨wordVal t (16 * t + 2 * k + 1), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) = amax := by
              apply Fin.ext; unfold wordVal
              have : ¬ (16 * t + 2 * k + 1 < 16 * t) := by omega
              simp only [this, ite_false]; omega
            rwa [this]
          · simp only [X, liftF, Finset.mem_filter, Finset.mem_univ, true_and]
            intro hmem
            have hw : (⟨wordVal t (16 * t + 2 * k + 2), wordVal_lt (by omega)⟩ : Fin (8 * t + s)) =
                ⟨amax.val + 1, by omega⟩ := by
              apply Fin.ext; unfold wordVal
              have : ¬ (16 * t + 2 * k + 2 < 16 * t) := by omega
              simp only [this, ite_false]; omega
            rw [hw] at hmem
            have := Finset.le_max' F ⟨amax.val + 1, by omega⟩ hmem
            change amax.val + 1 ≤ amax.val at this
            omega
      · let q := amax.val / 8
        have hq : q < t := by omega
        have hdiv : amax.val = 8 * q + amax.val % 8 := (Nat.div_add_mod amax.val 8).symm
        by_cases hlo : amax.val % 8 < 4
        · by_cases hf1 : (⟨8 * q + 1, by omega⟩ : Fin (8 * t + s)) ∈ F
          · refine ⟨⟨10 * q + 5, by omega⟩, ?_⟩
            have hP5 : P ⟨10 * q + 5, by omega⟩ = {⟨16 * q + 9, by unfold N; omega⟩} :=
              tposSet_blk_eq hq (by omega : 5 < 9)
            exact hsing_odd _ _ hP5 ((hmem_blk q 9 hq (by omega)).mpr hf1)
          · by_cases hf0 : (⟨8 * q + 0, by omega⟩ : Fin (8 * t + s)) ∈ F
            · refine ⟨⟨10 * q + 6, by omega⟩, ?_⟩
              have hP6 : P ⟨10 * q + 6, by omega⟩ =
                  {⟨16 * q + 10, by unfold N; omega⟩, ⟨16 * q + 11, by unfold N; omega⟩} :=
                tposSet_blk_eq hq (by omega : 6 < 9)
              exact hpair_odd _ _ _ hP6 (Or.inr ⟨mt (hmem_blk q 10 hq (by omega)).mp hf1,
                (hmem_blk q 11 hq (by omega)).mpr hf0⟩)
            · by_cases hf2 : (⟨8 * q + 2, by omega⟩ : Fin (8 * t + s)) ∈ F
              · refine ⟨⟨10 * q + 0, by omega⟩, ?_⟩
                have hP0 : P ⟨10 * q + 0, by omega⟩ =
                    {⟨16 * q + 0, by unfold N; omega⟩, ⟨16 * q + 1, by unfold N; omega⟩} :=
                  tposSet_blk_eq hq (by omega : 0 < 9)
                exact hpair_odd _ _ _ hP0 (Or.inr ⟨mt (hmem_blk q 0 hq (by omega)).mp hf0,
                  (hmem_blk q 1 hq (by omega)).mpr hf2⟩)
              · have hf3 : (⟨8 * q + 3, by omega⟩ : Fin (8 * t + s)) ∈ F := by
                  have hr3 : amax.val % 8 = 3 := by
                    by_contra hne3
                    have : amax.val % 8 = 0 ∨ amax.val % 8 = 1 ∨ amax.val % 8 = 2 := by omega
                    rcases this with h0 | h1 | h2
                    · have : (⟨8 * q + 0, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf0 (this ▸ hmax_mem)
                    · have : (⟨8 * q + 1, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf1 (this ▸ hmax_mem)
                    · have : (⟨8 * q + 2, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf2 (this ▸ hmax_mem)
                  have : (⟨8 * q + 3, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                  exact this ▸ hmax_mem
                refine ⟨⟨10 * q + 3, by omega⟩, ?_⟩
                have hP3 : P ⟨10 * q + 3, by omega⟩ = {⟨16 * q + 6, by unfold N; omega⟩} :=
                  tposSet_blk_eq hq (by omega : 3 < 9)
                exact hsing_odd _ _ hP3 ((hmem_blk q 6 hq (by omega)).mpr hf3)
        · by_cases hf4 : (⟨8 * q + 4, by omega⟩ : Fin (8 * t + s)) ∈ F
          · refine ⟨⟨10 * q + 7, by omega⟩, ?_⟩
            have hP7 : P ⟨10 * q + 7, by omega⟩ = {⟨16 * q + 12, by unfold N; omega⟩} :=
              tposSet_blk_eq hq (by omega : 7 < 9)
            exact hsing_odd _ _ hP7 ((hmem_blk q 12 hq (by omega)).mpr hf4)
          · by_cases hf5 : (⟨8 * q + 5, by omega⟩ : Fin (8 * t + s)) ∈ F
            · refine ⟨⟨10 * q + 2, by omega⟩, ?_⟩
              have hP2 : P ⟨10 * q + 2, by omega⟩ =
                  {⟨16 * q + 4, by unfold N; omega⟩, ⟨16 * q + 5, by unfold N; omega⟩} :=
                tposSet_blk_eq hq (by omega : 2 < 9)
              exact hpair_odd _ _ _ hP2 (Or.inl ⟨(hmem_blk q 4 hq (by omega)).mpr hf5,
                mt (hmem_blk q 5 hq (by omega)).mp hf4⟩)
            · by_cases hf6 : (⟨8 * q + 6, by omega⟩ : Fin (8 * t + s)) ∈ F
              · refine ⟨⟨10 * q + 1, by omega⟩, ?_⟩
                have hP1 : P ⟨10 * q + 1, by omega⟩ =
                    {⟨16 * q + 2, by unfold N; omega⟩, ⟨16 * q + 3, by unfold N; omega⟩} :=
                  tposSet_blk_eq hq (by omega : 1 < 9)
                exact hpair_odd _ _ _ hP1 (Or.inl ⟨(hmem_blk q 2 hq (by omega)).mpr hf6,
                  mt (hmem_blk q 3 hq (by omega)).mp hf5⟩)
              · have hf7 : (⟨8 * q + 7, by omega⟩ : Fin (8 * t + s)) ∈ F := by
                  have hr7 : amax.val % 8 = 7 := by
                    by_contra hne7
                    have : amax.val % 8 = 4 ∨ amax.val % 8 = 5 ∨ amax.val % 8 = 6 := by omega
                    rcases this with h4 | h5 | h6
                    · have : (⟨8 * q + 4, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf4 (this ▸ hmax_mem)
                    · have : (⟨8 * q + 5, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf5 (this ▸ hmax_mem)
                    · have : (⟨8 * q + 6, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                      exact hf6 (this ▸ hmax_mem)
                  have : (⟨8 * q + 7, by omega⟩ : Fin (8 * t + s)) = amax := Fin.ext (by dsimp only; omega)
                  exact this ▸ hmax_mem
                refine ⟨⟨10 * q + 8, by omega⟩, ?_⟩
                have hP8 : P ⟨10 * q + 8, by omega⟩ =
                    {⟨16 * q + 13, by unfold N; omega⟩, ⟨16 * q + 14, by unfold N; omega⟩} :=
                  tposSet_blk_eq hq (by omega : 8 < 9)
                exact hpair_odd _ _ _ hP8 (Or.inr ⟨mt (hmem_blk q 13 hq (by omega)).mp hf6,
                  (hmem_blk q 14 hq (by omega)).mpr hf7⟩)
    obtain ⟨j0, hj0⟩ := hex
    have hpos : 0 < (Finset.univ.filter (fun j : Fin h => (X ∩ P j).card % 2 = 1)).card :=
      Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
    dsimp only [X] at hodd_even hpos
    omega

lemma part2_iff (h : Nat) :
    (∃ P : Fin h → Finset (Fin (N t s)), worksF t s h P ∧ onceF t s h P) ↔
      8 * t + s + max 1 (2 * t) ≤ h := by
  constructor
  · rintro ⟨P, hw, ho⟩
    exact part2_forward hm P hw ho
  · intro hh
    by_cases ht : t = 0
    · exact part2_backward_t0 hm ht hh
    · exact part2_backward_tpos hm (by omega) hh

end Fixed

lemma finset_pair_eq_dec {α : Type*} (d1 d2 : DecidableEq α) (x y : α) :
    @insert α (Finset α) (@Finset.instInsert α d1) x {y} =
      @insert α (Finset α) (@Finset.instInsert α d2) x {y} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma finset_image_eq_dec {α β : Type*} (d1 d2 : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image α β d1 f s = @Finset.image α β d2 f s := by
  ext z
  simp only [Finset.mem_image]

lemma finset_inter_eq_dec {α : Type*} (d1 d2 : DecidableEq α) (s t : Finset α) :
    (letI := d1; s ∩ t) = (letI := d2; s ∩ t) := by
  ext z
  simp only [Finset.mem_inter]

lemma finset_filter_card_eq_dec {α : Type*} {p : α → Prop} (d1 d2 : DecidablePred p) (s : Finset α) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1
  ext z
  simp only [Finset.mem_filter]

lemma ite_eq_dec {α : Type*} {p : Prop} (d1 d2 : Decidable p) (a b : α) :
    @ite α p d1 a b = @ite α p d2 a b := by
  by_cases h : p <;> simp [h]

lemma works_dec_iff (t s h : Nat) (P : Fin h → Finset (Fin (N t s))) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (N t s), y.val = (x.val + 1) % N t s ∧ P j = {x, y}) ∧
     ∀ (U : Finset (Fin (N t s))) (π ρ : Equiv.Perm (Fin (N t s))),
       (∀ i, (if (π i).val < 16 * t then 8 * ((π i).val / 16) + blockL.getD ((π i).val % 16) 0
              else 8 * t + ((π i).val - 16 * t) / 2) =
             (if i.val < 16 * t then 8 * (i.val / 16) + blockL.getD (i.val % 16) 0
              else 8 * t + (i.val - 16 * t) / 2)) →
       (∀ i, (if (ρ i).val < 16 * t then 8 * ((ρ i).val / 16) + blockL.getD ((ρ i).val % 16) 0
              else 8 * t + ((ρ i).val - 16 * t) / 2) =
             (if i.val < 16 * t then 8 * (i.val / 16) + blockL.getD (i.val % 16) 0
              else 8 * t + (i.val - 16 * t) / 2)) →
       U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
       2 ≤ (Finset.univ.filter (fun j =>
         (U.image (fun i => π i) ∩ P j).card % 2 ≠ (U.image (fun i => ρ i) ∩ P j).card % 2)).card) ↔
    worksF t s h P := by
  have hword : ∀ x : Fin (N t s),
      @ite Nat (x.val < 16 * t) (Classical.propDecidable _)
        (8 * (x.val / 16) + blockL.getD (x.val % 16) 0) (8 * t + (x.val - 16 * t) / 2) =
      wordF t s x := fun x => by
    dsimp only [wordF, wordVal]
    exact ite_eq_dec _ _ _ _
  simp only [worksF, hword,
    finset_pair_eq_dec (fun a b => Classical.propDecidable (a = b)) inferInstance,
    finset_image_eq_dec (fun a b => Classical.propDecidable (a = b)) inferInstance,
    finset_inter_eq_dec (fun a b => Classical.propDecidable (a = b)) inferInstance]

lemma once_dec_iff (t s h : Nat) (P : Fin h → Finset (Fin (N t s))) :
    (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
     ∀ x : Fin (N t s), (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ↔
    onceF t s h P := by
  simp only [onceF, finset_filter_card_eq_dec (fun _ => Classical.propDecidable _) inferInstance]

lemma main_core :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (t s h : Nat), 0 < 8*t+s →
      let m := 8*t+s
      let n := 2*m
      let block : List Nat := [0,2,6,5,5,4,3,3,2,1,1,0,4,6,7,7]
      let word := fun x : Fin n => if x.val < 16*t then
        8*(x.val/16) + block.getD (x.val % 16) 0 else 8*t + (x.val-16*t)/2
      let Col := Finset (Fin n)
      let follows := fun x y : Fin n => y.val = (x.val + 1) % n
      let good := fun π : Equiv.Perm (Fin n) => ∀ i, word (π i) = word i
      let works := fun P : Fin h → Col =>
        (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
        ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
          let A := U.image (fun i => π i)
          let B := U.image (fun i => ρ i)
          A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
            (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
      let once := fun P : Fin h → Col => ∀ x : Fin n,
        (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1
      ((∃ P, works P ∧ (∑ j, (P j).card) = 2*m) ↔ m+1 ≤ h) ∧
      ((∃ P, works P ∧ once P) ↔ m + max 1 (2*t) ≤ h) := by
  intro t s h hm
  dsimp only
  constructor
  · rw [← part1_iff hm h]
    exact exists_congr (fun P => and_congr_left (fun _ => works_dec_iff t s h P))
  · rw [← part2_iff hm h]
    exact exists_congr (fun P => and_congr (works_dec_iff t s h P) (once_dec_iff t s h P))

end PEqualNP.Outside.L_lib_1939_aux

theorem PEqualNP.Outside.L_lib_1939 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (t s h : Nat), 0 < 8*t+s →
      let m := 8*t+s
      let n := 2*m
      let block : List Nat := [0,2,6,5,5,4,3,3,2,1,1,0,4,6,7,7]
      let word := fun x : Fin n => if x.val < 16*t then
        8*(x.val/16) + block.getD (x.val % 16) 0 else 8*t + (x.val-16*t)/2
      let Col := Finset (Fin n)
      let follows := fun x y : Fin n => y.val = (x.val + 1) % n
      let good := fun π : Equiv.Perm (Fin n) => ∀ i, word (π i) = word i
      let works := fun P : Fin h → Col =>
        (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
        ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
          let A := U.image (fun i => π i)
          let B := U.image (fun i => ρ i)
          A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
            (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
      let once := fun P : Fin h → Col => ∀ x : Fin n,
        (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1
      ((∃ P, works P ∧ (∑ j, (P j).card) = 2*m) ↔ m+1 ≤ h) ∧
      ((∃ P, works P ∧ once P) ↔ m + max 1 (2*t) ≤ h) :=
  PEqualNP.Outside.L_lib_1939_aux.main_core
