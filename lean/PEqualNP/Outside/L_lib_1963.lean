import PEqualNP.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_1963_aux

def ofInt3 (z : Int) : Fin 3 :=
  ⟨(z % 3).toNat, by omega⟩

def step3 (a c : Fin 3) : Int :=
  if (a.val + 1) % 3 = c.val then (1 : Int) else -1

lemma ofInt3_add (z : Int) (k : Nat) :
    ofInt3 (z + k) = ofInt3 z + Fin.ofNat 3 k := by
  ext
  change ((z + k) % 3).toNat = ((z % 3).toNat + k % 3) % 3
  omega

lemma ofInt3_nat (k : Nat) : ofInt3 (k : Int) = Fin.ofNat 3 k := by
  ext
  change ((k : Int) % 3).toNat = k % 3
  omega

lemma ofInt3_zero : ofInt3 0 = 0 := rfl

lemma step3_ofInt3_add_one (z : Int) : step3 (ofInt3 z) (ofInt3 (z + 1)) = 1 := by
  unfold step3 ofInt3
  have h : ((z % 3).toNat + 1) % 3 = ((z + 1) % 3).toNat := by omega
  simp [h]

lemma step3_ofInt3_sub_one (z : Int) : step3 (ofInt3 z) (ofInt3 (z - 1)) = -1 := by
  unfold step3 ofInt3
  have h : ((z % 3).toNat + 1) % 3 ≠ ((z - 1) % 3).toNat := by omega
  simp [h]

lemma ofInt3_ne_of_step {z1 z2 : Int} (h : z2 = z1 + 1 ∨ z2 = z1 - 1) :
    ofInt3 z1 ≠ ofInt3 z2 := by
  intro heq
  have hv : (ofInt3 z1).val = (ofInt3 z2).val := congrArg Fin.val heq
  rcases h with rfl | rfl <;> unfold ofInt3 at hv <;> simp only at hv <;> omega

lemma step3_add_const (a c d : Fin 3) : step3 (a + d) (c + d) = step3 a c := by
  fin_cases a <;> fin_cases c <;> fin_cases d <;> decide

lemma step3_mod3 (a c : Fin 3) (h : a ≠ c) :
    (step3 a c - ((c.val : Int) - (a.val : Int))) % 3 = 0 := by
  fin_cases a <;> fin_cases c <;> simp_all [step3]

lemma step3_mod2 (a c : Fin 3) : step3 a c % 2 = 1 := by
  unfold step3
  split_ifs <;> decide

lemma step3_abs_le (a c : Fin 3) : -1 ≤ step3 a c ∧ step3 a c ≤ 1 := by
  unfold step3
  split_ifs <;> omega

lemma cell_wind_zero (a b c d : Fin 3)
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : d ≠ c) (h4 : a ≠ d) :
    step3 a b + step3 b c - step3 d c - step3 a d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step3]

lemma mod_in_band {q p b x : Nat} (hp : b < p) (h1 : q * p ≤ x) (h2 : x ≤ q * p + b) :
    x % p ≤ b := by
  have hcomm : q * p = p * q := Nat.mul_comm q p
  have hx : x = (x - q * p) + p * q := by omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

-- ===================== Discrete Green's Theorem on Rectangles =====================

def hEdge (f : Nat → Nat → Fin 3) (x y : Nat) : Int :=
  step3 (f x y) (f (x + 1) y)

def vEdge (f : Nat → Nat → Fin 3) (x y : Nat) : Int :=
  step3 (f x y) (f x (y + 1))

def rectWind (f : Nat → Nat → Fin 3) (x1 x2 y1 y2 : Nat) : Int :=
  (∑ x ∈ Finset.Ico x1 x2, hEdge f x y1) +
  (∑ y ∈ Finset.Ico y1 y2, vEdge f x2 y) -
  (∑ x ∈ Finset.Ico x1 x2, hEdge f x y2) -
  (∑ y ∈ Finset.Ico y1 y2, vEdge f x1 y)

lemma rectWind_split_x (f : Nat → Nat → Fin 3) {x1 xm x2 y1 y2 : Nat}
    (h1 : x1 ≤ xm) (h2 : xm ≤ x2) :
    rectWind f x1 x2 y1 y2 = rectWind f x1 xm y1 y2 + rectWind f xm x2 y1 y2 := by
  unfold rectWind
  rw [← Finset.sum_Ico_consecutive _ h1 h2, ← Finset.sum_Ico_consecutive _ h1 h2]
  ring

lemma rectWind_split_y (f : Nat → Nat → Fin 3) {x1 x2 y1 ym y2 : Nat}
    (h1 : y1 ≤ ym) (h2 : ym ≤ y2) :
    rectWind f x1 x2 y1 y2 = rectWind f x1 x2 y1 ym + rectWind f x1 x2 ym y2 := by
  unfold rectWind
  rw [← Finset.sum_Ico_consecutive _ h1 h2, ← Finset.sum_Ico_consecutive _ h1 h2]
  ring

lemma rectWind_unit (f : Nat → Nat → Fin 3) (x y : Nat) :
    rectWind f x (x + 1) y (y + 1) =
      step3 (f x y) (f (x + 1) y) + step3 (f (x + 1) y) (f (x + 1) (y + 1)) -
      step3 (f x (y + 1)) (f (x + 1) (y + 1)) - step3 (f x y) (f x (y + 1)) := by
  unfold rectWind hEdge vEdge
  simp

lemma rectWind_empty_x (f : Nat → Nat → Fin 3) (x y1 y2 : Nat) :
    rectWind f x x y1 y2 = 0 := by
  unfold rectWind
  simp

lemma rectWind_empty_y (f : Nat → Nat → Fin 3) (x1 x2 y : Nat) :
    rectWind f x1 x2 y y = 0 := by
  unfold rectWind
  simp

lemma rectWind_zero_of_all_legal (f : Nat → Nat → Fin 3) {x1 x2 y1 y2 : Nat}
    (hx : x1 ≤ x2) (hy : y1 ≤ y2)
    (hH : ∀ x, x1 ≤ x → x < x2 → ∀ y, y1 ≤ y → y ≤ y2 → f x y ≠ f (x + 1) y)
    (hV : ∀ x, x1 ≤ x → x ≤ x2 → ∀ y, y1 ≤ y → y < y2 → f x y ≠ f x (y + 1)) :
    rectWind f x1 x2 y1 y2 = 0 := by
  obtain ⟨dx, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨dy, rfl⟩ := Nat.exists_eq_add_of_le hy
  clear hx hy
  induction dx generalizing x1 with
  | zero => simp [rectWind_empty_x]
  | succ dx ihx =>
    have hsplit := rectWind_split_x f (x1 := x1) (xm := x1 + dx) (x2 := x1 + (dx + 1))
      (y1 := y1) (y2 := y1 + dy) (by omega) (by omega)
    rw [hsplit]
    have hleft : rectWind f x1 (x1 + dx) y1 (y1 + dy) = 0 :=
      ihx (fun x hx1 hx2 y hy1 hy2 => hH x hx1 (by omega) y hy1 hy2)
        (fun x hx1 hx2 y hy1 hy2 => hV x hx1 (by omega) y hy1 hy2)
    rw [hleft, zero_add]
    clear ihx hleft hsplit
    have hstrip : ∀ k ≤ dy, rectWind f (x1 + dx) (x1 + dx + 1) y1 (y1 + k) = 0 := by
      intro k hk
      induction k with
      | zero => simp [rectWind_empty_y]
      | succ k ihk =>
        have hsy := rectWind_split_y f (x1 := x1 + dx) (x2 := x1 + dx + 1)
          (y1 := y1) (ym := y1 + k) (y2 := y1 + (k + 1)) (by omega) (by omega)
        rw [hsy, ihk (by omega), zero_add]
        have hu : y1 + (k + 1) = (y1 + k) + 1 := by omega
        rw [hu, rectWind_unit]
        exact cell_wind_zero _ _ _ _
          (hH (x1 + dx) (by omega) (by omega) (y1 + k) (by omega) (by omega))
          (hV (x1 + dx + 1) (by omega) (by omega) (y1 + k) (by omega) (by omega))
          (hH (x1 + dx) (by omega) (by omega) (y1 + k + 1) (by omega) (by omega))
          (hV (x1 + dx) (by omega) (by omega) (y1 + k) (by omega) (by omega))
    have heq : x1 + (dx + 1) = x1 + dx + 1 := by omega
    rw [heq]
    exact hstrip dy (le_refl dy)

lemma sum_Ico_step_mod3 (g : Nat → Fin 3) {a b : Nat} (hab : a ≤ b)
    (hne : ∀ k, a ≤ k → k < b → g k ≠ g (k + 1)) :
    ((∑ k ∈ Finset.Ico a b, step3 (g k) (g (k + 1))) - ((g b).val - (g a).val : Int)) % 3 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (by omega)]
    have hih := ih (fun k hk1 hk2 => hne k hk1 (by omega))
    have hst := step3_mod3 (g (a + d)) (g (a + d + 1)) (hne (a + d) (by omega) (by omega))
    omega

lemma sum_Ico_step_mod2 (g : Nat → Fin 3) {a b : Nat} (hab : a ≤ b) :
    ((∑ k ∈ Finset.Ico a b, step3 (g k) (g (k + 1))) - ((b - a : Nat) : Int)) % 2 = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (by omega)]
    have hst := step3_mod2 (g (a + d)) (g (a + d + 1))
    omega

lemma sum_Ico_step_bounds (g : Nat → Fin 3) {a b : Nat} (hab : a ≤ b) :
    -((b - a : Nat) : Int) ≤ (∑ k ∈ Finset.Ico a b, step3 (g k) (g (k + 1))) ∧
    (∑ k ∈ Finset.Ico a b, step3 (g k) (g (k + 1))) ≤ ((b - a : Nat) : Int) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (by omega)]
    have hst := step3_abs_le (g (a + d)) (g (a + d + 1))
    omega

lemma hole_wind_bound (f : Nat → Nat → Fin 3) (x1 y1 l : Nat)
    (hBot : ∀ x, x1 ≤ x → x < x1 + l → f x y1 ≠ f (x + 1) y1)
    (hTop : ∀ x, x1 ≤ x → x < x1 + l → f x (y1 + l) ≠ f (x + 1) (y1 + l))
    (hLft : ∀ y, y1 ≤ y → y < y1 + l → f x1 y ≠ f x1 (y + 1))
    (hRgt : ∀ y, y1 ≤ y → y < y1 + l → f (x1 + l) y ≠ f (x1 + l) (y + 1)) :
    -(6 * ((4 * l / 6 : Nat) : Int)) ≤ rectWind f x1 (x1 + l) y1 (y1 + l) ∧
    rectWind f x1 (x1 + l) y1 (y1 + l) ≤ 6 * ((4 * l / 6 : Nat) : Int) := by
  unfold rectWind hEdge vEdge
  have hm1 := sum_Ico_step_mod3 (fun x => f x y1) (Nat.le_add_right x1 l) hBot
  have hm2 := sum_Ico_step_mod3 (fun y => f (x1 + l) y) (Nat.le_add_right y1 l) hRgt
  have hm3 := sum_Ico_step_mod3 (fun x => f x (y1 + l)) (Nat.le_add_right x1 l) hTop
  have hm4 := sum_Ico_step_mod3 (fun y => f x1 y) (Nat.le_add_right y1 l) hLft
  have hp1 := sum_Ico_step_mod2 (fun x => f x y1) (Nat.le_add_right x1 l)
  have hp2 := sum_Ico_step_mod2 (fun y => f (x1 + l) y) (Nat.le_add_right y1 l)
  have hp3 := sum_Ico_step_mod2 (fun x => f x (y1 + l)) (Nat.le_add_right x1 l)
  have hp4 := sum_Ico_step_mod2 (fun y => f x1 y) (Nat.le_add_right y1 l)
  have hb1 := sum_Ico_step_bounds (fun x => f x y1) (Nat.le_add_right x1 l)
  have hb2 := sum_Ico_step_bounds (fun y => f (x1 + l) y) (Nat.le_add_right y1 l)
  have hb3 := sum_Ico_step_bounds (fun x => f x (y1 + l)) (Nat.le_add_right x1 l)
  have hb4 := sum_Ico_step_bounds (fun y => f x1 y) (Nat.le_add_right y1 l)
  have hsub1 : x1 + l - x1 = l := by omega
  have hsub2 : y1 + l - y1 = l := by omega
  rw [hsub1] at hp1 hp3 hb1 hb3
  rw [hsub2] at hp2 hp4 hb2 hb4
  omega

-- ===================== Explicit Word & Height Construction =====================

section Params
variable (s b l : Nat)

def pVal : Nat := b + l
def DVal : Nat := s * pVal b l + b
def KVal : Nat := 4 * l / 6

def mjVal (j : Nat) : Nat :=
  3 * s * min (j + 1) (s - (j + 1)) * KVal l + 1

def cjVal (j : Nat) : Nat :=
  b / (2 * mjVal s l j)

def offVal : Nat → Nat
  | 0 => 0
  | k + 1 => offVal k + cjVal s b l k

lemma offVal_eq_sum (k : Nat) :
    offVal s b l k = ∑ j : Fin k, cjVal s b l j.val := by
  induction k with
  | zero => simp [offVal]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    rfl

lemma offVal_mono {a c : Nat} (h : a ≤ c) : offVal s b l a ≤ offVal s b l c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, offVal]
    omega

def nVal : Nat := ∑ j : Fin (s - 1), cjVal s b l j.val

lemma offVal_sub_one : offVal s b l (s - 1) = nVal s b l :=
  offVal_eq_sum s b l (s - 1)

def stepDir (u : Fin (nVal s b l) → Bool) (x : Nat) : Int :=
  let p := pVal b l
  let q := x / p
  let rem := x % p
  if hq : 1 ≤ q ∧ q < s then
    let j := q - 1
    let m := mjVal s l j
    let c := cjVal s b l j
    let r := rem / (2 * m)
    let t := rem % (2 * m)
    if hr : r < c then
      let idx : Fin (nVal s b l) := ⟨offVal s b l j + r, by
        have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
        rw [offVal_sub_one] at hle
        rw [offVal] at hle
        omega⟩
      if u idx then (if t < m then 1 else -1) else (if t < m then -1 else 1)
    else 1
  else 1

lemma stepDir_pm1 (u : Fin (nVal s b l) → Bool) (x : Nat) :
    stepDir s b l u x = 1 ∨ stepDir s b l u x = -1 := by
  unfold stepDir
  dsimp only
  split_ifs <;> simp

def HVal (u : Fin (nVal s b l) → Bool) (x : Nat) : Int :=
  ∑ k ∈ Finset.range x, stepDir s b l u k

lemma HVal_zero (u : Fin (nVal s b l) → Bool) : HVal s b l u 0 = 0 := by
  simp [HVal]

lemma HVal_succ (u : Fin (nVal s b l) → Bool) (x : Nat) :
    HVal s b l u (x + 1) = HVal s b l u x + stepDir s b l u x := by
  unfold HVal
  rw [Finset.sum_range_succ]

lemma HVal_step_pm1 (u : Fin (nVal s b l) → Bool) (x : Nat) :
    HVal s b l u (x + 1) = HVal s b l u x + 1 ∨ HVal s b l u (x + 1) = HVal s b l u x - 1 := by
  rw [HVal_succ]
  rcases stepDir_pm1 s b l u x with h | h <;> rw [h] <;> omega

lemma HVal_bounds (u : Fin (nVal s b l) → Bool) (x : Nat) :
    -(x : Int) ≤ HVal s b l u x ∧ HVal s b l u x ≤ (x : Int) := by
  induction x with
  | zero => simp [HVal_zero]
  | succ x ih =>
    rcases HVal_step_pm1 s b l u x with h | h <;> omega

lemma HVal_mod2 (u : Fin (nVal s b l) → Bool) (x : Nat) :
    (HVal s b l u x - (x : Int)) % 2 = 0 := by
  induction x with
  | zero => simp [HVal_zero]
  | succ x ih =>
    rcases HVal_step_pm1 s b l u x with h | h <;> omega

def WVal (u : Fin (nVal s b l) → Bool) (x : Nat) : Fin 3 :=
  ofInt3 (HVal s b l u x)

lemma step3_WVal (u : Fin (nVal s b l) → Bool) (x : Nat) :
    step3 (WVal s b l u x) (WVal s b l u (x + 1)) = stepDir s b l u x := by
  unfold WVal
  rw [HVal_succ]
  rcases stepDir_pm1 s b l u x with h | h
  · rw [h]; exact step3_ofInt3_add_one _
  · rw [h]; exact step3_ofInt3_sub_one _

lemma sum_step3_WVal_Ico (u : Fin (nVal s b l) → Bool) {a c : Nat} (hac : a ≤ c) :
    (∑ x ∈ Finset.Ico a c, step3 (WVal s b l u x) (WVal s b l u (x + 1))) =
      HVal s b l u c - HVal s b l u a := by
  have h1 : (∑ x ∈ Finset.Ico a c, step3 (WVal s b l u x) (WVal s b l u (x + 1))) =
      ∑ x ∈ Finset.Ico a c, stepDir s b l u x := by
    apply Finset.sum_congr rfl
    intro x _
    exact step3_WVal s b l u x
  rw [h1]
  unfold HVal
  have h2 := Finset.sum_Ico_consecutive (f := stepDir s b l u) (Nat.zero_le a) hac
  simp only [Nat.Ico_zero_eq_range] at h2
  omega

lemma stepDir_lt_p (u : Fin (nVal s b l) → Bool) {x : Nat} (hx : x < pVal b l) :
    stepDir s b l u x = 1 := by
  unfold stepDir
  dsimp only
  have hq : x / pVal b l = 0 := Nat.div_eq_of_lt hx
  have hnot : ¬ (1 ≤ x / pVal b l ∧ x / pVal b l < s) := by omega
  rw [dite_eq_right_iff]
  intro h; exact absurd h hnot

lemma HVal_le_b (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool) {x : Nat} (hx : x ≤ b) :
    HVal s b l u x = x := by
  induction x with
  | zero => simp [HVal_zero]
  | succ x ih =>
    rw [HVal_succ, ih (by omega), stepDir_lt_p s b l u (by unfold pVal; omega)]
    omega

lemma stepDir_ge_sp (hb : 0 < b) (u : Fin (nVal s b l) → Bool) {x : Nat} (hx : s * pVal b l ≤ x) :
    stepDir s b l u x = 1 := by
  unfold stepDir
  dsimp only
  have hp : 0 < pVal b l := by unfold pVal; omega
  have hq : s ≤ x / pVal b l := (Nat.le_div_iff_mul_le hp).2 hx
  have hnot : ¬ (1 ≤ x / pVal b l ∧ x / pVal b l < s) := by omega
  rw [dif_neg hnot]

lemma stepDir_in_block (hb : 0 < b) (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool)
    {j r t : Nat} (hj : j < s - 1) (hr : r < cjVal s b l j) (ht : t < 2 * mjVal s l j) :
    let m := mjVal s l j
    let x := (j + 1) * pVal b l + r * (2 * m) + t
    let idx : Fin (nVal s b l) := ⟨offVal s b l j + r, by
      have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
      rw [offVal_sub_one] at hle; rw [offVal] at hle; omega⟩
    stepDir s b l u x = if u idx then (if t < m then 1 else -1) else (if t < m then -1 else 1) := by
  intro m x idx
  have hm_pos : 0 < m := by unfold m mjVal; omega
  have h2m_pos : 0 < 2 * m := by omega
  have hcm : cjVal s b l j * (2 * m) ≤ b := by
    simpa [cjVal, m, Nat.mul_comm] using Nat.mul_div_le b (2 * m)
  have hrem_lt_b : r * (2 * m) + t < b := by
    have : (r + 1) * (2 * m) ≤ cjVal s b l j * (2 * m) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hrem_lt_p : r * (2 * m) + t < pVal b l := by unfold pVal; omega
  have hp_pos : 0 < pVal b l := by unfold pVal; omega
  have hq : x / pVal b l = j + 1 := by
    have hx_eq : x = (r * (2 * m) + t) + pVal b l * (j + 1) := by ring
    rw [hx_eq, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hrem_lt_p, zero_add]
  have hrem : x % pVal b l = r * (2 * m) + t := by
    have hx_eq : x = (r * (2 * m) + t) + pVal b l * (j + 1) := by ring
    rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt_p]
  have hdiv2m : (r * (2 * m) + t) / (2 * m) = r := by
    have : r * (2 * m) + t = t + (2 * m) * r := by ring
    rw [this, Nat.add_mul_div_left _ _ h2m_pos, Nat.div_eq_of_lt ht, zero_add]
  have hmod2m : (r * (2 * m) + t) % (2 * m) = t := by
    have : r * (2 * m) + t = t + (2 * m) * r := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  unfold stepDir
  dsimp only
  have hq_cond : 1 ≤ x / pVal b l ∧ x / pVal b l < s := by omega
  rw [dif_pos hq_cond]
  simp only [hq, hrem, Nat.add_sub_cancel]
  have hdiv2m' : (r * (2 * m) + t) / (2 * mjVal s l j) = r := hdiv2m
  have hmod2m' : (r * (2 * m) + t) % (2 * mjVal s l j) = t := hmod2m
  simp only [hdiv2m', hmod2m']
  rw [dif_pos hr]

lemma stepDir_tail_in_band (hb : 0 < b) (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool)
    {j rem : Nat} (hj : j < s - 1) (hlo : cjVal s b l j * (2 * mjVal s l j) ≤ rem)
    (hhi : rem < pVal b l) :
    stepDir s b l u ((j + 1) * pVal b l + rem) = 1 := by
  set m := mjVal s l j
  set c := cjVal s b l j
  have hp_pos : 0 < pVal b l := by unfold pVal; omega
  have h2m_pos : 0 < 2 * m := by unfold m mjVal; omega
  set x := (j + 1) * pVal b l + rem
  have hx_eq : x = rem + pVal b l * (j + 1) := by ring
  have hq : x / pVal b l = j + 1 := by
    rw [hx_eq, Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hhi, zero_add]
  have hrem : x % pVal b l = rem := by
    rw [hx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]
  have hdiv : c ≤ rem / (2 * m) := (Nat.le_div_iff_mul_le h2m_pos).2 hlo
  unfold stepDir
  dsimp only
  have hq_cond : 1 ≤ x / pVal b l ∧ x / pVal b l < s := by omega
  rw [dif_pos hq_cond]
  simp only [hq, hrem, Nat.add_sub_cancel]
  have hnot : ¬ (rem / (2 * mjVal s l j) < cjVal s b l j) := by
    change ¬ (rem / (2 * m) < c); omega
  rw [dif_neg hnot]

lemma sum_block_first_half (hb : 0 < b) (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool)
    {j r : Nat} (hj : j < s - 1) (hr : r < cjVal s b l j) :
    let m := mjVal s l j
    let x0 := (j + 1) * pVal b l + r * (2 * m)
    let idx : Fin (nVal s b l) := ⟨offVal s b l j + r, by
      have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
      rw [offVal_sub_one] at hle; rw [offVal] at hle; omega⟩
    (∑ t ∈ Finset.range m, stepDir s b l u (x0 + t)) = if u idx then (m : Int) else -(m : Int) := by
  intro m x0 idx
  have hcongr : (∑ t ∈ Finset.range m, stepDir s b l u (x0 + t)) =
      ∑ _t ∈ Finset.range m, (if u idx then (1 : Int) else -1) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hs := stepDir_in_block s b l hb hl u hj hr (t := t) (by omega)
    dsimp only at hs
    rw [hs]
    have ht' : t < mjVal s l j := ht
    simp [ht', idx]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  cases h : u idx <;> simp

lemma sum_block_second_half (hb : 0 < b) (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool)
    {j r : Nat} (hj : j < s - 1) (hr : r < cjVal s b l j) :
    let m := mjVal s l j
    let x0 := (j + 1) * pVal b l + r * (2 * m)
    let idx : Fin (nVal s b l) := ⟨offVal s b l j + r, by
      have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
      rw [offVal_sub_one] at hle; rw [offVal] at hle; omega⟩
    (∑ t ∈ Finset.range m, stepDir s b l u (x0 + m + t)) = if u idx then -(m : Int) else (m : Int) := by
  intro m x0 idx
  have hcongr : (∑ t ∈ Finset.range m, stepDir s b l u (x0 + m + t)) =
      ∑ _t ∈ Finset.range m, (if u idx then (-1 : Int) else 1) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hs := stepDir_in_block s b l hb hl u hj hr (t := m + t) (by omega)
    dsimp only at hs
    have heq : x0 + m + t = (j + 1) * pVal b l + r * (2 * m) + (m + t) := by omega
    rw [heq, hs]
    have hnot : ¬ (m + t < mjVal s l j) := by change ¬ (m + t < m); omega
    simp [hnot, idx]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  cases h : u idx <;> simp

lemma sum_block_full (hb : 0 < b) (hl : 2 ≤ l) (u : Fin (nVal s b l) → Bool)
    {j r : Nat} (hj : j < s - 1) (hr : r < cjVal s b l j) :
    let m := mjVal s l j
    let x0 := (j + 1) * pVal b l + r * (2 * m)
    (∑ t ∈ Finset.range (2 * m), stepDir s b l u (x0 + t)) = 0 := by
  intro m x0
  have hsplit : 2 * m = m + m := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 := sum_block_first_half s b l hb hl u hj hr
  have h2 := sum_block_second_half s b l hb hl u hj hr
  dsimp only at h1 h2
  have h2' : (∑ x ∈ Finset.range m, stepDir s b l u (x0 + (m + x))) =
      ∑ x ∈ Finset.range m, stepDir s b l u (x0 + m + x) := by
    apply Finset.sum_congr rfl; intro x _; congr 1; omega
  rw [h2', h1, h2]
  split_ifs <;> omega

lemma sum_block_prefix_le (hb : 0 < b) (hl : 2 ≤ l) {u v : Fin (nVal s b l) → Bool}
    (hincl : ∀ i, u i = true → v i = true)
    {j r t : Nat} (hj : j < s - 1) (hr : r < cjVal s b l j) (ht : t ≤ 2 * mjVal s l j) :
    let m := mjVal s l j
    let x0 := (j + 1) * pVal b l + r * (2 * m)
    (∑ k ∈ Finset.range t, stepDir s b l u (x0 + k)) ≤
      (∑ k ∈ Finset.range t, stepDir s b l v (x0 + k)) := by
  intro m x0
  let idx : Fin (nVal s b l) := ⟨offVal s b l j + r, by
    have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
    rw [offVal_sub_one] at hle; rw [offVal] at hle; omega⟩
  have heval : ∀ (w : Fin (nVal s b l) → Bool), ∀ t' ≤ 2 * m,
      (∑ k ∈ Finset.range t', stepDir s b l w (x0 + k)) =
        if w idx then ((min t' (2 * m - t') : Nat) : Int) else -((min t' (2 * m - t') : Nat) : Int) := by
    intro w t' ht'
    induction t' with
    | zero => simp
    | succ t' ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hs := stepDir_in_block s b l hb hl w hj hr (t := t') (by omega)
      dsimp only at hs
      rw [hs]
      cases hw : w idx <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        split_ifs <;> omega
  rw [heval u t ht, heval v t ht]
  cases hu : u idx
  · cases hv : v idx <;> simp [hu, hv] <;> omega
  · have hv : v idx = true := hincl idx hu
    simp [hu, hv]

lemma sum_k_blocks_zero (hb : 0 < b) (hl : 2 ≤ l) (w : Fin (nVal s b l) → Bool)
    {j k : Nat} (hj : j < s - 1) (hk : k ≤ cjVal s b l j) :
    let m := mjVal s l j
    (∑ t ∈ Finset.range (k * (2 * m)), stepDir s b l w ((j + 1) * pVal b l + t)) = 0 := by
  intro m
  induction k with
  | zero => simp
  | succ k ihk =>
    have hmul : (k + 1) * (2 * m) = k * (2 * m) + 2 * m := by ring
    rw [hmul, Finset.sum_range_add, ihk (by omega), zero_add]
    have hsh : (∑ t ∈ Finset.range (2 * m), stepDir s b l w ((j + 1) * pVal b l + (k * (2 * m) + t))) =
        ∑ t ∈ Finset.range (2 * m), stepDir s b l w ((j + 1) * pVal b l + k * (2 * m) + t) := by
      apply Finset.sum_congr rfl; intro t _; congr 1; omega
    rw [hsh]
    exact sum_block_full s b l hb hl w hj (by omega)

lemma HVal_eq_at_block_starts (hb : 0 < b) (hl : 2 ≤ l) (u v : Fin (nVal s b l) → Bool)
    {q : Nat} (hq : q ≤ s) :
    HVal s b l u (q * pVal b l) = HVal s b l v (q * pVal b l) := by
  induction q with
  | zero => simp [HVal_zero]
  | succ q ih =>
    have hstep : ∀ w : Fin (nVal s b l) → Bool,
        HVal s b l w ((q + 1) * pVal b l) =
          HVal s b l w (q * pVal b l) + ∑ t ∈ Finset.range (pVal b l), stepDir s b l w (q * pVal b l + t) := by
      intro w
      unfold HVal
      have heq : (q + 1) * pVal b l = q * pVal b l + pVal b l := by ring
      rw [heq, Finset.sum_range_add]
    rw [hstep u, hstep v, ih (by omega)]
    congr 1
    by_cases hq0 : q = 0
    · subst hq0
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [zero_mul, zero_add, stepDir_lt_p s b l u ht, stepDir_lt_p s b l v ht]
    · set j := q - 1
      have hj : j < s - 1 := by omega
      have hqj : q = j + 1 := by omega
      rw [hqj]
      set m := mjVal s l j
      set c := cjVal s b l j
      have hcm : c * (2 * m) ≤ pVal b l := by
        have h1 : c * (2 * m) ≤ b := by simpa [c, cjVal, m, Nat.mul_comm] using Nat.mul_div_le b (2 * m)
        unfold pVal; omega
      have hsplit_p : ∀ w : Fin (nVal s b l) → Bool,
          (∑ t ∈ Finset.range (pVal b l), stepDir s b l w ((j + 1) * pVal b l + t)) =
            (∑ t ∈ Finset.range (c * (2 * m)), stepDir s b l w ((j + 1) * pVal b l + t)) +
            (∑ t ∈ Finset.range (pVal b l - c * (2 * m)),
              stepDir s b l w ((j + 1) * pVal b l + (c * (2 * m) + t))) := by
        intro w
        have hp_eq : c * (2 * m) + (pVal b l - c * (2 * m)) = pVal b l := by omega
        have h := Finset.sum_range_add (fun t => stepDir s b l w ((j + 1) * pVal b l + t))
          (c * (2 * m)) (pVal b l - c * (2 * m))
        rwa [hp_eq] at h
      rw [hsplit_p u, hsplit_p v,
        sum_k_blocks_zero s b l hb hl u hj (le_refl c),
        sum_k_blocks_zero s b l hb hl v hj (le_refl c),
        zero_add, zero_add]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have hhi : c * (2 * m) + t < pVal b l := by omega
      have hlo : cjVal s b l j * (2 * mjVal s l j) ≤ c * (2 * m) + t := Nat.le_add_right _ _
      rw [stepDir_tail_in_band s b l hb hl u hj hlo hhi,
          stepDir_tail_in_band s b l hb hl v hj hlo hhi]

lemma HVal_eq_ge_sp (hb : 0 < b) (hl : 2 ≤ l) (u v : Fin (nVal s b l) → Bool)
    {x : Nat} (hx : s * pVal b l ≤ x) :
    HVal s b l u x = HVal s b l v x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction k with
  | zero => simpa using HVal_eq_at_block_starts s b l hb hl u v (le_refl s)
  | succ k ih =>
    have h1 : s * pVal b l + (k + 1) = (s * pVal b l + k) + 1 := by omega
    rw [h1, HVal_succ, HVal_succ, ih,
      stepDir_ge_sp s b l hb u (by omega), stepDir_ge_sp s b l hb v (by omega)]

lemma HVal_le_of_incl (hb : 0 < b) (hl : 2 ≤ l) {u v : Fin (nVal s b l) → Bool}
    (hincl : ∀ i, u i = true → v i = true) (x : Nat) :
    HVal s b l u x ≤ HVal s b l v x := by
  have hp_pos : 0 < pVal b l := by unfold pVal; omega
  set q := x / pVal b l
  set rem := x % pVal b l
  have hx_eq : x = q * pVal b l + rem := by
    have hdm : pVal b l * q + rem = x := Nat.div_add_mod x (pVal b l)
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hrem_lt : rem < pVal b l := Nat.mod_lt x hp_pos
  by_cases hq_ge : s ≤ q
  · have hx_ge : s * pVal b l ≤ x := by
      have : s * pVal b l ≤ q * pVal b l := Nat.mul_le_mul_right _ hq_ge
      omega
    exact le_of_eq (HVal_eq_ge_sp s b l hb hl u v hx_ge)
  · by_cases hq0 : q = 0
    · have hlt : x < pVal b l := by rw [hx_eq, hq0, zero_mul, zero_add]; exact hrem_lt
      have h1 : ∀ w, ∀ y ≤ x, HVal s b l w y = y := by
        intro w y hy
        induction y with
        | zero => simp [HVal_zero]
        | succ y ihy =>
          rw [HVal_succ, ihy (by omega), stepDir_lt_p s b l w (by omega)]
          omega
      rw [h1 u x (le_refl x), h1 v x (le_refl x)]
    · have hq_lt_s : q < s := by omega
      have hq_ge_1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      set j := q - 1 with hj_def
      have hj : j < s - 1 := by omega
      have hqj : q = j + 1 := by omega
      set m := mjVal s l j
      set c := cjVal s b l j
      have hm_pos : 0 < m := by unfold m mjVal; omega
      have h2m_pos : 0 < 2 * m := by omega
      have hbase : HVal s b l u (q * pVal b l) = HVal s b l v (q * pVal b l) :=
        HVal_eq_at_block_starts s b l hb hl u v (by omega)
      have hsplit_x : ∀ w, HVal s b l w x =
          HVal s b l w (q * pVal b l) + ∑ t ∈ Finset.range rem, stepDir s b l w (q * pVal b l + t) := by
        intro w; unfold HVal; conv_lhs => rw [hx_eq]; rw [Finset.sum_range_add]
      rw [hsplit_x u, hsplit_x v, hbase, hqj]
      apply Int.add_le_add_left
      by_cases hrem_in : rem < c * (2 * m)
      · set r := rem / (2 * m)
        set t := rem % (2 * m)
        have hr_lt : r < c := (Nat.div_lt_iff_lt_mul h2m_pos).2 (by simpa [Nat.mul_comm] using hrem_in)
        have ht_lt : t < 2 * m := Nat.mod_lt rem h2m_pos
        have hrem_eq : rem = r * (2 * m) + t := by
          have hdm : 2 * m * r + t = rem := Nat.div_add_mod rem (2 * m)
          rw [Nat.mul_comm (2 * m) r] at hdm
          exact hdm.symm
        have hsp : ∀ w, (∑ k ∈ Finset.range rem, stepDir s b l w ((j + 1) * pVal b l + k)) =
            ∑ k ∈ Finset.range t, stepDir s b l w ((j + 1) * pVal b l + r * (2 * m) + k) := by
          intro w
          conv_lhs => rw [hrem_eq]
          rw [Finset.sum_range_add, sum_k_blocks_zero s b l hb hl w hj (by omega), zero_add]
          apply Finset.sum_congr rfl; intro k _; congr 1; omega
        rw [hsp u, hsp v]
        exact sum_block_prefix_le s b l hb hl hincl hj hr_lt (by omega)
      · have hsp : ∀ w, (∑ k ∈ Finset.range rem, stepDir s b l w ((j + 1) * pVal b l + k)) =
            ∑ k ∈ Finset.range (rem - c * (2 * m)), stepDir s b l w ((j + 1) * pVal b l + (c * (2 * m) + k)) := by
          intro w
          have hrem_eq : rem = c * (2 * m) + (rem - c * (2 * m)) := by omega
          conv_lhs => rw [hrem_eq]
          rw [Finset.sum_range_add, sum_k_blocks_zero s b l hb hl w hj (le_refl c), zero_add]
        rw [hsp u, hsp v]
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hhi : c * (2 * m) + k < pVal b l := by omega
        have hlo : cjVal s b l j * (2 * mjVal s l j) ≤ c * (2 * m) + k := Nat.le_add_right _ _
        rw [stepDir_tail_in_band s b l hb hl u hj hlo hhi,
            stepDir_tail_in_band s b l hb hl v hj hlo hhi]

lemma exists_jr_of_fin (i : Fin (nVal s b l)) :
    ∃ j r, j < s - 1 ∧ r < cjVal s b l j ∧ i.val = offVal s b l j + r := by
  have hi : i.val < offVal s b l (s - 1) := by rw [offVal_sub_one]; exact i.isLt
  have hgen : ∀ k, i.val < offVal s b l k →
      ∃ j r, j < k ∧ r < cjVal s b l j ∧ i.val = offVal s b l j + r := by
    intro k hk
    induction k with
    | zero => simp [offVal] at hk
    | succ k ih =>
      by_cases hlt : i.val < offVal s b l k
      · obtain ⟨j, r, hj, hr, heq⟩ := ih hlt
        exact ⟨j, r, by omega, hr, heq⟩
      · rw [offVal] at hk
        exact ⟨k, i.val - offVal s b l k, by omega, by omega, by omega⟩
  exact hgen (s - 1) hi

lemma HVal_mid_diff (hb : 0 < b) (hl : 2 ≤ l) {u v : Fin (nVal s b l) → Bool}
    {i : Fin (nVal s b l)} (hu : u i = true) (hv : v i = false) :
    ∃ j x0, j < s - 1 ∧
      (j + 1) * pVal b l ≤ x0 ∧ x0 ≤ (j + 1) * pVal b l + b ∧
      HVal s b l u x0 - HVal s b l v x0 = 2 * (mjVal s l j : Int) := by
  obtain ⟨j, r, hj, hr, hi_eq⟩ := exists_jr_of_fin s b l i
  set m := mjVal s l j
  set c := cjVal s b l j
  set xStart := (j + 1) * pVal b l + r * (2 * m)
  set x0 := xStart + m
  have hcm : c * (2 * m) ≤ b := by
    simpa [c, cjVal, m, Nat.mul_comm] using Nat.mul_div_le b (2 * m)
  have hx0_le : x0 ≤ (j + 1) * pVal b l + b := by
    have hrm : (r + 1) * (2 * m) ≤ c * (2 * m) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (r + 1) * (2 * m) = r * (2 * m) + 2 * m := by ring
    omega
  refine ⟨j, x0, hj, by omega, hx0_le, ?_⟩
  have hbase_q : HVal s b l u ((j + 1) * pVal b l) = HVal s b l v ((j + 1) * pVal b l) :=
    HVal_eq_at_block_starts s b l hb hl u v (by omega)
  have hstart : ∀ w : Fin (nVal s b l) → Bool,
      HVal s b l w xStart = HVal s b l w ((j + 1) * pVal b l) := by
    intro w
    unfold HVal
    rw [Finset.sum_range_add, sum_k_blocks_zero s b l hb hl w hj (by omega), add_zero]
  have hmid : ∀ w, HVal s b l w x0 = HVal s b l w xStart + ∑ t ∈ Finset.range m, stepDir s b l w (xStart + t) := by
    intro w; unfold HVal; exact Finset.sum_range_add _ xStart m
  rw [hmid u, hmid v, hstart u, hstart v, hbase_q]
  have h1 := sum_block_first_half s b l hb hl u hj hr
  have h2 := sum_block_first_half s b l hb hl v hj hr
  dsimp only at h1 h2
  have hidx : (⟨offVal s b l j + r, by
    have hle : offVal s b l (j + 1) ≤ offVal s b l (s - 1) := offVal_mono s b l (by omega)
    rw [offVal_sub_one] at hle; rw [offVal] at hle; omega⟩ : Fin (nVal s b l)) = i := Fin.ext hi_eq.symm
  rw [hidx] at h1 h2
  rw [h1, h2, hu, hv]
  simp
  ring

-- ===================== Period-Grid Winding Bound on Mesh =====================

lemma mesh_period_block_bound (hb : 0 < b) (hl : 2 ≤ l) (f : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
      (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1)))
    {ix iy : Nat} (hix : ix < s) (hiy : iy < s) :
    -(6 * (KVal l : Int)) ≤ rectWind f (ix * pVal b l) ((ix + 1) * pVal b l) (iy * pVal b l) ((iy + 1) * pVal b l) ∧
    rectWind f (ix * pVal b l) ((ix + 1) * pVal b l) (iy * pVal b l) ((iy + 1) * pVal b l) ≤ 6 * (KVal l : Int) := by
  set p := pVal b l
  have hp_def : p = b + l := rfl
  have hbp : b < p := by omega
  have hD_ge_x : (ix + 1) * p ≤ DVal s b l := by
    have : (ix + 1) * p ≤ s * p := Nat.mul_le_mul_right _ (by omega)
    change (ix + 1) * p ≤ s * p + b; omega
  have hD_ge_y : (iy + 1) * p ≤ DVal s b l := by
    have : (iy + 1) * p ≤ s * p := Nat.mul_le_mul_right _ (by omega)
    change (iy + 1) * p ≤ s * p + b; omega
  have hix_end : (ix + 1) * p = ix * p + b + l := by nlinarith
  have hiy_end : (iy + 1) * p = iy * p + b + l := by nlinarith
  have hsx := rectWind_split_x f (x1 := ix * p) (xm := ix * p + b) (x2 := (ix + 1) * p)
    (y1 := iy * p) (y2 := (iy + 1) * p) (by omega) (by omega)
  have hleft_zero : rectWind f (ix * p) (ix * p + b) (iy * p) ((iy + 1) * p) = 0 := by
    apply rectWind_zero_of_all_legal f (by omega) (by omega)
    · intro x hx1 hx2 y hy1 hy2
      have hmx : x % p ≤ b := mod_in_band (q := ix) hbp hx1 (by omega)
      have hmx1 : (x + 1) % p ≤ b := mod_in_band (q := ix) hbp (by omega) (by omega)
      exact (hleg x (by omega) y (by omega) (Or.inl hmx)).1 (by omega) (Or.inl hmx1)
    · intro x hx1 hx2 y hy1 hy2
      have hmx : x % p ≤ b := mod_in_band (q := ix) hbp hx1 hx2
      exact (hleg x (by omega) y (by omega) (Or.inl hmx)).2 (by omega) (Or.inl hmx)
  have hsy := rectWind_split_y f (x1 := ix * p + b) (x2 := (ix + 1) * p)
    (y1 := iy * p) (ym := iy * p + b) (y2 := (iy + 1) * p) (by omega) (by omega)
  have hbot_zero : rectWind f (ix * p + b) ((ix + 1) * p) (iy * p) (iy * p + b) = 0 := by
    apply rectWind_zero_of_all_legal f (by omega) (by omega)
    · intro x hx1 hx2 y hy1 hy2
      have hmy : y % p ≤ b := mod_in_band (q := iy) hbp hy1 hy2
      exact (hleg x (by omega) y (by omega) (Or.inr hmy)).1 (by omega) (Or.inr hmy)
    · intro x hx1 hx2 y hy1 hy2
      have hmy : y % p ≤ b := mod_in_band (q := iy) hbp hy1 (by omega)
      have hmy1 : (y + 1) % p ≤ b := mod_in_band (q := iy) hbp (by omega) (by omega)
      exact (hleg x (by omega) y (by omega) (Or.inr hmy)).2 (by omega) (Or.inr hmy1)
  rw [hsx, hleft_zero, zero_add, hsy, hbot_zero, zero_add, hix_end, hiy_end]
  apply hole_wind_bound f (ix * p + b) (iy * p + b) l
  · intro x hx1 hx2
    have hmy : (iy * p + b) % p ≤ b := mod_in_band (q := iy) hbp (by omega) (le_refl _)
    exact (hleg x (by omega) (iy * p + b) (by omega) (Or.inr hmy)).1 (by omega) (Or.inr hmy)
  · intro x hx1 hx2
    have hmy : (iy * p + b + l) % p ≤ b := by
      rw [← hiy_end]; exact mod_in_band (q := iy + 1) hbp (le_refl _) (by omega)
    exact (hleg x (by omega) (iy * p + b + l) (by omega) (Or.inr hmy)).1 (by omega) (Or.inr hmy)
  · intro y hy1 hy2
    have hmx : (ix * p + b) % p ≤ b := mod_in_band (q := ix) hbp (by omega) (le_refl _)
    exact (hleg (ix * p + b) (by omega) y (by omega) (Or.inl hmx)).2 (by omega) (Or.inl hmx)
  · intro y hy1 hy2
    have hmx : (ix * p + b + l) % p ≤ b := by
      rw [← hix_end]; exact mod_in_band (q := ix + 1) hbp (le_refl _) (by omega)
    exact (hleg (ix * p + b + l) (by omega) y (by omega) (Or.inl hmx)).2 (by omega) (Or.inl hmx)

lemma mesh_grid_bound (hb : 0 < b) (hl : 2 ≤ l) (f : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
      (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1)))
    {a c : Nat} (hac : a ≤ c) (hc : c ≤ s) :
    -(((c - a) * s : Nat) * (6 * (KVal l : Int))) ≤ rectWind f (a * pVal b l) (c * pVal b l) 0 (s * pVal b l) ∧
    rectWind f (a * pVal b l) (c * pVal b l) 0 (s * pVal b l) ≤ ((c - a) * s : Nat) * (6 * (KVal l : Int)) := by
  set p := pVal b l
  have hcol : ∀ ix < s,
      -(s * (6 * (KVal l : Int))) ≤ rectWind f (ix * p) ((ix + 1) * p) 0 (s * p) ∧
      rectWind f (ix * p) ((ix + 1) * p) 0 (s * p) ≤ s * (6 * (KVal l : Int)) := by
    intro ix hix
    have hgen : ∀ k ≤ s,
        -(k * (6 * (KVal l : Int))) ≤ rectWind f (ix * p) ((ix + 1) * p) 0 (k * p) ∧
        rectWind f (ix * p) ((ix + 1) * p) 0 (k * p) ≤ k * (6 * (KVal l : Int)) := by
      intro k hk
      induction k with
      | zero => simp [rectWind_empty_y]
      | succ k ih =>
        have hsy := rectWind_split_y f (x1 := ix * p) (x2 := (ix + 1) * p)
          (y1 := 0) (ym := k * p) (y2 := (k + 1) * p) (Nat.zero_le _) (Nat.mul_le_mul_right _ (by omega))
        rw [hsy]
        have h1 := ih (by omega)
        have h2 := mesh_period_block_bound s b l hb hl f hleg (ix := ix) (iy := k) hix (by omega)
        change -(6 * (KVal l : Int)) ≤ rectWind f (ix * p) ((ix + 1) * p) (k * p) ((k + 1) * p) ∧
          rectWind f (ix * p) ((ix + 1) * p) (k * p) ((k + 1) * p) ≤ 6 * (KVal l : Int) at h2
        push_cast
        constructor <;> linarith
    exact hgen s (le_refl s)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  clear hac
  have hsub : a + d - a = d := by omega
  rw [hsub]
  clear hsub
  induction d with
  | zero => simp [rectWind_empty_x]
  | succ d ih =>
    have hsx := rectWind_split_x f (x1 := a * p) (xm := (a + d) * p) (x2 := (a + (d + 1)) * p)
      (y1 := 0) (y2 := s * p)
      (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
    rw [hsx]
    have h1 := ih (by omega)
    have h2 := hcol (a + d) (by omega)
    have heq : (a + (d + 1)) * p = (a + d + 1) * p := by ring
    rw [heq]
    push_cast at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma mesh_band_zero (hb : 0 < b) (hl : 2 ≤ l) (f : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
      (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1)))
    {q x1 x2 : Nat} (hq : q ≤ s) (h1 : q * pVal b l ≤ x1) (h12 : x1 ≤ x2) (h2 : x2 ≤ q * pVal b l + b) :
    rectWind f x1 x2 0 (DVal s b l) = 0 := by
  have hbp : b < pVal b l := by unfold pVal; omega
  have hD_ge : x2 ≤ DVal s b l := by
    unfold DVal; have : q * pVal b l ≤ s * pVal b l := Nat.mul_le_mul_right _ hq; omega
  apply rectWind_zero_of_all_legal f h12 (Nat.zero_le _)
  · intro x hx1 hx2 y hy1 hy2
    have hmx : x % pVal b l ≤ b := mod_in_band (q := q) hbp (by omega) (by omega)
    have hmx1 : (x + 1) % pVal b l ≤ b := mod_in_band (q := q) hbp (by omega) (by omega)
    exact (hleg x (by omega) y (by omega) (Or.inl hmx)).1 (by omega) (Or.inl hmx1)
  · intro x hx1 hx2 y hy1 hy2
    have hmx : x % pVal b l ≤ b := mod_in_band (q := q) hbp (by omega) (by omega)
    exact (hleg x (by omega) y (by omega) (Or.inl hmx)).2 (by omega) (Or.inl hmx)

lemma mesh_top_strip_zero (hb : 0 < b) (hl : 2 ≤ l) (f : Nat → Nat → Fin 3)
    (hleg : ∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
      (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
      (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1)))
    {x1 x2 : Nat} (h12 : x1 ≤ x2) (h2 : x2 ≤ DVal s b l) :
    rectWind f x1 x2 (s * pVal b l) (DVal s b l) = 0 := by
  have hbp : b < pVal b l := by unfold pVal; omega
  have hD_eq : DVal s b l = s * pVal b l + b := rfl
  apply rectWind_zero_of_all_legal f h12 (by omega)
  · intro x hx1 hx2 y hy1 hy2
    have hmy : y % pVal b l ≤ b := mod_in_band (q := s) hbp hy1 (by omega)
    exact (hleg x (by omega) y (by omega) (Or.inr hmy)).1 (by omega) (Or.inr hmy)
  · intro x hx1 hx2 y hy1 hy2
    have hmy : y % pVal b l ≤ b := mod_in_band (q := s) hbp hy1 (by omega)
    have hmy1 : (y + 1) % pVal b l ≤ b := mod_in_band (q := s) hbp (by omega) (by omega)
    exact (hleg x (by omega) y (by omega) (Or.inr hmy)).2 (by omega) (Or.inr hmy1)

-- ===================== Main Theorem Body =====================

lemma main_proof (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) :
    ∃ (W : (Fin (nVal s b l) → Bool) → Nat → Fin 3) (e : Fin 3) (d : Int),
      (∀ u, W u 0 = 0 ∧ W u (DVal s b l) = e ∧
        (∑ x ∈ Finset.range (DVal s b l), step3 (W u x) (W u (x + 1))) = d) ∧
      ∀ u v : (Fin (nVal s b l) → Bool),
        (∃ f : Nat → Nat → Fin 3,
          (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l,
            (x ≤ b ∨ s * pVal b l ≤ x ∨ y ≤ b ∨ s * pVal b l ≤ y) →
            (x < DVal s b l → (x + 1 ≤ b ∨ s * pVal b l ≤ x + 1 ∨ y ≤ b ∨ s * pVal b l ≤ y) → f x y ≠ f (x + 1) y) ∧
            (y < DVal s b l → (x ≤ b ∨ s * pVal b l ≤ x ∨ y + 1 ≤ b ∨ s * pVal b l ≤ y + 1) → f x y ≠ f x (y + 1))) ∧
          ∀ j ≤ DVal s b l, f j 0 = W v j ∧ f j (DVal s b l) = W u j + Fin.ofNat 3 (DVal s b l) ∧
            f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e + Fin.ofNat 3 j) ∧
        ((∃ f : Nat → Nat → Fin 3,
          (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l,
            (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
            (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
            (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1))) ∧
          ∀ j ≤ DVal s b l, f j 0 = W v j ∧ f j (DVal s b l) = W u j + Fin.ofNat 3 (DVal s b l) ∧
            f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e + Fin.ofNat 3 j) ↔
          (∀ i, u i = true → v i = true)) ∧
        ((∀ i, u i = true → v i = true) →
          ∃ f : Nat → Nat → Fin 3,
            (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, True →
              (x < DVal s b l → True → f x y ≠ f (x + 1) y) ∧
              (y < DVal s b l → True → f x y ≠ f x (y + 1))) ∧
            ∀ j ≤ DVal s b l, f j 0 = W v j ∧ f j (DVal s b l) = W u j + Fin.ofNat 3 (DVal s b l) ∧
              f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e + Fin.ofNat 3 j) := by
  let d0 : Int := HVal s b l (fun _ => false) (DVal s b l)
  let e0 : Fin 3 := ofInt3 d0
  have hHd : ∀ u, HVal s b l u (DVal s b l) = d0 := fun u =>
    HVal_eq_ge_sp s b l hb hl u (fun _ => false) (by unfold DVal; omega)
  refine ⟨WVal s b l, e0, d0, ?_, ?_⟩
  · intro u
    refine ⟨by simp [WVal, HVal_zero, ofInt3_zero], ?_, ?_⟩
    · simp [WVal, e0, hHd u]
    · have hsum := sum_step3_WVal_Ico s b l u (Nat.zero_le (DVal s b l))
      simp only [Nat.Ico_zero_eq_range, HVal_zero, sub_zero, hHd u] at hsum
      exact hsum
  · intro u v
    have hSolid : (∀ i, u i = true → v i = true) →
        ∃ f : Nat → Nat → Fin 3,
          (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, True →
            (x < DVal s b l → True → f x y ≠ f (x + 1) y) ∧
            (y < DVal s b l → True → f x y ≠ f x (y + 1))) ∧
          ∀ j ≤ DVal s b l, f j 0 = WVal s b l v j ∧ f j (DVal s b l) = WVal s b l u j + Fin.ofNat 3 (DVal s b l) ∧
            f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e0 + Fin.ofNat 3 j := by
      intro hincl
      let h : Nat → Nat → Int := fun x y => min (HVal s b l v x + y) (HVal s b l u x + 2 * (DVal s b l : Int) - y)
      refine ⟨fun x y => ofInt3 (h x y), ?_, ?_⟩
      · intro x hx y hy _
        constructor
        · intro hxlt _
          apply ofInt3_ne_of_step
          have hv := HVal_step_pm1 s b l v x
          have hu := HVal_step_pm1 s b l u x
          have hpv := HVal_mod2 s b l v x
          have hpu := HVal_mod2 s b l u x
          have hpv1 := HVal_mod2 s b l v (x + 1)
          have hpu1 := HVal_mod2 s b l u (x + 1)
          dsimp only [h]
          omega
        · intro hylt _
          apply ofInt3_ne_of_step
          have hpv := HVal_mod2 s b l v x
          have hpu := HVal_mod2 s b l u x
          dsimp only [h]
          omega
      · intro j hj
        have hle := HVal_le_of_incl s b l hb hl hincl j
        have hbu := HVal_bounds s b l u j
        have hbv := HVal_bounds s b l v j
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [h, WVal]; congr 1; omega
        · dsimp only [h, WVal]
          have : min (HVal s b l v j + (DVal s b l : Int)) (HVal s b l u j + 2 * (DVal s b l : Int) - (DVal s b l : Int)) =
              HVal s b l u j + (DVal s b l : Int) := by omega
          rw [this, ofInt3_add]
        · dsimp only [h]; rw [HVal_zero, HVal_zero]
          have : min (0 + (j : Int)) (0 + 2 * (DVal s b l : Int) - (j : Int)) = (j : Int) := by omega
          rw [this, ofInt3_nat]
        · dsimp only [h, e0]; rw [hHd u, hHd v]
          have : min (d0 + (j : Int)) (d0 + 2 * (DVal s b l : Int) - (j : Int)) = d0 + (j : Int) := by omega
          rw [this, ofInt3_add]
    have hFrame : ∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x ≤ b ∨ s * pVal b l ≤ x ∨ y ≤ b ∨ s * pVal b l ≤ y) →
          (x < DVal s b l → (x + 1 ≤ b ∨ s * pVal b l ≤ x + 1 ∨ y ≤ b ∨ s * pVal b l ≤ y) → f x y ≠ f (x + 1) y) ∧
          (y < DVal s b l → (x ≤ b ∨ s * pVal b l ≤ x ∨ y + 1 ≤ b ∨ s * pVal b l ≤ y + 1) → f x y ≠ f x (y + 1))) ∧
        ∀ j ≤ DVal s b l, f j 0 = WVal s b l v j ∧ f j (DVal s b l) = WVal s b l u j + Fin.ofNat 3 (DVal s b l) ∧
          f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e0 + Fin.ofNat 3 j := by
      let hF : Nat → Nat → Int := fun x y => if y ≤ b then HVal s b l v x + y else HVal s b l u x + y
      have hsp_gt : b + 1 < s * pVal b l := by unfold pVal; nlinarith
      refine ⟨fun x y => ofInt3 (hF x y), ?_, ?_⟩
      · intro x hx y hy hxy
        constructor
        · intro hxlt _
          apply ofInt3_ne_of_step
          dsimp only [hF]
          split_ifs
          · rcases HVal_step_pm1 s b l v x with h | h <;> omega
          · rcases HVal_step_pm1 s b l u x with h | h <;> omega
        · intro hylt hxy1
          apply ofInt3_ne_of_step
          dsimp only [hF]
          by_cases hyb : y ≤ b
          · by_cases hy1b : y + 1 ≤ b
            · simp only [hyb, hy1b, ↓reduceIte]; omega
            · have hxe : x ≤ b ∨ s * pVal b l ≤ x := by omega
              have heq : HVal s b l u x = HVal s b l v x := by
                rcases hxe with hxb | hxsp
                · rw [HVal_le_b s b l hl u hxb, HVal_le_b s b l hl v hxb]
                · exact HVal_eq_ge_sp s b l hb hl u v hxsp
              simp only [hyb, hy1b, ↓reduceIte, heq]; omega
          · have hy1b : ¬ (y + 1 ≤ b) := by omega
            simp only [hyb, hy1b, ↓reduceIte]; omega
      · intro j hj
        have hDb : ¬ (DVal s b l ≤ b) := by unfold DVal pVal; nlinarith
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [hF, WVal]; simp
        · dsimp only [hF, WVal]; simp only [hDb, ↓reduceIte]; exact ofInt3_add _ _
        · dsimp only [hF]; rw [HVal_zero, HVal_zero]; split_ifs <;> simp [ofInt3_nat]
        · dsimp only [hF, e0]; rw [hHd u, hHd v]; split_ifs <;> exact ofInt3_add _ _
    have hMeshToIncl : (∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ DVal s b l, ∀ y ≤ DVal s b l, (x % pVal b l ≤ b ∨ y % pVal b l ≤ b) →
          (x < DVal s b l → ((x + 1) % pVal b l ≤ b ∨ y % pVal b l ≤ b) → f x y ≠ f (x + 1) y) ∧
          (y < DVal s b l → (x % pVal b l ≤ b ∨ (y + 1) % pVal b l ≤ b) → f x y ≠ f x (y + 1))) ∧
        ∀ j ≤ DVal s b l, f j 0 = WVal s b l v j ∧ f j (DVal s b l) = WVal s b l u j + Fin.ofNat 3 (DVal s b l) ∧
          f 0 j = Fin.ofNat 3 j ∧ f (DVal s b l) j = e0 + Fin.ofNat 3 j) →
        ∀ i, u i = true → v i = true := by
      rintro ⟨f, hleg, hbd⟩ i hu
      by_contra hnv
      have hv : v i = false := by cases h : v i <;> simp_all
      obtain ⟨j, x0, hj, hx0_lo, hx0_hi, hdiff⟩ := HVal_mid_diff s b l hb hl hu hv
      have hD_def : DVal s b l = s * pVal b l + b := rfl
      have hjp_le_sp : (j + 1) * pVal b l ≤ s * pVal b l := Nat.mul_le_mul_right _ (by omega)
      have hx0_le_D : x0 ≤ DVal s b l := by omega
      have hVert_bounds : -(DVal s b l : Int) ≤ (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f x0 y) ∧
          (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f x0 y) ≤ (DVal s b l : Int) := by
        simpa [vEdge] using sum_Ico_step_bounds (fun y => f x0 y) (Nat.zero_le (DVal s b l))
      have hBotSum : ∀ {a c : Nat}, a ≤ c → c ≤ DVal s b l →
          (∑ x ∈ Finset.Ico a c, hEdge f x 0) = HVal s b l v c - HVal s b l v a := by
        intro a c hac hcD
        have h1 : (∑ x ∈ Finset.Ico a c, hEdge f x 0) =
            ∑ x ∈ Finset.Ico a c, step3 (WVal s b l v x) (WVal s b l v (x + 1)) := by
          apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_Ico] at hx
          unfold hEdge
          rw [(hbd x (by omega)).1, (hbd (x + 1) (by omega)).1]
        rw [h1, sum_step3_WVal_Ico s b l v hac]
      have hTopSum : ∀ {a c : Nat}, a ≤ c → c ≤ DVal s b l →
          (∑ x ∈ Finset.Ico a c, hEdge f x (DVal s b l)) = HVal s b l u c - HVal s b l u a := by
        intro a c hac hcD
        have h1 : (∑ x ∈ Finset.Ico a c, hEdge f x (DVal s b l)) =
            ∑ x ∈ Finset.Ico a c, step3 (WVal s b l u x) (WVal s b l u (x + 1)) := by
          apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_Ico] at hx
          unfold hEdge
          rw [(hbd x (by omega)).2.1, (hbd (x + 1) (by omega)).2.1, step3_add_const]
        rw [h1, sum_step3_WVal_Ico s b l u hac]
      have hLeftSum : (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f 0 y) = (DVal s b l : Int) := by
        have h1 : (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f 0 y) = ∑ _y ∈ Finset.Ico 0 (DVal s b l), (1 : Int) := by
          apply Finset.sum_congr rfl; intro y hy; rw [Finset.mem_Ico] at hy
          unfold vEdge
          rw [(hbd y (by omega)).2.2.1, (hbd (y + 1) (by omega)).2.2.1]
          rw [← ofInt3_nat y, ← ofInt3_nat (y + 1)]
          simpa [Nat.cast_add] using step3_ofInt3_add_one (y : Int)
        rw [h1, Finset.sum_const, Nat.card_Ico]; simp
      have hRightSum : (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f (DVal s b l) y) = (DVal s b l : Int) := by
        have h1 : (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f (DVal s b l) y) = ∑ _y ∈ Finset.Ico 0 (DVal s b l), (1 : Int) := by
          apply Finset.sum_congr rfl; intro y hy; rw [Finset.mem_Ico] at hy
          unfold vEdge
          rw [(hbd y (by omega)).2.2.2, (hbd (y + 1) (by omega)).2.2.2]
          rw [add_comm e0, add_comm e0, step3_add_const]
          rw [← ofInt3_nat y, ← ofInt3_nat (y + 1)]
          simpa [Nat.cast_add] using step3_ofInt3_add_one (y : Int)
        rw [h1, Finset.sum_const, Nat.card_Ico]; simp
      by_cases hside : j + 1 ≤ s - (j + 1)
      · have hmin : min (j + 1) (s - (j + 1)) = j + 1 := Nat.min_eq_left hside
        have hW_val : rectWind f 0 x0 0 (DVal s b l) =
            (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f x0 y) - (DVal s b l : Int) - (HVal s b l u x0 - HVal s b l v x0) := by
          unfold rectWind
          rw [hBotSum (Nat.zero_le x0) hx0_le_D, hTopSum (Nat.zero_le x0) hx0_le_D, hLeftSum,
            HVal_zero, HVal_zero]
          ring
        have hW_split1 := rectWind_split_x f (x1 := 0) (xm := (j + 1) * pVal b l) (x2 := x0)
          (y1 := 0) (y2 := DVal s b l) (Nat.zero_le _) hx0_lo
        have hband := mesh_band_zero s b l hb hl f hleg (q := j + 1) (by omega) (le_refl _) hx0_lo hx0_hi
        have hW_split2 := rectWind_split_y f (x1 := 0) (x2 := (j + 1) * pVal b l)
          (y1 := 0) (ym := s * pVal b l) (y2 := DVal s b l) (Nat.zero_le _) (by omega)
        have htop0 := mesh_top_strip_zero s b l hb hl f hleg (x1 := 0) (x2 := (j + 1) * pVal b l)
          (Nat.zero_le _) (by omega)
        have hgrid := mesh_grid_bound s b l hb hl f hleg (a := 0) (c := j + 1) (Nat.zero_le _) (by omega)
        rw [zero_mul, Nat.sub_zero] at hgrid
        have hW_eq : rectWind f 0 x0 0 (DVal s b l) = rectWind f 0 ((j + 1) * pVal b l) 0 (s * pVal b l) := by
          rw [hW_split1, hband, add_zero, hW_split2, htop0, add_zero]
        have hmj : (mjVal s l j : Int) = 3 * (s : Int) * ((j + 1 : Nat) : Int) * (KVal l : Int) + 1 := by
          unfold mjVal; rw [hmin]; push_cast; ring
        have hlower := hgrid.1
        rw [← hW_eq, hW_val, hdiff, hmj] at hlower
        push_cast at hlower
        linarith [hVert_bounds.2]
      · have hmin : min (j + 1) (s - (j + 1)) = s - (j + 1) := Nat.min_eq_right (by omega)
        have hW_val : rectWind f x0 (DVal s b l) 0 (DVal s b l) =
            (HVal s b l u x0 - HVal s b l v x0) + (DVal s b l : Int) - (∑ y ∈ Finset.Ico 0 (DVal s b l), vEdge f x0 y) := by
          unfold rectWind
          rw [hBotSum hx0_le_D (le_refl _), hTopSum hx0_le_D (le_refl _), hRightSum, hHd u, hHd v]
          ring
        have hbandL := mesh_band_zero s b l hb hl f hleg (q := j + 1) (by omega) (le_refl _) hx0_lo hx0_hi
        have hbandR := mesh_band_zero s b l hb hl f hleg (q := s) (x1 := s * pVal b l) (x2 := DVal s b l)
          (le_refl s) (le_refl _) (by omega) (by omega)
        have hW_left := rectWind_split_x f (x1 := (j + 1) * pVal b l) (xm := x0) (x2 := DVal s b l)
          (y1 := 0) (y2 := DVal s b l) hx0_lo hx0_le_D
        have hW_right := rectWind_split_x f (x1 := (j + 1) * pVal b l) (xm := s * pVal b l) (x2 := DVal s b l)
          (y1 := 0) (y2 := DVal s b l) hjp_le_sp (by omega)
        have hW_top := rectWind_split_y f (x1 := (j + 1) * pVal b l) (x2 := s * pVal b l)
          (y1 := 0) (ym := s * pVal b l) (y2 := DVal s b l) (Nat.zero_le _) (by omega)
        have htop0 := mesh_top_strip_zero s b l hb hl f hleg (x1 := (j + 1) * pVal b l) (x2 := s * pVal b l)
          hjp_le_sp (by omega)
        have hgrid := mesh_grid_bound s b l hb hl f hleg (a := j + 1) (c := s) (by omega) (le_refl s)
        have hW_eq : rectWind f x0 (DVal s b l) 0 (DVal s b l) = rectWind f ((j + 1) * pVal b l) (s * pVal b l) 0 (s * pVal b l) := by
          have : rectWind f ((j + 1) * pVal b l) (DVal s b l) 0 (DVal s b l) = rectWind f x0 (DVal s b l) 0 (DVal s b l) := by
            rw [hW_left, hbandL, zero_add]
          rw [← this, hW_right, hbandR, add_zero, hW_top, htop0, add_zero]
        have hmj : (mjVal s l j : Int) = 3 * (s : Int) * ((s - (j + 1) : Nat) : Int) * (KVal l : Int) + 1 := by
          unfold mjVal; rw [hmin]; push_cast; ring
        have hupper := hgrid.2
        rw [← hW_eq, hW_val, hdiff, hmj] at hupper
        push_cast at hupper
        linarith [hVert_bounds.2]
    refine ⟨hFrame, ⟨hMeshToIncl, ?_⟩, hSolid⟩
    intro hincl
    obtain ⟨f, hleg, hbd⟩ := hSolid hincl
    exact ⟨f, fun x hx y hy _ => ⟨fun h1 _ => (hleg x hx y hy trivial).1 h1 trivial,
      fun h2 _ => (hleg x hx y hy trivial).2 h2 trivial⟩, hbd⟩

end Params

end PEqualNP.Outside.L_lib_1963_aux

theorem PEqualNP.Outside.L_lib_1963 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (T : Nat → Nat → Prop) (f : Nat → Nat → Fin 3) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let K := 4*l/6
  let n := ∑ j : Fin (s-1), b/(2*(3*s*(min (j.val+1) (s-(j.val+1)))*K+1))
  let V := Fin n → Bool
  let frame := fun (x y : Nat) => x ≤ b ∨ s*p ≤ x ∨ y ≤ b ∨ s*p ≤ y
  let incl := fun (u v : V) => ∀ i, u i = true → v i = true
  let step := fun (a c : Fin 3) => if (a.val+1)%3 = c.val then (1 : Int) else -1
  ∃ (W : V → Nat → Fin 3) (e : Fin 3) (d : Int),
    (∀ u, W u 0 = 0 ∧ W u D = e ∧ (∑ x ∈ Finset.range D, step (W u x) (W u (x+1))) = d) ∧
    ∀ u v : V,
      let fits := fun (S : Nat → Nat → Prop) => ∃ f : Nat → Nat → Fin 3, legal S f ∧
        ∀ j ≤ D, f j 0 = W v j ∧ f j D = W u j + (Fin.ofNat 3 D) ∧
          f 0 j = (Fin.ofNat 3 j) ∧ f D j = e + (Fin.ofNat 3 j)
      fits frame ∧ (fits mesh ↔ incl u v) ∧ (incl u v → fits (fun _ _ => True))) := by
  intro s b l hs hb hl
  dsimp only
  obtain ⟨W, e, d, h1, h2⟩ := PEqualNP.Outside.L_lib_1963_aux.main_proof s b l hs hb hl
  refine ⟨W, e, d, ?_, h2⟩
  intro u
  refine ⟨(h1 u).1, (h1 u).2.1, ?_⟩
  rw [← (h1 u).2.2]
  apply Finset.sum_congr rfl
  intro x _
  unfold PEqualNP.Outside.L_lib_1963_aux.step3
  split_ifs <;> rfl
