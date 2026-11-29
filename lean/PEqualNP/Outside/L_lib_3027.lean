import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_3027_aux

private lemma fin3_val_add (a b : Fin 3) : (a + b).val = (a.val + b.val) % 3 := rfl
private lemma fin3_val_sub (a b : Fin 3) : (a - b).val = (a.val + (3 - b.val)) % 3 := by
  fin_cases a <;> fin_cases b <;> decide

private def stepDelta (a b : Fin 3) : Int :=
  if b = a then 0
  else if b = a + 2 then 1
  else -1

private lemma stepDelta_spec (a b : Fin 3) :
    (-1 ≤ stepDelta a b ∧ stepDelta a b ≤ 1) ∧
    (stepDelta a b = 0 ↔ b = a) ∧
    ((a.val : Int) + 2 * stepDelta a b) % 3 = (b.val : Int) := by
  fin_cases a <;> fin_cases b <;> decide

private def liftZ {N T : Nat} (h : Fin (T + 1) → Fin N → Fin 3) : Nat → Fin N → Int
  | 0, _ => 0
  | t + 1, v =>
    if ht : t < T then
      liftZ h t v + stepDelta (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v)
    else
      liftZ h t v

private lemma liftZ_mod {N T : Nat} (h : Fin (T + 1) → Fin N → Fin 3) :
    ∀ t (ht : t ≤ T) (v : Fin N),
      (((h 0 v).val : Int) + 2 * liftZ h t v) % 3 = ((h ⟨t, by omega⟩ v).val : Int) := by
  intro t
  induction t with
  | zero =>
    intro ht v
    simp only [liftZ, mul_zero, add_zero]
    have hv : (h 0 v).val < 3 := (h 0 v).isLt
    change ((h 0 v).val : Int) % 3 = ((h 0 v).val : Int)
    omega
  | succ t ih =>
    intro ht v
    have hlt : t < T := by omega
    simp only [liftZ, hlt, ↓reduceDIte]
    have hih := ih (by omega) v
    have hd := (stepDelta_spec (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v)).2.2
    omega

private lemma liftZ_step {N T : Nat} (h : Fin (T + 1) → Fin N → Fin 3)
    (t : Nat) (ht : t < T) (v : Fin N) :
    liftZ h (t + 1) v = liftZ h t v + stepDelta (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v) := by
  simp only [liftZ, ht, ↓reduceDIte]

private lemma asc_edge_inv {N T : Nat} (h : Fin (T + 1) → Fin N → Fin 3)
    (u v : Fin N)
    (hstart : h 0 v = h 0 u + 1)
    (hprop : ∀ t : Fin (T + 1), h t u ≠ h t v)
    (hpar : ∀ t : Fin T, h t.succ u = h t.castSucc u ∨ h t.succ v = h t.castSucc v) :
    ∀ t (ht : t ≤ T), liftZ h t u - 1 ≤ liftZ h t v ∧ liftZ h t v ≤ liftZ h t u := by
  intro t
  induction t with
  | zero =>
    intro _; simp only [liftZ]; omega
  | succ t ih =>
    intro ht
    have hlt : t < T := by omega
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    have hsu := liftZ_step h t hlt u
    have hsv := liftZ_step h t hlt v
    have hdu := stepDelta_spec (h ⟨t, by omega⟩ u) (h ⟨t + 1, by omega⟩ u)
    have hdv := stepDelta_spec (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v)
    have hmu := liftZ_mod h (t + 1) ht u
    have hmv := liftZ_mod h (t + 1) ht v
    have hne : (h ⟨t + 1, by omega⟩ u).val ≠ (h ⟨t + 1, by omega⟩ v).val :=
      fun heq => hprop ⟨t + 1, by omega⟩ (Fin.ext heq)
    have hne_int : ((h ⟨t + 1, by omega⟩ u).val : Int) ≠ ((h ⟨t + 1, by omega⟩ v).val : Int) := by
      intro heq; exact hne (Int.ofNat.inj heq)
    have hst_val : (h 0 v).val = ((h 0 u).val + 1) % 3 := by
      rw [hstart]; rfl
    have hpar_t := hpar ⟨t, hlt⟩
    have hpar_z : liftZ h (t + 1) u = liftZ h t u ∨ liftZ h (t + 1) v = liftZ h t v := by
      rcases hpar_t with hu | hv
      · left
        have h0 : stepDelta (h ⟨t, by omega⟩ u) (h ⟨t + 1, by omega⟩ u) = 0 := hdu.2.1.mpr hu
        omega
      · right
        have h0 : stepDelta (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v) = 0 := hdv.2.1.mpr hv
        omega
    have hu_lt : (h 0 u).val < 3 := (h 0 u).isLt
    have hrange : liftZ h (t + 1) u - 2 ≤ liftZ h (t + 1) v ∧ liftZ h (t + 1) v ≤ liftZ h (t + 1) u + 1 := by omega
    have hnot1 : liftZ h (t + 1) v ≠ liftZ h (t + 1) u + 1 := by intro hbad; omega
    have hnot2 : liftZ h (t + 1) v ≠ liftZ h (t + 1) u - 2 := by intro hbad; omega
    omega

private lemma asc_edge_steps {N T : Nat} (h : Fin (T + 1) → Fin N → Fin 3)
    (u v : Fin N)
    (hstart : h 0 v = h 0 u + 1)
    (hprop : ∀ t : Fin (T + 1), h t u ≠ h t v)
    (hpar : ∀ t : Fin T, h t.succ u = h t.castSucc u ∨ h t.succ v = h t.castSucc v)
    (t : Nat) (ht : t < T) :
    liftZ h (t + 1) v ≤ liftZ h t u ∧
    liftZ h t u - 1 ≤ liftZ h (t + 1) v ∧
    liftZ h t v ≤ liftZ h (t + 1) u ∧
    liftZ h (t + 1) u ≤ liftZ h t v + 1 := by
  have hinv0 := asc_edge_inv h u v hstart hprop hpar t (by omega)
  have hinv1 := asc_edge_inv h u v hstart hprop hpar (t + 1) (by omega)
  have hdu := stepDelta_spec (h ⟨t, by omega⟩ u) (h ⟨t + 1, by omega⟩ u)
  have hdv := stepDelta_spec (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v)
  have hsu := liftZ_step h t ht u
  have hsv := liftZ_step h t ht v
  rcases hpar ⟨t, ht⟩ with hu | hv
  · have h0 : stepDelta (h ⟨t, by omega⟩ u) (h ⟨t + 1, by omega⟩ u) = 0 := hdu.2.1.mpr hu
    omega
  · have h0 : stepDelta (h ⟨t, by omega⟩ v) (h ⟨t + 1, by omega⟩ v) = 0 := hdv.2.1.mpr hv
    omega

private lemma cycle_bounds {N T m base : Nat} (hm : 2 ≤ m) (hbase : base + m ≤ N)
    (h : Fin (T + 1) → Fin N → Fin 3)
    (hstep_asc : ∀ i (hi : i + 1 < m),
      h 0 ⟨base + (i + 1), by omega⟩ = h 0 ⟨base + i, by omega⟩ + 1)
    (hclose_asc : h 0 ⟨base + (m - 1), by omega⟩ = h 0 ⟨base, by omega⟩ + 1)
    (hstep_prop : ∀ t i (hi : i + 1 < m),
      h t ⟨base + i, by omega⟩ ≠ h t ⟨base + (i + 1), by omega⟩)
    (hclose_prop : ∀ t, h t ⟨base, by omega⟩ ≠ h t ⟨base + (m - 1), by omega⟩)
    (hstep_par : ∀ (t : Fin T) i (hi : i + 1 < m),
      h t.succ ⟨base + i, by omega⟩ = h t.castSucc ⟨base + i, by omega⟩ ∨
      h t.succ ⟨base + (i + 1), by omega⟩ = h t.castSucc ⟨base + (i + 1), by omega⟩)
    (hclose_par : ∀ (t : Fin T),
      h t.succ ⟨base, by omega⟩ = h t.castSucc ⟨base, by omega⟩ ∨
      h t.succ ⟨base + (m - 1), by omega⟩ = h t.castSucc ⟨base + (m - 1), by omega⟩) :
    (∀ t (ht : t ≤ T), liftZ h t ⟨base + (m - 1), by omega⟩ ≤ (t / m : Nat)) ∧
    (∀ t (ht : t ≤ T), -((t / m : Nat) : Int) ≤ liftZ h t ⟨base, by omega⟩) := by
  have hwalk_up : ∀ s r i (hri : r ≤ i) (him : i < m) (hsr : s + r ≤ T),
      liftZ h (s + r) ⟨base + i, by omega⟩ ≤ liftZ h s ⟨base + (i - r), by omega⟩ := by
    intro s r
    induction r with
    | zero => intro i _ _ _; simp
    | succ r ih =>
      intro i hri him hsr
      have h1 := (asc_edge_steps h ⟨base + (i - 1), by omega⟩ ⟨base + i, by omega⟩
        (by
          have ha := hstep_asc (i - 1) (by omega)
          have hfin : (⟨base + (i - 1 + 1), by omega⟩ : Fin N) = ⟨base + i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at ha; exact ha)
        (fun t => by
          have hp := hstep_prop t (i - 1) (by omega)
          have hfin : (⟨base + (i - 1 + 1), by omega⟩ : Fin N) = ⟨base + i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hp; exact hp)
        (fun t => by
          have hp := hstep_par t (i - 1) (by omega)
          have hfin : (⟨base + (i - 1 + 1), by omega⟩ : Fin N) = ⟨base + i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin] at hp; exact hp)
        (s + r) (by omega)).1
      have h2 := ih (i - 1) (by omega) (by omega) (by omega)
      have hfin : (⟨base + (i - 1 - r), by omega⟩ : Fin N) = ⟨base + (i - (r + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at h2
      rw [← Nat.add_assoc]
      omega
  have hwalk_dn : ∀ s r i (hir : i + r < m) (hsr : s + r ≤ T),
      liftZ h s ⟨base + (i + r), by omega⟩ ≤ liftZ h (s + r) ⟨base + i, by omega⟩ := by
    intro s r
    induction r with
    | zero => intro i _ _; simp
    | succ r ih =>
      intro i hir hsr
      have h1 := (asc_edge_steps h ⟨base + i, by omega⟩ ⟨base + (i + 1), by omega⟩
        (hstep_asc i (by omega))
        (fun t => hstep_prop t i (by omega))
        (fun t => hstep_par t i (by omega))
        (s + r) (by omega)).2.2.1
      have h2 := ih (i + 1) (by omega) (by omega)
      have hfin : (⟨base + (i + 1 + r), by omega⟩ : Fin N) = ⟨base + (i + (r + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at h2
      have htr : s + (r + 1) = s + r + 1 := (Nat.add_assoc s r 1).symm
      rw [htr]
      omega
  have hlap_up : ∀ s (hsm : s + m ≤ T),
      liftZ h (s + m) ⟨base + (m - 1), by omega⟩ ≤ liftZ h s ⟨base + (m - 1), by omega⟩ + 1 := by
    intro s hsm
    have h1 := (asc_edge_steps h ⟨base, by omega⟩ ⟨base + (m - 1), by omega⟩
      hclose_asc hclose_prop hclose_par s (by omega)).2.2.2
    have h2 := hwalk_up (s + 1) (m - 1) (m - 1) (by omega) (by omega) (by omega)
    have ht : s + 1 + (m - 1) = s + m := by omega
    have hi0 : (⟨base + (m - 1 - (m - 1)), by omega⟩ : Fin N) = ⟨base, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ht, hi0] at h2
    omega
  have hlap_dn : ∀ s (hsm : s + m ≤ T),
      liftZ h s ⟨base, by omega⟩ - 1 ≤ liftZ h (s + m) ⟨base, by omega⟩ := by
    intro s hsm
    have h1 := (asc_edge_steps h ⟨base, by omega⟩ ⟨base + (m - 1), by omega⟩
      hclose_asc hclose_prop hclose_par s (by omega)).2.1
    have h2 := hwalk_dn (s + 1) (m - 1) 0 (by omega) (by omega)
    have ht : s + 1 + (m - 1) = s + m := by omega
    have hi0 : (⟨base + 0, by omega⟩ : Fin N) = ⟨base, by omega⟩ := Fin.ext (Nat.add_zero base)
    have hi1 : (⟨base + (0 + (m - 1)), by omega⟩ : Fin N) = ⟨base + (m - 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [ht, hi0, hi1] at h2
    omega
  constructor
  · intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases hlt : t < m
      · have hw := hwalk_up 0 t (m - 1) (by omega) (by omega) (by omega)
        simp only [Nat.zero_add, liftZ] at hw
        have hdiv : t / m = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv]; omega
      · have h1 := hlap_up (t - m) (by omega)
        have h2 := ih (t - m) (by omega) (by omega)
        have htm : t - m + m = t := by omega
        rw [htm] at h1
        have hdiv : t / m = (t - m) / m + 1 := by
          conv_lhs => rw [← htm]
          rw [Nat.add_div_right _ (by omega)]
        omega
  · intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases hlt : t < m
      · have hw := hwalk_dn 0 t 0 (by omega) (by omega)
        simp only [Nat.zero_add, liftZ] at hw
        have hi0 : (⟨base + 0, by omega⟩ : Fin N) = ⟨base, by omega⟩ := Fin.ext (Nat.add_zero base)
        rw [hi0] at hw
        have hdiv : t / m = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv]; omega
      · have h1 := hlap_dn (t - m) (by omega)
        have h2 := ih (t - m) (by omega) (by omega)
        have htm : t - m + m = t := by omega
        rw [htm] at h1
        have hdiv : t / m = (t - m) / m + 1 := by
          conv_lhs => rw [← htm]
          rw [Nat.add_div_right _ (by omega)]
        omega

private lemma div_step_le (a m : Nat) (hm : 0 < m) :
    (a + 1) / m ≤ a / m + 1 ∧ a / m ≤ (a + 1) / m := by
  constructor
  · have := Nat.div_le_div_right (c := m) (show a + 1 ≤ a + m by omega)
    rw [Nat.add_div_right a hm] at this
    exact this
  · exact Nat.div_le_div_right (by omega)

private lemma div_step_mod (a m : Nat) (hm : 0 < m) (hne : (a + 1) / m ≠ a / m) :
    (a + 1) % m = 0 := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod (a + 1) m
  have h3 := Nat.mod_lt a hm
  have h4 := Nat.mod_lt (a + 1) hm
  have h5 := div_step_le a m hm
  have hq : (a + 1) / m = a / m + 1 := by omega
  rw [hq] at h2
  have : m * (a / m + 1) = m * (a / m) + m := by rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma int_step_one (r : Nat) (z1 z2 : Int) (hr : r < 3)
    (hlo : z1 ≤ z2) (hhi : z2 ≤ z1 + 1)
    (h1 : ((((1 + (3 - r)) % 3 : Nat) : Int) + 2 * z1) % 3 = (((1 + r) % 3 : Nat) : Int))
    (h2 : ((((1 + (3 - (r + 1) % 3)) % 3 : Nat) : Int) + 2 * z2) % 3 = (((1 + (r + 1) % 3) % 3 : Nat) : Int)) :
    z2 = z1 + 1 := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> omega

private lemma fin3_ne_add_two (a : Fin 3) : a ≠ a + 1 + 1 := by
  fin_cases a <;> decide

private lemma mod_succ_ne {m x y : Nat} (hm : 2 ≤ m) (hx : x < m) (hy : y < m) (hxy : x ≠ y) :
    (x + 1) % m ≠ (y + 1) % m := by
  by_cases hx1 : x + 1 < m <;> by_cases hy1 : y + 1 < m
  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1]; omega
  · have : y + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hx1, this, Nat.mod_self]; omega
  · have : x + 1 = m := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hy1]; omega
  · omega

private lemma main_iff (k T : Nat) (hk : 1 ≤ k) :
    let B := 6 * k
    let m := B + 2
    let R := m - 1 + 2 * B
    let N := R + m
    let V := Fin N
    let edge := fun u v : V => v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val = m - 1) ∨ (u.val = R ∧ v.val = N - 1)
    let start := fun v : V => if v.val < m then Fin.ofNat 3 v.val
      else if v.val < R then 1 - (Fin.ofNat 3 (v.val - (m - 1)))
      else 1 + (Fin.ofNat 3 (v.val - R))
    let goal := fun v : V => if m - 1 ≤ v.val ∧ v.val ≤ R then
      1 + (Fin.ofNat 3 (v.val - (m - 1))) else start v
    (∃ h : Fin (T + 1) → V → Fin 3, h 0 = start ∧ h (Fin.last T) = goal ∧
      (∀ t u v, edge u v → h t u ≠ h t v) ∧
      (∀ (t : Fin T) u v, edge u v →
        h t.succ u = h t.castSucc u ∨ h t.succ v = h t.castSucc v)) ↔ m * B ≤ T := by
  intro B m R N V edge start goal
  have hm_ge : 8 ≤ m := by dsimp [m, B]; omega
  have hB_mod3 : B % 3 = 0 := by dsimp [B]; omega
  have hstart_val : ∀ v : V,
      (v.val < m → (start v).val = v.val % 3) ∧
      (m - 1 ≤ v.val → v.val ≤ R → (start v).val = (1 + (3 - (v.val - (m - 1)) % 3)) % 3) ∧
      (R ≤ v.val → (start v).val = (1 + (v.val - R) % 3) % 3) := by
    intro v
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      dsimp [start]; rw [if_pos hlt]; rfl
    · intro hlo hhi
      by_cases hlt : v.val < m
      · have hv : v.val = m - 1 := by omega
        dsimp [start]; rw [if_pos hlt, hv]
        have : (m - 1) % 3 = 1 := by dsimp [m, B]; omega
        change (m - 1) % 3 = _; omega
      · by_cases hltR : v.val < R
        · dsimp [start]; rw [if_neg hlt, if_pos hltR]
          rw [fin3_val_sub]; rfl
        · have hv : v.val = R := by omega
          dsimp [start]; rw [if_neg hlt, if_neg hltR, hv, fin3_val_add]
          have h2B : (R - (m - 1)) % 3 = 0 := by dsimp [R, m, B]; omega
          change (1 + (R - R) % 3) % 3 = _; omega
    · intro hge
      have hlt : ¬ v.val < m := by omega
      have hltR : ¬ v.val < R := by omega
      dsimp [start]; rw [if_neg hlt, if_neg hltR]
      rw [fin3_val_add]; rfl
  have hstart_left_asc : ∀ i (hi : i + 1 < m),
      start ⟨0 + (i + 1), by omega⟩ = start ⟨0 + i, by omega⟩ + 1 := by
    intro i hi
    apply Fin.ext
    have h1 := (hstart_val ⟨0 + (i + 1), by omega⟩).1 (by dsimp; omega)
    have h2 := (hstart_val ⟨0 + i, by omega⟩).1 (by dsimp; omega)
    rw [fin3_val_add, h1, h2]
    dsimp; omega
  have hstart_left_close :
      start ⟨0 + (m - 1), by omega⟩ = start ⟨0, by omega⟩ + 1 := by
    apply Fin.ext
    have h1 := (hstart_val ⟨0 + (m - 1), by omega⟩).1 (by dsimp; omega)
    have h2 := (hstart_val ⟨0, by omega⟩).1 (by dsimp; omega)
    rw [fin3_val_add, h1, h2]
    dsimp [m, B]; omega
  have hstart_right_asc : ∀ i (hi : i + 1 < m),
      start ⟨R + (i + 1), by omega⟩ = start ⟨R + i, by omega⟩ + 1 := by
    intro i hi
    apply Fin.ext
    have h1 := (hstart_val ⟨R + (i + 1), by omega⟩).2.2 (by dsimp; omega)
    have h2 := (hstart_val ⟨R + i, by omega⟩).2.2 (by dsimp; omega)
    rw [fin3_val_add, h1, h2]
    dsimp; omega
  have hstart_right_close :
      start ⟨R + (m - 1), by omega⟩ = start ⟨R, by omega⟩ + 1 := by
    apply Fin.ext
    have h1 := (hstart_val ⟨R + (m - 1), by omega⟩).2.2 (by dsimp; omega)
    have h2 := (hstart_val ⟨R, by omega⟩).2.2 (by dsimp; omega)
    rw [fin3_val_add, h1, h2]
    dsimp [m, B]; omega
  have hstart_path_desc : ∀ i (hi : i < 2 * B),
      start ⟨m - 1 + i, by omega⟩ = start ⟨m - 1 + (i + 1), by omega⟩ + 1 := by
    intro i hi
    apply Fin.ext
    have h1 := (hstart_val ⟨m - 1 + i, by omega⟩).2.1 (by dsimp; omega) (by dsimp [R]; omega)
    have h2 := (hstart_val ⟨m - 1 + (i + 1), by omega⟩).2.1 (by dsimp; omega) (by dsimp [R]; omega)
    rw [fin3_val_add, h1, h2]
    dsimp; omega
  constructor
  · rintro ⟨h, h0, hT, hprop, hpar⟩
    have hL := cycle_bounds (base := 0) (m := m) (by omega) (by dsimp [N, R]; omega) h
      (fun i hi => by rw [h0]; exact hstart_left_asc i hi)
      (by rw [h0]; exact hstart_left_close)
      (fun t i hi => hprop t _ _ (Or.inl (by dsimp; omega)))
      (fun t => hprop t _ _ (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))
      (fun t i hi => hpar t _ _ (Or.inl (by dsimp; omega)))
      (fun t => hpar t _ _ (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))
    have hR := cycle_bounds (base := R) (m := m) (by omega) (by dsimp [N]; omega) h
      (fun i hi => by rw [h0]; exact hstart_right_asc i hi)
      (by rw [h0]; exact hstart_right_close)
      (fun t i hi => hprop t _ _ (Or.inl (by dsimp; omega)))
      (fun t => hprop t _ _ (Or.inr (Or.inr ⟨rfl, by dsimp [N]; omega⟩)))
      (fun t i hi => hpar t _ _ (Or.inl (by dsimp; omega)))
      (fun t => hpar t _ _ (Or.inr (Or.inr ⟨rfl, by dsimp [N]; omega⟩)))
    have hL_const : ∀ i (hi : i < m), liftZ h T ⟨0 + i, by omega⟩ = liftZ h T ⟨0, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hinv := asc_edge_inv h ⟨0 + i, by omega⟩ ⟨0 + (i + 1), by omega⟩
          (by rw [h0]; exact hstart_left_asc i hi)
          (fun t => hprop t _ _ (Or.inl (by dsimp; omega)))
          (fun t => hpar t _ _ (Or.inl (by dsimp; omega)))
          T (le_refl T)
        have hmod1 := liftZ_mod h T (le_refl T) ⟨0 + i, by omega⟩
        have hmod2 := liftZ_mod h T (le_refl T) ⟨0 + (i + 1), by omega⟩
        have hlast_eq : ∀ v : V, h ⟨T, by omega⟩ v = goal v := fun v => by
          have : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext rfl
          rw [this, hT]
        have hg1 : goal ⟨0 + i, by omega⟩ = start ⟨0 + i, by omega⟩ := by
          dsimp [goal]; rw [if_neg (by omega)]
        have hg2 : goal ⟨0 + (i + 1), by omega⟩ = start ⟨0 + (i + 1), by omega⟩ := by
          by_cases hlt : i + 1 < m - 1
          · dsimp [goal]; rw [if_neg (by omega)]
          · have heq : i + 1 = m - 1 := by omega
            dsimp [goal]; rw [if_pos (by dsimp [R]; omega)]
            apply Fin.ext
            have hs := (hstart_val ⟨0 + (i + 1), by omega⟩).1 (by dsimp; omega)
            rw [fin3_val_add, hs]; dsimp [m, B]; omega
        rw [h0, hlast_eq, hg1] at hmod1
        rw [h0, hlast_eq, hg2] at hmod2
        have hih := ih (by omega)
        omega
    have hR_const : ∀ i (hi : i < m), liftZ h T ⟨R + i, by omega⟩ = liftZ h T ⟨R, by omega⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hinv := asc_edge_inv h ⟨R + i, by omega⟩ ⟨R + (i + 1), by omega⟩
          (by rw [h0]; exact hstart_right_asc i hi)
          (fun t => hprop t _ _ (Or.inl (by dsimp; omega)))
          (fun t => hpar t _ _ (Or.inl (by dsimp; omega)))
          T (le_refl T)
        have hmod1 := liftZ_mod h T (le_refl T) ⟨R + i, by omega⟩
        have hmod2 := liftZ_mod h T (le_refl T) ⟨R + (i + 1), by omega⟩
        have hlast_eq : ∀ v : V, h ⟨T, by omega⟩ v = goal v := fun v => by
          have : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext rfl
          rw [this, hT]
        have hg1 : goal ⟨R + i, by omega⟩ = start ⟨R + i, by omega⟩ := by
          by_cases hi0 : i = 0
          · dsimp [goal]; rw [if_pos (by dsimp [R]; omega)]
            apply Fin.ext
            have hs := (hstart_val ⟨R + i, by omega⟩).2.2 (by dsimp; omega)
            rw [fin3_val_add, hs]; dsimp [R, m, B]; omega
          · dsimp [goal]; rw [if_neg (by omega)]
        have hg2 : goal ⟨R + (i + 1), by omega⟩ = start ⟨R + (i + 1), by omega⟩ := by
          dsimp [goal]; rw [if_neg (by omega)]
        rw [h0, hlast_eq, hg1] at hmod1
        rw [h0, hlast_eq, hg2] at hmod2
        have hih := ih (by omega)
        omega
    have hpath_slope : ∀ i (hi : i ≤ 2 * B),
        liftZ h T ⟨m - 1 + i, by omega⟩ = liftZ h T ⟨m - 1, by omega⟩ + (i : Int) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hlt1 : m - 1 + i < N := by dsimp [N, R]; omega
        have hlt2 : m - 1 + (i + 1) < N := by dsimp [N, R]; omega
        let u1 : V := ⟨m - 1 + i, hlt1⟩
        let u2 : V := ⟨m - 1 + (i + 1), hlt2⟩
        have hinv := asc_edge_inv h u2 u1
          (by rw [h0]; exact hstart_path_desc i (by omega))
          (fun t => (hprop t _ _ (Or.inl (by dsimp [u1, u2]; omega))).symm)
          (fun t => (hpar t _ _ (Or.inl (by dsimp [u1, u2]; omega))).symm)
          T (le_refl T)
        have hmod1 := liftZ_mod h T (le_refl T) u1
        have hmod2 := liftZ_mod h T (le_refl T) u2
        have hlast_eq : ∀ v : V, h ⟨T, by omega⟩ v = goal v := fun v => by
          have : (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext rfl
          rw [this, hT]
        rw [h0, hlast_eq] at hmod1 hmod2
        have hs1 : (start u1).val = (1 + (3 - i % 3)) % 3 := by
          have h' := (hstart_val u1).2.1 (by dsimp [u1]; omega) (by dsimp [u1, R]; omega)
          have hsub : u1.val - (m - 1) = i := by dsimp [u1]; omega
          rw [hsub] at h'; exact h'
        have hs2 : (start u2).val = (1 + (3 - (i + 1) % 3)) % 3 := by
          have h' := (hstart_val u2).2.1 (by dsimp [u2]; omega) (by dsimp [u2, R]; omega)
          have hsub : u2.val - (m - 1) = i + 1 := by dsimp [u2]; omega
          rw [hsub] at h'; exact h'
        have hg1 : (goal u1).val = (1 + i % 3) % 3 := by
          dsimp [goal]; rw [if_pos (by dsimp [u1, R]; omega), fin3_val_add]
          have hsub : u1.val - (m - 1) = i := by dsimp [u1]; omega
          change (1 + (u1.val - (m - 1)) % 3) % 3 = _; rw [hsub]
        have hg2 : (goal u2).val = (1 + (i + 1) % 3) % 3 := by
          dsimp [goal]; rw [if_pos (by dsimp [u2, R]; omega), fin3_val_add]
          have hsub : u2.val - (m - 1) = i + 1 := by dsimp [u2]; omega
          change (1 + (u2.val - (m - 1)) % 3) % 3 = _; rw [hsub]
        rw [hs1, hg1] at hmod1
        rw [hs2, hg2] at hmod2
        have hih := ih (by omega)
        have hmod_succ : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
        rw [hmod_succ] at hmod2
        have hstep1 : liftZ h T u2 = liftZ h T u1 + 1 :=
          int_step_one (i % 3) (liftZ h T u1) (liftZ h T u2)
            (Nat.mod_lt i (by omega)) hinv.2 (sub_le_iff_le_add.mp hinv.1) hmod1 hmod2
        change liftZ h T u2 = liftZ h T ⟨m - 1, by omega⟩ + ((i + 1 : Nat) : Int)
        rw [hstep1, hih, Nat.cast_succ, add_assoc]
    have hzL_ge : -((T / m : Nat) : Int) ≤ liftZ h T ⟨m - 1, by omega⟩ := by
      have h1 := hL.2 T (le_refl T)
      have h2 := hL_const (m - 1) (by omega)
      have hfin : (⟨0 + (m - 1), by omega⟩ : Fin N) = ⟨m - 1, by omega⟩ := Fin.ext (Nat.zero_add _)
      rw [hfin] at h2
      omega
    have hzR_le : liftZ h T ⟨R, by omega⟩ ≤ ((T / m : Nat) : Int) := by
      have h1 := hR.1 T (le_refl T)
      have h2 := hR_const (m - 1) (by omega)
      omega
    have hdiff := hpath_slope (2 * B) (le_refl _)
    have hfinR : (⟨m - 1 + 2 * B, by omega⟩ : Fin N) = ⟨R, by omega⟩ := Fin.ext rfl
    rw [hfinR] at hdiff
    have hB_le_div : B ≤ T / m := by omega
    have hmul : m * B ≤ m * (T / m) := Nat.mul_le_mul_left m hB_le_div
    have hdiv_le : m * (T / m) ≤ T := Nat.mul_div_le T m
    omega
  · intro hTge
    let zOf : Nat → V → Int := fun t v =>
      let t' := min t (m * B)
      if v.val < m then
        -(((t' + v.val) / m : Nat) : Int)
      else if v.val ≤ m - 1 + B then
        -((min (B - (v.val - (m - 1))) ((t' + (m - 1 - (v.val - (m - 1)))) / m) : Nat) : Int)
      else if v.val < R then
        ((min (B - (R - v.val)) ((t' + (m - 1 - (R - v.val))) / m) : Nat) : Int)
      else
        (((t' + (N - 1 - v.val)) / m : Nat) : Int)
    let h : Fin (T + 1) → V → Fin 3 := fun t v =>
      Fin.ofNat 3 ((((start v).val : Int) + 2 * zOf t.val v) % 3).toNat
    have h_val : ∀ (t : Fin (T + 1)) (v : V),
        ((h t v).val : Int) = (((start v).val : Int) + 2 * zOf t.val v) % 3 := by
      intro t v
      dsimp only [h]
      have hmod_ge : 0 ≤ (((start v).val : Int) + 2 * zOf t.val v) % 3 := Int.emod_nonneg _ (by omega)
      have hmod_lt : (((start v).val : Int) + 2 * zOf t.val v) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
      change ((((((start v).val : Int) + 2 * zOf t.val v) % 3).toNat % 3 : Nat) : Int) = _
      omega
    have hdiv_le_B : ∀ t : Nat, (min t (m * B) + (m - 1)) / m ≤ B := by
      intro t
      have h1 : min t (m * B) + (m - 1) < (B + 1) * m := by
        have : (B + 1) * m = m * B + m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr h1)
    have hz_eq_left_path : ∀ t (v : V), v.val = m - 1 →
        zOf t v = -((min (B - (v.val - (m - 1))) ((min t (m * B) + (m - 1 - (v.val - (m - 1)))) / m) : Nat) : Int) := by
      intro t v hv
      dsimp only [zOf]
      rw [if_pos (by omega), hv]
      have h0 : m - 1 - (m - 1) = 0 := Nat.sub_self _
      have hB0 : B - 0 = B := Nat.sub_zero _
      have hm0 : m - 1 - 0 = m - 1 := Nat.sub_zero _
      rw [h0, hB0, hm0, Nat.min_eq_right (hdiv_le_B t)]
    have hz_eq_right_path : ∀ t (v : V), v.val = R →
        zOf t v = ((min (B - (R - v.val)) ((min t (m * B) + (m - 1 - (R - v.val))) / m) : Nat) : Int) := by
      intro t v hv
      dsimp only [zOf]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hv]
      have hNR : N - 1 - R = m - 1 := by dsimp [N]; omega
      have h0 : R - R = 0 := Nat.sub_self _
      have hB0 : B - 0 = B := Nat.sub_zero _
      have hm0 : m - 1 - 0 = m - 1 := Nat.sub_zero _
      rw [hNR, h0, hB0, hm0, Nat.min_eq_right (hdiv_le_B t)]
    have hz_eq_mid : ∀ t (v : V), v.val = m - 1 + B →
        zOf t v = 0 ∧
        ((min (B - (R - v.val)) ((min t (m * B) + (m - 1 - (R - v.val))) / m) : Nat) : Int) = 0 := by
      intro t v hv
      dsimp only [zOf]
      rw [if_neg (by omega), if_pos (by omega), hv]
      have h1 : B - (m - 1 + B - (m - 1)) = 0 := by omega
      have h2 : B - (R - (m - 1 + B)) = 0 := by dsimp [R]; omega
      rw [h1, h2]; simp
    have hstep_z : ∀ (t : Nat) (u v : V), edge u v →
        (start v = start u + 1 →
          zOf t u - 1 ≤ zOf t v ∧ zOf t v ≤ zOf t u ∧
          (zOf (t + 1) u = zOf t u ∨ zOf (t + 1) v = zOf t v)) ∧
        (start u = start v + 1 →
          zOf t v - 1 ≤ zOf t u ∧ zOf t u ≤ zOf t v ∧
          (zOf (t + 1) u = zOf t u ∨ zOf (t + 1) v = zOf t v)) := by
      intro t u v hedge
      have hmove_div : ∀ a1 a2 : Nat,
          (a1 + 1) % m ≠ (a2 + 1) % m →
          (min (t + 1) (m * B) + a1) / m = (min t (m * B) + a1) / m ∨
          (min (t + 1) (m * B) + a2) / m = (min t (m * B) + a2) / m := by
        intro a1 a2 hne
        by_cases hlt : t < m * B
        · have ht0 : min t (m * B) = t := Nat.min_eq_left (by omega)
          have ht1 : min (t + 1) (m * B) = t + 1 := Nat.min_eq_left (by omega)
          rw [ht0, ht1]
          by_cases h1 : (t + 1 + a1) / m = (t + a1) / m
          · exact Or.inl h1
          · right
            by_contra h2
            have hm1 := div_step_mod (t + a1) m (by omega) (by
              have : t + a1 + 1 = t + 1 + a1 := by omega
              rw [this]; exact h1)
            have hm2 := div_step_mod (t + a2) m (by omega) (by
              have : t + a2 + 1 = t + 1 + a2 := by omega
              rw [this]; exact h2)
            have h01 : (t % m + (a1 + 1) % m) % m = 0 := by
              rw [← Nat.add_mod, show t + (a1 + 1) = t + a1 + 1 by omega]; exact hm1
            have h02 : (t % m + (a2 + 1) % m) % m = 0 := by
              rw [← Nat.add_mod, show t + (a2 + 1) = t + a2 + 1 by omega]; exact hm2
            have ha1 : (a1 + 1) % m < m := Nat.mod_lt _ (by omega)
            have ha2 : (a2 + 1) % m < m := Nat.mod_lt _ (by omega)
            have htlt : t % m < m := Nat.mod_lt _ (by omega)
            by_cases ht0z : t % m = 0
            · rw [ht0z, Nat.zero_add, Nat.mod_eq_of_lt ha1] at h01
              rw [ht0z, Nat.zero_add, Nat.mod_eq_of_lt ha2] at h02
              omega
            · have hsum_m : ∀ x < m, (t % m + x) % m = 0 → t % m + x = m := by
                intro x hx h0
                by_cases hsm : t % m + x < m
                · rw [Nat.mod_eq_of_lt hsm] at h0; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
              have he1 := hsum_m _ ha1 h01
              have he2 := hsum_m _ ha2 h02
              omega
        · have ht0 : min t (m * B) = m * B := Nat.min_eq_right (by omega)
          have ht1 : min (t + 1) (m * B) = m * B := Nat.min_eq_right (by omega)
          rw [ht0, ht1]; exact Or.inl rfl
      rcases hedge with hsucc | ⟨hu0, hvm⟩ | ⟨huR, hvN⟩
      · by_cases h1 : v.val < m
        · have hu_lt : u.val < m := by omega
          have hst : start v = start u + 1 := by
            have := hstart_left_asc u.val (by omega)
            have hv_eq : (⟨0 + (u.val + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
            have hu_eq : (⟨0 + u.val, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
            rw [hv_eq, hu_eq] at this; exact this
          refine ⟨fun _ => ?_, fun hbad => False.elim (fin3_ne_add_two (start u) (by rw [← hst]; exact hbad))⟩
          have hd := div_step_le (min t (m * B) + u.val) m (by omega)
          have hm0 := hmove_div u.val v.val (mod_succ_ne (by omega) hu_lt h1 (by omega))
          dsimp only [zOf]
          simp only [hu_lt, h1, ↓reduceIte]
          have hvu : min t (m * B) + v.val = min t (m * B) + u.val + 1 := by omega
          refine ⟨by rw [hvu]; omega, by rw [hvu]; omega, ?_⟩
          rcases hm0 with hm0 | hm0
          · left; rw [hm0]
          · right; rw [hm0]
        · by_cases h2 : v.val ≤ m - 1 + B
          · have hst : start u = start v + 1 := by
              have := hstart_path_desc (u.val - (m - 1)) (by omega)
              have hu_eq : (⟨m - 1 + (u.val - (m - 1)), by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
              have hv_eq : (⟨m - 1 + (u.val - (m - 1) + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
              rw [hu_eq, hv_eq] at this; exact this
            refine ⟨fun hbad => False.elim (fin3_ne_add_two (start v) (by rw [← hst]; exact hbad)), fun _ => ?_⟩
            have hzu : ∀ s, zOf s u =
                -((min (B - (u.val - (m - 1))) ((min s (m * B) + (m - 1 - (u.val - (m - 1)))) / m) : Nat) : Int) := by
              intro s
              by_cases hum : u.val < m
              · exact hz_eq_left_path s u (by omega)
              · dsimp only [zOf]; rw [if_neg hum, if_pos (by omega)]
            have hzv : ∀ s, zOf s v =
                -((min (B - (v.val - (m - 1))) ((min s (m * B) + (m - 1 - (v.val - (m - 1)))) / m) : Nat) : Int) := by
              intro s
              dsimp only [zOf]; rw [if_neg h1, if_pos h2]
            let a1 := m - 1 - (u.val - (m - 1))
            let a2 := m - 1 - (v.val - (m - 1))
            have ha : a1 = a2 + 1 := by dsimp [a1, a2]; omega
            have hd := div_step_le (min t (m * B) + a2) m (by omega)
            have hm0 := hmove_div a1 a2 (mod_succ_ne (by omega) (by dsimp [a1]; omega) (by dsimp [a2]; omega) (by omega))
            rw [hzu t, hzv t, hzu (t + 1), hzv (t + 1)]
            have ha_add : min t (m * B) + (m - 1 - (u.val - (m - 1))) = min t (m * B) + a2 + 1 := by
              dsimp [a2]; omega
            have ha2_eq : m - 1 - (v.val - (m - 1)) = a2 := rfl
            refine ⟨?_, ?_, ?_⟩
            · rw [ha_add, ha2_eq]; omega
            · rw [ha_add, ha2_eq]; omega
            · rcases hm0 with hm0 | hm0
              · left; dsimp [a1] at hm0; rw [hm0]
              · right; dsimp [a2] at hm0; rw [hm0]
          · by_cases h3 : u.val < R
            · have hst : start u = start v + 1 := by
                have := hstart_path_desc (u.val - (m - 1)) (by omega)
                have hu_eq : (⟨m - 1 + (u.val - (m - 1)), by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
                have hv_eq : (⟨m - 1 + (u.val - (m - 1) + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
                rw [hu_eq, hv_eq] at this; exact this
              refine ⟨fun hbad => False.elim (fin3_ne_add_two (start v) (by rw [← hst]; exact hbad)), fun _ => ?_⟩
              have hzu : ∀ s, zOf s u =
                  ((min (B - (R - u.val)) ((min s (m * B) + (m - 1 - (R - u.val))) / m) : Nat) : Int) := by
                intro s
                by_cases humid : u.val = m - 1 + B
                · obtain ⟨hz1, hz2⟩ := hz_eq_mid s u humid
                  rw [hz1, ← hz2]
                · dsimp only [zOf]
                  rw [if_neg (by omega), if_neg (by omega), if_pos h3]
              have hzv : ∀ s, zOf s v =
                  ((min (B - (R - v.val)) ((min s (m * B) + (m - 1 - (R - v.val))) / m) : Nat) : Int) := by
                intro s
                by_cases hvR : v.val = R
                · exact hz_eq_right_path s v hvR
                · dsimp only [zOf]
                  rw [if_neg h1, if_neg h2, if_pos (by omega)]
              let a1 := m - 1 - (R - u.val)
              let a2 := m - 1 - (R - v.val)
              have ha : a2 = a1 + 1 := by dsimp [a1, a2, R]; omega
              have hd := div_step_le (min t (m * B) + a1) m (by omega)
              have hm0 := hmove_div a1 a2 (mod_succ_ne (by omega) (by dsimp [a1, R]; omega) (by dsimp [a2, R]; omega) (by omega))
              rw [hzu t, hzv t, hzu (t + 1), hzv (t + 1)]
              have ha_add : min t (m * B) + (m - 1 - (R - v.val)) = min t (m * B) + a1 + 1 := by
                dsimp [a1, R]; omega
              have ha1_eq : m - 1 - (R - u.val) = a1 := rfl
              refine ⟨?_, ?_, ?_⟩
              · rw [ha_add, ha1_eq]; omega
              · rw [ha_add, ha1_eq]; omega
              · rcases hm0 with hm0 | hm0
                · left; dsimp [a1] at hm0; rw [hm0]
                · right; dsimp [a2] at hm0; rw [hm0]
            · have hst : start v = start u + 1 := by
                have := hstart_right_asc (u.val - R) (by dsimp [N]; omega)
                have hv_eq : (⟨R + (u.val - R + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
                have hu_eq : (⟨R + (u.val - R), by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
                rw [hv_eq, hu_eq] at this; exact this
              refine ⟨fun _ => ?_, fun hbad => False.elim (fin3_ne_add_two (start u) (by rw [← hst]; exact hbad))⟩
              let a1 := N - 1 - u.val
              let a2 := N - 1 - v.val
              have hd := div_step_le (min t (m * B) + a2) m (by omega)
              have hm0 := hmove_div a1 a2 (mod_succ_ne (by omega) (by dsimp [a1, N]; omega) (by dsimp [a2, N]; omega) (by dsimp [a1, a2]; omega))
              have hzu : ∀ s, zOf s u = (((min s (m * B) + (N - 1 - u.val)) / m : Nat) : Int) := fun s => by
                dsimp only [zOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              have hzv : ∀ s, zOf s v = (((min s (m * B) + (N - 1 - v.val)) / m : Nat) : Int) := fun s => by
                dsimp only [zOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              rw [hzu t, hzv t, hzu (t + 1), hzv (t + 1)]
              have ha_add : min t (m * B) + (N - 1 - u.val) = min t (m * B) + a2 + 1 := by
                dsimp [a2]; omega
              have ha2_eq : N - 1 - v.val = a2 := rfl
              refine ⟨by rw [ha_add, ha2_eq]; omega, by rw [ha_add, ha2_eq]; omega, ?_⟩
              rcases hm0 with hm0 | hm0
              · left; dsimp [a1] at hm0; rw [hm0]
              · right; dsimp [a2] at hm0; rw [hm0]
      · have hst : start v = start u + 1 := by
          have := hstart_left_close
          have hv_eq : (⟨0 + (m - 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
          have hu_eq : (⟨0, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
          rw [hv_eq, hu_eq] at this; exact this
        refine ⟨fun _ => ?_, fun hbad => False.elim (fin3_ne_add_two (start u) (by rw [← hst]; exact hbad))⟩
        have hm0 := hmove_div 0 (m - 1) (mod_succ_ne (by omega) (by omega) (by omega) (by omega))
        have hzu : ∀ s, zOf s u = -(((min s (m * B) + 0) / m : Nat) : Int) := fun s => by
          dsimp only [zOf]; rw [if_pos (by omega), hu0]
        have hzv : ∀ s, zOf s v = -(((min s (m * B) + (m - 1)) / m : Nat) : Int) := fun s => by
          dsimp only [zOf]; rw [if_pos (by omega), hvm]
        rw [hzu t, hzv t, hzu (t + 1), hzv (t + 1)]
        have hdiv_le : (min t (m * B) + (m - 1)) / m ≤ (min t (m * B) + 0) / m + 1 := by
          rw [Nat.add_zero]
          have := Nat.div_le_div_right (c := m) (show min t (m * B) + (m - 1) ≤ min t (m * B) + m by omega)
          rw [Nat.add_div_right _ (by omega)] at this; exact this
        have hdiv_ge : (min t (m * B) + 0) / m ≤ (min t (m * B) + (m - 1)) / m :=
          Nat.div_le_div_right (by omega)
        refine ⟨by omega, by omega, ?_⟩
        rcases hm0 with hm0 | hm0
        · left; rw [hm0]
        · right; rw [hm0]
      · have hst : start v = start u + 1 := by
          have := hstart_right_close
          have hv_eq : (⟨R + (m - 1), by omega⟩ : V) = v := Fin.ext (by dsimp [N] at hvN ⊢; omega)
          have hu_eq : (⟨R, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
          rw [hv_eq, hu_eq] at this; exact this
        refine ⟨fun _ => ?_, fun hbad => False.elim (fin3_ne_add_two (start u) (by rw [← hst]; exact hbad))⟩
        have hm0 := hmove_div (m - 1) 0 (mod_succ_ne (by omega) (by omega) (by omega) (by omega))
        have hzu : ∀ s, zOf s u = (((min s (m * B) + (m - 1)) / m : Nat) : Int) := fun s => by
          dsimp only [zOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), huR]
          have hNR : N - 1 - R = m - 1 := by dsimp [N]; omega
          rw [hNR]
        have hzv : ∀ s, zOf s v = (((min s (m * B) + 0) / m : Nat) : Int) := fun s => by
          dsimp only [zOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hvN, Nat.sub_self]
        rw [hzu t, hzv t, hzu (t + 1), hzv (t + 1)]
        have hdiv_le : (min t (m * B) + (m - 1)) / m ≤ (min t (m * B) + 0) / m + 1 := by
          rw [Nat.add_zero]
          have := Nat.div_le_div_right (c := m) (show min t (m * B) + (m - 1) ≤ min t (m * B) + m by omega)
          rw [Nat.add_div_right _ (by omega)] at this; exact this
        have hdiv_ge : (min t (m * B) + 0) / m ≤ (min t (m * B) + (m - 1)) / m :=
          Nat.div_le_div_right (by omega)
        refine ⟨by omega, by omega, ?_⟩
        rcases hm0 with hm0 | hm0
        · left; rw [hm0]
        · right; rw [hm0]
    have hedge_dir : ∀ u v : V, edge u v → start v = start u + 1 ∨ start u = start v + 1 := by
      intro u v hedge
      rcases hedge with hsucc | ⟨hu0, hvm⟩ | ⟨huR, hvN⟩
      · by_cases h1 : v.val < m
        · left
          have := hstart_left_asc u.val (by omega)
          have hv_eq : (⟨0 + (u.val + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
          have hu_eq : (⟨0 + u.val, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
          rw [hv_eq, hu_eq] at this; exact this
        · by_cases h2 : u.val < R
          · right
            have := hstart_path_desc (u.val - (m - 1)) (by omega)
            have hu_eq : (⟨m - 1 + (u.val - (m - 1)), by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
            have hv_eq : (⟨m - 1 + (u.val - (m - 1) + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
            rw [hu_eq, hv_eq] at this; exact this
          · left
            have := hstart_right_asc (u.val - R) (by dsimp [N]; omega)
            have hv_eq : (⟨R + (u.val - R + 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
            have hu_eq : (⟨R + (u.val - R), by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
            rw [hv_eq, hu_eq] at this; exact this
      · left
        have := hstart_left_close
        have hv_eq : (⟨0 + (m - 1), by omega⟩ : V) = v := Fin.ext (by dsimp; omega)
        have hu_eq : (⟨0, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
        rw [hv_eq, hu_eq] at this; exact this
      · left
        have := hstart_right_close
        have hv_eq : (⟨R + (m - 1), by omega⟩ : V) = v := Fin.ext (by dsimp [N] at hvN ⊢; omega)
        have hu_eq : (⟨R, by omega⟩ : V) = u := Fin.ext (by dsimp; omega)
        rw [hv_eq, hu_eq] at this; exact this
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · funext v
      apply Fin.ext
      have hz0 : zOf 0 v = 0 := by
        dsimp only [zOf]
        have hmin0 : min 0 (m * B) = 0 := Nat.min_eq_left (Nat.zero_le _)
        rw [hmin0]
        split_ifs with h1 h2 h3
        · have : (0 + v.val) / m = 0 := Nat.div_eq_of_lt (by omega)
          rw [this]; rfl
        · have : (0 + (m - 1 - (v.val - (m - 1)))) / m = 0 := Nat.div_eq_of_lt (by omega)
          rw [this]; simp
        · have : (0 + (m - 1 - (R - v.val))) / m = 0 := Nat.div_eq_of_lt (by dsimp [R]; omega)
          rw [this]; simp
        · have : (0 + (N - 1 - v.val)) / m = 0 := Nat.div_eq_of_lt (by dsimp [N]; omega)
          rw [this]; rfl
      have hv := h_val 0 v
      have h0v : (0 : Fin (T + 1)).val = 0 := rfl
      rw [h0v, hz0] at hv
      have hlt : (start v).val < 3 := (start v).isLt
      omega
    · funext v
      apply Fin.ext
      have hminT : min T (m * B) = m * B := Nat.min_eq_right hTge
      have hdiv_add : ∀ a : Nat, a < m → (m * B + a) / m = B := by
        intro a ha
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
      have hv := h_val (Fin.last T) v
      change ((h (Fin.last T) v).val : Int) = (((start v).val : Int) + 2 * zOf T v) % 3 at hv
      by_cases h1 : v.val < m
      · have hzT : zOf T v = -(B : Int) := by
          dsimp only [zOf]; rw [hminT, if_pos h1, hdiv_add v.val h1]
        rw [hzT] at hv
        by_cases hm1 : v.val = m - 1
        · dsimp [goal]; rw [if_pos (by dsimp [R]; omega), fin3_val_add]
          have hs := (hstart_val v).1 h1
          rw [hs] at hv
          have : (m - 1) % 3 = 1 := by dsimp [m, B]; omega
          change _ = (1 + (v.val - (m - 1)) % 3) % 3
          omega
        · dsimp [goal]; rw [if_neg (by omega)]
          have hlt : (start v).val < 3 := (start v).isLt
          omega
      · by_cases h2 : v.val ≤ m - 1 + B
        · have hzT : zOf T v = -((B - (v.val - (m - 1)) : Nat) : Int) := by
            dsimp only [zOf]; rw [hminT, if_neg h1, if_pos h2]
            rw [hdiv_add _ (by omega), Nat.min_eq_left (by omega)]
          rw [hzT] at hv
          dsimp [goal]; rw [if_pos (by dsimp [R]; omega), fin3_val_add]
          have hs := (hstart_val v).2.1 (by omega) (by dsimp [R]; omega)
          rw [hs] at hv
          change _ = (1 + (v.val - (m - 1)) % 3) % 3
          omega
        · by_cases h3 : v.val < R
          · have hzT : zOf T v = ((B - (R - v.val) : Nat) : Int) := by
              dsimp only [zOf]; rw [hminT, if_neg h1, if_neg h2, if_pos h3]
              rw [hdiv_add _ (by dsimp [R]; omega), Nat.min_eq_left (by omega)]
            rw [hzT] at hv
            dsimp [goal]; rw [if_pos (by dsimp [R]; omega), fin3_val_add]
            have hs := (hstart_val v).2.1 (by omega) (by dsimp [R]; omega)
            rw [hs] at hv
            change _ = (1 + (v.val - (m - 1)) % 3) % 3
            have : B - (R - v.val) = v.val - (m - 1) - B := by dsimp [R]; omega
            omega
          · have hzT : zOf T v = (B : Int) := by
              dsimp only [zOf]; rw [hminT, if_neg h1, if_neg h2, if_neg h3, hdiv_add _ (by dsimp [N]; omega)]
            rw [hzT] at hv
            by_cases hvR : v.val = R
            · dsimp [goal]; rw [if_pos (by dsimp [R]; omega), fin3_val_add]
              have hs := (hstart_val v).2.2 (by omega)
              rw [hs] at hv
              have : (R - (m - 1)) % 3 = 0 := by dsimp [R, m, B]; omega
              change _ = (1 + (v.val - (m - 1)) % 3) % 3
              omega
            · dsimp [goal]; rw [if_neg (by omega)]
              have hlt : (start v).val < 3 := (start v).isLt
              omega
    · intro t u v hedge
      have hu := h_val t u
      have hv := h_val t v
      have hst_u : (start u).val < 3 := (start u).isLt
      have hst_v : (start v).val < 3 := (start v).isLt
      intro heq
      have hveq : ((h t u).val : Int) = ((h t v).val : Int) := congrArg (fun x => (x.val : Int)) heq
      rcases hedge_dir u v hedge with hdir | hdir
      · have hst : (start v).val = ((start u).val + 1) % 3 := by rw [hdir]; rfl
        have hstep := (hstep_z t.val u v hedge).1 hdir
        omega
      · have hst : (start u).val = ((start v).val + 1) % 3 := by rw [hdir]; rfl
        have hstep := (hstep_z t.val u v hedge).2 hdir
        omega
    · intro t u v hedge
      have hz_par : zOf (t.val + 1) u = zOf t.val u ∨ zOf (t.val + 1) v = zOf t.val v := by
        rcases hedge_dir u v hedge with hdir | hdir
        · exact ((hstep_z t.val u v hedge).1 hdir).2.2
        · exact ((hstep_z t.val u v hedge).2 hdir).2.2
      rcases hz_par with hu | hv
      · left; apply Fin.ext
        have h1 := h_val t.succ u
        have h2 := h_val t.castSucc u
        change ((h t.succ u).val : Int) = (((start u).val : Int) + 2 * zOf (t.val + 1) u) % 3 at h1
        change ((h t.castSucc u).val : Int) = (((start u).val : Int) + 2 * zOf t.val u) % 3 at h2
        omega
      · right; apply Fin.ext
        have h1 := h_val t.succ v
        have h2 := h_val t.castSucc v
        change ((h t.succ v).val : Int) = (((start v).val : Int) + 2 * zOf (t.val + 1) v) % 3 at h1
        change ((h t.castSucc v).val : Int) = (((start v).val : Int) + 2 * zOf t.val v) % 3 at h2
        omega

end PEqualNP.Outside.L_lib_3027_aux

theorem PEqualNP.Outside.L_lib_3027 :
∀ k T : Nat, 1 ≤ k →
  let B := 6*k
  let m := B+2
  let R := m-1+2*B
  let N := R+m
  let V := Fin N
  let edge := fun u v : V => v.val = u.val+1 ∨
    (u.val = 0 ∧ v.val = m-1) ∨ (u.val = R ∧ v.val = N-1)
  let start := fun v : V => if v.val < m then Fin.ofNat 3 v.val
    else if v.val < R then 1 - (Fin.ofNat 3 (v.val-(m-1)))
    else 1 + (Fin.ofNat 3 (v.val-R))
  let goal := fun v : V => if m-1 ≤ v.val ∧ v.val ≤ R then
    1 + (Fin.ofNat 3 (v.val-(m-1))) else start v
  (∃ h : Fin (T+1) → V → Fin 3, h 0 = start ∧ h (Fin.last T) = goal ∧
    (∀ t u v, edge u v → h t u ≠ h t v) ∧
    (∀ (t : Fin T) u v, edge u v →
      h t.succ u = h t.castSucc u ∨ h t.succ v = h t.castSucc v)) ↔ m*B ≤ T :=
  PEqualNP.Outside.L_lib_3027_aux.main_iff
