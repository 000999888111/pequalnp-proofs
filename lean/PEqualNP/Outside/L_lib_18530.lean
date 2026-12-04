import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18530

def U1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1
def U2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1

theorem colour_facts : ∀ x : ZMod 3,
    U1 (x + 1) + U1 (x + 2) = -U1 x ∧
    U2 (x + 1) + U2 (x + 2) = -U2 x ∧
    (U1 (x + 1) * U1 (x + 1) - 3 * U2 (x + 1) * U2 (x + 1)) +
      (U1 (x + 2) * U1 (x + 2) - 3 * U2 (x + 2) * U2 (x + 2)) = -2 * U1 x ∧
    2 * U1 (x + 1) * U2 (x + 1) + 2 * U1 (x + 2) * U2 (x + 2) = 2 * U2 x ∧
    U1 x * U1 x + 3 * (U2 x * U2 x) = 4 ∧
    U1 x * U1 x - 3 * (U2 x * U2 x) = 2 * U1 x ∧
    U1 x * U2 x = -U2 x := by
  decide

theorem sum_three (F : ZMod 3 → ℤ) (x : ZMod 3) :
    (∑ b : ZMod 3, if b = x then 0 else F b) = F (x + 1) + F (x + 2) := by
  have h : ∀ y : ZMod 3, (Finset.univ : Finset (ZMod 3)) = {y, y + 1, y + 2} := by decide
  rw [h x]
  have h1 : x ≠ x + 1 := by revert x; decide
  have h2 : x ≠ x + 2 := by revert x; decide
  have h3 : x + 1 ≠ x + 2 := by revert x; decide
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
  simp [h1.symm, h2.symm]

theorem nbr_sum {n k : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (hp : ∀ v w : Fin n, adj v w = true → c v ≠ c w)
    (he : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
      (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k)
    (g : ZMod 3 → ℤ) (w : Fin n) :
    (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => g (c a))
      = (k : ℤ) * (g (c w + 1) + g (c w + 2)) := by
  have h2 : (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => g (c a))
      = ∑ b : ZMod 3, (Finset.univ.filter (fun a : Fin n => adj w a = true ∧ c a = b)).sum
          (fun a => g (c a)) := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun a : Fin n => adj w a = true)) c
      (fun a => g (c a))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.filter_filter]
  have h1 : ∀ b : ZMod 3,
      (Finset.univ.filter (fun a : Fin n => adj w a = true ∧ c a = b)).sum (fun a => g (c a))
        = if b = c w then 0 else (k : ℤ) * g b := by
    intro b
    have e : (Finset.univ.filter (fun a : Fin n => adj w a = true ∧ c a = b)).sum (fun a => g (c a))
        = (Finset.univ.filter (fun a : Fin n => adj w a = true ∧ c a = b)).sum (fun _ => g b) :=
      Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2.2])
    rw [e, Finset.sum_const, nsmul_eq_mul]
    by_cases hb : b = c w
    · have hz : Finset.univ.filter (fun a : Fin n => adj w a = true ∧ c a = b) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro a _ h
        exact hp w a h.1 (by rw [h.2, hb])
      rw [hz, if_pos hb]
      simp
    · rw [he w b hb, if_neg hb]
  rw [h2, Finset.sum_congr rfl (fun b _ => h1 b), sum_three (fun b => (k : ℤ) * g b) (c w)]
  ring

theorem pair_sum {n : ℕ} (A : Fin n → Bool) (G : Fin n → Fin n → ℤ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 = true ∧ A p.2 = true ∧ p.1 ≠ p.2)).sum
        (fun p => G p.1 p.2)
      = (Finset.univ.filter (fun a : Fin n => A a = true)).sum (fun a =>
          (Finset.univ.filter (fun b : Fin n => A b = true)).sum (fun b => G a b))
        - (Finset.univ.filter (fun a : Fin n => A a = true)).sum (fun a => G a a) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : A a = true
  · rw [if_pos ha, if_pos ha, Finset.sum_filter]
    have hterm : ∀ b : Fin n, (if (A a = true ∧ A b = true ∧ a ≠ b) then G a b else 0)
        = (if A b = true then G a b else 0) - (if b = a then G a a else 0) := by
      intro b
      by_cases hb : A b = true
      · by_cases hab : b = a
        · subst hab
          simp [hb]
        · have hne : a ≠ b := fun h => hab h.symm
          simp [ha, hb, hab, hne]
      · by_cases hab : b = a
        · subst hab
          exact absurd ha hb
        · simp [hb, hab]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  · rw [if_neg ha, if_neg ha]
    simp [ha]

end PEqualNP.Outside.L_lib_18530

theorem PEqualNP.Outside.L_lib_18530 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  let S1 : Fin n → ℤ := fun w => (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => u1 (c a));
  let S2 : Fin n → ℤ := fun w => (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => u2 (c a));
  let D1 : Fin n → ℤ := fun w => (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => u1 (c a) * u1 (c a) - 3 * u2 (c a) * u2 (c a));
  let D2 : Fin n → ℤ := fun w => (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a => 2 * u1 (c a) * u2 (c a));
  let ch1 : Fin n → ℤ := fun w =>
    (Finset.univ.filter (fun p : Fin n × Fin n => adj w p.1 = true ∧ adj w p.2 = true ∧ p.1 ≠ p.2)).sum
      (fun p => u1 (c p.1) * u1 (c p.2) - 3 * u2 (c p.1) * u2 (c p.2));
  let ch2 : Fin n → ℤ := fun w =>
    (Finset.univ.filter (fun p : Fin n × Fin n => adj w p.1 = true ∧ adj w p.2 = true ∧ p.1 ≠ p.2)).sum
      (fun p => u1 (c p.1) * u2 (c p.2) + u2 (c p.1) * u1 (c p.2));
  (∀ w : Fin n, ch1 w = S1 w * S1 w - 3 * S2 w * S2 w - D1 w ∧ ch2 w = 2 * S1 w * S2 w - D2 w) ∧
  (∀ w : Fin n, ch1 w = 2 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c w) ∧ ch2 w = -(2 * (k : ℤ) * ((k : ℤ) + 1)) * u2 (c w)) ∧
  (∀ w : Fin n, u1 (c w) * ch1 w - 3 * u2 (c w) * ch2 w = 8 * (k : ℤ) * ((k : ℤ) + 1)) ∧
  ((Finset.univ : Finset (Fin n)).sum (fun w => u1 (c w) * ch1 w - 3 * u2 (c w) * ch2 w) = 8 * (n : ℤ) * (k : ℤ) * ((k : ℤ) + 1))) := by
  intro u1 u2 n k adj c hp he S1 S2 D1 D2 ch1 ch2
  have F : ∀ x : ZMod 3,
      u1 (x + 1) + u1 (x + 2) = -u1 x ∧
      u2 (x + 1) + u2 (x + 2) = -u2 x ∧
      (u1 (x + 1) * u1 (x + 1) - 3 * u2 (x + 1) * u2 (x + 1)) +
        (u1 (x + 2) * u1 (x + 2) - 3 * u2 (x + 2) * u2 (x + 2)) = -2 * u1 x ∧
      2 * u1 (x + 1) * u2 (x + 1) + 2 * u1 (x + 2) * u2 (x + 2) = 2 * u2 x ∧
      u1 x * u1 x + 3 * (u2 x * u2 x) = 4 ∧
      u1 x * u1 x - 3 * (u2 x * u2 x) = 2 * u1 x ∧
      u1 x * u2 x = -u2 x := PEqualNP.Outside.L_lib_18530.colour_facts
  have hS1 : ∀ w : Fin n, S1 w = (k : ℤ) * (u1 (c w + 1) + u1 (c w + 2)) :=
    fun w => PEqualNP.Outside.L_lib_18530.nbr_sum adj c hp he u1 w
  have hS2 : ∀ w : Fin n, S2 w = (k : ℤ) * (u2 (c w + 1) + u2 (c w + 2)) :=
    fun w => PEqualNP.Outside.L_lib_18530.nbr_sum adj c hp he u2 w
  have hD1 : ∀ w : Fin n, D1 w = (k : ℤ) * ((u1 (c w + 1) * u1 (c w + 1) - 3 * u2 (c w + 1) * u2 (c w + 1)) +
      (u1 (c w + 2) * u1 (c w + 2) - 3 * u2 (c w + 2) * u2 (c w + 2))) :=
    fun w => PEqualNP.Outside.L_lib_18530.nbr_sum adj c hp he (fun a => u1 a * u1 a - 3 * u2 a * u2 a) w
  have hD2 : ∀ w : Fin n, D2 w = (k : ℤ) * (2 * u1 (c w + 1) * u2 (c w + 1) + 2 * u1 (c w + 2) * u2 (c w + 2)) :=
    fun w => PEqualNP.Outside.L_lib_18530.nbr_sum adj c hp he (fun a => 2 * u1 a * u2 a) w
  have hc1 : ∀ w : Fin n, ch1 w = S1 w * S1 w - 3 * S2 w * S2 w - D1 w := by
    intro w
    have h : ch1 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
          (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b =>
            u1 (c a) * u1 (c b) - 3 * u2 (c a) * u2 (c b)))
        - (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
            u1 (c a) * u1 (c a) - 3 * u2 (c a) * u2 (c a)) :=
      PEqualNP.Outside.L_lib_18530.pair_sum (adj w)
        (fun a b => u1 (c a) * u1 (c b) - 3 * u2 (c a) * u2 (c b))
    have e1 : S1 w * S1 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b => u1 (c a) * u1 (c b))) :=
      Finset.sum_mul_sum _ _ _ _
    have e2 : S2 w * S2 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b => u2 (c a) * u2 (c b))) :=
      Finset.sum_mul_sum _ _ _ _
    have e3 : (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
          (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b =>
            u1 (c a) * u1 (c b) - 3 * u2 (c a) * u2 (c b)))
        = S1 w * S1 w - 3 * (S2 w * S2 w) := by
      rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    have e4 : D1 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        u1 (c a) * u1 (c a) - 3 * u2 (c a) * u2 (c a)) := rfl
    rw [h, e3, ← e4]
    ring
  have hc2 : ∀ w : Fin n, ch2 w = 2 * S1 w * S2 w - D2 w := by
    intro w
    have h : ch2 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
          (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b =>
            u1 (c a) * u2 (c b) + u2 (c a) * u1 (c b)))
        - (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
            u1 (c a) * u2 (c a) + u2 (c a) * u1 (c a)) :=
      PEqualNP.Outside.L_lib_18530.pair_sum (adj w)
        (fun a b => u1 (c a) * u2 (c b) + u2 (c a) * u1 (c b))
    have e1 : S1 w * S2 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b => u1 (c a) * u2 (c b))) :=
      Finset.sum_mul_sum _ _ _ _
    have e2 : S2 w * S1 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b => u2 (c a) * u1 (c b))) :=
      Finset.sum_mul_sum _ _ _ _
    have e3 : (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
          (Finset.univ.filter (fun b : Fin n => adj w b = true)).sum (fun b =>
            u1 (c a) * u2 (c b) + u2 (c a) * u1 (c b)))
        = S1 w * S2 w + S2 w * S1 w := by
      rw [e1, e2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
    have e4 : D2 w = (Finset.univ.filter (fun a : Fin n => adj w a = true)).sum (fun a =>
        u1 (c a) * u2 (c a) + u2 (c a) * u1 (c a)) :=
      Finset.sum_congr rfl (fun a _ => by ring)
    rw [h, e3, ← e4]
    ring
  have hv1 : ∀ w : Fin n, ch1 w = 2 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c w) := by
    intro w
    obtain ⟨a1, a2, a3, -, -, a6, -⟩ := F (c w)
    rw [hc1 w, hS1 w, hS2 w, hD1 w, a1, a2, a3]
    linear_combination (k : ℤ) ^ 2 * a6
  have hv2 : ∀ w : Fin n, ch2 w = -(2 * (k : ℤ) * ((k : ℤ) + 1)) * u2 (c w) := by
    intro w
    obtain ⟨a1, a2, -, a4, -, -, a7⟩ := F (c w)
    rw [hc2 w, hS1 w, hS2 w, hD2 w, a1, a2, a4]
    linear_combination 2 * (k : ℤ) ^ 2 * a7
  have hv3 : ∀ w : Fin n, u1 (c w) * ch1 w - 3 * u2 (c w) * ch2 w = 8 * (k : ℤ) * ((k : ℤ) + 1) := by
    intro w
    obtain ⟨-, -, -, -, a5, -, -⟩ := F (c w)
    rw [hv1 w, hv2 w]
    linear_combination 2 * (k : ℤ) * ((k : ℤ) + 1) * a5
  refine ⟨fun w => ⟨hc1 w, hc2 w⟩, fun w => ⟨hv1 w, hv2 w⟩, hv3, ?_⟩
  rw [Finset.sum_congr rfl (fun w _ => hv3 w), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring
