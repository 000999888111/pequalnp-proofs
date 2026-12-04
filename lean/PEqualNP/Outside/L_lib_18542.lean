import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18542_aux

open Finset

theorem fib {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : Fin n → ZMod 3) (φ : ZMod 3 → ℤ) :
    (∑ d : Fin n, if P d then φ (c d) else 0) =
      ∑ z : ZMod 3, φ z * ∑ d : Fin n, (if P d ∧ c d = z then (1 : ℤ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hP : P d
  · simp [hP]
  · simp [hP]

theorem key {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (c : Fin n → ZMod 3)
    (E : Finset (Fin n)) (hE : ∀ e ∈ E, P e) (φ : ZMod 3 → ℤ) :
    (∑ d : Fin n, if P d ∧ d ∉ E then φ (c d) else 0) =
      ∑ z : ZMod 3, φ z * ((∑ d : Fin n, if P d ∧ c d = z then (1 : ℤ) else 0) -
        ∑ e ∈ E, if c e = z then (1 : ℤ) else 0) := by
  have h1 : (∑ d : Fin n, if P d then φ (c d) else 0) =
      (∑ d : Fin n, if P d ∧ d ∉ E then φ (c d) else 0) + ∑ e ∈ E, φ (c e) := by
    have : (∑ e ∈ E, φ (c e)) = ∑ d : Fin n, if d ∈ E then φ (c d) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext d; simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∈ E
    · simp [hd, hE d hd]
    · by_cases hP : P d <;> simp [hd, hP]
  have h2 : (∑ e ∈ E, φ (c e)) =
      ∑ z : ZMod 3, φ z * ∑ e ∈ E, (if c e = z then (1 : ℤ) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp
  have h3 := fib P c φ
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← h3, ← h2]
  linarith

def Kf (cw : ZMod 3) (k : ℕ) (x : ZMod 3) : ℤ := if x = cw then 0 else (k : ℤ)

theorem triple {n k : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (hp : ∀ v w : Fin n, adj v w = true → c v ≠ c w)
    (hk : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
      (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k)
    (w : Fin n) (F : ZMod 3 → ZMod 3 → ZMod 3 → ℤ) :
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj w t.1 = true ∧ adj w t.2.1 = true ∧ adj w t.2.2 = true ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).sum (fun t => F (c t.1) (c t.2.1) (c t.2.2)) =
    ∑ x : ZMod 3, (∑ y : ZMod 3, (∑ z : ZMod 3, F x y z * (Kf (c w) k z -
      ((if x = z then 1 else 0) + (if y = z then 1 else 0)))) *
      (Kf (c w) k y - (if x = y then 1 else 0))) * Kf (c w) k x := by
  have cntK : ∀ z : ZMod 3,
      (∑ d : Fin n, if adj w d = true ∧ c d = z then (1 : ℤ) else 0) = Kf (c w) k z := by
    intro z
    rw [Finset.sum_boole]
    by_cases hz : z = c w
    · have : (Finset.univ.filter (fun d : Fin n => adj w d = true ∧ c d = z)) = ∅ := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        exact hp w d h1 (hz ▸ h2).symm
      rw [this]
      simp [Kf, hz]
    · rw [hk w z hz]
      simp [Kf, hz]
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hB : ∀ a b : Fin n, (∑ d : Fin n, if adj w a = true ∧ adj w b = true ∧ adj w d = true ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d then F (c a) (c b) (c d) else 0) =
      if adj w a = true ∧ adj w b = true ∧ a ≠ b then
        ∑ z : ZMod 3, F (c a) (c b) z * (Kf (c w) k z -
          ((if c a = z then 1 else 0) + (if c b = z then 1 else 0))) else 0 := by
    intro a b
    by_cases h : adj w a = true ∧ adj w b = true ∧ a ≠ b
    · rw [ite_cond_eq_true _ _ (eq_true h)]
      have e1 : (∑ d : Fin n, if adj w a = true ∧ adj w b = true ∧ adj w d = true ∧
          a ≠ b ∧ a ≠ d ∧ b ≠ d then F (c a) (c b) (c d) else 0) =
          ∑ d : Fin n, if adj w d = true ∧ d ∉ ({a, b} : Finset (Fin n))
            then F (c a) (c b) (c d) else 0 := by
        apply Finset.sum_congr rfl
        intro d _
        apply if_congr _ rfl rfl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨_, _, hd, _, h1, h2⟩
          exact ⟨hd, fun e => h1 e.symm, fun e => h2 e.symm⟩
        · rintro ⟨hd, h1, h2⟩
          exact ⟨h.1, h.2.1, hd, h.2.2, fun e => h1 e.symm, fun e => h2 e.symm⟩
      rw [e1]
      have hk2 := key (fun d => adj w d = true) c {a, b}
        (by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact h.1
          · exact h.2.1)
        (fun z => F (c a) (c b) z)
      rw [hk2]
      apply Finset.sum_congr rfl
      intro z _
      rw [cntK z, Finset.sum_pair h.2.2]
    · rw [ite_cond_eq_false _ _ (eq_false h)]
      apply Finset.sum_eq_zero
      intro d _
      rw [if_neg]
      tauto
  simp_rw [hB]
  have hC : ∀ a : Fin n, (∑ b : Fin n, if adj w a = true ∧ adj w b = true ∧ a ≠ b then
      ∑ z : ZMod 3, F (c a) (c b) z * (Kf (c w) k z -
        ((if c a = z then 1 else 0) + (if c b = z then 1 else 0))) else 0) =
      if adj w a = true then
        ∑ y : ZMod 3, (∑ z : ZMod 3, F (c a) y z * (Kf (c w) k z -
          ((if c a = z then 1 else 0) + (if y = z then 1 else 0)))) *
          (Kf (c w) k y - (if c a = y then 1 else 0)) else 0 := by
    intro a
    by_cases h : adj w a = true
    · rw [ite_cond_eq_true _ _ (eq_true h)]
      have e1 : (∑ b : Fin n, if adj w a = true ∧ adj w b = true ∧ a ≠ b then
          ∑ z : ZMod 3, F (c a) (c b) z * (Kf (c w) k z -
            ((if c a = z then 1 else 0) + (if c b = z then 1 else 0))) else 0) =
          ∑ b : Fin n, if adj w b = true ∧ b ∉ ({a} : Finset (Fin n)) then
            ∑ z : ZMod 3, F (c a) (c b) z * (Kf (c w) k z -
              ((if c a = z then 1 else 0) + (if c b = z then 1 else 0))) else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        apply if_congr _ rfl rfl
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨_, hb, hne⟩
          exact ⟨hb, fun e => hne e.symm⟩
        · rintro ⟨hb, hne⟩
          exact ⟨h, hb, fun e => hne e.symm⟩
      rw [e1]
      have hk2 := key (fun d => adj w d = true) c {a}
        (by
          intro e he
          simp only [Finset.mem_singleton] at he
          rw [he]
          exact h)
        (fun y => ∑ z : ZMod 3, F (c a) y z * (Kf (c w) k z -
          ((if c a = z then 1 else 0) + (if y = z then 1 else 0))))
      rw [hk2]
      apply Finset.sum_congr rfl
      intro y _
      rw [cntK y, Finset.sum_singleton]
    · rw [ite_cond_eq_false _ _ (eq_false h)]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      tauto
  simp_rw [hC]
  have hD := fib (fun a => adj w a = true) c
    (fun x => ∑ y : ZMod 3, (∑ z : ZMod 3, F x y z * (Kf (c w) k z -
      ((if x = z then 1 else 0) + (if y = z then 1 else 0)))) *
      (Kf (c w) k y - (if x = y then 1 else 0)))
  rw [hD]
  apply Finset.sum_congr rfl
  intro x _
  rw [cntK x]

theorem univ3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

theorem sum3 (f : ZMod 3 → ℤ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  rw [univ3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

end PEqualNP.Outside.L_lib_18542_aux

open PEqualNP.Outside.L_lib_18542_aux in
theorem PEqualNP.Outside.L_lib_18542 : let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
  let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
  (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  ∀ w : Fin n,
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj w t.1 = true ∧ adj w t.2.1 = true ∧ adj w t.2.2 = true ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).sum
      (fun t => u1 (c t.1) * u1 (c t.2.1) * u1 (c t.2.2) -
        3 * (u1 (c t.1) * u2 (c t.2.1) * u2 (c t.2.2) +
             u2 (c t.1) * u1 (c t.2.1) * u2 (c t.2.2) +
             u2 (c t.1) * u2 (c t.2.1) * u1 (c t.2.2))) =
      -8 * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) + 4) ∧
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      adj w t.1 = true ∧ adj w t.2.1 = true ∧ adj w t.2.2 = true ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).sum
      (fun t => u1 (c t.1) * u1 (c t.2.1) * u2 (c t.2.2) +
        u1 (c t.1) * u2 (c t.2.1) * u1 (c t.2.2) +
        u2 (c t.1) * u1 (c t.2.1) * u1 (c t.2.2) -
        3 * u2 (c t.1) * u2 (c t.2.1) * u2 (c t.2.2)) = 0) ∧
  (∀ k : ℤ, 6 * k * k * (k - 1) * (k - 1) - 4 * k * k * (k - 1) * (k - 2) -
  2 * k * (k - 1) * (k - 2) * (k - 3) = 12 * k * (k - 1) * (k - 1)) := by
  intro u1 u2
  refine ⟨fun n k adj c hp hk w => ⟨?_, ?_⟩, fun k => by ring⟩
  · have h := triple adj c hp hk w (fun x y z => u1 x * u1 y * u1 z -
        3 * (u1 x * u2 y * u2 z + u2 x * u1 y * u2 z + u2 x * u2 y * u1 z))
    rw [h]
    generalize c w = cw
    simp only [sum3]
    rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) cw with hc | hc | hc <;>
      subst hc <;> simp (config := {decide := true}) only [Kf, u1, u2, ite_true, ite_false] <;> ring
  · have h := triple adj c hp hk w (fun x y z => u1 x * u1 y * u2 z + u1 x * u2 y * u1 z +
        u2 x * u1 y * u1 z - 3 * u2 x * u2 y * u2 z)
    rw [h]
    generalize c w = cw
    simp only [sum3]
    rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) cw with hc | hc | hc <;>
      subst hc <;> simp (config := {decide := true}) only [Kf, u1, u2, ite_true, ite_false] <;> ring
