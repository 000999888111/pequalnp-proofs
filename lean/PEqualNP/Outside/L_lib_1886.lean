import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1886_aux

noncomputable section

open scoped Classical

private def step0 (a b : Fin 3) : Int :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private def hx0 (f : Nat → Nat → Fin 3) (x y : Nat) : Int :=
  ∑ i ∈ Finset.range 6, step0 (f (6 * x + i) (6 * y)) (f (6 * x + i + 1) (6 * y))

private def vy0 (f : Nat → Nat → Fin 3) (x y : Nat) : Int :=
  ∑ i ∈ Finset.range 6, step0 (f (6 * x) (6 * y + i)) (f (6 * x) (6 * y + i + 1))

private def legal0 (s : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  (∀ x < 6 * s, ∀ y ≤ s, f x (6 * y) ≠ f (x + 1) (6 * y)) ∧
  (∀ y < 6 * s, ∀ x ≤ s, f (6 * x) y ≠ f (6 * x) (y + 1))

private def face0 (s : Nat) (f : Nat → Nat → Fin 3) (q : Fin s × Fin s) : Int :=
  hx0 f q.1.val q.2.val + vy0 f (q.1.val + 1) q.2.val -
  hx0 f q.1.val (q.2.val + 1) - vy0 f q.1.val q.2.val

private def near0 {s : Nat} (a b : Fin s × Fin s) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

private def ok0 (s : Nat) (B : Nat → Nat → Fin 3) : Prop :=
  ∀ i < 6 * s, B i 0 ≠ B (i + 1) 0 ∧ B i (6 * s) ≠ B (i + 1) (6 * s) ∧
    B 0 i ≠ B 0 (i + 1) ∧ B (6 * s) i ≠ B (6 * s) (i + 1)

private def agrees0 (s : Nat) (B f : Nat → Nat → Fin 3) : Prop :=
  ∀ i ≤ 6 * s, f i 0 = B i 0 ∧ f i (6 * s) = B i (6 * s) ∧
    f 0 i = B 0 i ∧ f (6 * s) i = B (6 * s) i

private def rim0 (s : Nat) (B : Nat → Nat → Fin 3) (q : Fin s × Fin s) : Int :=
  (if q.2.val = 0 then hx0 B q.1.val 0 else 0) +
  (if q.1.val + 1 = s then vy0 B s q.2.val else 0) -
  (if q.2.val + 1 = s then hx0 B q.1.val s else 0) -
  (if q.1.val = 0 then vy0 B 0 q.2.val else 0)

private lemma step0_props (a b : Fin 3) :
    (step0 a b = 1 ∨ step0 a b = -1) ∧
    (a ≠ b → ((a.val : Int) + step0 a b) % 3 = (b.val : Int)) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma step0_abs_le (a b : Fin 3) : |step0 a b| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_range6_props (c : Nat → Fin 3) :
    (2 ∣ ∑ i ∈ Finset.range 6, step0 (c i) (c (i + 1))) ∧
    |∑ i ∈ Finset.range 6, step0 (c i) (c (i + 1))| ≤ 6 ∧
    ((∀ i < 6, c i ≠ c (i + 1)) →
      (((c 0).val : Int) + ∑ i ∈ Finset.range 6, step0 (c i) (c (i + 1))) % 3 = ((c 6).val : Int)) := by
  have hsum : (∑ i ∈ Finset.range 6, step0 (c i) (c (i + 1))) =
      step0 (c 0) (c 1) + step0 (c 1) (c 2) + step0 (c 2) (c 3) +
      step0 (c 3) (c 4) + step0 (c 4) (c 5) + step0 (c 5) (c 6) := by
    simp [Finset.sum_range_succ, add_assoc]
  have h0 := step0_props (c 0) (c 1)
  have h1 := step0_props (c 1) (c 2)
  have h2 := step0_props (c 2) (c 3)
  have h3 := step0_props (c 3) (c 4)
  have h4 := step0_props (c 4) (c 5)
  have h5 := step0_props (c 5) (c 6)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    rcases h0.1 with e0 | e0 <;> rcases h1.1 with e1 | e1 <;> rcases h2.1 with e2 | e2 <;>
      rcases h3.1 with e3 | e3 <;> rcases h4.1 with e4 | e4 <;> rcases h5.1 with e5 | e5 <;>
      simp [e0, e1, e2, e3, e4, e5]
  · rw [hsum]
    have a0 := step0_abs_le (c 0) (c 1)
    have a1 := step0_abs_le (c 1) (c 2)
    have a2 := step0_abs_le (c 2) (c 3)
    have a3 := step0_abs_le (c 3) (c 4)
    have a4 := step0_abs_le (c 4) (c 5)
    have a5 := step0_abs_le (c 5) (c 6)
    have hc : ∀ x : Int, |x| ≤ 1 → -1 ≤ x ∧ x ≤ 1 := fun x hx => abs_le.mp hx
    have ⟨l0, u0⟩ := hc _ a0; have ⟨l1, u1⟩ := hc _ a1; have ⟨l2, u2⟩ := hc _ a2
    have ⟨l3, u3⟩ := hc _ a3; have ⟨l4, u4⟩ := hc _ a4; have ⟨l5, u5⟩ := hc _ a5
    rw [abs_le]
    omega
  · intro hne
    rw [hsum]
    have m0 := h0.2 (hne 0 (by decide))
    have m1 := h1.2 (hne 1 (by decide))
    have m2 := h2.2 (hne 2 (by decide))
    have m3 := h3.2 (hne 3 (by decide))
    have m4 := h4.2 (hne 4 (by decide))
    have m5 := h5.2 (hne 5 (by decide))
    have b0 := (c 0).isLt; have b1 := (c 1).isLt; have b2 := (c 2).isLt
    have b3 := (c 3).isLt; have b4 := (c 4).isLt; have b5 := (c 5).isLt; have b6 := (c 6).isLt
    omega

private def path6 (a : Fin 3) (v : Int) (r : Nat) : Fin 3 :=
  let p : Nat := ((v + 6) / 2).toNat
  ⟨(a.val + if r ≤ p then r else p + 2 * (r - p)) % 3, Nat.mod_lt _ (by decide)⟩

private lemma path6_zero (a : Fin 3) (v : Int) : path6 a v 0 = a := by
  apply Fin.ext
  simp [path6, Nat.mod_eq_of_lt a.isLt]

private lemma path6_props (a b : Fin 3) (v : Int)
    (heven : 2 ∣ v) (hle : |v| ≤ 6)
    (hmod : ((a.val : Int) + v) % 3 = (b.val : Int)) :
    path6 a v 0 = a ∧
    path6 a v 6 = b ∧
    (∀ r < 6, path6 a v r ≠ path6 a v (r + 1)) ∧
    (∑ r ∈ Finset.range 6, step0 (path6 a v r) (path6 a v (r + 1))) = v := by
  have ⟨hl, hu⟩ := abs_le.mp hle
  obtain ⟨t, ht⟩ := heven
  have ht_rng : -3 ≤ t ∧ t ≤ 3 := by omega
  have hp_eq : ((v + 6) / 2).toNat = (t + 3).toNat := by
    have : (v + 6) / 2 = t + 3 := by omega
    rw [this]
  let p : Nat := ((v + 6) / 2).toNat
  have hp_int : (p : Int) = t + 3 := by
    change (((v + 6) / 2).toNat : Int) = t + 3
    rw [hp_eq]
    omega
  have hp_le : p ≤ 6 := by omega
  have hstep_r : ∀ r < 6, path6 a v r ≠ path6 a v (r + 1) ∧
      step0 (path6 a v r) (path6 a v (r + 1)) = if r < p then 1 else -1 := by
    intro r hr
    by_cases hlt : r < p
    · have h1 : r ≤ p := by omega
      have h2 : r + 1 ≤ p := by omega
      have hval1 : (path6 a v r).val = (a.val + r) % 3 := by
        simp [path6, p, h1]
      have hval2 : (path6 a v (r + 1)).val = (a.val + r + 1) % 3 := by
        simp [path6, p, h2, add_assoc]
      have hmod1 : ((path6 a v r).val + 1) % 3 = (path6 a v (r + 1)).val := by
        rw [hval1, hval2]
        omega
      refine ⟨?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq
        rw [hval1, hval2] at hv
        omega
      · simp [step0, hmod1, hlt]
    · have h2 : ¬ (r + 1 ≤ p) := by omega
      have hval1 : (path6 a v r).val = (a.val + (p + 2 * (r - p))) % 3 := by
        by_cases heq : r = p
        · subst heq; simp [path6, p]
        · have hnot : ¬ (r ≤ p) := by omega
          simp [path6, p, hnot]
      have hval2 : (path6 a v (r + 1)).val = (a.val + (p + 2 * (r - p)) + 2) % 3 := by
        have hsub : r + 1 - p = (r - p) + 1 := by omega
        have hmul : p + 2 * ((r - p) + 1) = (p + 2 * (r - p)) + 2 := by omega
        simp [path6, p, h2, hsub, hmul, add_assoc]
      have hmod2 : ((path6 a v r).val + 1) % 3 ≠ (path6 a v (r + 1)).val := by
        rw [hval1, hval2]
        omega
      refine ⟨?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq
        rw [hval1, hval2] at hv
        omega
      · simp [step0, hmod2, hlt]
  refine ⟨path6_zero a v, ?_, fun r hr => (hstep_r r hr).1, ?_⟩
  · apply Fin.ext
    have h6val : (path6 a v 6).val = (a.val + (12 - p)) % 3 := by
      by_cases hp6 : p = 6
      · simp [path6, p, hp6]
      · have hnot : ¬ (6 ≤ p) := by omega
        have har : p + 2 * (6 - p) = 12 - p := by omega
        simp [path6, p, hnot, har]
    rw [h6val]
    have ha := a.isLt
    have hb := b.isLt
    omega
  · have hcongr : (∑ r ∈ Finset.range 6, step0 (path6 a v r) (path6 a v (r + 1))) =
        ∑ r ∈ Finset.range 6, (if r < p then (1 : Int) else -1) :=
      Finset.sum_congr rfl (fun r hr => (hstep_r r (Finset.mem_range.mp hr)).2)
    rw [hcongr]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    omega

private def gridColor (s : Nat) (B : Nat → Nat → Fin 3)
    (H V : Nat → Nat → Int) (J : Nat → Nat → Fin 3) (X Y : Nat) : Fin 3 :=
  let D := 6 * s
  if Y = 0 ∨ Y = D ∨ X = 0 ∨ X = D then B X Y
  else if Y % 6 = 0 ∧ Y / 6 < s ∧ X < D then
    path6 (J (X / 6) (Y / 6)) (H (X / 6) (Y / 6)) (X % 6)
  else if X % 6 = 0 ∧ X / 6 < s ∧ Y < D then
    path6 (J (X / 6) (Y / 6)) (V (X / 6) (Y / 6)) (Y % 6)
  else 0

private lemma build_grid_coloring (s : Nat) (B : Nat → Nat → Fin 3) (hok : ok0 s B)
    (H V : Nat → Nat → Int) (J : Nat → Nat → Fin 3)
    (hH0 : ∀ x < s, H x 0 = hx0 B x 0)
    (hHs : ∀ x < s, H x s = hx0 B x s)
    (hV0 : ∀ y < s, V 0 y = vy0 B 0 y)
    (hVs : ∀ y < s, V s y = vy0 B s y)
    (hJbot : ∀ x ≤ s, J x 0 = B (6 * x) 0)
    (hJtop : ∀ x ≤ s, J x s = B (6 * x) (6 * s))
    (hJleft : ∀ y ≤ s, J 0 y = B 0 (6 * y))
    (hJright : ∀ y ≤ s, J s y = B (6 * s) (6 * y))
    (hHint : ∀ x < s, ∀ y, 0 < y → y < s →
      (2 ∣ H x y) ∧ |H x y| ≤ 6 ∧ ((J x y).val + H x y) % 3 = ((J (x + 1) y).val : Int))
    (hVint : ∀ x, 0 < x → x < s → ∀ y < s,
      (2 ∣ V x y) ∧ |V x y| ≤ 6 ∧ ((J x y).val + V x y) % 3 = ((J x (y + 1)).val : Int)) :
    let f := gridColor s B H V J
    legal0 s f ∧ agrees0 s B f ∧
    (∀ x < s, ∀ y ≤ s, hx0 f x y = H x y) ∧
    (∀ x ≤ s, ∀ y < s, vy0 f x y = V x y) := by
  let f := gridColor s B H V J
  change legal0 s f ∧ agrees0 s B f ∧
    (∀ x < s, ∀ y ≤ s, hx0 f x y = H x y) ∧
    (∀ x ≤ s, ∀ y < s, vy0 f x y = V x y)
  have hag : agrees0 s B f := by
    intro i _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f, gridColor]
  have hf_horiz : ∀ x < s, ∀ y, 0 < y → y < s → ∀ r ≤ 6,
      f (6 * x + r) (6 * y) = path6 (J x y) (H x y) r := by
    intro x hx y hy0 hys r hr
    have hprops := hHint x hx y hy0 hys
    have hp := path6_props (J x y) (J (x + 1) y) (H x y) hprops.1 hprops.2.1 hprops.2.2
    by_cases hr0 : r = 0
    · subst hr0
      rw [hp.1]
      by_cases hx0' : x = 0
      · subst hx0'; simp [f, gridColor, hJleft y (by omega)]
      · have hc1 : ¬ (6 * y = 0 ∨ 6 * y = 6 * s ∨ 6 * x + 0 = 0 ∨ 6 * x + 0 = 6 * s) := by omega
        have hc2 : (6 * y) % 6 = 0 ∧ (6 * y) / 6 < s ∧ 6 * x + 0 < 6 * s := by omega
        dsimp only [f, gridColor]
        rw [if_neg hc1, if_pos hc2]
        have hd1 : (6 * x + 0) / 6 = x := by omega
        have hm1 : (6 * x + 0) % 6 = 0 := by omega
        have hd2 : (6 * y) / 6 = y := by omega
        rw [hd1, hm1, hd2, path6_zero]
    · by_cases hr6 : r = 6
      · subst hr6
        rw [hp.2.1]
        by_cases hx1 : x + 1 = s
        · have hXeq : 6 * x + 6 = 6 * s := by omega
          have hc1 : 6 * y = 0 ∨ 6 * y = 6 * s ∨ 6 * x + 6 = 0 ∨ 6 * x + 6 = 6 * s := Or.inr (Or.inr (Or.inr hXeq))
          dsimp only [f, gridColor]
          rw [if_pos hc1, hXeq, ← hJright y (by omega), hx1]
        · have hc1 : ¬ (6 * y = 0 ∨ 6 * y = 6 * s ∨ 6 * x + 6 = 0 ∨ 6 * x + 6 = 6 * s) := by omega
          have hc2 : (6 * y) % 6 = 0 ∧ (6 * y) / 6 < s ∧ 6 * x + 6 < 6 * s := by omega
          dsimp only [f, gridColor]
          rw [if_neg hc1, if_pos hc2]
          have hd1 : (6 * x + 6) / 6 = x + 1 := by omega
          have hm1 : (6 * x + 6) % 6 = 0 := by omega
          have hd2 : (6 * y) / 6 = y := by omega
          rw [hd1, hm1, hd2, path6_zero]
      · have hc1 : ¬ (6 * y = 0 ∨ 6 * y = 6 * s ∨ 6 * x + r = 0 ∨ 6 * x + r = 6 * s) := by omega
        have hc2 : (6 * y) % 6 = 0 ∧ (6 * y) / 6 < s ∧ 6 * x + r < 6 * s := by omega
        dsimp only [f, gridColor]
        rw [if_neg hc1, if_pos hc2]
        have hd1 : (6 * x + r) / 6 = x := by omega
        have hm1 : (6 * x + r) % 6 = r := by omega
        have hd2 : (6 * y) / 6 = y := by omega
        rw [hd1, hm1, hd2]
  have hf_vert : ∀ x, 0 < x → x < s → ∀ y < s, ∀ r ≤ 6,
      f (6 * x) (6 * y + r) = path6 (J x y) (V x y) r := by
    intro x hx0' hxs y hy r hr
    have hprops := hVint x hx0' hxs y hy
    have hp := path6_props (J x y) (J x (y + 1)) (V x y) hprops.1 hprops.2.1 hprops.2.2
    by_cases hr0 : r = 0
    · subst hr0
      rw [hp.1]
      by_cases hy0 : y = 0
      · subst hy0; simp [f, gridColor, hJbot x (by omega)]
      · have hc1 : ¬ (6 * y + 0 = 0 ∨ 6 * y + 0 = 6 * s ∨ 6 * x = 0 ∨ 6 * x = 6 * s) := by omega
        have hc2 : (6 * y + 0) % 6 = 0 ∧ (6 * y + 0) / 6 < s ∧ 6 * x < 6 * s := by omega
        dsimp only [f, gridColor]
        rw [if_neg hc1, if_pos hc2]
        have hd1 : (6 * x) / 6 = x := by omega
        have hm1 : (6 * x) % 6 = 0 := by omega
        have hd2 : (6 * y + 0) / 6 = y := by omega
        rw [hd1, hm1, hd2, path6_zero]
    · by_cases hr6 : r = 6
      · subst hr6
        rw [hp.2.1]
        by_cases hy1 : y + 1 = s
        · have hYeq : 6 * y + 6 = 6 * s := by omega
          have hc1 : 6 * y + 6 = 0 ∨ 6 * y + 6 = 6 * s ∨ 6 * x = 0 ∨ 6 * x = 6 * s := Or.inr (Or.inl hYeq)
          dsimp only [f, gridColor]
          rw [if_pos hc1, hYeq, ← hJtop x (by omega), hy1]
        · have hc1 : ¬ (6 * y + 6 = 0 ∨ 6 * y + 6 = 6 * s ∨ 6 * x = 0 ∨ 6 * x = 6 * s) := by omega
          have hc2 : (6 * y + 6) % 6 = 0 ∧ (6 * y + 6) / 6 < s ∧ 6 * x < 6 * s := by omega
          dsimp only [f, gridColor]
          rw [if_neg hc1, if_pos hc2]
          have hd1 : (6 * x) / 6 = x := by omega
          have hm1 : (6 * x) % 6 = 0 := by omega
          have hd2 : (6 * y + 6) / 6 = y + 1 := by omega
          rw [hd1, hm1, hd2, path6_zero]
      · have hc1 : ¬ (6 * y + r = 0 ∨ 6 * y + r = 6 * s ∨ 6 * x = 0 ∨ 6 * x = 6 * s) := by omega
        have hc2 : ¬ ((6 * y + r) % 6 = 0 ∧ (6 * y + r) / 6 < s ∧ 6 * x < 6 * s) := by omega
        have hc3 : (6 * x) % 6 = 0 ∧ (6 * x) / 6 < s ∧ 6 * y + r < 6 * s := by omega
        dsimp only [f, gridColor]
        rw [if_neg hc1, if_neg hc2, if_pos hc3]
        have hd1 : (6 * x) / 6 = x := by omega
        have hd2 : (6 * y + r) / 6 = y := by omega
        have hm2 : (6 * y + r) % 6 = r := by omega
        rw [hd1, hd2, hm2]
  refine ⟨?_, hag, ?_, ?_⟩
  · constructor
    · intro X hX y hy
      by_cases hy0 : y = 0
      · subst hy0
        simp only [Nat.mul_zero]
        rw [(hag X (by omega)).1, (hag (X + 1) (by omega)).1]
        exact (hok X hX).1
      · by_cases hys : y = s
        · subst hys
          rw [(hag X (by omega)).2.1, (hag (X + 1) (by omega)).2.1]
          exact (hok X hX).2.1
        · let x := X / 6
          let r := X % 6
          have hxlt : x < s := by omega
          have hrlt : r < 6 := by omega
          have hXeq : X = 6 * x + r := by omega
          have hX1eq : X + 1 = 6 * x + (r + 1) := by omega
          rw [hX1eq, hXeq, hf_horiz x hxlt y (by omega) (by omega) r (by omega),
            hf_horiz x hxlt y (by omega) (by omega) (r + 1) (by omega)]
          have hprops := hHint x hxlt y (by omega) (by omega)
          exact (path6_props (J x y) (J (x + 1) y) (H x y) hprops.1 hprops.2.1 hprops.2.2).2.2.1 r hrlt
    · intro Y hY x hx
      by_cases hx0' : x = 0
      · subst hx0'
        simp only [Nat.mul_zero]
        rw [(hag Y (by omega)).2.2.1, (hag (Y + 1) (by omega)).2.2.1]
        exact (hok Y hY).2.2.1
      · by_cases hxs : x = s
        · subst hxs
          rw [(hag Y (by omega)).2.2.2, (hag (Y + 1) (by omega)).2.2.2]
          exact (hok Y hY).2.2.2
        · let y := Y / 6
          let r := Y % 6
          have hylt : y < s := by omega
          have hrlt : r < 6 := by omega
          have hYeq : Y = 6 * y + r := by omega
          have hY1eq : Y + 1 = 6 * y + (r + 1) := by omega
          rw [hY1eq, hYeq, hf_vert x (by omega) (by omega) y hylt r (by omega),
            hf_vert x (by omega) (by omega) y hylt (r + 1) (by omega)]
          have hprops := hVint x (by omega) (by omega) y hylt
          exact (path6_props (J x y) (J x (y + 1)) (V x y) hprops.1 hprops.2.1 hprops.2.2).2.2.1 r hrlt
  · intro x hx y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [hH0 x hx]
      apply Finset.sum_congr rfl
      intro r hr
      have hrl : r < 6 := Finset.mem_range.mp hr
      simp only [Nat.mul_zero]
      rw [(hag (6 * x + r) (by omega)).1, (hag (6 * x + r + 1) (by omega)).1]
    · by_cases hys : y = s
      · subst hys
        rw [hHs x hx]
        apply Finset.sum_congr rfl
        intro r hr
        have hrl : r < 6 := Finset.mem_range.mp hr
        rw [(hag (6 * x + r) (by omega)).2.1, (hag (6 * x + r + 1) (by omega)).2.1]
      · have hprops := hHint x hx y (by omega) (by omega)
        have hp := path6_props (J x y) (J (x + 1) y) (H x y) hprops.1 hprops.2.1 hprops.2.2
        rw [← hp.2.2.2]
        apply Finset.sum_congr rfl
        intro r hr
        have hrl : r < 6 := Finset.mem_range.mp hr
        rw [hf_horiz x hx y (by omega) (by omega) r (by omega),
          show 6 * x + r + 1 = 6 * x + (r + 1) by omega,
          hf_horiz x hx y (by omega) (by omega) (r + 1) (by omega)]
  · intro x hx y hy
    by_cases hx0' : x = 0
    · subst hx0'
      rw [hV0 y hy]
      apply Finset.sum_congr rfl
      intro r hr
      have hrl : r < 6 := Finset.mem_range.mp hr
      simp only [Nat.mul_zero]
      rw [(hag (6 * y + r) (by omega)).2.2.1, (hag (6 * y + r + 1) (by omega)).2.2.1]
    · by_cases hxs : x = s
      · subst hxs
        rw [hVs y hy]
        apply Finset.sum_congr rfl
        intro r hr
        have hrl : r < 6 := Finset.mem_range.mp hr
        rw [(hag (6 * y + r) (by omega)).2.2.2, (hag (6 * y + r + 1) (by omega)).2.2.2]
      · have hprops := hVint x (by omega) (by omega) y hy
        have hp := path6_props (J x y) (J x (y + 1)) (V x y) hprops.1 hprops.2.1 hprops.2.2
        rw [← hp.2.2.2]
        apply Finset.sum_congr rfl
        intro r hr
        have hrl : r < 6 := Finset.mem_range.mp hr
        rw [hf_vert x (by omega) (by omega) y hy r (by omega),
          show 6 * y + r + 1 = 6 * y + (r + 1) by omega,
          hf_vert x (by omega) (by omega) y hy (r + 1) (by omega)]

private def fval (c : Fin 7) : Int := (c.val : Int) - 3

private def ValidFlow {V : Type*} (adj : V → V → Prop) (h : V → V → Fin 7) : Prop :=
  (∀ u v, fval (h u v) = - fval (h v u)) ∧
  (∀ u v, ¬ adj u v → fval (h u v) = 0)

private lemma augment_flow {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    (hsym : ∀ u v, adj u v → adj v u) :
    ∀ (p : List V) (hp : 2 ≤ p.length) (h : V → V → Fin 7),
      ValidFlow adj h →
      p.Nodup →
      (∀ r, (hr : r + 1 < p.length) → adj p[r] p[r + 1] ∧ fval (h p[r] p[r + 1]) < 3) →
      ∃ h' : V → V → Fin 7,
        ValidFlow adj h' ∧
        (∀ u, (∑ v : V, fval (h' u v)) =
          (∑ v : V, fval (h u v)) +
            (if u = p.head (List.ne_nil_of_length_pos (by omega)) then 1 else 0) -
            (if u = p.getLast (List.ne_nil_of_length_pos (by omega)) then 1 else 0)) ∧
        (∀ x y, (x ∉ p ∨ y ∉ p) → h' x y = h x y)
  | [], hp, _, _, _, _ => by simp at hp
  | [_], hp, _, _, _, _ => by simp at hp
  | [u, v], _, h, hV, hnod, hres => by
    have huv_ne : u ≠ v := by
      have := List.nodup_cons.mp hnod
      simpa using this.1
    have hadj : adj u v := (hres 0 (by simp)).1
    have hlt : fval (h u v) < 3 := (hres 0 (by simp)).2
    have hgt : -3 < fval (h v u) := by have := hV.1 u v; omega
    let inc : Fin 7 := ⟨(h u v).val + 1, by dsimp [fval] at hlt; omega⟩
    let dec : Fin 7 := ⟨(h v u).val - 1, by dsimp [fval] at hgt; omega⟩
    have hinc : fval inc = fval (h u v) + 1 := by dsimp [fval, inc]; omega
    have hdec : fval dec = fval (h v u) - 1 := by dsimp [fval, dec] at hgt ⊢; omega
    let h' : V → V → Fin 7 := fun x y =>
      if x = u ∧ y = v then inc else if x = v ∧ y = u then dec else h x y
    refine ⟨h', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      dsimp only [h']
      by_cases h1 : x = u ∧ y = v
      · rw [h1.1, h1.2]
        simp [huv_ne, huv_ne.symm, hinc, hdec]
        have := hV.1 u v; omega
      · by_cases h2 : x = v ∧ y = u
        · rw [h2.1, h2.2]
          simp [huv_ne, huv_ne.symm, hinc, hdec]
          have := hV.1 u v; omega
        · have h3 : ¬ (y = u ∧ x = v) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
          have h4 : ¬ (y = v ∧ x = u) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          simp only [h1, h2, h3, h4, ↓reduceIte]
          exact hV.1 x y
    · intro x y hna
      dsimp only [h']
      have h1 : ¬ (x = u ∧ y = v) := fun ⟨a, b⟩ => hna (a ▸ b ▸ hadj)
      have h2 : ¬ (x = v ∧ y = u) := fun ⟨a, b⟩ => hna (a ▸ b ▸ hsym u v hadj)
      simp only [h1, h2, ↓reduceIte]
      exact hV.2 x y hna
    · intro x
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil v []), List.getLast_singleton]
      by_cases hxu : x = u
      · subst x
        have hrow : ∀ y : V, fval (h' u y) = fval (h u y) + (if y = v then 1 else 0) := by
          intro y
          by_cases hyv : y = v
          · subst y; simp [h', hinc]
          · simp [h', hyv, huv_ne]
        calc (∑ y : V, fval (h' u y))
            = ∑ y : V, (fval (h u y) + if y = v then 1 else 0) := Finset.sum_congr rfl (fun y _ => hrow y)
          _ = (∑ y : V, fval (h u y)) + ∑ y : V, (if y = v then (1 : Int) else 0) := Finset.sum_add_distrib
          _ = (∑ y : V, fval (h u y)) + 1 := by simp
          _ = (∑ y : V, fval (h u y)) + (if u = u then 1 else 0) - (if u = v then 1 else 0) := by
                simp [huv_ne]
      · by_cases hxv : x = v
        · subst x
          have hrow : ∀ y : V, fval (h' v y) = fval (h v y) - (if y = u then 1 else 0) := by
            intro y
            by_cases hyu : y = u
            · subst y; simp [h', hdec, huv_ne.symm]
            · simp [h', hyu, huv_ne.symm]
          calc (∑ y : V, fval (h' v y))
              = ∑ y : V, (fval (h v y) - if y = u then 1 else 0) := Finset.sum_congr rfl (fun y _ => hrow y)
            _ = (∑ y : V, fval (h v y)) - ∑ y : V, (if y = u then (1 : Int) else 0) := by rw [Finset.sum_sub_distrib]
            _ = (∑ y : V, fval (h v y)) - 1 := by simp
            _ = (∑ y : V, fval (h v y)) + (if v = u then 1 else 0) - (if v = v then 1 else 0) := by
                  simp [huv_ne.symm]
        · have hrow : ∀ y : V, fval (h' x y) = fval (h x y) := by
            intro y; simp [h', hxu, hxv]
          rw [Finset.sum_congr rfl (fun y _ => hrow y)]
          simp [hxu, hxv]
    · intro x y hnot
      dsimp only [h']
      have h1 : ¬ (x = u ∧ y = v) := by
        rintro ⟨hx, hy⟩; rw [hx, hy] at hnot; rcases hnot with hn | hn <;> simp at hn
      have h2 : ¬ (x = v ∧ y = u) := by
        rintro ⟨hx, hy⟩; rw [hx, hy] at hnot; rcases hnot with hn | hn <;> simp at hn
      simp [h1, h2]
  | u :: v :: w :: rest, _, h, hV, hnod, hres => by
    let p' := v :: w :: rest
    have hcons := List.nodup_cons.mp hnod
    have hu_not : u ∉ p' := hcons.1
    have hnod' : p'.Nodup := hcons.2
    have huv_ne : u ≠ v := fun heq => hu_not (by simp [p', heq])
    have hu_ne_last : u ≠ p'.getLast (List.cons_ne_nil _ _) := fun heq =>
      hu_not (heq ▸ List.getLast_mem (List.cons_ne_nil _ _))
    have hres' : ∀ r, (hr : r + 1 < p'.length) → adj p'[r] p'[r + 1] ∧ fval (h p'[r] p'[r + 1]) < 3 := by
      intro r hr
      have := hres (r + 1) (by simp [p'] at hr ⊢; omega)
      simpa [p'] using this
    obtain ⟨h1, h1V, h1sum, h1out⟩ := augment_flow adj hsym p' (by simp [p']) h hV hnod' hres'
    have h1_uv : h1 u v = h u v := h1out u v (Or.inl hu_not)
    have h1_vu : h1 v u = h v u := h1out v u (Or.inr hu_not)
    have hadj0 : adj u v := (hres 0 (by simp)).1
    have hlt0 : fval (h1 u v) < 3 := by rw [h1_uv]; exact (hres 0 (by simp)).2
    have hgt0 : -3 < fval (h1 v u) := by have := h1V.1 u v; omega
    let inc : Fin 7 := ⟨(h1 u v).val + 1, by dsimp [fval] at hlt0; omega⟩
    let dec : Fin 7 := ⟨(h1 v u).val - 1, by dsimp [fval] at hgt0; omega⟩
    have hinc : fval inc = fval (h1 u v) + 1 := by dsimp [fval, inc]; omega
    have hdec : fval dec = fval (h1 v u) - 1 := by dsimp [fval, dec] at hgt0 ⊢; omega
    let h' : V → V → Fin 7 := fun x y =>
      if x = u ∧ y = v then inc else if x = v ∧ y = u then dec else h1 x y
    refine ⟨h', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      dsimp only [h']
      by_cases c1 : x = u ∧ y = v
      · rw [c1.1, c1.2]
        simp [huv_ne, huv_ne.symm, hinc, hdec]
        have := h1V.1 u v; omega
      · by_cases c2 : x = v ∧ y = u
        · rw [c2.1, c2.2]
          simp [huv_ne, huv_ne.symm, hinc, hdec]
          have := h1V.1 u v; omega
        · have c3 : ¬ (y = u ∧ x = v) := fun ⟨a, b⟩ => c2 ⟨b, a⟩
          have c4 : ¬ (y = v ∧ x = u) := fun ⟨a, b⟩ => c1 ⟨b, a⟩
          simp only [c1, c2, c3, c4, ↓reduceIte]
          exact h1V.1 x y
    · intro x y hna
      dsimp only [h']
      have c1 : ¬ (x = u ∧ y = v) := fun ⟨a, b⟩ => hna (a ▸ b ▸ hadj0)
      have c2 : ¬ (x = v ∧ y = u) := fun ⟨a, b⟩ => hna (a ▸ b ▸ hsym u v hadj0)
      simp only [c1, c2, ↓reduceIte]
      exact h1V.2 x y hna
    · intro x
      have hlast_eq : (u :: p').getLast (List.cons_ne_nil _ _) = p'.getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      have hhead_eq : (u :: p').head (List.cons_ne_nil _ _) = u := rfl
      change (∑ y : V, fval (h' x y)) =
        (∑ y : V, fval (h x y)) +
          (if x = (u :: p').head (List.cons_ne_nil _ _) then 1 else 0) -
          (if x = (u :: p').getLast (List.cons_ne_nil _ _) then 1 else 0)
      rw [hlast_eq, hhead_eq]
      have hx1 := h1sum x
      by_cases hxu : x = u
      · subst x
        have hrow : ∀ y : V, fval (h' u y) = fval (h1 u y) + (if y = v then 1 else 0) := by
          intro y
          by_cases hyv : y = v
          · subst y; simp [h', hinc]
          · simp [h', hyv, huv_ne]
        have hs' : (∑ y : V, fval (h' u y)) = (∑ y : V, fval (h1 u y)) + 1 := by
          rw [Finset.sum_congr rfl (fun y _ => hrow y), Finset.sum_add_distrib]; simp
        simp only [p', List.head_cons, huv_ne, hu_ne_last, ↓reduceIte] at hx1 ⊢
        omega
      · by_cases hxv : x = v
        · subst x
          have hrow : ∀ y : V, fval (h' v y) = fval (h1 v y) - (if y = u then 1 else 0) := by
            intro y
            by_cases hyu : y = u
            · subst y; simp [h', hdec, huv_ne.symm]
            · simp [h', hyu, huv_ne.symm]
          have hs' : (∑ y : V, fval (h' v y)) = (∑ y : V, fval (h1 v y)) - 1 := by
            rw [Finset.sum_congr rfl (fun y _ => hrow y), Finset.sum_sub_distrib]; simp
          simp only [p', List.head_cons, hxu, ↓reduceIte] at hx1 ⊢
          omega
        · have hrow : ∀ y : V, fval (h' x y) = fval (h1 x y) := by
            intro y; simp [h', hxu, hxv]
          rw [Finset.sum_congr rfl (fun y _ => hrow y)]
          simp only [p', List.head_cons, hxu, hxv, ↓reduceIte] at hx1 ⊢
          omega
    · intro x y hnot
      have hnot' : x ∉ p' ∨ y ∉ p' := by
        rcases hnot with hx | hy
        · exact Or.inl (fun hm => hx (List.mem_cons_of_mem u hm))
        · exact Or.inr (fun hm => hy (List.mem_cons_of_mem u hm))
      have c1 : ¬ (x = u ∧ y = v) := by
        rintro ⟨hx, hy⟩
        rw [hx, hy] at hnot
        rcases hnot with hn | hn
        · exact hn (List.mem_cons_self ..)
        · exact hn (List.mem_cons_of_mem u (List.mem_cons_self ..))
      have c2 : ¬ (x = v ∧ y = u) := by
        rintro ⟨hx, hy⟩
        rw [hx, hy] at hnot
        rcases hnot with hn | hn
        · exact hn (List.mem_cons_of_mem u (List.mem_cons_self ..))
        · exact hn (List.mem_cons_self ..)
      dsimp only [h']
      simp only [c1, c2, ↓reduceIte]
      exact h1out x y hnot'

private def ResPath {V : Type*} (adj : V → V → Prop) (h : V → V → Fin 7)
    (defi : V → Int) (p : List V) : Prop :=
  ∃ hp : p ≠ [],
    0 < defi (p.head hp) ∧
    ∀ r, (hr : r + 1 < p.length) → adj p[r] p[r + 1] ∧ fval (h p[r] p[r + 1]) < 3

private lemma exists_simple_res_path {V : Type*} (adj : V → V → Prop) (h : V → V → Fin 7)
    (defi : V → Int) (uEnd : V)
    (hex : ∃ p : List V, ∃ hp : p ≠ [], ResPath adj h defi p ∧ p.getLast hp = uEnd) :
    ∃ p : List V, ∃ hp : p ≠ [], ResPath adj h defi p ∧ p.getLast hp = uEnd ∧ p.Nodup := by
  let Pred : Nat → Prop := fun m =>
    ∃ p : List V, p.length = m ∧ ∃ hp : p ≠ [], ResPath adj h defi p ∧ p.getLast hp = uEnd
  have hExM : ∃ m, Pred m := by
    obtain ⟨p, hp, hR, hE⟩ := hex
    exact ⟨p.length, p, rfl, hp, hR, hE⟩
  obtain ⟨p, hlen, hp, ⟨_, hhead, hstep⟩, hlast⟩ := Nat.find_spec hExM
  have hmin : ∀ p' : List V, ∀ hp' : p' ≠ [],
      ResPath adj h defi p' → p'.getLast hp' = uEnd → p.length ≤ p'.length := by
    intro p' hp' hR' hE'
    rw [hlen]
    exact Nat.find_min' hExM ⟨p', rfl, hp', hR', hE'⟩
  have hnod : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hcontra : ∀ (r s : Nat) (hrp : r < p.length) (hsp : s < p.length),
        r < s → p[r] = p[s] → False := by
      intro r s hrp hsp hlt hpeq
      let p' := p.take r ++ p.drop s
      have hlen_p' : p'.length = r + (p.length - s) := by simp [p', Nat.le_of_lt hrp]
      have hdrop_ne : p.drop s ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      have hp' : p' ≠ [] := by simp [p', hdrop_ne]
      have hget_lt : ∀ t, (ht : t < r) → p'[t]'(by omega) = p[t]'(by omega) := by
        intro t ht
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hget_ge : ∀ t, (ht1 : r ≤ t) → (ht2 : t < p'.length) →
          p'[t]'ht2 = p[s + (t - r)]'(by omega) := by
        intro t ht1 ht2
        rw [List.getElem_append_right (by simp; omega)]
        have htr : (p.take r).length = r := by simp [Nat.le_of_lt hrp]
        simp [htr]
      have hhead' : p'.head hp' = p.head hp := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        by_cases hr0 : r = 0
        · subst hr0
          have := hget_ge 0 (Nat.le_refl 0) (by omega)
          simpa [hpeq] using this
        · exact hget_lt 0 (by omega)
      have hlast' : p'.getLast hp' = p.getLast hp := by
        rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
      have hstep' : ∀ t, (ht : t + 1 < p'.length) → adj p'[t] p'[t + 1] ∧ fval (h p'[t] p'[t + 1]) < 3 := by
        intro t ht
        by_cases h1 : t + 1 < r
        · rw [hget_lt t (by omega), hget_lt (t + 1) h1]
          exact hstep t (by omega)
        · by_cases h2 : t + 1 = r
          · rw [hget_lt t (by omega), hget_ge (t + 1) (by omega) ht]
            have hidx : s + (t + 1 - r) = s := by omega
            have hpr : p[t + 1]'(by omega) = p[r]'hrp := by congr 1
            have hs0 := hstep t (by omega)
            simp only [hidx, ← hpeq]
            simpa [hpr] using hs0
          · rw [hget_ge t (by omega) (by omega), hget_ge (t + 1) (by omega) ht]
            have hidx : s + (t + 1 - r) = (s + (t - r)) + 1 := by omega
            have hp2 : p[s + (t + 1 - r)]'(by omega) = p[(s + (t - r)) + 1]'(by omega) := by congr 1
            rw [hp2]
            exact hstep (s + (t - r)) (by omega)
      have hle := hmin p' hp' ⟨hp', hhead' ▸ hhead, hstep'⟩ (hlast'.trans hlast)
      omega
    intro ⟨r, hr⟩ ⟨s, hs⟩ heq
    by_contra hne
    have hne' : r ≠ s := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hcontra r s hr hs hlt heq
    · exact hcontra s r hs hr hgt heq.symm
  exact ⟨p, hp, ⟨hp, hhead, hstep⟩, hlast, hnod⟩

private lemma antisym_sum_zero {V : Type*} [DecidableEq V] (U : Finset V) (g : V → V → Int)
    (hanti : ∀ u v, g u v = - g v u) :
    (∑ u ∈ U, ∑ v ∈ U, g u v) = 0 := by
  have h1 : (∑ u ∈ U, ∑ v ∈ U, g u v) = ∑ u ∈ U, ∑ v ∈ U, - g v u :=
    Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hanti u v))
  have h2 : (∑ u ∈ U, ∑ v ∈ U, - g v u) = - ∑ u ∈ U, ∑ v ∈ U, g u v := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  omega

private lemma exists_integral_flow {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsym : ∀ u v, adj u v → adj v u)
    (dem : V → Int) (hbal : (∑ u : V, dem u) = 0)
    (hcut : ∀ U : Finset V, (∑ u ∈ U, dem u) ≤
      3 * ∑ u ∈ U, (((Finset.univ.filter (fun b : V => b ∉ U ∧ adj u b)).card : Nat) : Int)) :
    ∃ h : V → V → Int,
      (∀ u v, h u v = - h v u) ∧
      (∀ u v, ¬ adj u v → h u v = 0) ∧
      (∀ u v, |h u v| ≤ 3) ∧
      (∀ u, (∑ v : V, h u v) = dem u) := by
  let Svalid : Finset (V → V → Fin 7) := Finset.univ.filter (ValidFlow adj)
  have hzero : (fun _ _ : V => (⟨3, by decide⟩ : Fin 7)) ∈ Svalid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro _ _; simp [fval]
    · intro _ _ _; simp [fval]
  let obj : (V → V → Fin 7) → Nat := fun h => ∑ u : V, (dem u - ∑ v : V, fval (h u v)).natAbs
  obtain ⟨h, hmem, hmin⟩ := Finset.exists_min_image Svalid obj ⟨_, hzero⟩
  have hV : ValidFlow adj h := (Finset.mem_filter.mp hmem).2
  let defi : V → Int := fun u => dem u - ∑ v : V, fval (h u v)
  have hdefi_sum : (∑ u : V, defi u) = 0 := by
    dsimp only [defi]
    rw [Finset.sum_sub_distrib, hbal, antisym_sum_zero Finset.univ (fun u v => fval (h u v)) hV.1]
    rfl
  have hall0 : ∀ u : V, defi u = 0 := by
    by_contra hnot
    push Not at hnot
    have hex_pos : ∃ u0 : V, 0 < defi u0 := by
      by_contra hnpos
      push Not at hnpos
      obtain ⟨u1, hu1⟩ := hnot
      have hneg1 : defi u1 < 0 := lt_of_le_of_ne (hnpos u1) hu1
      have hsum_neg : (∑ u : V, defi u) < 0 := by
        have hsum_le : (∑ u ∈ Finset.univ.erase u1, defi u) ≤ 0 :=
          Finset.sum_nonpos (fun u _ => hnpos u)
        have hsplit := Finset.add_sum_erase Finset.univ defi (Finset.mem_univ u1)
        omega
      omega
    obtain ⟨u0, hu0⟩ := hex_pos
    let Reach : V → Prop := fun v =>
      ∃ p : List V, ∃ hp : p ≠ [], ResPath adj h defi p ∧ p.getLast hp = v
    let U : Finset V := Finset.univ.filter Reach
    have hu0U : u0 ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [u0], List.cons_ne_nil _ _, ?_, rfl⟩
      exact ⟨List.cons_ne_nil _ _, hu0, fun r hr => by simp at hr⟩
    have hU_nonneg : ∀ u ∈ U, 0 ≤ defi u := by
      intro u hu
      by_contra hlt
      have hu_neg : defi u < 0 := by omega
      obtain ⟨p, hp, ⟨_, hhead, hstep⟩, hlast, hnod⟩ :=
        exists_simple_res_path adj h defi u (Finset.mem_filter.mp hu).2
      have hhead_ne_last : p.head hp ≠ p.getLast hp := by
        intro heq
        rw [hlast] at heq
        rw [heq] at hhead
        omega
      have hlen2 : 2 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl hp
        | cons a l =>
          cases l with
          | nil => exact absurd rfl hhead_ne_last
          | cons b bs => simp
      obtain ⟨h', h'V, h'sum, _⟩ := augment_flow adj hsym p hlen2 h hV hnod hstep
      have h'mem : h' ∈ Svalid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'V⟩
      let a0 := p.head hp
      let b0 := p.getLast hp
      have ha0_ne_b0 : a0 ≠ b0 := hhead_ne_last
      have hpos_a0 : 0 < defi a0 := hhead
      have hneg_b0 : defi b0 < 0 := by change defi (p.getLast hp) < 0; rw [hlast]; exact hu_neg
      have hdefi' : ∀ x : V,
          (dem x - ∑ v : V, fval (h' x v)).natAbs =
            if x = a0 then (defi a0).natAbs - 1
            else if x = b0 then (defi b0).natAbs - 1
            else (defi x).natAbs := by
        intro x
        have hs : (∑ v : V, fval (h' x v)) =
            (∑ v : V, fval (h x v)) + (if x = a0 then 1 else 0) - (if x = b0 then 1 else 0) := h'sum x
        by_cases hxa : x = a0
        · subst x
          have h1 : dem a0 - ∑ v : V, fval (h' a0 v) = defi a0 - 1 := by
            simp only [ha0_ne_b0, ↓reduceIte] at hs
            dsimp only [defi]; omega
          simp only [↓reduceIte, h1]
          omega
        · by_cases hxb : x = b0
          · subst x
            have h1 : dem b0 - ∑ v : V, fval (h' b0 v) = defi b0 + 1 := by
              simp only [ha0_ne_b0.symm, ↓reduceIte] at hs
              dsimp only [defi]; omega
            simp only [hxa, ↓reduceIte, h1]
            omega
          · have h1 : dem x - ∑ v : V, fval (h' x v) = defi x := by
              simp only [hxa, hxb, ↓reduceIte] at hs
              dsimp only [defi]; omega
            simp only [hxa, hxb, ↓reduceIte, h1]
      have hobj_lt : obj h' < obj h := by
        have hpos_a : 1 ≤ (defi a0).natAbs := by omega
        have hpos_b : 1 ≤ (defi b0).natAbs := by omega
        have hle_all : ∀ x : V, (dem x - ∑ v : V, fval (h' x v)).natAbs +
            (if x = a0 then 1 else 0) + (if x = b0 then 1 else 0) = (defi x).natAbs := by
          intro x
          rw [hdefi' x]
          by_cases hxa : x = a0
          · subst x; simp [ha0_ne_b0]; omega
          · by_cases hxb : x = b0
            · subst x; simp [hxa]; omega
            · simp [hxa, hxb]
        have hsum_eq : obj h' + 2 = obj h := by
          have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun x _ => hle_all x)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htot
          change obj h' + 1 + 1 = obj h at htot
          omega
        omega
      have hle := hmin h' h'mem
      omega
    have hsat : ∀ u ∈ U, ∀ v, v ∉ U → adj u v → fval (h u v) = 3 := by
      intro u hu v hv hadj
      have hle3 : fval (h u v) ≤ 3 := by dsimp [fval]; omega
      by_contra hne3
      have hlt3 : fval (h u v) < 3 := by omega
      obtain ⟨p0, hp0, ⟨_, hhead0, hstep0⟩, hlast0⟩ := (Finset.mem_filter.mp hu).2
      let p := p0 ++ [v]
      have hp : p ≠ [] := by simp [p]
      have hvU : v ∈ U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, ⟨hp, ?_, ?_⟩, by simp [p]⟩
        · rw [List.head_append_of_ne_nil hp0]; exact hhead0
        · intro r hr
          have hlenp : p.length = p0.length + 1 := by simp [p]
          by_cases h1 : r + 1 < p0.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hstep0 r h1
          · have hr_eq : r + 1 = p0.length := by omega
            have g1 : p[r]'(by omega) = p0[r]'(by omega) := List.getElem_append_left (by omega)
            have g2 : p[r + 1]'hr = v := by rw [List.getElem_append_right (by omega)]; simp [hr_eq]
            have hlast_idx : p0[r]'(by omega) = p0.getLast hp0 := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [g1, g2, hlast_idx, hlast0]
            exact ⟨hadj, hlt3⟩
      exact hv hvU
    have hdefi_pos : 0 < ∑ u ∈ U, defi u := by
      have hrest : 0 ≤ ∑ u ∈ U.erase u0, defi u :=
        Finset.sum_nonneg (fun u hu => hU_nonneg u (Finset.mem_of_mem_erase hu))
      have hsplit := Finset.add_sum_erase U defi hu0U
      omega
    have hflow_U : (∑ u ∈ U, ∑ v : V, fval (h u v)) =
        3 * ∑ u ∈ U, (((Finset.univ.filter (fun b : V => b ∉ U ∧ adj u b)).card : Nat) : Int) := by
      have hsplit : ∀ u ∈ U, (∑ v : V, fval (h u v)) =
          (∑ v ∈ U, fval (h u v)) +
          ∑ v ∈ Finset.univ.filter (fun b : V => b ∉ U ∧ adj u b), fval (h u v) := by
        intro u _
        have hun : (∑ v : V, fval (h u v)) =
            (∑ v ∈ U, fval (h u v)) + ∑ v ∈ Finset.univ \ U, fval (h u v) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff)]
          congr 1; ext v; by_cases hv : v ∈ U <;> simp [hv]
        rw [hun]
        congr 1
        symm
        apply Finset.sum_subset
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv.1⟩
        · intro v hv hnot
          have hvnotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
          have hna : ¬ adj u v := fun ha => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnotU, ha⟩)
          exact hV.2 u v hna
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        antisym_sum_zero U (fun u v => fval (h u v)) hV.1, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have hcongr : (∑ v ∈ Finset.univ.filter (fun b : V => b ∉ U ∧ adj u b), fval (h u v)) =
          ∑ _v ∈ Finset.univ.filter (fun b : V => b ∉ U ∧ adj u b), (3 : Int) :=
        Finset.sum_congr rfl (fun v hv => by
          have := (Finset.mem_filter.mp hv).2
          exact hsat u hu v this.1 this.2)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hdem_U : (∑ u ∈ U, dem u) = (∑ u ∈ U, defi u) + (∑ u ∈ U, ∑ v : V, fval (h u v)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _; dsimp only [defi]; omega
    have hcutU := hcut U
    rw [hdem_U, hflow_U] at hcutU
    omega
  refine ⟨fun u v => fval (h u v), hV.1, hV.2, ?_, ?_⟩
  · intro u v
    dsimp [fval]
    have := (h u v).isLt
    rw [abs_le]
    omega
  · intro u
    dsimp only
    have := hall0 u
    dsimp only [defi] at this
    omega

private lemma near0_symm {s : Nat} (a b : Fin s × Fin s) (h : near0 a b) : near0 b a := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma grid_flow_sum {s : Nat} (g : (Fin s × Fin s) → (Fin s × Fin s) → Int)
    (hsupp : ∀ a b, ¬ near0 a b → g a b = 0)
    (q : Fin s × Fin s) :
    (∑ b : Fin s × Fin s, g q b) =
      (if h : 0 < q.2.val then g q (q.1, ⟨q.2.val - 1, by omega⟩) else 0) +
      (if h : q.1.val + 1 < s then g q (⟨q.1.val + 1, h⟩, q.2) else 0) +
      (if h : q.2.val + 1 < s then g q (q.1, ⟨q.2.val + 1, h⟩) else 0) +
      (if h : 0 < q.1.val then g q (⟨q.1.val - 1, by omega⟩, q.2) else 0) := by
  let S : Finset (Fin s × Fin s) := Finset.univ.filter (fun b => near0 q b)
  have hsumS : (∑ b : Fin s × Fin s, g q b) = ∑ b ∈ S, g q b := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hnot
    exact hsupp q b (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [hsumS]
  let S1 : Finset (Fin s × Fin s) := Finset.univ.filter (fun b => b.1 = q.1 ∧ b.2.val + 1 = q.2.val)
  let S2 : Finset (Fin s × Fin s) := Finset.univ.filter (fun b => b.2 = q.2 ∧ q.1.val + 1 = b.1.val)
  let S3 : Finset (Fin s × Fin s) := Finset.univ.filter (fun b => b.1 = q.1 ∧ q.2.val + 1 = b.2.val)
  let S4 : Finset (Fin s × Fin s) := Finset.univ.filter (fun b => b.2 = q.2 ∧ b.1.val + 1 = q.1.val)
  have hU : S = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext b
    simp only [S, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [near0]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨h1.symm, h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inr ⟨h1.symm, h2⟩
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := congrArg Fin.val h1.1; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro b h1 h3
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3
    rcases h1 with ha | hb
    · omega
    · have := congrArg Fin.val hb.1; omega
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro b h1 h4
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h4
    rcases h1 with (ha | hb) | hc
    · have := congrArg Fin.val ha.1; omega
    · omega
    · have := congrArg Fin.val hc.1; omega
  rw [hU, Finset.sum_union hd1234, Finset.sum_union hd123, Finset.sum_union hd12]
  have hs1 : (∑ b ∈ S1, g q b) = if h : 0 < q.2.val then g q (q.1, ⟨q.2.val - 1, by omega⟩) else 0 := by
    have hq2 := q.2.isLt
    by_cases h : 0 < q.2.val
    · have hS1 : S1 = {(q.1, ⟨q.2.val - 1, by omega⟩)} := by
        ext b; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext h1 (Fin.ext (by dsimp; omega))
        · rintro rfl; exact ⟨rfl, by dsimp; omega⟩
      rw [hS1, Finset.sum_singleton, dif_pos h]
    · have hS1 : S1 = ∅ := by
        ext b; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩; omega
      rw [hS1, Finset.sum_empty, dif_neg h]
  have hs2 : (∑ b ∈ S2, g q b) = if h : q.1.val + 1 < s then g q (⟨q.1.val + 1, h⟩, q.2) else 0 := by
    by_cases h : q.1.val + 1 < s
    · have hS2 : S2 = {(⟨q.1.val + 1, h⟩, q.2)} := by
        ext b; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (by dsimp; omega)) h1
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [hS2, Finset.sum_singleton, dif_pos h]
    · have hS2 : S2 = ∅ := by
        ext b; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩; have := b.1.isLt; omega
      rw [hS2, Finset.sum_empty, dif_neg h]
  have hs3 : (∑ b ∈ S3, g q b) = if h : q.2.val + 1 < s then g q (q.1, ⟨q.2.val + 1, h⟩) else 0 := by
    by_cases h : q.2.val + 1 < s
    · have hS3 : S3 = {(q.1, ⟨q.2.val + 1, h⟩)} := by
        ext b; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext h1 (Fin.ext (by dsimp; omega))
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [hS3, Finset.sum_singleton, dif_pos h]
    · have hS3 : S3 = ∅ := by
        ext b; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩; have := b.2.isLt; omega
      rw [hS3, Finset.sum_empty, dif_neg h]
  have hs4 : (∑ b ∈ S4, g q b) = if h : 0 < q.1.val then g q (⟨q.1.val - 1, by omega⟩, q.2) else 0 := by
    have hq1 := q.1.isLt
    by_cases h : 0 < q.1.val
    · have hS4 : S4 = {(⟨q.1.val - 1, by omega⟩, q.2)} := by
        ext b; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext (by dsimp; omega)) h1
        · rintro rfl; exact ⟨rfl, by dsimp; omega⟩
      rw [hS4, Finset.sum_singleton, dif_pos h]
    · have hS4 : S4 = ∅ := by
        ext b; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, h2⟩; omega
      rw [hS4, Finset.sum_empty, dif_neg h]
  rw [hs1, hs2, hs3, hs4]

private def defaultStepVal (a b : Fin 3) : Int :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then -2 else 2

private lemma defaultStepVal_props (a b : Fin 3) :
    (2 ∣ defaultStepVal a b) ∧ |defaultStepVal a b| ≤ 6 ∧
    ((a.val : Int) + defaultStepVal a b) % 3 = (b.val : Int) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma main_core (k : Nat) (B : Nat → Nat → Fin 3) :
    let s := 2 * k + 2
    let F := Fin s × Fin s
    let realize := fun (w : F → Int) => ∃ f : Nat → Nat → Fin 3,
      legal0 s f ∧ agrees0 s B f ∧ ∀ q : F, face0 s f q = 6 * w q
    (∀ w : F → Int, realize w ↔ ok0 s B ∧ ∀ U : Finset F,
      |∑ q ∈ U, (6 * w q - rim0 s B q)| ≤ 6 * ∑ q ∈ U,
        (((Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b)).card : Nat) : Int)) ∧
    (ok0 s B ↔ ∃ codes : (Fin k × Fin k → Fin 3) → (F → Int),
      Function.Injective codes ∧ ∀ z, realize (codes z)) := by
  let s := 2 * k + 2
  let D := 6 * s
  let F := Fin s × Fin s
  let realize := fun (w : F → Int) => ∃ f : Nat → Nat → Fin 3,
    legal0 s f ∧ agrees0 s B f ∧ ∀ q : F, face0 s f q = 6 * w q
  have hreal_ok : ∀ w : F → Int, realize w → ok0 s B := by
    rintro w ⟨f, hleg, hag, _⟩ i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← (hag i (by omega)).1, ← (hag (i + 1) (by omega)).1]; exact hleg.1 i hi 0 (Nat.zero_le s)
    · rw [← (hag i (by omega)).2.1, ← (hag (i + 1) (by omega)).2.1]; exact hleg.1 i hi s le_rfl
    · rw [← (hag i (by omega)).2.2.1, ← (hag (i + 1) (by omega)).2.2.1]; exact hleg.2 i hi 0 (Nat.zero_le s)
    · rw [← (hag i (by omega)).2.2.2, ← (hag (i + 1) (by omega)).2.2.2]; exact hleg.2 i hi s le_rfl
  have hpart1 : ∀ w : F → Int, realize w ↔ ok0 s B ∧ ∀ U : Finset F,
      |∑ q ∈ U, (6 * w q - rim0 s B q)| ≤ 6 * ∑ q ∈ U,
        (((Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b)).card : Nat) : Int) := by
    intro w
    constructor
    · intro hreal
      refine ⟨hreal_ok w hreal, ?_⟩
      obtain ⟨f, _, hag, hface⟩ := hreal
      let g : F → F → Int := fun a b =>
        if a.1 = b.1 ∧ b.2.val + 1 = a.2.val then hx0 f a.1.val a.2.val
        else if a.1 = b.1 ∧ a.2.val + 1 = b.2.val then - hx0 f a.1.val (a.2.val + 1)
        else if a.2 = b.2 ∧ a.1.val + 1 = b.1.val then vy0 f (a.1.val + 1) a.2.val
        else if a.2 = b.2 ∧ b.1.val + 1 = a.1.val then - vy0 f a.1.val a.2.val
        else 0
      have hg_anti : ∀ a b : F, g a b = - g b a := by
        intro a b
        dsimp only [g]
        by_cases c1 : a.1 = b.1 ∧ b.2.val + 1 = a.2.val
        · have d1 : ¬ (b.1 = a.1 ∧ a.2.val + 1 = b.2.val) := by omega
          have d2 : b.1 = a.1 ∧ b.2.val + 1 = a.2.val := ⟨c1.1.symm, c1.2⟩
          rw [if_pos c1, if_neg d1, if_pos d2, c1.1, ← c1.2, neg_neg]
        · by_cases c2 : a.1 = b.1 ∧ a.2.val + 1 = b.2.val
          · have d1 : b.1 = a.1 ∧ a.2.val + 1 = b.2.val := ⟨c2.1.symm, c2.2⟩
            rw [if_neg c1, if_pos c2, if_pos d1, c2.1, ← c2.2]
          · by_cases c3 : a.2 = b.2 ∧ a.1.val + 1 = b.1.val
            · have d1 : ¬ (b.1 = a.1 ∧ a.2.val + 1 = b.2.val) := by
                intro h; have := congrArg Fin.val h.1; omega
              have d2 : ¬ (b.1 = a.1 ∧ b.2.val + 1 = a.2.val) := by
                intro h; have := congrArg Fin.val h.1; omega
              have d3 : ¬ (b.2 = a.2 ∧ b.1.val + 1 = a.1.val) := by omega
              have d4 : b.2 = a.2 ∧ a.1.val + 1 = b.1.val := ⟨c3.1.symm, c3.2⟩
              rw [if_neg c1, if_neg c2, if_pos c3, if_neg d1, if_neg d2, if_neg d3, if_pos d4,
                c3.1, ← c3.2, neg_neg]
            · by_cases c4 : a.2 = b.2 ∧ b.1.val + 1 = a.1.val
              · have d1 : ¬ (b.1 = a.1 ∧ a.2.val + 1 = b.2.val) := by
                  intro h; have := congrArg Fin.val h.1; omega
                have d2 : ¬ (b.1 = a.1 ∧ b.2.val + 1 = a.2.val) := by
                  intro h; have := congrArg Fin.val h.1; omega
                have d3 : b.2 = a.2 ∧ b.1.val + 1 = a.1.val := ⟨c4.1.symm, c4.2⟩
                rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4, if_neg d1, if_neg d2, if_pos d3,
                  c4.1, ← c4.2]
              · have d1 : ¬ (b.1 = a.1 ∧ a.2.val + 1 = b.2.val) := fun h => c2 ⟨h.1.symm, h.2⟩
                have d2 : ¬ (b.1 = a.1 ∧ b.2.val + 1 = a.2.val) := fun h => c1 ⟨h.1.symm, h.2⟩
                have d3 : ¬ (b.2 = a.2 ∧ b.1.val + 1 = a.1.val) := fun h => c4 ⟨h.1.symm, h.2⟩
                have d4 : ¬ (b.2 = a.2 ∧ a.1.val + 1 = b.1.val) := fun h => c3 ⟨h.1.symm, h.2⟩
                rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg d1, if_neg d2, if_neg d3, if_neg d4, neg_zero]
      have hg_supp : ∀ a b : F, ¬ near0 a b → g a b = 0 := by
        intro a b hna
        dsimp only [g]
        have c1 : ¬ (a.1 = b.1 ∧ b.2.val + 1 = a.2.val) := fun h => hna (Or.inl ⟨h.1, Or.inr h.2⟩)
        have c2 : ¬ (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) := fun h => hna (Or.inl ⟨h.1, Or.inl h.2⟩)
        have c3 : ¬ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val) := fun h => hna (Or.inr ⟨h.1, Or.inl h.2⟩)
        have c4 : ¬ (a.2 = b.2 ∧ b.1.val + 1 = a.1.val) := fun h => hna (Or.inr ⟨h.1, Or.inr h.2⟩)
        simp [c1, c2, c3, c4]
      have hg_abs : ∀ a b : F, |g a b| ≤ 6 := by
        intro a b
        dsimp only [g]
        split_ifs
        · exact (sum_range6_props (fun i => f (6 * a.1.val + i) (6 * a.2.val))).2.1
        · rw [abs_neg]; exact (sum_range6_props (fun i => f (6 * a.1.val + i) (6 * (a.2.val + 1)))).2.1
        · exact (sum_range6_props (fun i => f (6 * (a.1.val + 1)) (6 * a.2.val + i))).2.1
        · rw [abs_neg]; exact (sum_range6_props (fun i => f (6 * a.1.val) (6 * a.2.val + i))).2.1
        · simp
      have hhx0_eq : ∀ x < s, hx0 f x 0 = hx0 B x 0 := fun x hx =>
        Finset.sum_congr rfl (fun r hr => by
          have hrl := Finset.mem_range.mp hr
          rw [(hag (6 * x + r) (by omega)).1, (hag (6 * x + r + 1) (by omega)).1])
      have hhxs_eq : ∀ x < s, hx0 f x s = hx0 B x s := fun x hx =>
        Finset.sum_congr rfl (fun r hr => by
          have hrl := Finset.mem_range.mp hr
          rw [(hag (6 * x + r) (by omega)).2.1, (hag (6 * x + r + 1) (by omega)).2.1])
      have hvy0_eq : ∀ y < s, vy0 f 0 y = vy0 B 0 y := fun y hy =>
        Finset.sum_congr rfl (fun r hr => by
          have hrl := Finset.mem_range.mp hr
          rw [(hag (6 * y + r) (by omega)).2.2.1, (hag (6 * y + r + 1) (by omega)).2.2.1])
      have hvys_eq : ∀ y < s, vy0 f s y = vy0 B s y := fun y hy =>
        Finset.sum_congr rfl (fun r hr => by
          have hrl := Finset.mem_range.mp hr
          rw [(hag (6 * y + r) (by omega)).2.2.2, (hag (6 * y + r + 1) (by omega)).2.2.2])
      have hcell : ∀ q : F, 6 * w q - rim0 s B q = ∑ b : F, g q b := by
        intro q
        rw [← hface q, grid_flow_sum g hg_supp q]
        dsimp only [face0, rim0]
        have h1 : (if q.2.val = 0 then hx0 B q.1.val 0 else 0) +
            (if h : 0 < q.2.val then g q (q.1, ⟨q.2.val - 1, by omega⟩) else 0) =
            hx0 f q.1.val q.2.val := by
          by_cases h0 : q.2.val = 0
          · simp [h0, hhx0_eq q.1.val q.1.isLt]
          · have hp : 0 < q.2.val := by omega
            simp only [h0, ↓reduceIte, zero_add, dif_pos hp, g]
            have hcond : q.1 = q.1 ∧ q.2.val - 1 + 1 = q.2.val := ⟨rfl, by omega⟩
            simp [hcond]
        have h2 : (if q.1.val + 1 = s then vy0 B s q.2.val else 0) +
            (if h : q.1.val + 1 < s then g q (⟨q.1.val + 1, h⟩, q.2) else 0) =
            vy0 f (q.1.val + 1) q.2.val := by
          by_cases h1s : q.1.val + 1 = s
          · have hnot : ¬ (q.1.val + 1 < s) := by omega
            simp [h1s, hnot, hvys_eq q.2.val q.2.isLt]
          · have hlt : q.1.val + 1 < s := by have := q.1.isLt; omega
            simp only [h1s, ↓reduceIte, zero_add, dif_pos hlt, g]
            have hne1 : q.1 ≠ ⟨q.1.val + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [hne1]
        have h3 : -(if q.2.val + 1 = s then hx0 B q.1.val s else 0) +
            (if h : q.2.val + 1 < s then g q (q.1, ⟨q.2.val + 1, h⟩) else 0) =
            -hx0 f q.1.val (q.2.val + 1) := by
          by_cases h2s : q.2.val + 1 = s
          · have hnot : ¬ (q.2.val + 1 < s) := by omega
            simp [h2s, hnot, hhxs_eq q.1.val q.1.isLt]
          · have hlt : q.2.val + 1 < s := by have := q.2.isLt; omega
            simp only [h2s, ↓reduceIte, neg_zero, zero_add, dif_pos hlt, g]
            have hne : ¬ (q.2.val + 1 + 1 = q.2.val) := by omega
            simp [hne]
        have h4 : -(if q.1.val = 0 then vy0 B 0 q.2.val else 0) +
            (if h : 0 < q.1.val then g q (⟨q.1.val - 1, by omega⟩, q.2) else 0) =
            -vy0 f q.1.val q.2.val := by
          by_cases h0 : q.1.val = 0
          · simp [h0, hvy0_eq q.2.val q.2.isLt]
          · have hp : 0 < q.1.val := by omega
            simp only [h0, ↓reduceIte, neg_zero, zero_add, dif_pos hp, g]
            have hne1 : q.1 ≠ ⟨q.1.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : ¬ (q.1.val + 1 = q.1.val - 1) := by omega
            have heq3 : q.1.val - 1 + 1 = q.1.val := by omega
            simp [hne1, hne2, heq3]
        linarith
      intro U
      rw [Finset.sum_congr rfl (fun q _ => hcell q)]
      have hsplit : (∑ q ∈ U, ∑ b : F, g q b) =
          ∑ q ∈ U, ∑ b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), g q b := by
        have hstep : ∀ q ∈ U, (∑ b : F, g q b) =
            (∑ b ∈ U, g q b) + ∑ b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), g q b := by
          intro q _
          have hun : (∑ b : F, g q b) = (∑ b ∈ U, g q b) + ∑ b ∈ Finset.univ \ U, g q b := by
            rw [← Finset.sum_union Finset.disjoint_sdiff]
            congr 1; ext b; by_cases hb : b ∈ U <;> simp [hb]
          rw [hun]; congr 1; symm
          apply Finset.sum_subset
          · intro b hb; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
          · intro b hb hnot
            exact hg_supp q b (fun hn => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb).2, hn⟩))
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, antisym_sum_zero U g hg_anti, zero_add]
      rw [hsplit, Finset.mul_sum]
      calc |∑ q ∈ U, ∑ b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), g q b|
          ≤ ∑ q ∈ U, |∑ b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), g q b| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ U, ∑ b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), |g q b| :=
              Finset.sum_le_sum (fun q _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ q ∈ U, ∑ _b ∈ Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b), (6 : Int) :=
              Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun b _ => hg_abs q b))
        _ = ∑ q ∈ U, 6 * (((Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b)).card : Nat) : Int) :=
              Finset.sum_congr rfl (fun q _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    · rintro ⟨hok, hcut⟩
      have heven_rim : ∀ q : F, 2 ∣ rim0 s B q := by
        intro q
        dsimp only [rim0]
        have e1 : 2 ∣ (if q.2.val = 0 then hx0 B q.1.val 0 else 0) := by
          split_ifs
          · exact (sum_range6_props (fun i => B (6 * q.1.val + i) 0)).1
          · exact dvd_zero 2
        have e2 : 2 ∣ (if q.1.val + 1 = s then vy0 B s q.2.val else 0) := by
          split_ifs
          · exact (sum_range6_props (fun i => B (6 * s) (6 * q.2.val + i))).1
          · exact dvd_zero 2
        have e3 : 2 ∣ (if q.2.val + 1 = s then hx0 B q.1.val s else 0) := by
          split_ifs
          · exact (sum_range6_props (fun i => B (6 * q.1.val + i) (6 * s))).1
          · exact dvd_zero 2
        have e4 : 2 ∣ (if q.1.val = 0 then vy0 B 0 q.2.val else 0) := by
          split_ifs
          · exact (sum_range6_props (fun i => B 0 (6 * q.2.val + i))).1
          · exact dvd_zero 2
        exact dvd_sub (dvd_sub (dvd_add e1 e2) e3) e4
      let dem : F → Int := fun q => (6 * w q - rim0 s B q) / 2
      have hdem_two : ∀ q : F, 2 * dem q = 6 * w q - rim0 s B q := by
        intro q
        have h2 : 2 ∣ (6 * w q - rim0 s B q) := dvd_sub ⟨3 * w q, by ring⟩ (heven_rim q)
        exact Int.mul_ediv_cancel' h2
      have hbal : (∑ q : F, dem q) = 0 := by
        have hU := hcut Finset.univ
        have hfilt_empty : ∀ q : F, Finset.univ.filter (fun b : F => b ∉ (Finset.univ : Finset F) ∧ near0 q b) = ∅ := by
          intro q; ext b; simp
        simp only [hfilt_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero, mul_zero] at hU
        have hsum0 : (∑ q : F, (6 * w q - rim0 s B q)) = 0 := by
          have := abs_le.mp hU; omega
        have hsum2 : 2 * (∑ q : F, dem q) = 0 := by
          rw [Finset.mul_sum]
          exact (Finset.sum_congr rfl (fun q _ => hdem_two q)).trans hsum0
        omega
      have hcut3 : ∀ U : Finset F, (∑ q ∈ U, dem q) ≤
          3 * ∑ q ∈ U, (((Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b)).card : Nat) : Int) := by
        intro U
        have hU := hcut U
        have hle := (abs_le.mp hU).2
        have h2 : 2 * (∑ q ∈ U, dem q) = ∑ q ∈ U, (6 * w q - rim0 s B q) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ => hdem_two q)
        omega
      obtain ⟨h, hanti, hsupp, habs, hrow⟩ := exists_integral_flow near0 near0_symm dem hbal hcut3
      let g : F → F → Int := fun a b => 2 * h a b
      have hg_anti : ∀ a b : F, g a b = - g b a := fun a b => by dsimp [g]; rw [hanti a b]; ring
      have hg_supp : ∀ a b : F, ¬ near0 a b → g a b = 0 := fun a b hn => by dsimp [g]; rw [hsupp a b hn]; ring
      have hg_row : ∀ q : F, (∑ b : F, g q b) = 6 * w q - rim0 s B q := fun q => by
        dsimp only [g]
        rw [← Finset.mul_sum, hrow q, hdem_two q]
      let H : Nat → Nat → Int := fun x y =>
        if y = 0 then hx0 B x 0
        else if y = s then hx0 B x s
        else if h1 : x < s ∧ 0 < y ∧ y < s then
          g (⟨x, h1.1⟩, ⟨y, h1.2.2⟩) (⟨x, h1.1⟩, ⟨y - 1, by omega⟩)
        else 0
      let V : Nat → Nat → Int := fun x y =>
        if x = 0 then vy0 B 0 y
        else if x = s then vy0 B s y
        else if h1 : 0 < x ∧ x < s ∧ y < s then
          g (⟨x - 1, by omega⟩, ⟨y, h1.2.2⟩) (⟨x, h1.2.1⟩, ⟨y, h1.2.2⟩)
        else 0
      have hcurl : ∀ q : F, H q.1.val q.2.val + V (q.1.val + 1) q.2.val -
          H q.1.val (q.2.val + 1) - V q.1.val q.2.val = 6 * w q := by
        intro q
        have hq1 := q.1.isLt
        have hq2 := q.2.isLt
        have hgs := grid_flow_sum g hg_supp q
        rw [hg_row q] at hgs
        have hbot : H q.1.val q.2.val = (if q.2.val = 0 then hx0 B q.1.val 0 else 0) +
            (if h : 0 < q.2.val then g q (q.1, ⟨q.2.val - 1, by omega⟩) else 0) := by
          by_cases h0 : q.2.val = 0
          · simp [H, h0]
          · have hp : 0 < q.2.val := by omega
            have hns : q.2.val ≠ s := by omega
            have hcond : q.1.val < s ∧ 0 < q.2.val ∧ q.2.val < s := ⟨hq1, hp, hq2⟩
            simp [H, h0, hns, hcond, hp]
        have hright : V (q.1.val + 1) q.2.val = (if q.1.val + 1 = s then vy0 B s q.2.val else 0) +
            (if h : q.1.val + 1 < s then g q (⟨q.1.val + 1, h⟩, q.2) else 0) := by
          by_cases h1s : q.1.val + 1 = s
          · have hnot : ¬ (q.1.val + 1 < s) := by omega
            have hne0 : q.1.val + 1 ≠ 0 := by omega
            simp [V, h1s, hnot, hne0]
          · have hlt : q.1.val + 1 < s := by omega
            have hne0 : q.1.val + 1 ≠ 0 := by omega
            have hcond : 0 < q.1.val + 1 ∧ q.1.val + 1 < s ∧ q.2.val < s := ⟨by omega, hlt, hq2⟩
            simp [V, h1s, hlt, hne0, hcond]
        have htop : - H q.1.val (q.2.val + 1) = -(if q.2.val + 1 = s then hx0 B q.1.val s else 0) +
            (if h : q.2.val + 1 < s then g q (q.1, ⟨q.2.val + 1, h⟩) else 0) := by
          by_cases h2s : q.2.val + 1 = s
          · have hnot : ¬ (q.2.val + 1 < s) := by omega
            have hne0 : q.2.val + 1 ≠ 0 := by omega
            simp [H, h2s, hnot, hne0]
          · have hlt : q.2.val + 1 < s := by omega
            have hne0 : q.2.val + 1 ≠ 0 := by omega
            have hcond : q.1.val < s ∧ 0 < q.2.val + 1 ∧ q.2.val + 1 < s := ⟨hq1, by omega, hlt⟩
            dsimp only [H]
            rw [if_neg hne0, if_neg h2s, dif_pos hcond, if_neg h2s, dif_pos hlt]
            simp only [neg_zero, zero_add]
            have hqeq : ((⟨q.1.val, hq1⟩, ⟨q.2.val + 1 - 1, by omega⟩) : F) = q := by
              ext <;> simp
            have hq2eq : ((⟨q.1.val, hq1⟩, ⟨q.2.val + 1, hlt⟩) : F) = (q.1, ⟨q.2.val + 1, hlt⟩) := by
              ext <;> simp
            rw [hqeq, hq2eq, hg_anti]
            ring
        have hleft : - V q.1.val q.2.val = -(if q.1.val = 0 then vy0 B 0 q.2.val else 0) +
            (if h : 0 < q.1.val then g q (⟨q.1.val - 1, by omega⟩, q.2) else 0) := by
          by_cases h0 : q.1.val = 0
          · simp [V, h0]
          · have hp : 0 < q.1.val := by omega
            have hns : q.1.val ≠ s := by omega
            have hcond : 0 < q.1.val ∧ q.1.val < s ∧ q.2.val < s := ⟨hp, hq1, hq2⟩
            dsimp only [V]
            rw [if_neg h0, if_neg hns, dif_pos hcond, if_neg h0, dif_pos hp]
            simp only [neg_zero, zero_add]
            have hqeq : ((⟨q.1.val, hq1⟩, ⟨q.2.val, hq2⟩) : F) = q := by ext <;> simp
            have hq1eq : ((⟨q.1.val - 1, by omega⟩, ⟨q.2.val, hq2⟩) : F) = (⟨q.1.val - 1, by omega⟩, q.2) := by
              ext <;> simp
            rw [hqeq, hq1eq, hg_anti]
            ring
        dsimp only [rim0] at hgs
        linarith
      let Jint : Nat → Nat → Int := fun x y =>
        ((B 0 0).val : Int) + (∑ i ∈ Finset.range x, H i 0) + (∑ j ∈ Finset.range y, V x j)
      let J : Nat → Nat → Fin 3 := fun x y =>
        ⟨(Jint x y % 3).toNat, by
          have h1 : 0 ≤ Jint x y % 3 := Int.emod_nonneg _ (by decide)
          have h2 : Jint x y % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
          omega⟩
      have hJ_val : ∀ x y, ((J x y).val : Int) = Jint x y % 3 := by
        intro x y
        have h1 : 0 ≤ Jint x y % 3 := Int.emod_nonneg _ (by decide)
        dsimp [J]; omega
      have hJ_vert : ∀ x ≤ s, ∀ y < s, ((J x y).val + V x y) % 3 = ((J x (y + 1)).val : Int) := by
        intro x _ y _
        rw [hJ_val, hJ_val]
        have hstep : Jint x (y + 1) = Jint x y + V x y := by
          simp [Jint, Finset.sum_range_succ, add_assoc]
        rw [hstep]
        omega
      have hJ_horiz : ∀ x < s, ∀ y ≤ s, ((J x y).val + H x y) % 3 = ((J (x + 1) y).val : Int) := by
        intro x hx y
        induction y with
        | zero =>
          intro _
          rw [hJ_val, hJ_val]
          have hstep : Jint (x + 1) 0 = Jint x 0 + H x 0 := by
            simp [Jint, Finset.sum_range_succ, add_assoc]
          rw [hstep]
          omega
        | succ y ih =>
          intro hys
          have hprev := ih (by omega)
          have hv1 := hJ_vert x (by omega) y (by omega)
          have hv2 := hJ_vert (x + 1) (by omega) y (by omega)
          have hc := hcurl (⟨x, hx⟩, ⟨y, by omega⟩)
          dsimp only at hc
          have hj1 := (J x y).isLt; have hj2 := (J (x + 1) y).isLt
          have hj3 := (J x (y + 1)).isLt; have hj4 := (J (x + 1) (y + 1)).isLt
          omega
      have hB_bot : ∀ x ≤ s, J x 0 = B (6 * x) 0 := by
        intro x
        induction x with
        | zero =>
          intro _; apply Fin.ext
          have := (B 0 0).isLt
          have hv := hJ_val 0 0
          dsimp [Jint] at hv
          simp only [Nat.mul_zero]
          omega
        | succ x ih =>
          intro hxs
          have hprev := ih (by omega)
          have hH := hJ_horiz x (by omega) 0 (Nat.zero_le s)
          have hstepB := (sum_range6_props (fun r => B (6 * x + r) 0)).2.2
            (fun r hr => (hok (6 * x + r) (by omega)).1)
          simp only [Nat.add_zero, ← add_assoc] at hstepB
          have hH0 : H x 0 = hx0 B x 0 := by simp [H]
          rw [hprev, hH0] at hH
          apply Fin.ext
          change (J (x + 1) 0).val = (B (6 * (x + 1)) 0).val
          have h6 : 6 * x + 6 = 6 * (x + 1) := by omega
          rw [← h6]
          have : ((J (x + 1) 0).val : Int) = ((B (6 * x + 6) 0).val : Int) := by
            dsimp only [hx0] at hH; simp only [Nat.mul_zero] at hH; omega
          omega
      have hB_left : ∀ y ≤ s, J 0 y = B 0 (6 * y) := by
        intro y
        induction y with
        | zero =>
          intro _; exact hB_bot 0 (Nat.zero_le s)
        | succ y ih =>
          intro hys
          have hprev := ih (by omega)
          have hV := hJ_vert 0 (Nat.zero_le s) y (by omega)
          have hstepB := (sum_range6_props (fun r => B 0 (6 * y + r))).2.2
            (fun r hr => (hok (6 * y + r) (by omega)).2.2.1)
          simp only [Nat.add_zero, ← add_assoc] at hstepB
          have hV0 : V 0 y = vy0 B 0 y := by simp [V]
          rw [hprev, hV0] at hV
          apply Fin.ext
          have h6 : 6 * y + 6 = 6 * (y + 1) := by omega
          rw [← h6]
          have : ((J 0 (y + 1)).val : Int) = ((B 0 (6 * y + 6)).val : Int) := by
            dsimp only [vy0] at hV; simp only [Nat.mul_zero] at hV; omega
          omega
      have hB_right : ∀ y ≤ s, J s y = B (6 * s) (6 * y) := by
        intro y
        induction y with
        | zero =>
          intro _; exact hB_bot s le_rfl
        | succ y ih =>
          intro hys
          have hprev := ih (by omega)
          have hV := hJ_vert s le_rfl y (by omega)
          have hstepB := (sum_range6_props (fun r => B (6 * s) (6 * y + r))).2.2
            (fun r hr => (hok (6 * y + r) (by omega)).2.2.2)
          simp only [Nat.add_zero, ← add_assoc] at hstepB
          have hsne : s ≠ 0 := by dsimp [s]; omega
          have hVs : V s y = vy0 B s y := by dsimp only [V]; rw [if_neg hsne, if_pos rfl]
          rw [hprev, hVs] at hV
          apply Fin.ext
          have h6 : 6 * y + 6 = 6 * (y + 1) := by omega
          rw [← h6]
          have : ((J s (y + 1)).val : Int) = ((B (6 * s) (6 * y + 6)).val : Int) := by
            dsimp only [vy0] at hV; omega
          omega
      have hB_top : ∀ x ≤ s, J x s = B (6 * x) (6 * s) := by
        intro x
        induction x with
        | zero =>
          intro _; exact hB_left s le_rfl
        | succ x ih =>
          intro hxs
          have hprev := ih (by omega)
          have hH := hJ_horiz x (by omega) s le_rfl
          have hstepB := (sum_range6_props (fun r => B (6 * x + r) (6 * s))).2.2
            (fun r hr => (hok (6 * x + r) (by omega)).2.1)
          simp only [Nat.add_zero, ← add_assoc] at hstepB
          have hsne : s ≠ 0 := by dsimp [s]; omega
          have hHs : H x s = hx0 B x s := by dsimp only [H]; rw [if_neg hsne, if_pos rfl]
          rw [hprev, hHs] at hH
          apply Fin.ext
          have h6 : 6 * x + 6 = 6 * (x + 1) := by omega
          rw [← h6]
          have : ((J (x + 1) s).val : Int) = ((B (6 * x + 6) (6 * s)).val : Int) := by
            dsimp only [hx0] at hH; omega
          omega
      have hsne : s ≠ 0 := by dsimp [s]; omega
      have hbuild := build_grid_coloring s B hok H V J
        (fun x _ => by simp [H])
        (fun x _ => by dsimp only [H]; rw [if_neg hsne, if_pos rfl])
        (fun y _ => by simp [V])
        (fun y _ => by dsimp only [V]; rw [if_neg hsne, if_pos rfl])
        hB_bot hB_top hB_left hB_right
        (fun x hx y hy0 hys => by
          have hne0 : y ≠ 0 := by omega
          have hnes : y ≠ s := by omega
          have hcond : x < s ∧ 0 < y ∧ y < s := ⟨hx, hy0, hys⟩
          have hHeq : H x y = 2 * h (⟨x, hx⟩, ⟨y, hys⟩) (⟨x, hx⟩, ⟨y - 1, by omega⟩) := by
            simp [H, hne0, hnes, hcond, g]
          refine ⟨⟨_, hHeq⟩, ?_, hJ_horiz x hx y (by omega)⟩
          rw [hHeq, abs_mul]
          have := habs (⟨x, hx⟩, ⟨y, hys⟩) (⟨x, hx⟩, ⟨y - 1, by omega⟩)
          have h2abs : |(2 : Int)| = 2 := by decide
          rw [h2abs]; omega)
        (fun x hx0' hxs y hy => by
          have hne0 : x ≠ 0 := by omega
          have hnes : x ≠ s := by omega
          have hcond : 0 < x ∧ x < s ∧ y < s := ⟨hx0', hxs, hy⟩
          have hVeq : V x y = 2 * h (⟨x - 1, by omega⟩, ⟨y, hy⟩) (⟨x, hxs⟩, ⟨y, hy⟩) := by
            simp [V, hne0, hnes, hcond, g]
          refine ⟨⟨_, hVeq⟩, ?_, hJ_vert x (by omega) y hy⟩
          rw [hVeq, abs_mul]
          have := habs (⟨x - 1, by omega⟩, ⟨y, hy⟩) (⟨x, hxs⟩, ⟨y, hy⟩)
          have h2abs : |(2 : Int)| = 2 := by decide
          rw [h2abs]; omega)
      obtain ⟨hleg, hag, hH_eq, hV_eq⟩ := hbuild
      refine ⟨gridColor s B H V J, hleg, hag, ?_⟩
      intro q
      dsimp only [face0]
      rw [hH_eq q.1.val q.1.isLt q.2.val (by omega),
        hV_eq (q.1.val + 1) (by omega) q.2.val q.2.isLt,
        hH_eq q.1.val q.1.isLt (q.2.val + 1) (by omega),
        hV_eq q.1.val (by omega) q.2.val q.2.isLt]
      exact hcurl q
  refine ⟨hpart1, ?_⟩
  constructor
  · intro hok
    let J : Nat → Nat → Fin 3 := fun x y =>
      if y = 0 then B (6 * x) 0
      else if y = s then B (6 * x) (6 * s)
      else if x = 0 then B 0 (6 * y)
      else if x = s then B (6 * s) (6 * y)
      else 0
    let Hz : (Fin k × Fin k → Fin 3) → Nat → Nat → Int := fun z x y =>
      if y = 0 then hx0 B x 0
      else if y = s then hx0 B x s
      else if h : x % 2 = 1 ∧ y % 2 = 1 ∧ x / 2 < k ∧ y / 2 < k then
        6 * (((z (⟨x / 2, h.2.2.1⟩, ⟨y / 2, h.2.2.2⟩)).val : Int) - 1)
      else defaultStepVal (J x y) (J (x + 1) y)
    let Vz : Nat → Nat → Int := fun x y =>
      if x = 0 then vy0 B 0 y
      else if x = s then vy0 B s y
      else defaultStepVal (J x y) (J x (y + 1))
    let fz : (Fin k × Fin k → Fin 3) → Nat → Nat → Fin 3 := fun z =>
      gridColor s B (Hz z) Vz J
    let codes : (Fin k × Fin k → Fin 3) → (F → Int) := fun z q => face0 s (fz z) q / 6
    have hbuild_z : ∀ z, legal0 s (fz z) ∧ agrees0 s B (fz z) ∧
        (∀ x < s, ∀ y ≤ s, hx0 (fz z) x y = Hz z x y) ∧
        (∀ x ≤ s, ∀ y < s, vy0 (fz z) x y = Vz x y) := by
      intro z
      have hsne : s ≠ 0 := by dsimp [s]; omega
      apply build_grid_coloring s B hok (Hz z) Vz J
      · intro x _; simp [Hz]
      · intro x _; dsimp only [Hz]; rw [if_neg hsne, if_pos rfl]
      · intro y _; simp [Vz]
      · intro y _; dsimp only [Vz]; rw [if_neg hsne, if_pos rfl]
      · intro x _; simp [J]
      · intro x _; dsimp only [J]; rw [if_neg hsne, if_pos rfl]
      · intro y hy
        by_cases hy0 : y = 0
        · subst hy0; simp [J]
        · by_cases hys : y = s
          · subst hys; simp [J, hy0]
          · simp [J, hy0, hys]
      · intro y hy
        by_cases hy0 : y = 0
        · subst hy0; simp [J]
        · by_cases hys : y = s
          · subst hys; simp [J, hy0]
          · dsimp only [J]; rw [if_neg hy0, if_neg hys, if_neg hsne, if_pos rfl]
      · intro x hx y hy0 hys
        have hne0 : y ≠ 0 := by omega
        have hnes : y ≠ s := by omega
        dsimp only [Hz]
        simp only [hne0, hnes, ↓reduceIte]
        split
        · rename_i hc
          have hx0' : x ≠ 0 := by omega
          have hxs : x ≠ s := by omega
          have hx10 : x + 1 ≠ 0 := by omega
          have hx1s : x + 1 ≠ s := by omega
          have hJ1 : J x y = 0 := by simp [J, hne0, hnes, hx0', hxs]
          have hJ2 : J (x + 1) y = 0 := by simp [J, hne0, hnes, hx10, hx1s]
          have hzv := (z (⟨x / 2, hc.2.2.1⟩, ⟨y / 2, hc.2.2.2⟩)).isLt
          refine ⟨⟨3 * (((z (⟨x / 2, hc.2.2.1⟩, ⟨y / 2, hc.2.2.2⟩)).val : Int) - 1), by ring⟩, ?_, ?_⟩
          · rw [abs_le]; omega
          · rw [hJ1, hJ2]; simp; omega
        · exact defaultStepVal_props (J x y) (J (x + 1) y)
      · intro x hx0' hxs y hy
        have hne0 : x ≠ 0 := by omega
        have hnes : x ≠ s := by omega
        dsimp only [Vz]
        simp only [hne0, hnes, ↓reduceIte]
        exact defaultStepVal_props (J x y) (J x (y + 1))
    refine ⟨codes, ?_, ?_⟩
    · intro z1 z2 heq
      funext ⟨a, b⟩
      let q : F := (⟨2 * a.val + 1, by omega⟩, ⟨2 * b.val + 1, by omega⟩)
      have hread : ∀ z, face0 s (fz z) q = 6 * (((z (a, b)).val : Int) - 1) := by
        intro z
        obtain ⟨_, _, hH, hV⟩ := hbuild_z z
        dsimp only [face0]
        rw [hH q.1.val q.1.isLt q.2.val (by omega),
          hV (q.1.val + 1) (by omega) q.2.val q.2.isLt,
          hH q.1.val q.1.isLt (q.2.val + 1) (by omega),
          hV q.1.val (by omega) q.2.val q.2.isLt]
        have hJ_all : J (2 * a.val + 1) (2 * b.val + 1) = 0 ∧
            J (2 * a.val + 2) (2 * b.val + 1) = 0 ∧
            J (2 * a.val + 1) (2 * b.val + 2) = 0 ∧
            J (2 * a.val + 2) (2 * b.val + 2) = 0 := by
          have ha := a.isLt; have hb := b.isLt
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [J, show 2 * a.val + 1 ≠ 0 by omega,
            show 2 * a.val + 1 ≠ s by omega, show 2 * a.val + 2 ≠ 0 by omega,
            show 2 * a.val + 2 ≠ s by omega, show 2 * b.val + 1 ≠ 0 by omega,
            show 2 * b.val + 1 ≠ s by omega, show 2 * b.val + 2 ≠ 0 by omega,
            show 2 * b.val + 2 ≠ s by omega]
        have hbot : Hz z (2 * a.val + 1) (2 * b.val + 1) = 6 * (((z (a, b)).val : Int) - 1) := by
          have ha := a.isLt; have hb := b.isLt
          have hne0 : 2 * b.val + 1 ≠ 0 := by omega
          have hnes : 2 * b.val + 1 ≠ s := by omega
          have hc : (2 * a.val + 1) % 2 = 1 ∧ (2 * b.val + 1) % 2 = 1 ∧
              (2 * a.val + 1) / 2 < k ∧ (2 * b.val + 1) / 2 < k := by omega
          dsimp only [Hz]
          rw [if_neg hne0, if_neg hnes, dif_pos hc]
          have ha' : (⟨(2 * a.val + 1) / 2, hc.2.2.1⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
          have hb' : (⟨(2 * b.val + 1) / 2, hc.2.2.2⟩ : Fin k) = b := Fin.ext (by dsimp; omega)
          rw [ha', hb']
        have htop : Hz z (2 * a.val + 1) (2 * b.val + 2) = 0 := by
          have ha := a.isLt; have hb := b.isLt
          have hne0 : 2 * b.val + 2 ≠ 0 := by omega
          have hnes : 2 * b.val + 2 ≠ s := by omega
          have hnc : ¬ ((2 * a.val + 1) % 2 = 1 ∧ (2 * b.val + 2) % 2 = 1 ∧
              (2 * a.val + 1) / 2 < k ∧ (2 * b.val + 2) / 2 < k) := by omega
          dsimp only [Hz]
          rw [if_neg hne0, if_neg hnes, dif_neg hnc]
          simp [hJ_all.2.2.1, hJ_all.2.2.2, defaultStepVal]
        have hright : Vz (2 * a.val + 2) (2 * b.val + 1) = 0 := by
          have ha := a.isLt; have hb := b.isLt
          dsimp only [Vz]
          rw [if_neg (by omega), if_neg (by omega)]
          simp [hJ_all.2.1, hJ_all.2.2.2, defaultStepVal]
        have hleft : Vz (2 * a.val + 1) (2 * b.val + 1) = 0 := by
          have ha := a.isLt; have hb := b.isLt
          dsimp only [Vz]
          rw [if_neg (by omega), if_neg (by omega)]
          simp [hJ_all.1, hJ_all.2.2.1, defaultStepVal]
        dsimp only [q]
        have ha2 : 2 * a.val + 1 + 1 = 2 * a.val + 2 := by omega
        have hb2 : 2 * b.val + 1 + 1 = 2 * b.val + 2 := by omega
        rw [ha2, hb2, hbot, hright, htop, hleft]
        ring
      have hcq := congrFun heq q
      dsimp only [codes] at hcq
      rw [hread z1, hread z2] at hcq
      have h1 : (6 * (((z1 (a, b)).val : Int) - 1)) / 6 = ((z1 (a, b)).val : Int) - 1 := by omega
      have h2 : (6 * (((z2 (a, b)).val : Int) - 1)) / 6 = ((z2 (a, b)).val : Int) - 1 := by omega
      rw [h1, h2] at hcq
      exact Fin.ext (by omega)
    · intro z
      obtain ⟨hleg, hag, _, _⟩ := hbuild_z z
      refine ⟨fz z, hleg, hag, ?_⟩
      intro q
      have h1 := sum_range6_props (fun r => fz z (6 * q.1.val + r) (6 * q.2.val))
      have h2 := sum_range6_props (fun r => fz z (6 * (q.1.val + 1)) (6 * q.2.val + r))
      have h3 := sum_range6_props (fun r => fz z (6 * q.1.val + r) (6 * (q.2.val + 1)))
      have h4 := sum_range6_props (fun r => fz z (6 * q.1.val) (6 * q.2.val + r))
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have m1 := h1.2.2 (fun r hr => hleg.1 (6 * q.1.val + r) (by omega) q.2.val (by omega))
      have m2 := h2.2.2 (fun r hr => hleg.2 (6 * q.2.val + r) (by omega) (q.1.val + 1) (by omega))
      have m3 := h3.2.2 (fun r hr => hleg.1 (6 * q.1.val + r) (by omega) (q.2.val + 1) (by omega))
      have m4 := h4.2.2 (fun r hr => hleg.2 (6 * q.2.val + r) (by omega) q.1.val (by omega))
      simp only [Nat.add_zero, ← add_assoc] at h1 h2 h3 h4 m1 m2 m3 m4
      have heven : 2 ∣ face0 s (fz z) q :=
        dvd_sub (dvd_sub (dvd_add h1.1 h2.1) h3.1) h4.1
      have hmod3 : face0 s (fz z) q % 3 = 0 := by
        have e1 : 6 * q.1.val + 6 = 6 * (q.1.val + 1) := by omega
        have e2 : 6 * q.2.val + 6 = 6 * (q.2.val + 1) := by omega
        dsimp only [face0, hx0, vy0]
        rw [e1] at m1 m3
        rw [e2] at m2 m4
        have b00 := (fz z (6 * q.1.val) (6 * q.2.val)).isLt
        have b10 := (fz z (6 * (q.1.val + 1)) (6 * q.2.val)).isLt
        have b01 := (fz z (6 * q.1.val) (6 * (q.2.val + 1))).isLt
        have b11 := (fz z (6 * (q.1.val + 1)) (6 * (q.2.val + 1))).isLt
        omega
      obtain ⟨t, ht⟩ := heven
      dsimp only [codes]
      change face0 s (fz z) q = 6 * (face0 s (fz z) q / 6)
      omega
  · rintro ⟨codes, _, hcodes⟩
    exact hreal_ok (codes (fun _ => 0)) (hcodes (fun _ => 0))

theorem main_bridge :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ k : Nat,
    let s := 2*k+2
    let D := 6*s
    let F := Fin s × Fin s
    let C := Nat → Nat → Fin 3
    let step := fun (a b : Fin 3) => if (a.val+1)%3 = b.val then (1 : Int) else -1
    let hx := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range 6,
      step (f (6*x+i) (6*y)) (f (6*x+i+1) (6*y))
    let vy := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range 6,
      step (f (6*x) (6*y+i)) (f (6*x) (6*y+i+1))
    let legal := fun (f : C) =>
      (∀ x < D, ∀ y ≤ s, f x (6*y) ≠ f (x+1) (6*y)) ∧
      (∀ y < D, ∀ x ≤ s, f (6*x) y ≠ f (6*x) (y+1))
    let face := fun (f : C) (q : F) =>
      hx f q.1.val q.2.val + vy f (q.1.val+1) q.2.val -
      hx f q.1.val (q.2.val+1) - vy f q.1.val q.2.val
    let near := fun (a b : F) =>
      (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
      (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
    ∀ B : C,
      let ok := ∀ i < D, B i 0 ≠ B (i+1) 0 ∧ B i D ≠ B (i+1) D ∧
        B 0 i ≠ B 0 (i+1) ∧ B D i ≠ B D (i+1)
      let agrees := fun (f : C) => ∀ i ≤ D, f i 0 = B i 0 ∧ f i D = B i D ∧
        f 0 i = B 0 i ∧ f D i = B D i
      let realize := fun (w : F → Int) => ∃ f : C, legal f ∧ agrees f ∧ ∀ q, face f q = 6*w q
      let rim := fun (q : F) =>
        (if q.2.val = 0 then hx B q.1.val 0 else 0) +
        (if q.1.val+1 = s then vy B s q.2.val else 0) -
        (if q.2.val+1 = s then hx B q.1.val s else 0) -
        (if q.1.val = 0 then vy B 0 q.2.val else 0)
      (∀ w : F → Int, realize w ↔ ok ∧ ∀ U : Finset F,
        |∑ q ∈ U, (6*w q - rim q)| ≤ 6 * ∑ q ∈ U,
          (((Finset.univ.filter (fun b : F => b ∉ U ∧ near q b)).card : Nat) : Int)) ∧
      (ok ↔ ∃ codes : (Fin k × Fin k → Fin 3) → (F → Int),
        Function.Injective codes ∧ ∀ z, realize (codes z)) := by
  dsimp only
  intro k B
  have hcore := main_core k B
  dsimp only at hcore
  let s := 2 * k + 2
  let F := Fin s × Fin s
  let cutSet0 : Finset F → F → Finset F := fun U q => Finset.univ.filter (fun b : F => b ∉ U ∧ near0 q b)
  let cut0 : Finset F → F → Nat := fun U q => (cutSet0 U q).card
  have hcutSet0_mem : ∀ (U : Finset F) (q b : F), b ∈ cutSet0 U q ↔ b ∉ U ∧ near0 q b := by
    intro U q b
    dsimp only [cutSet0]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hstep : ∀ a b : Fin 3, (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = step0 a b := by
    intro a b; by_cases h : (a.val + 1) % 3 = b.val <;> simp [step0, h]
  have hhx : ∀ f x y, (∑ i ∈ Finset.range 6,
      if ((f (6 * x + i) (6 * y)).val + 1) % 3 = (f (6 * x + i + 1) (6 * y)).val then (1 : Int) else -1) =
      hx0 f x y := fun f x y => Finset.sum_congr rfl (fun _ _ => hstep _ _)
  have hvy : ∀ f x y, (∑ i ∈ Finset.range 6,
      if ((f (6 * x) (6 * y + i)).val + 1) % 3 = (f (6 * x) (6 * y + i + 1)).val then (1 : Int) else -1) =
      vy0 f x y := fun f x y => Finset.sum_congr rfl (fun _ _ => hstep _ _)
  have hrim : ∀ q : F,
      ((if q.2.val = 0 then ∑ i ∈ Finset.range 6,
          if ((B (6 * q.1.val + i) (6 * 0)).val + 1) % 3 = (B (6 * q.1.val + i + 1) (6 * 0)).val then (1 : Int) else -1 else 0) +
        (if q.1.val + 1 = s then ∑ i ∈ Finset.range 6,
          if ((B (6 * s) (6 * q.2.val + i)).val + 1) % 3 = (B (6 * s) (6 * q.2.val + i + 1)).val then (1 : Int) else -1 else 0) -
        (if q.2.val + 1 = s then ∑ i ∈ Finset.range 6,
          if ((B (6 * q.1.val + i) (6 * s)).val + 1) % 3 = (B (6 * q.1.val + i + 1) (6 * s)).val then (1 : Int) else -1 else 0) -
        (if q.1.val = 0 then ∑ i ∈ Finset.range 6,
          if ((B (6 * 0) (6 * q.2.val + i)).val + 1) % 3 = (B (6 * 0) (6 * q.2.val + i + 1)).val then (1 : Int) else -1 else 0)) =
      rim0 s B q := by
    intro q
    simp only [hhx, hvy, rim0]
    congr 1; congr 1; congr 1
    · by_cases h : q.2.val = 0 <;> simp [h]
    · by_cases h : q.1.val + 1 = s <;> simp [h]
    · by_cases h : q.2.val + 1 = s <;> simp [h]
    · by_cases h : q.1.val = 0 <;> simp [h]
  have hcut : ∀ (U : Finset F) (q : F),
      (Finset.univ.filter (fun b : F => b ∉ U ∧
        ((q.1 = b.1 ∧ (q.2.val + 1 = b.2.val ∨ b.2.val + 1 = q.2.val)) ∨
         (q.2 = b.2 ∧ (q.1.val + 1 = b.1.val ∨ b.1.val + 1 = q.1.val))))).card = cut0 U q := by
    intro U q
    dsimp only [cut0]
    congr 1
    ext b
    rw [Finset.mem_filter, hcutSet0_mem]
    simp only [Finset.mem_univ, true_and, near0]
  have hreal_eq : ∀ w : F → Int,
      (∃ f : Nat → Nat → Fin 3,
        ((∀ x < 6 * s, ∀ y ≤ s, f x (6 * y) ≠ f (x + 1) (6 * y)) ∧
         (∀ y < 6 * s, ∀ x ≤ s, f (6 * x) y ≠ f (6 * x) (y + 1))) ∧
        (∀ i ≤ 6 * s, f i 0 = B i 0 ∧ f i (6 * s) = B i (6 * s) ∧
          f 0 i = B 0 i ∧ f (6 * s) i = B (6 * s) i) ∧
        ∀ q : F,
          (∑ i ∈ Finset.range 6, if ((f (6 * q.1.val + i) (6 * q.2.val)).val + 1) % 3 =
              (f (6 * q.1.val + i + 1) (6 * q.2.val)).val then (1 : Int) else -1) +
          (∑ i ∈ Finset.range 6, if ((f (6 * (q.1.val + 1)) (6 * q.2.val + i)).val + 1) % 3 =
              (f (6 * (q.1.val + 1)) (6 * q.2.val + i + 1)).val then (1 : Int) else -1) -
          (∑ i ∈ Finset.range 6, if ((f (6 * q.1.val + i) (6 * (q.2.val + 1))).val + 1) % 3 =
              (f (6 * q.1.val + i + 1) (6 * (q.2.val + 1))).val then (1 : Int) else -1) -
          (∑ i ∈ Finset.range 6, if ((f (6 * q.1.val) (6 * q.2.val + i)).val + 1) % 3 =
              (f (6 * q.1.val) (6 * q.2.val + i + 1)).val then (1 : Int) else -1) = 6 * w q) ↔
      (∃ f : Nat → Nat → Fin 3, legal0 s f ∧ agrees0 s B f ∧ ∀ q : F, face0 s f q = 6 * w q) := by
    intro w
    simp only [hhx, hvy, legal0, agrees0, face0]
  constructor
  · intro w
    rw [hreal_eq w]
    refine (hcore.1 w).trans ?_
    apply and_congr Iff.rfl
    apply forall_congr'
    intro U
    have hL : (∑ q ∈ U, (6 * w q - rim0 s B q)) =
        ∑ q ∈ U, (6 * w q -
          ((if q.2.val = 0 then ∑ i ∈ Finset.range 6,
              if ((B (6 * q.1.val + i) (6 * 0)).val + 1) % 3 = (B (6 * q.1.val + i + 1) (6 * 0)).val then (1 : Int) else -1 else 0) +
            (if q.1.val + 1 = s then ∑ i ∈ Finset.range 6,
              if ((B (6 * s) (6 * q.2.val + i)).val + 1) % 3 = (B (6 * s) (6 * q.2.val + i + 1)).val then (1 : Int) else -1 else 0) -
            (if q.2.val + 1 = s then ∑ i ∈ Finset.range 6,
              if ((B (6 * q.1.val + i) (6 * s)).val + 1) % 3 = (B (6 * q.1.val + i + 1) (6 * s)).val then (1 : Int) else -1 else 0) -
            (if q.1.val = 0 then ∑ i ∈ Finset.range 6,
              if ((B (6 * 0) (6 * q.2.val + i)).val + 1) % 3 = (B (6 * 0) (6 * q.2.val + i + 1)).val then (1 : Int) else -1 else 0))) :=
      Finset.sum_congr rfl (fun q _ => by rw [hrim q])
    have hR : (∑ q ∈ U, ((cut0 U q : Nat) : Int)) =
        ∑ q ∈ U, (((Finset.univ.filter (fun b : F => b ∉ U ∧
          ((q.1 = b.1 ∧ (q.2.val + 1 = b.2.val ∨ b.2.val + 1 = q.2.val)) ∨
           (q.2 = b.2 ∧ (q.1.val + 1 = b.1.val ∨ b.1.val + 1 = q.1.val))))).card : Nat) : Int) :=
      Finset.sum_congr rfl (fun q _ => by rw [hcut U q])
    change (|∑ q ∈ U, (6 * w q - rim0 s B q)| ≤ 6 * ∑ q ∈ U, ((cut0 U q : Nat) : Int)) ↔ _
    rw [hL, hR]
  · refine hcore.2.trans ?_
    apply exists_congr
    intro codes
    apply and_congr Iff.rfl
    apply forall_congr'
    intro z
    exact (hreal_eq (codes z)).symm

end

end PEqualNP.Outside.L_lib_1886_aux

open PEqualNP.Outside.L_lib_1886_aux in
theorem PEqualNP.Outside.L_lib_1886 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let s := 2*k+2
  let D := 6*s
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let step := fun (a b : Fin 3) => if (a.val+1)%3 = b.val then (1 : Int) else -1
  let hx := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range 6,
    step (f (6*x+i) (6*y)) (f (6*x+i+1) (6*y))
  let vy := fun (f : C) (x y : Nat) => ∑ i ∈ Finset.range 6,
    step (f (6*x) (6*y+i)) (f (6*x) (6*y+i+1))
  let legal := fun (f : C) =>
    (∀ x < D, ∀ y ≤ s, f x (6*y) ≠ f (x+1) (6*y)) ∧
    (∀ y < D, ∀ x ≤ s, f (6*x) y ≠ f (6*x) (y+1))
  let face := fun (f : C) (q : F) =>
    hx f q.1.val q.2.val + vy f (q.1.val+1) q.2.val -
    hx f q.1.val (q.2.val+1) - vy f q.1.val q.2.val
  let near := fun (a b : F) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  ∀ B : C,
    let ok := ∀ i < D, B i 0 ≠ B (i+1) 0 ∧ B i D ≠ B (i+1) D ∧
      B 0 i ≠ B 0 (i+1) ∧ B D i ≠ B D (i+1)
    let agrees := fun (f : C) => ∀ i ≤ D, f i 0 = B i 0 ∧ f i D = B i D ∧
      f 0 i = B 0 i ∧ f D i = B D i
    let realize := fun (w : F → Int) => ∃ f : C, legal f ∧ agrees f ∧ ∀ q, face f q = 6*w q
    let rim := fun (q : F) =>
      (if q.2.val = 0 then hx B q.1.val 0 else 0) +
      (if q.1.val+1 = s then vy B s q.2.val else 0) -
      (if q.2.val+1 = s then hx B q.1.val s else 0) -
      (if q.1.val = 0 then vy B 0 q.2.val else 0)
    (∀ w : F → Int, realize w ↔ ok ∧ ∀ U : Finset F,
      |∑ q ∈ U, (6*w q - rim q)| ≤ 6 * ∑ q ∈ U,
        (((Finset.univ.filter (fun b : F => b ∉ U ∧ near q b)).card : Nat) : Int)) ∧
    (ok ↔ ∃ codes : (Fin k × Fin k → Fin 3) → (F → Int),
      Function.Injective codes ∧ ∀ z, realize (codes z)) :=
  main_bridge
