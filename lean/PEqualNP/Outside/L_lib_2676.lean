import Mathlib.Algebra.Order.Ring.Abs

namespace PEqualNP.Outside.L_lib_2676

lemma up_bounds (p : Nat → Int) (t : Nat)
    (h : ∀ i < t, p (i + 1) = p i ∨ p (i + 1) = p i + 1) :
    p 0 ≤ p t ∧ p t ≤ p 0 + (t : Int) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

lemma step_bound (c : Nat → Int) (k : Nat)
    (h : ∀ i < k, |c (i + 1) - c i| ≤ 1) :
    c 0 - (k : Int) ≤ c k ∧ c k ≤ c 0 + (k : Int) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    have h3 : -1 ≤ c (n + 1) - c n ∧ c (n + 1) - c n ≤ 1 := abs_le.mp h2
    omega

lemma down_exact (t : Nat → Int) (n : Nat)
    (h : ∀ i < n, t (i + 1) = t i - 1) :
    t n = t 0 - (n : Int) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

lemma abs_sum_ne_one (a b c : Int) (h1 : |b - a| = 1) (h2 : |c - b| = 1) :
    c - a ≠ 1 := by
  rcases eq_or_eq_neg_of_abs_eq h1 with h1 | h1 <;>
  rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2 <;>
  omega

lemma up_step_const (p : Nat → Int) (t : Nat)
    (hup : ∀ i < t, p (i + 1) = p i ∨ p (i + 1) = p i + 1)
    (hno : ∀ i < t - 1, p (i + 2) - p i ≠ 1) :
    (∀ i ≤ t, p i = p 0) ∨ (∀ i ≤ t, p i = p 0 + (i : Int)) := by
  induction t with
  | zero =>
    left
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    cases n with
    | zero =>
      rcases hup 0 (by omega) with h0 | h0
      · left
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · right
        intro i hi
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> omega
    | succ m =>
      have hih := ih (fun i hi => hup i (by omega)) (fun i hi => hno i (by omega))
      have hlast : p (m + 2) = p (m + 1) ∨ p (m + 2) = p (m + 1) + 1 := hup (m + 1) (by omega)
      have hgap := hno m (by omega)
      rcases hih with h0 | h1
      · left
        have hm := h0 m (by omega)
        have hm1 := h0 (m + 1) (by omega)
        intro i hi
        by_cases hlt : i ≤ m + 1
        · exact h0 i hlt
        · have : i = m + 2 := by omega
          subst this
          omega
      · right
        have hm := h1 m (by omega)
        have hm1 := h1 (m + 1) (by omega)
        intro i hi
        by_cases hlt : i ≤ m + 1
        · exact h1 i hlt
        · have : i = m + 2 := by omega
          subst this
          omega

end PEqualNP.Outside.L_lib_2676

theorem PEqualNP.Outside.L_lib_2676 : (∀ K : Nat, ∀ (M : Fin (2*K+1) → Bool) (x y : Int),
  let J := Fin (2*K+1)
  let L := 2*K+3
  let up := fun (p : Nat → Int) (t : Nat) => ∀ i < t, p (i+1) = p i ∨ p (i+1) = p i+1
  (∃ j : J, y-x = (j.val : Int)-(K : Int) ∧ M j = true) ↔
    (∃ c : Nat → Int, c 0 = x ∧ c K = y ∧ ∀ i < K, |c (i+1)-c i| ≤ 1) ∧
    ∀ j : J, ∃ p b q t : Nat → Int,
      p 0 = x ∧ up p L ∧
      (∀ i < L-1,
        (|b i - p i| = 1 ∨ (i = 0 ∧ M j = true ∧ b i = p i)) ∧
        |p (i+2) - b i| = 1) ∧
      q 0 = p L ∧ up q (L-2) ∧ t 0 = q (L-2) ∧
      (∀ i < L-1+K-j.val, t (i+1) = t i-1) ∧ t (L-1+K-j.val) = y) := by
  intro K M x y
  dsimp only
  constructor
  · rintro ⟨j₀, hj₀_eq, hj₀_true⟩
    constructor
    · refine ⟨fun i => if (i : Int) ≤ |y - x| then (if x ≤ y then x + (i : Int) else x - (i : Int)) else y, ?_, ?_, ?_⟩
      · have h0 : (0 : Int) ≤ |y - x| := abs_nonneg _
        simp [h0]
      · by_cases hxy : x ≤ y
        · have habs : |y - x| = y - x := abs_of_nonneg (by omega)
          have hle : |y - x| ≤ (K : Int) := by omega
          by_cases hEq : (K : Int) ≤ |y - x|
          · simp only [hEq, ite_true, hxy]
            omega
          · simp only [hEq, ite_false]
        · have habs : |y - x| = -(y - x) := abs_of_neg (by omega)
          have hle : |y - x| ≤ (K : Int) := by omega
          by_cases hEq : (K : Int) ≤ |y - x|
          · simp only [hEq, ite_true, hxy, ite_false]
            omega
          · simp only [hEq, ite_false]
      · intro i hi
        dsimp only
        by_cases hxy : x ≤ y
        · have habs : |y - x| = y - x := abs_of_nonneg (by omega)
          split_ifs <;> rw [abs_le] <;> omega
        · have habs : |y - x| = -(y - x) := abs_of_neg (by omega)
          split_ifs <;> rw [abs_le] <;> omega
    · intro j
      by_cases hlt : j₀.val < j.val
      · let s : Nat := 2 * K + 2 + j₀.val - j.val
        refine ⟨fun _ => x, fun _ => x + 1, fun i => x + ((min i s : Nat) : Int), fun i => x + (s : Int) - (i : Int), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rfl
        · intro i _; left; rfl
        · intro i _
          dsimp only
          constructor
          · left
            have : x + 1 - x = 1 := by omega
            rw [this]; decide
          · have : x - (x + 1) = -1 := by omega
            rw [this]; decide
        · simp
        · intro i _
          dsimp only
          by_cases h : i < s
          · right; omega
          · left; omega
        · dsimp only
          have hs : s ≤ 2 * K + 3 - 2 := by omega
          have hmin : min (2 * K + 3 - 2) s = s := Nat.min_eq_right hs
          rw [hmin]
          omega
        · intro i _; dsimp only; omega
        · dsimp only; omega
      · by_cases hgt : j.val < j₀.val
        · let s : Nat := j₀.val - j.val - 1
          refine ⟨fun i => x + (i : Int), fun i => x + (i : Int) + 1, fun i => x + ((2 * K + 3 : Nat) : Int) + ((min i s : Nat) : Int), fun i => x + ((2 * K + 3 : Nat) : Int) + (s : Int) - (i : Int), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · intro i _; dsimp only; right; omega
          · intro i _
            dsimp only
            constructor
            · left
              have : x + (i : Int) + 1 - (x + (i : Int)) = 1 := by omega
              rw [this]; decide
            · have : x + ((i + 2 : Nat) : Int) - (x + (i : Int) + 1) = 1 := by omega
              rw [this]; decide
          · simp
          · intro i _
            dsimp only
            by_cases h : i < s
            · right; omega
            · left; omega
          · dsimp only
            have hs : s ≤ 2 * K + 3 - 2 := by omega
            have hmin : min (2 * K + 3 - 2) s = s := Nat.min_eq_right hs
            rw [hmin]
            omega
          · intro i _; dsimp only; omega
          · dsimp only; omega
        · have hjEq : j = j₀ := Fin.ext (by omega)
          have hMj : M j = true := hjEq ▸ hj₀_true
          refine ⟨fun i => if i = 0 then x else x + (i : Int) - 1,
            fun i => if i = 0 then x else x + (i : Int),
            fun _ => x + ((2 * K + 3 : Nat) : Int) - 1,
            fun i => x + ((2 * K + 3 : Nat) : Int) - 1 - (i : Int),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · intro i _
            dsimp only
            by_cases hi : i = 0
            · subst hi; left; simp
            · right; simp [hi]; omega
          · intro i _
            dsimp only
            by_cases hi : i = 0
            · subst hi
              constructor
              · right; exact ⟨rfl, hMj, rfl⟩
              · have : x + ((0 + 2 : Nat) : Int) - 1 - x = 1 := by omega
                simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false, ite_true]
                rw [this]; decide
            · constructor
              · left
                simp only [hi, ite_false]
                have : x + (i : Int) - (x + (i : Int) - 1) = 1 := by omega
                rw [this]; decide
              · simp only [hi, ite_false, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
                have : x + ((i + 2 : Nat) : Int) - 1 - (x + (i : Int)) = 1 := by omega
                rw [this]; decide
          · simp
          · intro i _; left; rfl
          · simp
          · intro i _; dsimp only; omega
          · dsimp only; omega
  · rintro ⟨⟨c, hc0, hcK, hcstep⟩, hall⟩
    have hcb := PEqualNP.Outside.L_lib_2676.step_bound c K hcstep
    rw [hc0, hcK] at hcb
    have hjval : (y - x + (K : Int)).toNat < 2 * K + 1 := by omega
    let j : Fin (2 * K + 1) := ⟨(y - x + (K : Int)).toNat, hjval⟩
    have hjeq : y - x = (j.val : Int) - (K : Int) := by
      show y - x = (((y - x + (K : Int)).toNat : Nat) : Int) - (K : Int)
      omega
    refine ⟨j, hjeq, ?_⟩
    by_contra hMf
    have hMfalse : M j = false := by cases h : M j <;> simp_all
    rcases hall j with ⟨p, b, q, t, hp0, hpup, hb, hq0, hqup, ht0, htdown, htend⟩
    have hno : ∀ i < (2 * K + 3) - 1, p (i + 2) - p i ≠ 1 := by
      intro i hi
      rcases hb i hi with ⟨hb1, hb2⟩
      rcases hb1 with hb1 | ⟨_, hMt, _⟩
      · exact PEqualNP.Outside.L_lib_2676.abs_sum_ne_one (p i) (b i) (p (i + 2)) hb1 hb2
      · rw [hMfalse] at hMt; cases hMt
    have hpconst := PEqualNP.Outside.L_lib_2676.up_step_const p (2 * K + 3) hpup hno
    have hqb := PEqualNP.Outside.L_lib_2676.up_bounds q (2 * K + 3 - 2) hqup
    have htd := PEqualNP.Outside.L_lib_2676.down_exact t (2 * K + 3 - 1 + K - j.val) htdown
    rcases hpconst with hpz | hpo
    · have hpL := hpz (2 * K + 3) (le_refl _)
      omega
    · have hpL := hpo (2 * K + 3) (le_refl _)
      omega
