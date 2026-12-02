import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7442
open PEqualNP.UniformTemplate

theorem iter_succ' (n r m : ℕ) (L : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m L (k + 1) s = round n r m L (iter n r m L k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [iter, ih]; rfl

theorem iter_inv (n r m : ℕ) (L : List Rule) (P : List ℕ → Prop)
    (hstep : ∀ s, P s → P (round n r m L s)) (k : ℕ) (s : List ℕ) (h0 : P s) :
    P (iter n r m L k s) := by
  induction k with
  | zero => exact h0
  | succ k ih => rw [iter_succ']; exact hstep _ ih

theorem iter_inv2 (n r m : ℕ) (L : List Rule) (P : List ℕ → Prop)
    (hstep : ∀ s, P s → P (round n r m L (round n r m L s))) (k : ℕ) (s : List ℕ) (h0 : P s) :
    P (iter n r m L (2 * k) s) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [this, iter_succ', iter_succ']; exact hstep _ ih

theorem maskOf_succ (N : ℕ) (p : ℕ → Bool) :
    maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
  simp [maskOf, List.range_succ]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    rw [maskOf_succ]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h : t = N
      · subst h; simp [hp]
      · have h' : ¬ N = t := fun e => h e.symm
        by_cases h2 : t < N
        · have : t < N + 1 := by omega
          simp [h2, this, h']
        · have : ¬ t < N + 1 := by omega
          simp [h2, this, h']
    · rw [if_neg hp, ih]
      by_cases h : t = N
      · subst h; simp [hp]
      · by_cases h2 : t < N
        · have : t < N + 1 := by omega
          simp [h2, this]
        · have : ¬ t < N + 1 := by omega
          simp [h2, this]

theorem maskOf_false (N : ℕ) (p : ℕ → Bool) (hp : ∀ t, p t = false) : maskOf N p = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [testBit_maskOf, hp]

theorem ans_false (r : ℕ) (L : List Rule) (P : List ℕ → Prop)
    (h0 : P (L.map fun _ => 0))
    (hstep : ∀ s, P s → P (round 2 r 0 L s))
    (hP : ∀ s, P s → Nat.testBit (getRel s L.length) 0 = false) :
    answer 2 r 0 L = false := by
  unfold answer
  have h := hP _ (iter_inv 2 r 0 L P hstep (L.length * 2 ^ r) _ h0)
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro he
  rw [he, Nat.testBit_two_pow_sub_one] at h
  simp at h

theorem ans_false2 (r : ℕ) (x y : Rule) (P : List ℕ → Prop)
    (h0 : P [0, 0])
    (hstep : ∀ s, P s → P (round 2 r 0 [x, y] (round 2 r 0 [x, y] s)))
    (hP : ∀ s, P s → Nat.testBit (getRel s 2) 0 = false) :
    answer 2 r 0 [x, y] = false := by
  unfold answer
  have h := hP _ (iter_inv2 2 r 0 [x, y] P hstep (2 ^ r) _ h0)
  simp only [beq_eq_false_iff_ne, ne_eq, List.length_cons, List.length_nil, List.map]
  intro he
  rw [he, Nat.testBit_two_pow_sub_one] at h
  simp at h

theorem roundT (n m a b c : ℕ) :
    round n 1 m [Rule.prev 2, Rule.not 1, Rule.not 2] [a, b, c]
      = [b, (2 ^ (n ^ 1) - 1) ^^^ b, b] := by
  simp [UniformTemplate.round, evalRule, getRel, ← Nat.xor_assoc]

theorem iterT (n m k : ℕ) :
    iter n 1 m [Rule.prev 2, Rule.not 1, Rule.not 2] (k + 1) [0, 0, 0]
      = if Even k then [0, 2 ^ (n ^ 1) - 1, 0] else [2 ^ (n ^ 1) - 1, 0, 2 ^ (n ^ 1) - 1] := by
  induction k with
  | zero => simp [iter, roundT]
  | succ k ih =>
    rw [iter_succ', ih]
    by_cases h : Even k
    · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this, roundT]
    · have : Even (k + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this, roundT]

theorem part2 (n m : ℕ) (hn : 1 ≤ n) :
    answer n 1 m [Rule.prev 2, Rule.not 1, Rule.not 2] = true ↔ Even n := by
  have hF : 2 ^ n - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  obtain ⟨k, hk⟩ : ∃ k, 3 * n ^ 1 = k + 1 := ⟨3 * n ^ 1 - 1, by simp; omega⟩
  unfold answer
  simp only [List.length_cons, List.length_nil, List.map, Nat.zero_add, Nat.reduceAdd]
  rw [hk, iterT]
  have hpar : Even k ↔ ¬ Even n := by
    simp at hk
    rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases h : Even n
  · have : ¬ Even k := by simpa [hpar] using h
    simp [this, h, getRel]
  · have : Even k := hpar.mpr h
    simp [this, h, getRel]
    exact fun e => hF e.symm

theorem maskOf_false' (N : ℕ) : maskOf N (fun _ => false) = 0 :=
  maskOf_false N _ (fun _ => rfl)

theorem maskOf_false'' (N n : ℕ) : maskOf N (fun _ => (List.range n).any fun _ => false) = 0 :=
  maskOf_false N _ (fun _ => by simp)

theorem notEqBit (r a b : ℕ) : Nat.testBit ((2 ^ (2 ^ r) - 1) ^^^
    maskOf (2 ^ r) (fun t => dig 2 t a == dig 2 t b)) 0 = false := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf]; simp [dig]

set_option maxHeartbeats 4000000 in
theorem part3 (r : ℕ) (L : List Rule) (hwf : WellFormed r false L = true) (hlen : L.length ≤ 2)
    (h1 : answer 1 r 0 L = false) (h2 : answer 2 r 0 L = true) : False := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · simp [WellFormed] at hwf
  · cases x with
    | E a b =>
      have := ans_false r [Rule.E a b] (fun s => getRel s 1 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 1) 0 = false; rw [show getRel s 1 = 0 from h]; simp); simp [this] at h2
    | eq a b =>
      simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
    | lt a b =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | and i k =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | or i k =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | ex a i =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | not i =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | prev i =>
      obtain rfl : i = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
      have := ans_false r [Rule.prev 1] (fun s => getRel s 1 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 1) 0 = false; rw [show getRel s 1 = 0 from h]; simp); simp [this] at h2
  · cases x with
    | E a b =>
      cases y with
      | E c d =>
        have := ans_false r [Rule.E a b, Rule.E c d] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
      | eq c d =>
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | lt c d =>
        exfalso; simp [WellFormed, wfAux] at hwf <;> omega
      | and j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        have := ans_false r [Rule.E a b, Rule.and 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | or j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        have := ans_false r [Rule.E a b, Rule.or 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | ex c j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        have := ans_false r [Rule.E a b, Rule.ex c 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | not j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | prev j =>
        obtain rfl | rfl : j = 1 ∨ j = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · have := ans_false r [Rule.E a b, Rule.prev 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
        · have := ans_false r [Rule.E a b, Rule.prev 2] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
    | eq a b =>
      cases y with
      | E c d =>
        have := ans_false r [Rule.eq a b, Rule.E c d] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
      | eq c d =>
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | lt c d =>
        exfalso; simp [WellFormed, wfAux] at hwf <;> omega
      | and j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | or j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | ex c j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | not j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        have := ans_false r [Rule.eq a b, Rule.not 1] (fun s => Nat.testBit (getRel s 2) 0 = false) (by simp [getRel]) (by intro s _; simpa [UniformTemplate.round, evalRule, getRel] using notEqBit r a b) (by intro s h; exact h); simp [this] at h2
      | prev j =>
        obtain rfl | rfl : j = 1 ∨ j = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
        · have := ans_false r [Rule.eq a b, Rule.prev 2] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
    | lt a b =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | and i k =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | or i k =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | ex a i =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | not i =>
      exfalso; simp [WellFormed, wfAux] at hwf <;> omega
    | prev i =>
      cases y with
      | E c d =>
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · have := ans_false r [Rule.prev 1, Rule.E c d] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
        · have := ans_false r [Rule.prev 2, Rule.E c d] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
      | eq c d =>
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
        · simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
      | lt c d =>
        exfalso; simp [WellFormed, wfAux] at hwf <;> omega
      | and j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · have := ans_false r [Rule.prev 1, Rule.and 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
        · have := ans_false r [Rule.prev 2, Rule.and 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | or j l =>
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ l = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · have := ans_false r [Rule.prev 1, Rule.or 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
        · have := ans_false r [Rule.prev 2, Rule.or 1 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | ex c j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · have := ans_false r [Rule.prev 1, Rule.ex c 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
        · have := ans_false r [Rule.prev 2, Rule.ex c 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
      | not j =>
        obtain rfl : j = 1 := by (simp [WellFormed, wfAux] at hwf; omega)
        obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · simp [answer, iter, UniformTemplate.round, evalRule, getRel, dig, Nat.mod_one, maskOf, setDig, adj] at h1
        · have := ans_false2 r (Rule.prev 2) (Rule.not 1) (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
      | prev j =>
        obtain rfl | rfl : j = 1 ∨ j = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
        · obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
          · have := ans_false r [Rule.prev 1, Rule.prev 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
          · have := ans_false r [Rule.prev 2, Rule.prev 1] (fun s => getRel s 1 = 0 ∧ getRel s 2 = 0) (by simp [getRel]) (by intro s h; obtain ⟨ha, hb⟩ := h; simp [getRel] at ha hb; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', ha, hb]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h.2]; simp); simp [this] at h2
        · obtain rfl | rfl : i = 1 ∨ i = 2 := by (simp [WellFormed, wfAux] at hwf; omega)
          · have := ans_false r [Rule.prev 1, Rule.prev 2] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
          · have := ans_false r [Rule.prev 2, Rule.prev 2] (fun s => getRel s 2 = 0) (by simp [getRel]) (by intro s h; simp [getRel] at h; simp [UniformTemplate.round, evalRule, getRel, adj, maskOf_false', maskOf_false'', h]) (by intro s h; show Nat.testBit (getRel s 2) 0 = false; rw [show getRel s 2 = 0 from h]; simp); simp [this] at h2
  · simp at hlen

end PEqualNP.Outside.L_lib_7442

theorem PEqualNP.Outside.L_lib_7442 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2]
(PEqualNP.UniformTemplate.WellFormed 1 false T = true ∧
  (∀ n m : ℕ, 1 ≤ n → (PEqualNP.UniformTemplate.answer n 1 m T = true ↔ Even n)) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ L : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false L = true → L.length ≤ 2 →
    ¬ (∀ n : ℕ, 1 ≤ n → n ≤ 4 → (PEqualNP.UniformTemplate.answer n r 0 L = true ↔ Even n))))) := by
  refine ⟨by decide, fun n m hn => PEqualNP.Outside.L_lib_7442.part2 n m hn, ?_⟩
  intro r _ L hwf hlen hall
  have h1 := hall 1 (by norm_num) (by norm_num)
  have h2 := hall 2 (by norm_num) (by norm_num)
  refine PEqualNP.Outside.L_lib_7442.part3 r L hwf hlen ?_ ?_
  · simpa using h1
  · exact h2.mpr (by decide)
