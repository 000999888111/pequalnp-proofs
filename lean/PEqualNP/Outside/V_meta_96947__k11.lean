import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96947__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ofL : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 2 ^ 60 * ofL ds

def mm128 : ℕ := 2 ^ 128 - 1

def bop (d : Bool) (a b : ℕ) : ℕ := if d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.lor_comm, Nat.land_comm]

theorem bop_bit (d : Bool) (a b i : ℕ) :
    (bop d a b).testBit i = if d then (a.testBit i || b.testBit i) else (a.testBit i && b.testBit i) := by
  cases d <;> simp [bop]

theorem disjoint_add_eq_xor (x y : ℕ) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_xor, Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simpa [Nat.testBit_zero] using hb
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : ℕ) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

def canon (z lsb w : ℕ) : ℕ :=
  let wz := w &&& z
  if wz.testBit lsb then z - wz else wz

theorem canon_eq_xor (z lsb w : ℕ) :
    canon z lsb w = if (w &&& z).testBit lsb then (w &&& z) ^^^ z else w &&& z := by
  simp only [canon, and_sub_eq_xor]

theorem canon_and (z lsb w : ℕ) : canon z lsb w &&& z = canon z lsb w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [canon_eq_xor]
  split_ifs <;> simp only [Nat.testBit_and, Nat.testBit_xor] <;>
    cases w.testBit i <;> cases z.testBit i <;> simp

theorem canon_lt {z lsb L : ℕ} (hz : z < 2 ^ L) (w : ℕ) : canon z lsb w < 2 ^ L := by
  have h1 : w &&& z < 2 ^ L := Nat.lt_of_le_of_lt Nat.and_le_right hz
  rw [canon_eq_xor]
  split_ifs
  · exact Nat.xor_lt_two_pow h1 hz
  · exact h1

theorem canon_and_eq (z lsb w : ℕ) : canon z lsb (w &&& z) = canon z lsb w := by
  simp [canon_eq_xor]

theorem canon_xor (z lsb w : ℕ) (hl : z.testBit lsb = true) : canon z lsb (w ^^^ z) = canon z lsb w := by
  have hx : (w ^^^ z) &&& z = (w &&& z) ^^^ z := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases w.testBit i <;> cases z.testBit i <;> rfl
  have ht : ((w ^^^ z) &&& z).testBit lsb = !(w &&& z).testBit lsb := by
    rw [hx, Nat.testBit_xor, hl]; cases (w &&& z).testBit lsb <;> rfl
  have hzz : ((w &&& z) ^^^ z) ^^^ z = w &&& z := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]; cases (w &&& z).testBit i <;> cases z.testBit i <;> rfl
  rw [canon_eq_xor, canon_eq_xor, ht, hx]
  cases (w &&& z).testBit lsb <;> simp [hzz]

theorem canon_zero (z lsb : ℕ) : canon z lsb 0 = 0 := by
  simp [canon_eq_xor]

theorem canon_self (z lsb : ℕ) (hl : z.testBit lsb = true) : canon z lsb z = 0 := by
  simp [canon_eq_xor, hl]

theorem canon_idem (z lsb w : ℕ) (hl : z.testBit lsb = true) : canon z lsb (canon z lsb w) = canon z lsb w := by
  have he : (w &&& z) &&& z = w &&& z := by simp [Nat.and_assoc]
  have ea : ((w &&& z) ^^^ z) &&& z = (w &&& z) ^^^ z := by
    apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases w.testBit i <;> cases z.testBit i <;> rfl
  rw [canon_eq_xor, canon_eq_xor]
  by_cases h1 : (w &&& z).testBit lsb = true
  · have h2 : (((w &&& z) ^^^ z) &&& z).testBit lsb = false := by
      rw [ea, Nat.testBit_xor, h1, hl]; rfl
    rw [if_pos h1, h2, if_neg Bool.false_ne_true, ea]
  · rw [if_neg h1, he, if_neg h1]

theorem canon_sub {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true) (w : ℕ) :
    canon z2 lsb2 (canon z1 lsb1 w) = canon z2 lsb2 w := by
  have ha : (w &&& z1) &&& z2 = w &&& z2 := by
    rw [Nat.and_assoc, Nat.and_comm z1 z2, hsub]
  by_cases h1 : (w &&& z1).testBit lsb1 = true
  · have hcan : canon z1 lsb1 w = (w &&& z1) ^^^ z1 := by simp [canon_eq_xor, h1]
    have h2 : (((w &&& z1) ^^^ z1) &&& z2) = (w &&& z2) ^^^ z2 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun t => t.testBit i) hsub
      simp only [Nat.testBit_and] at hi
      simp only [Nat.testBit_and, Nat.testBit_xor]
      revert hi
      cases w.testBit i <;> cases z1.testBit i <;> cases z2.testBit i <;> decide
    rw [hcan, ← canon_and_eq z2 lsb2 ((w &&& z1) ^^^ z1), h2, canon_xor z2 lsb2 (w &&& z2) hl2, canon_and_eq]
  · have h1f : (w &&& z1).testBit lsb1 = false := Bool.eq_false_iff.2 h1
    have hcan : canon z1 lsb1 w = w &&& z1 := by simp [canon_eq_xor, h1f]
    rw [hcan, ← canon_and_eq z2 lsb2 (w &&& z1), ha, canon_and_eq]

theorem canon_eq_cases (z lsb w : ℕ) :
    w &&& z = canon z lsb w ∨ w &&& z = canon z lsb w ^^^ z := by
  rw [canon_eq_xor]
  split_ifs
  · right
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]; cases (w &&& z).testBit i <;> cases z.testBit i <;> simp
  · exact Or.inl rfl

theorem canon_bit_ne {z lsb w p q : ℕ} (hp : z.testBit p = true) (hq : z.testBit q = true) :
    ((canon z lsb w).testBit p != (canon z lsb w).testBit q) = (w.testBit p != w.testBit q) := by
  rw [canon_eq_xor]
  split_ifs <;> simp only [Nat.testBit_xor, Nat.testBit_and, hp, hq, Bool.and_true] <;>
    cases w.testBit p <;> cases w.testBit q <;> simp

def op4 (z lsb d a b : ℕ) : ℕ :=
  if d = 0 then canon z lsb (a &&& b)
  else if d = 1 then canon z lsb (a &&& (b ^^^ z))
  else if d = 2 then canon z lsb ((a ^^^ z) &&& b)
  else canon z lsb (a ||| b)

theorem op4_canon (z lsb d a b : ℕ) (hl : z.testBit lsb = true) :
    canon z lsb (op4 z lsb d a b) = op4 z lsb d a b := by
  unfold op4
  split_ifs <;> exact canon_idem z lsb _ hl

theorem op4_lt {z lsb L : ℕ} (hz : z < 2 ^ L) (d a b : ℕ) : op4 z lsb d a b < 2 ^ L := by
  unfold op4
  split_ifs <;> exact canon_lt hz _

theorem op4_and (z lsb d a b : ℕ) : op4 z lsb d a b &&& z = op4 z lsb d a b := by
  unfold op4; split_ifs <;> exact canon_and _ _ _

theorem op4_swap (z lsb d a b : ℕ) :
    ∃ d', d' < 4 ∧ op4 z lsb d a b = op4 z lsb d' b a := by
  rcases Nat.lt_trichotomy d 2 with h | rfl | h
  · by_cases hd : d = 0
    · subst hd; refine ⟨0, by omega, ?_⟩; simp [op4, Nat.and_comm]
    · have : d = 1 := by omega
      subst this; refine ⟨2, by omega, ?_⟩; simp [op4, Nat.and_comm]
  · refine ⟨1, by omega, ?_⟩; simp [op4, Nat.and_comm]
  · refine ⟨3, by omega, ?_⟩
    unfold op4
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), Nat.or_comm]

theorem op4_bop {z lsb : ℕ} (hl : z.testBit lsb = true) (f : Bool) (x y : ℕ) :
    ∃ d, d < 4 ∧ canon z lsb (bop f x y) = op4 z lsb d (canon z lsb x) (canon z lsb y) := by
  have hb0 : ∀ a b, bop false a b = a &&& b := fun a b => if_neg Bool.false_ne_true
  have hb1 : ∀ a b, bop true a b = a ||| b := fun a b => if_pos rfl
  set cx := canon z lsb x
  set cy := canon z lsb y
  rcases canon_eq_cases z lsb x with hx | hx <;> rcases canon_eq_cases z lsb y with hy | hy <;> cases f
  · refine ⟨0, by omega, ?_⟩
    rw [← canon_and_eq z lsb (bop false x y)]
    have e : bop false x y &&& z = cx &&& cy := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb0, Nat.testBit_and] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [e]; rfl
  · refine ⟨3, by omega, ?_⟩
    rw [← canon_and_eq z lsb (bop true x y)]
    have e : bop true x y &&& z = (cx ||| cy) &&& z := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb1, Nat.testBit_and, Nat.testBit_or] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [e, canon_and_eq]; unfold op4; simp
  · refine ⟨1, by omega, ?_⟩
    rw [← canon_and_eq z lsb (bop false x y)]
    have e : bop false x y &&& z = cx &&& (cy ^^^ z) := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb0, Nat.testBit_and, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [e]; unfold op4; simp
  · refine ⟨2, by omega, ?_⟩
    rw [← canon_xor z lsb _ hl]
    have e : (bop true x y ^^^ z) &&& z = (cx ^^^ z) &&& cy := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [← canon_and_eq z lsb (bop true x y ^^^ z), e]; unfold op4; simp
  · refine ⟨2, by omega, ?_⟩
    rw [← canon_and_eq z lsb (bop false x y)]
    have e : bop false x y &&& z = (cx ^^^ z) &&& cy := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb0, Nat.testBit_and, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [e]; unfold op4; simp
  · refine ⟨1, by omega, ?_⟩
    rw [← canon_xor z lsb _ hl]
    have e : (bop true x y ^^^ z) &&& z = cx &&& (cy ^^^ z) := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [← canon_and_eq z lsb (bop true x y ^^^ z), e]; unfold op4; simp
  · refine ⟨3, by omega, ?_⟩
    rw [← canon_xor z lsb _ hl]
    have e : (bop false x y ^^^ z) &&& z = (cx ||| cy) &&& z := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb0, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [← canon_and_eq z lsb (bop false x y ^^^ z), e, canon_and_eq]; unfold op4; simp
  · refine ⟨0, by omega, ?_⟩
    rw [← canon_xor z lsb _ hl]
    have e : (bop true x y ^^^ z) &&& z = cx &&& cy := by
      apply Nat.eq_of_testBit_eq; intro i
      have e1 := congrArg (fun t => t.testBit i) hx
      have e2 := congrArg (fun t => t.testBit i) hy
      simp only [hb1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at e1 e2 ⊢
      revert e1 e2
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> cases cx.testBit i <;> cases cy.testBit i <;> decide
    rw [← canon_and_eq z lsb (bop true x y ^^^ z), e]; rfl

theorem op4_triv {z lsb : ℕ} (hl : z.testBit lsb = true) (d a b : ℕ)
    (ha : canon z lsb a = a) (hb : canon z lsb b = b) (hc : a = 0 ∨ b = 0 ∨ a = b) :
    op4 z lsb d a b = 0 ∨ op4 z lsb d a b = a ∨ op4 z lsb d a b = b := by
  have haz : a &&& z = a := by rw [← ha]; exact canon_and z lsb a
  have hbz : b &&& z = b := by rw [← hb]; exact canon_and z lsb b
  rcases hc with rfl | rfl | rfl
  · by_cases hd0 : d = 0
    · left; subst hd0; simp [op4, canon_zero]
    · by_cases hd1 : d = 1
      · left; subst hd1; simp [op4, canon_zero]
      · by_cases hd2 : d = 2
        · right; right; subst hd2; simp only [op4, ite_false, ite_true]
          have : (0 ^^^ z) &&& b = b := by rw [Nat.zero_xor, Nat.and_comm]; exact hbz
          rw [this]; exact hb
        · right; right; simp only [op4, hd0, hd1, hd2, ite_false, Nat.zero_or]; exact hb
  · by_cases hd0 : d = 0
    · left; subst hd0; simp [op4, canon_zero]
    · by_cases hd1 : d = 1
      · right; left; subst hd1; simp only [op4, ite_false, ite_true]
        have : a &&& (0 ^^^ z) = a := by rw [Nat.zero_xor]; exact haz
        rw [this]; exact ha
      · by_cases hd2 : d = 2
        · left; subst hd2; simp [op4, canon_zero]
        · right; left; simp only [op4, hd0, hd1, hd2, ite_false, Nat.or_zero]; exact ha
  · by_cases hd0 : d = 0
    · right; left; subst hd0; simp [op4, Nat.and_self, ha]
    · by_cases hd1 : d = 1
      · left; subst hd1; unfold op4; simp
        have : a &&& (a ^^^ z) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun t => t.testBit i) haz
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
          revert hi; cases a.testBit i <;> cases z.testBit i <;> decide
        rw [this, canon_zero]
      · by_cases hd2 : d = 2
        · left; subst hd2; unfold op4; simp
          have : (a ^^^ z) &&& a = 0 := by
            apply Nat.eq_of_testBit_eq; intro i
            have hi := congrArg (fun t => t.testBit i) haz
            simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
            revert hi; cases a.testBit i <;> cases z.testBit i <;> decide
          rw [this, canon_zero]
        · right; left; simp [op4, hd0, hd1, hd2, Nat.or_self, ha]

theorem op4_proj {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (d a b : ℕ) :
    ∃ d', d' < 4 ∧ canon z2 lsb2 (op4 z1 lsb1 d a b) = op4 z2 lsb2 d' (canon z2 lsb2 a) (canon z2 lsb2 b) := by
  have hb0 : ∀ u v, bop false u v = u &&& v := fun u v => if_neg Bool.false_ne_true
  by_cases hd0 : d = 0
  · subst hd0; rw [op4, if_pos rfl, canon_sub hsub hl2]
    exact op4_bop hl2 false a b
  · by_cases hd1 : d = 1
    · subst hd1
      have h1 : op4 z1 lsb1 1 a b = canon z1 lsb1 (a &&& (b ^^^ z1)) := by unfold op4; simp
      rw [h1, canon_sub hsub hl2, ← canon_and_eq z2 lsb2 (a &&& (b ^^^ z1))]
      have e : (a &&& (b ^^^ z1)) &&& z2 = bop false a (b ^^^ z2) &&& z2 := by
        apply Nat.eq_of_testBit_eq; intro i
        have hi := congrArg (fun t => t.testBit i) hsub
        simp only [Nat.testBit_and] at hi
        simp only [hb0, Nat.testBit_and, Nat.testBit_xor]
        revert hi; cases a.testBit i <;> cases b.testBit i <;> cases z1.testBit i <;> cases z2.testBit i <;> decide
      rw [e, canon_and_eq]
      simpa [canon_xor z2 lsb2 b hl2] using op4_bop hl2 false a (b ^^^ z2)
    · by_cases hd2 : d = 2
      · subst hd2
        have h2 : op4 z1 lsb1 2 a b = canon z1 lsb1 ((a ^^^ z1) &&& b) := by unfold op4; simp
        rw [h2, canon_sub hsub hl2, ← canon_and_eq z2 lsb2 ((a ^^^ z1) &&& b)]
        have e : ((a ^^^ z1) &&& b) &&& z2 = bop false (a ^^^ z2) b &&& z2 := by
          apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun t => t.testBit i) hsub
          simp only [Nat.testBit_and] at hi
          simp only [hb0, Nat.testBit_and, Nat.testBit_xor]
          revert hi; cases a.testBit i <;> cases b.testBit i <;> cases z1.testBit i <;> cases z2.testBit i <;> decide
        rw [e, canon_and_eq]
        simpa [canon_xor z2 lsb2 a hl2] using op4_bop hl2 false (a ^^^ z2) b
      · have h3 : op4 z1 lsb1 d a b = canon z1 lsb1 (a ||| b) := by
          unfold op4; simp [hd0, hd1, hd2]
        rw [h3, canon_sub hsub hl2]
        exact op4_bop hl2 true a b

def RchF (z lsb T : ℕ) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨
      (∃ d a b, d < 4 ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ RchF z lsb T q (insert (op4 z lsb d a b) S))

theorem RchF.fin {z lsb T q : ℕ} {S : Set ℕ} (h : T ∈ S) : RchF z lsb T q S := by
  cases q with
  | zero => exact h
  | succ q => unfold RchF; exact Or.inl h

theorem RchF.two {z lsb T q : ℕ} {S : Set ℕ} (d a b : ℕ) (hd : d < 4) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (h : RchF z lsb T q (insert (op4 z lsb d a b) S)) : RchF z lsb T (q + 1) S := by
  unfold RchF; exact Or.inr ⟨d, a, b, hd, hab, ha, hb, h⟩

theorem RchF.rec' {z lsb T : ℕ} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h2 : ∀ q S d a b, d < 4 → a ≠ b → a ∈ S → b ∈ S → RchF z lsb T q (insert (op4 z lsb d a b) S) →
      M q (insert (op4 z lsb d a b) S) → M (q + 1) S) :
    ∀ q S, RchF z lsb T q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold RchF at h
    rcases h with h | ⟨d, a, b, hd, hab, ha, hb, h⟩
    · exact h0 _ S h
    · exact h2 q S d a b hd hab ha hb h (ih _ h)

theorem RchF.mono {z lsb T q : ℕ} {S : Set ℕ} (h : RchF z lsb T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → RchF z lsb T q' S' := by
  refine RchF.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → RchF z lsb T q' S')
    ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S d a b hd hab ha hb _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .two d a b hd hab (hS ha) (hS hb) (ih (by omega) (Set.insert_subset_insert hS))

def FrF (z lsb T : ℕ) : ℕ → Finset ℕ → Prop
  | 0, S => S = {T}
  | k + 1, S => ∃ d a b U, d < 4 ∧ a ≠ b ∧ S = insert a (insert b U) ∧
      FrF z lsb T k (insert (op4 z lsb d a b) U)

theorem FrF.last {z lsb T : ℕ} : FrF z lsb T 0 {T} := rfl

theorem FrF.two {z lsb T k : ℕ} {U : Finset ℕ} (d a b : ℕ) (hd : d < 4) (hab : a ≠ b)
    (h : FrF z lsb T k (insert (op4 z lsb d a b) U)) : FrF z lsb T (k + 1) (insert a (insert b U)) := by
  unfold FrF; exact ⟨d, a, b, U, hd, hab, rfl, h⟩

theorem FrF.rec' {z lsb T : ℕ} {M : ℕ → Finset ℕ → Prop}
    (h0 : M 0 {T})
    (h2 : ∀ k U d a b, d < 4 → a ≠ b → FrF z lsb T k (insert (op4 z lsb d a b) U) →
      M k (insert (op4 z lsb d a b) U) → M (k + 1) (insert a (insert b U))) :
    ∀ k S, FrF z lsb T k S → M k S := by
  intro k
  induction k with
  | zero => intro S h; unfold FrF at h; subst h; exact h0
  | succ k ih =>
    intro S h
    unfold FrF at h
    rcases h with ⟨d, a, b, U, hd, hab, rfl, h⟩
    exact h2 k U d a b hd hab h (ih _ h)

theorem FrF.rch {z lsb T k : ℕ} {S : Finset ℕ} (h : FrF z lsb T k S) :
    RchF z lsb T k (S : Set ℕ) := by
  refine FrF.rec' (M := fun k S => RchF z lsb T k (S : Set ℕ)) ?_ ?_ k S h
  · exact .fin (by simp)
  · intro k U d a b hd hab _ ih
    refine .two d a b hd hab (by simp) (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem RchF.fr {z lsb T q : ℕ} {S : Set ℕ} (h : RchF z lsb T q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ FrF z lsb T k S0 := by
  refine RchF.rec' (M := fun q S => ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ FrF z lsb T k S0)
    ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, {T}, by simpa using h, .last⟩
  · intro q S d a b hd hab ha hb _ ih
    obtain ⟨k, hk, S1, hS1, hF⟩ := ih
    by_cases hv : op4 z lsb d a b ∈ S1
    · refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op4 z lsb d a b))), ?_,
        .two d a b hd hab (by rwa [Finset.insert_erase hv])⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, S1, ?_, hF⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl0 (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0}

theorem mem_Cl0 {x : ℕ} {S : Finset ℕ} : x ∈ Cl0 S ↔ x ∈ S ∨ x = 0 := Iff.rfl

theorem freshF {z lsb T k d a b : ℕ} {U : Finset ℕ} (hd : d < 4) (hab : a ≠ b)
    (hm : ∀ q < k + 1, ¬ RchF z lsb T q (Cl0 (insert a (insert b U))))
    (hF : FrF z lsb T k (insert (op4 z lsb d a b) U)) :
    op4 z lsb d a b ∉ Cl0 (insert a (insert b U)) ∧
      ∀ q < k, ¬ RchF z lsb T q (Cl0 (insert (op4 z lsb d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (by simp [hx])
  · intro q hq hr
    refine hm (q + 1) (by omega) (.two d a b hd hab (Or.inl (by simp)) (Or.inl (by simp)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl0, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl0, Finset.mem_insert]
    tauto

theorem frF_size {z lsb T : ℕ} : ∀ {k : ℕ} {S : Finset ℕ}, FrF z lsb T k S →
    (∀ q < k, ¬ RchF z lsb T q (Cl0 S)) → S.card ≤ k + 1 := by
  intro k S h
  refine FrF.rec' (M := fun k S => (∀ q < k, ¬ RchF z lsb T q (Cl0 S)) → S.card ≤ k + 1) ?_ ?_ k S h
  · intro _; simp
  · intro k U d a b hd hab hF ih hm
    obtain ⟨hv, hm'⟩ := freshF hd hab hm hF
    have h1 := ih hm'
    have hvU : op4 z lsb d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

def covF : List ℕ → ℕ → ℕ → Bool
  | [], o, t0 => decide (o = 0) || decide (t0 = 0)
  | w :: l, o, t0 =>
    if decide (o = 0) || decide (t0 = 0) then true
    else
      let ow := o &&& w
      let tw := t0 &&& w
      covF l ow tw && covF l (o - ow) (t0 - tw)

theorem ex_testBit_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  cases hbi : n.testBit i
  · rfl
  · exact absurd ⟨i, hbi⟩ h

theorem covF_ok : ∀ (l : List ℕ) (o t0 : ℕ), o < 2 ^ 128 → t0 < 2 ^ 128 →
    (∀ p q, o.testBit p = true → t0.testBit q = true → ∃ w ∈ l, w.testBit p ≠ w.testBit q) →
    covF l o t0 = true
  | [], o, t0, _, _, h => by
    unfold covF
    by_cases ho : o = 0
    · simp [ho]
    · by_cases ht : t0 = 0
      · simp [ht]
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, ho128, ht128, h => by
    unfold covF
    split_ifs
    · rfl
    · simp only [Bool.and_eq_true]
      have sub_eq : ∀ u : ℕ, u < 2 ^ 128 → u - (u &&& w) = u &&& (w ^^^ mm128) := by
        intro u hu128
        rw [Nat.and_comm u w, and_sub_eq_xor w u]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_xor]
        by_cases hi : i < 128
        · have hm : mm128.testBit i = true := by
            unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
          rw [hm]; cases w.testBit i <;> cases u.testBit i <;> rfl
        · have hu : u.testBit i = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu128 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hu]
      constructor
      · refine covF_ok l (o &&& w) (t0 &&& w)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ho128)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ht128) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hne⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hp.2, hq.2] at hne; exact absurd rfl hne
        · exact ⟨w', hw', hne⟩
      · rw [sub_eq o ho128, sub_eq t0 ht128]
        refine covF_ok l (o &&& (w ^^^ mm128)) (t0 &&& (w ^^^ mm128))
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ ho128)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ ht128) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hp hq
        have hp128 : p < 128 := Nat.lt_of_not_le fun hpge => by
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho128 (Nat.pow_le_pow_right (by omega) hpge))
          rw [hp.1] at this; exact absurd this (by decide)
        have hq128 : q < 128 := Nat.lt_of_not_le fun hqge => by
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ht128 (Nat.pow_le_pow_right (by omega) hqge))
          rw [hq.1] at this; exact absurd this (by decide)
        have hmp : mm128.testBit p = true := by
          unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hp128]
        have hmq : mm128.testBit q = true := by
          unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hq128]
        have hwp : w.testBit p = false := by
          have hp2 := hp.2; rw [hmp] at hp2; revert hp2; cases w.testBit p <;> decide
        have hwq : w.testBit q = false := by
          have hq2 := hq.2; rw [hmq] at hq2; revert hq2; cases w.testBit q <;> decide
        obtain ⟨w', hw', hne⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hwp, hwq] at hne; exact absurd rfl hne
        · exact ⟨w', hw', hne⟩

theorem frF_sep {z lsb T1 T0 : ℕ} (hz128 : z < 2 ^ 128)
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      z.testBit p = true ∧ z.testBit q = true ∧ (canon z lsb T1).testBit p ≠ (canon z lsb T1).testBit q) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrF z lsb (canon z lsb T1) k S →
      ∀ p q, T1.testBit p = true → T0.testBit q = true → ∃ w ∈ S, w.testBit p ≠ w.testBit q := by
  intro k S hF
  refine FrF.rec' (M := fun k S => ∀ p q, T1.testBit p = true → T0.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q) ?_ ?_ k S hF
  · intro p q hp hq
    exact ⟨canon z lsb T1, Finset.mem_singleton_self _, (h10 p q hp hq).2.2⟩
  · intro k U d a b hd _ _ ih p q hp hq
    obtain ⟨w, hw, hne⟩ := ih p q hp hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases ha : a.testBit p ≠ a.testBit q
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, fun hb => hne ?_⟩
        have hzp := (h10 p q hp hq).1
        have hzq := (h10 p q hp hq).2.1
        have ea : a.testBit p = a.testBit q := Decidable.not_not.1 ha
        have ebit : ∀ u, (canon z lsb u).testBit p = (canon z lsb u).testBit q ↔ u.testBit p = u.testBit q := by
          intro u
          have := canon_bit_ne (z := z) (lsb := lsb) (w := u) hzp hzq
          revert this
          cases (canon z lsb u).testBit p <;> cases (canon z lsb u).testBit q <;>
            cases u.testBit p <;> cases u.testBit q <;> decide
        unfold op4
        split_ifs <;> rw [ebit] <;> simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hzp, hzq, ea, hb]
    · exact ⟨w, by simp [hw], hne⟩

def ImF (z lsb : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun w => canon z lsb w

theorem mem_ClImF {z lsb x : ℕ} {S : Finset ℕ} :
    x ∈ Cl0 (ImF z lsb S) ↔ (∃ w ∈ S, canon z lsb w = x) ∨ x = 0 := by
  simp [mem_Cl0, ImF]

theorem cstz_canon_iff {z lsb w : ℕ} (hl : z.testBit lsb = true) :
    canon z lsb w = 0 ↔ w &&& z = 0 ∨ w &&& z = z := by
  constructor
  · intro h
    rcases canon_eq_cases z lsb w with e | e
    · left; rw [e, h]
    · right; rw [e, h, Nat.zero_xor]
  · intro h
    rcases h with h | h
    · rw [← canon_and_eq z lsb w, h, canon_zero]
    · rw [← canon_and_eq z lsb w, h, canon_self z lsb hl]

def cstz (z w : ℕ) : Bool :=
  let x := w &&& z
  decide (x = 0) || decide (x = z)

theorem cstz_op4 {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (d a b : ℕ) (ha : cstz z2 a = true) :
    canon z2 lsb2 (op4 z1 lsb1 d a b) = 0 ∨
      canon z2 lsb2 (op4 z1 lsb1 d a b) = canon z2 lsb2 b := by
  obtain ⟨d', _, heq⟩ := op4_proj (z1 := z1) (lsb1 := lsb1) hsub hl2 d a b
  rw [heq]
  have hca : canon z2 lsb2 a = 0 := by
    rw [cstz_canon_iff hl2]
    simpa [cstz] using ha
  rw [hca]
  rcases op4_triv hl2 d' 0 (canon z2 lsb2 b) (canon_zero z2 lsb2) (canon_idem z2 lsb2 b hl2) (Or.inl rfl)
    with h | h | h
  · left; exact h
  · left; exact h
  · right; exact h

theorem cstz_op4_2 {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (d a b : ℕ) (ha : cstz z2 a = true) (hb : cstz z2 b = true) :
    cstz z2 (op4 z1 lsb1 d a b) = true := by
  rw [cstz, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← cstz_canon_iff hl2]
  rcases cstz_op4 hsub hl2 d a b ha with h | h
  · exact h
  · rw [h, cstz_canon_iff hl2]; simpa [cstz] using hb

theorem card_ins_le (z x : ℕ) (U : Finset ℕ) :
    ((insert x U).filter fun w => cstz z w = true).card ≤
      (U.filter fun w => cstz z w = true).card + (if cstz z x = true then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · omega

theorem card_ins_nc (z x : ℕ) (U : Finset ℕ) (h : cstz z x = false) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card := by
  rw [Finset.filter_insert]; simp [h]

theorem card_ins_c (z x : ℕ) (U : Finset ℕ) (h : cstz z x = true) (hx : x ∉ U) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card + 1 := by
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hx])]

theorem card_mono_ins (z x : ℕ) (U : Finset ℕ) :
    (U.filter fun w => cstz z w = true).card ≤ ((insert x U).filter fun w => cstz z w = true).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))

theorem projF {z1 lsb1 T z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (hTz : canon z2 lsb2 T ≠ 0) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrF z1 lsb1 T k S → (∀ q < k, ¬ RchF z1 lsb1 T q (Cl0 S)) →
      ∃ q, q + (S.filter fun w => cstz z2 w = true).card ≤ k ∧
        RchF z2 lsb2 (canon z2 lsb2 T) q (Cl0 (ImF z2 lsb2 S)) := by
  intro k S h hmin
  refine FrF.rec' (M := fun k S => (∀ q < k, ¬ RchF z1 lsb1 T q (Cl0 S)) →
    ∃ q, q + (S.filter fun w => cstz z2 w = true).card ≤ k ∧
      RchF z2 lsb2 (canon z2 lsb2 T) q (Cl0 (ImF z2 lsb2 S))) ?_ ?_ k S h hmin
  · intro _
    refine ⟨0, ?_, .fin (mem_ClImF.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z2 T = false := by
      cases h : cstz z2 T
      · rfl
      · exfalso; apply hTz; rw [cstz_canon_iff hl2]; simpa [cstz] using h
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k U d a b hd hab hF ih hm
    obtain ⟨hv, hm'⟩ := freshF hd hab hm hF
    have hvU : op4 z1 lsb1 d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih hm'
    have hS : ∀ w ∈ insert (op4 z1 lsb1 d a b) U,
        canon z2 lsb2 w ∈ Cl0 (ImF z2 lsb2 (insert a (insert b U))) ∨ w = op4 z1 lsb1 d a b := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_ClImF.2 (Or.inl ⟨w, by simp [hw], rfl⟩))
    by_cases hc : cstz z2 a = true ∨ cstz z2 b = true
    · have hvin : canon z2 lsb2 (op4 z1 lsb1 d a b) ∈ Cl0 (ImF z2 lsb2 (insert a (insert b U))) := by
        rcases hc with hca | hcb
        · rcases cstz_op4 hsub hl2 d a b hca with e | e
          · exact Or.inr e
          · rw [e]; exact mem_ClImF.2 (Or.inl ⟨b, by simp, rfl⟩)
        · obtain ⟨d', _, eop⟩ := op4_swap z1 lsb1 d a b
          rw [eop]
          rcases cstz_op4 hsub hl2 d' b a hcb with e | e
          · exact Or.inr e
          · rw [e]; exact mem_ClImF.2 (Or.inl ⟨a, by simp, rfl⟩)
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z2 a (insert b U)
        have h2 := card_ins_le z2 b U
        by_cases hcv : cstz z2 (op4 z1 lsb1 d a b) = true
        · rw [card_ins_c z2 _ U hcv hvU] at hq
          split_ifs at h1 h2 <;> omega
        · simp only [Bool.not_eq_true] at hcv
          rw [card_ins_nc z2 _ U hcv] at hq
          rcases hc with hca | hcb
          · by_cases hcb : cstz z2 b = true
            · exact absurd (cstz_op4_2 hsub hl2 d a b hca hcb) (by rw [hcv]; simp)
            · rw [if_pos hca] at h1; rw [if_neg hcb] at h2; omega
          · by_cases hca : cstz z2 a = true
            · exact absurd (cstz_op4_2 hsub hl2 d a b hca hcb) (by rw [hcv]; simp)
            · rw [if_neg hca] at h1; rw [if_pos hcb] at h2; omega
      · intro x hx
        rcases mem_ClImF.1 hx with ⟨w, hw, rfl⟩ | h0
        · rcases hS w hw with h | rfl
          · exact h
          · exact hvin
        · exact Or.inr h0
    · push Not at hc
      simp only [Bool.not_eq_true] at hc
      by_cases heqc : canon z2 lsb2 a = canon z2 lsb2 b
      · have ha0 : canon z2 lsb2 a ≠ 0 := by rw [Ne, cstz_canon_iff hl2]; simpa [cstz] using hc.1
        obtain ⟨d', _, eop⟩ := op4_proj (z1 := z1) (lsb1 := lsb1) hsub hl2 d a b
        have hvin : canon z2 lsb2 (op4 z1 lsb1 d a b) ∈ Cl0 (ImF z2 lsb2 (insert a (insert b U))) := by
          rw [eop]
          rcases op4_triv hl2 d' (canon z2 lsb2 a) (canon z2 lsb2 b)
              (canon_idem z2 lsb2 a hl2) (canon_idem z2 lsb2 b hl2) (Or.inr (Or.inr heqc))
            with h | h | h
          · exact Or.inr h
          · rw [h]; exact mem_ClImF.2 (Or.inl ⟨a, by simp, rfl⟩)
          · rw [h]; exact mem_ClImF.2 (Or.inl ⟨b, by simp, rfl⟩)
        refine ⟨q, ?_, hr.mono le_rfl ?_⟩
        · have e1 : ((insert a (insert b U)).filter fun w => cstz z2 w = true).card =
              (U.filter fun w => cstz z2 w = true).card := by
            rw [card_ins_nc z2 a _ hc.1, card_ins_nc z2 b _ hc.2]
          rw [e1]
          have := card_mono_ins z2 (op4 z1 lsb1 d a b) U
          omega
        · intro x hx
          rcases mem_ClImF.1 hx with ⟨w, hw, rfl⟩ | h0
          · rcases hS w hw with h | rfl
            · exact h
            · exact hvin
          · exact Or.inr h0
      · obtain ⟨d', hd', eop⟩ := op4_proj (z1 := z1) (lsb1 := lsb1) hsub hl2 d a b
        refine ⟨q + 1, ?_, ?_⟩
        · have e1 : ((insert a (insert b U)).filter fun w => cstz z2 w = true).card =
              (U.filter fun w => cstz z2 w = true).card := by
            rw [card_ins_nc z2 a _ hc.1, card_ins_nc z2 b _ hc.2]
          rw [e1]
          have := card_mono_ins z2 (op4 z1 lsb1 d a b) U
          omega
        · refine .two d' (canon z2 lsb2 a) (canon z2 lsb2 b) hd' heqc
            (mem_ClImF.2 (Or.inl ⟨a, by simp, rfl⟩)) (mem_ClImF.2 (Or.inl ⟨b, by simp, rfl⟩))
            (hr.mono le_rfl ?_)
          intro x hx
          rcases mem_ClImF.1 hx with ⟨w, hw, rfl⟩ | h0
          · rcases hS w hw with h | rfl
            · exact Set.mem_insert_iff.2 (Or.inr h)
            · exact Set.mem_insert_iff.2 (Or.inl eop)
          · exact Set.mem_insert_iff.2 (Or.inr (Or.inr h0))

section S
variable (z0 lsb0 T T1 T0 : ℕ) (R : List ((ℕ × ℕ) × ℕ))

def nw (v : ℕ) (l : List ℕ) : Bool :=
  !(decide (v = 0)) && !(l.any fun x => decide (x = v))

def rmv (a b : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => !(decide (x = a)) && !(decide (x = b))

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => decide (x = T)
  | _ => false

def klt (d a b d' a' b' : ℕ) : Bool :=
  decide (a < a') || (decide (a = a') && (decide (b < b') || (decide (b = b') && decide (d < d'))))

def alw (pr : ℕ × ℕ × ℕ × ℕ) (d a b : ℕ) : Bool :=
  decide (pr.1 = 0) || decide (a = pr.1) || decide (b = pr.1) || klt pr.2.1 pr.2.2.1 pr.2.2.2 d a b

def trivz (rz v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& rz
  let vzc := rz - vz
  decide (vz = 0) || decide (vz = rz) || l.any fun w =>
    let wz := w &&& rz
    decide (wz = vz) || decide (wz = vzc)

def upd (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  (R.zip nz).map fun e => if trivz e.1.1.1 v l = true then e.2 else e.2 + 1

def czc (rz : ℕ) (l : List ℕ) : ℕ := l.countP fun w => cstz rz w

def bok (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  (R.zip nz).all fun e => decide (e.1.2 + czc e.1.1.1 l ≤ e.2 + k)

def mkB (d a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (k : ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let v := op4 z0 lsb0 d a b
  if (nw v l && alw pr d a b) = true then
    let r := rmv a b l
    let p2 := (v, d, a, b)
    let n2 := upd R v l nz
    ([v :: r, v :: a :: r, v :: b :: r, v :: a :: b :: r].filter fun c => decide (c.length ≤ k + 1)).map
      fun c => (c, p2, n2)
  else []

def kids (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => l.flatMap fun b =>
    if a < b then
      mkB z0 lsb0 R 0 a b l pr nz k ++ mkB z0 lsb0 R 1 a b l pr nz k ++
        mkB z0 lsb0 R 2 a b l pr nz k ++ mkB z0 lsb0 R 3 a b l pr nz k
    else []

def prn (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  decide (k + 2 < l.length) || !(covF l T1 T0) || !(bok R (k + 1) l nz)

def srch (k : ℕ) : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun l _ _ => !(isT T l))
    (fun k Rec l pr nz => prn T1 T0 R k l nz ||
      (kids z0 lsb0 R k l pr nz).all fun e => Rec e.1 e.2.1 e.2.2) k

def sJ (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  srch z0 lsb0 T T1 T0 R j.1 j.2.1 j.2.2.1 j.2.2.2

def ex1 (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match j with
  | (0, l, pr, nz) => [(0, l, pr, nz)]
  | (k + 1, l, pr, nz) => if prn T1 T0 R k l nz = true then [] else
      (kids z0 lsb0 R k l pr nz).map fun e => (k, e.1, e.2.1, e.2.2)

def exN : ℕ → List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, J => J
  | d + 1, J => exN d (J.flatMap (ex1 z0 lsb0 T1 T0 R))

end S

def pcs {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | s :: ss, l => l.take s :: pcs ss (l.drop s)

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (subs l).flatMap fun x => [x, a :: x]

def jobs0 (R : List ((ℕ × ℕ) × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs b).flatMap fun l => (List.range L).map fun k =>
    (k, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

theorem filter_subs (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := filter_subs p l
    simp only [subs, List.mem_flatMap]
    refine ⟨l.filter p, ih, ?_⟩
    by_cases h : p a = true
    · simp [List.filter_cons, h]
    · simp [List.filter_cons, h]

theorem all_pcs {α : Type} (f : α → Bool) : ∀ (ss : List ℕ) (l : List α), l.length ≤ ss.sum →
    (∀ i < ss.length, ((pcs ss l).getD i []).all f = true) → l.all f = true
  | [], l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | s :: ss, l, h, hp => by
    rw [← List.take_append_drop s l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa [pcs] using hp 0 (by simp), all_pcs f ss (l.drop s) ?_ ?_⟩
    · simp only [List.sum_cons, List.length_drop] at h ⊢; omega
    · intro i hi
      simpa [pcs] using hp (i + 1) (by simp; omega)

theorem exN_ok {z0 lsb0 T T1 T0 : ℕ} {R : List ((ℕ × ℕ) × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
    (exN z0 lsb0 T1 T0 R d J).all (sJ z0 lsb0 T T1 T0 R) = true → J.all (sJ z0 lsb0 T T1 T0 R) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro j hj
    have h2 : (ex1 z0 lsb0 T1 T0 R j).all (sJ z0 lsb0 T T1 T0 R) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact h1 x (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    obtain ⟨k, l, pr, nz⟩ := j
    cases k with
    | zero => simpa [ex1] using h2
    | succ k =>
      show srch z0 lsb0 T T1 T0 R (k + 1) l pr nz = true
      have e : srch z0 lsb0 T T1 T0 R (k + 1) l pr nz = (prn T1 T0 R k l nz ||
          (kids z0 lsb0 R k l pr nz).all fun e => srch z0 lsb0 T T1 T0 R k e.1 e.2.1 e.2.2) := rfl
      rw [e]
      by_cases hp : prn T1 T0 R k l nz = true
      · simp [hp]
      · simp only [ex1, hp, Bool.false_eq_true, if_false, List.all_map] at h2
        have h3 : (kids z0 lsb0 R k l pr nz).all
            (fun e => srch z0 lsb0 T T1 T0 R k e.1 e.2.1 e.2.2) = true := by
          simpa [Function.comp_def, sJ] using h2
        simp [h3]

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, List.mem_filter]

theorem nw_ok {v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl0 S) :
    nw v l = true := by
  simp only [mem_Cl0, not_or] at h
  obtain ⟨h1, h2⟩ := h
  have h4 : (l.any fun x => decide (x = v)) = false := by
    rw [List.any_eq_false]
    intro x hx e
    simp only [decide_eq_true_eq] at e
    subst e
    exact h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp [nw, h2, h4]

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem mem_mkB {z0 lsb0 k d a b : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a < b) (hd : d < 4)
    (hnw : nw (op4 z0 lsb0 d a b) l = true) (hal : alw pr d a b = true) :
    ∀ c ∈ [op4 z0 lsb0 d a b :: rmv a b l, op4 z0 lsb0 d a b :: a :: rmv a b l,
      op4 z0 lsb0 d a b :: b :: rmv a b l, op4 z0 lsb0 d a b :: a :: b :: rmv a b l],
      c.length ≤ k + 1 →
      (c, (op4 z0 lsb0 d a b, d, a, b), upd R (op4 z0 lsb0 d a b) l nz) ∈ kids z0 lsb0 R k l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, b, hb, ?_⟩
  rw [if_pos hlt]
  have hm : (c, (op4 z0 lsb0 d a b, d, a, b), upd R (op4 z0 lsb0 d a b) l nz) ∈
      mkB z0 lsb0 R d a b l pr nz k := by
    simp only [mkB, hnw, hal, Bool.and_self, ite_true, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq, true_and, and_true]
    refine ⟨c, ⟨?_, hlen⟩, rfl⟩
    simpa using hc
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · simp [hm]
  · simp [hm]
  · simp [hm]
  · simp [hm]

theorem pick2 {l : List ℕ} {U : Finset ℕ} {a b v : ℕ} {P : List ℕ → Prop} (hab : a ≠ b) (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U) (hv : v ∉ l)
    (h1 : P (v :: rmv a b l)) (h2 : P (v :: a :: rmv a b l)) (h3 : P (v :: b :: rmv a b l))
    (h4 : P (v :: a :: b :: rmv a b l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ P c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hb : b ∈ l := (hS b).2 (Or.inr (Or.inl rfl))
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvb : v ≠ b := fun e => hv (e ▸ hb)
  have hvr : v ∉ rmv a b l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a b l := fun h => (mem_rmv.1 h).2.1 rfl
  have hbr : b ∉ rmv a b l := fun h => (mem_rmv.1 h).2.2 rfl
  have hr : (rmv a b l).Nodup := hl.filter _
  by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
  · refine ⟨_, ?_, ?_, h4⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hva, hvb, hvr⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hab, har⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h3⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hvb, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]

def StF (z0 lsb0 : ℕ) (S S' : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ U, S = insert a (insert b U) ∧ S' = insert (op4 z0 lsb0 d a b) U ∧ d < 4 ∧ a < b

def FMvF (z0 lsb0 T k : ℕ) (S : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ S', StF z0 lsb0 S S' d a b ∧ FrF z0 lsb0 T k S'

theorem frF_fm {z0 lsb0 T k : ℕ} {S : Finset ℕ} (h : FrF z0 lsb0 T (k + 1) S) :
    ∃ d a b, FMvF z0 lsb0 T k S d a b := by
  unfold FrF at h
  rcases h with ⟨d, a, b, U, hd, hab, rfl, h⟩
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨d, a, b, insert (op4 z0 lsb0 d a b) U, ⟨U, rfl, rfl, hd, hlt⟩, h⟩
  · obtain ⟨d', hd', heq⟩ := op4_swap z0 lsb0 d a b
    exact ⟨d', b, a, insert (op4 z0 lsb0 d' b a) U, ⟨U, Finset.insert_comm _ _ _, rfl, hd', hlt⟩,
      by rw [← heq]; exact h⟩

theorem fm_frF {z0 lsb0 T k : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMvF z0 lsb0 T k S d a b) :
    FrF z0 lsb0 T (k + 1) S := by
  obtain ⟨S', ⟨U, rfl, rfl, hd, hab⟩, hF⟩ := h
  exact FrF.two d a b hd (by omega) hF

theorem stF_swap {z0 lsb0 : ℕ} {S S1 S2 : Finset ℕ} {d1 a1 b1 d2 a2 b2 : ℕ}
    (h1 : StF z0 lsb0 S S1 d1 a1 b1) (h2 : StF z0 lsb0 S1 S2 d2 a2 b2)
    (ha : a2 ≠ op4 z0 lsb0 d1 a1 b1) (hb : b2 ≠ op4 z0 lsb0 d1 a1 b1) :
    ∃ S1', StF z0 lsb0 S S1' d2 a2 b2 ∧ StF z0 lsb0 S1' S2 d1 a1 b1 := by
  classical
  obtain ⟨U1, hS, hS1, hc1d, hc1ab⟩ := h1
  obtain ⟨U2, hS1', hS2, hc2d, hc2ab⟩ := h2
  generalize hv1 : op4 z0 lsb0 d1 a1 b1 = v1 at hS1 ha hb
  generalize hv2 : op4 z0 lsb0 d2 a2 b2 = v2 at hS2
  have mS : ∀ x, x ∈ S ↔ x = a1 ∨ x = b1 ∨ x ∈ U1 := fun x => by rw [hS]; simp
  have mS1 : ∀ x, x ∈ S1 ↔ x = v1 ∨ x ∈ U1 := fun x => by rw [hS1]; simp
  have mS1' : ∀ x, x ∈ S1 ↔ x = a2 ∨ x = b2 ∨ x ∈ U2 := fun x => by rw [hS1']; simp
  have mS2 : ∀ x, x ∈ S2 ↔ x = v2 ∨ x ∈ U2 := fun x => by rw [hS2]; simp
  have ha2S : a2 ∈ S := by
    have h := (mS1' a2).2 (Or.inl rfl)
    rcases (mS1 a2).1 h with h | h
    · exact absurd h ha
    · exact (mS a2).2 (Or.inr (Or.inr h))
  have hb2S : b2 ∈ S := by
    have h := (mS1' b2).2 (Or.inr (Or.inl rfl))
    rcases (mS1 b2).1 h with h | h
    · exact absurd h hb
    · exact (mS b2).2 (Or.inr (Or.inr h))
  have hv1U2 : v1 ∈ U2 := by
    rcases (mS1' v1).1 ((mS1 v1).2 (Or.inl rfl)) with h | h | h
    · exact absurd h.symm ha
    · exact absurd h.symm hb
    · exact h
  let U2' : Finset ℕ := S.filter (fun x => x ≠ a2 ∧ x ≠ b2) ∪
    ({a2, b2} : Finset ℕ).filter (fun x => x = a1 ∨ x = b1 ∨ x ∈ S2)
  let U1' : Finset ℕ := (insert v2 U2').filter (fun x => x ≠ a1 ∧ x ≠ b1) ∪
    ({a1, b1} : Finset ℕ).filter (fun x => x ∈ S2)
  have mU2' : ∀ x, x ∈ U2' ↔ (x ∈ S ∧ x ≠ a2 ∧ x ≠ b2) ∨ ((x = a2 ∨ x = b2) ∧ (x = a1 ∨ x = b1 ∨ x ∈ S2)) := by
    intro x; simp [U2']
  have mU1' : ∀ x, x ∈ U1' ↔ ((x = v2 ∨ x ∈ U2') ∧ x ≠ a1 ∧ x ≠ b1) ∨ ((x = a1 ∨ x = b1) ∧ x ∈ S2) := by
    intro x; simp [U1']
  have ha1 : a1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : a1 = a2 ∨ a1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS a1).2 (Or.inl rfl), h.1, h.2⟩)
  have hb1 : b1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : b1 = a2 ∨ b1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inl rfl)⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS b1).2 (Or.inr (Or.inl rfl)), h.1, h.2⟩)
  refine ⟨insert v2 U2', ⟨U2', ?_, by rw [hv2], hc2d, hc2ab⟩, ⟨U1', ?_, ?_, hc1d, hc1ab⟩⟩
  · ext x
    rw [Finset.mem_insert, Finset.mem_insert, mU2']
    constructor
    · intro hx
      by_cases h1 : x = a2
      · exact Or.inl h1
      · by_cases h2 : x = b2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha2S
      · exact hb2S
      · exact hx
      · exact ha2S
      · exact hb2S
  · ext x
    rw [show x ∈ insert a1 (insert b1 U1') ↔ x = a1 ∨ x = b1 ∨ x ∈ U1' by simp, mU1']
    constructor
    · intro hx
      by_cases h1 : x = a1
      · exact Or.inl h1
      · by_cases h2 : x = b1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨(Finset.mem_insert.1 hx), h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha1
      · exact hb1
      · exact Finset.mem_insert.2 hx
      · exact ha1
      · exact hb1
  · ext x
    rw [hv1, Finset.mem_insert, mU1']
    constructor
    · intro hx
      by_cases hx1 : x = v1
      · exact Or.inl hx1
      · right
        by_cases hab : x = a1 ∨ x = b1
        · exact Or.inr ⟨hab, hx⟩
        · push Not at hab
          refine Or.inl ⟨?_, hab.1, hab.2⟩
          rcases (mS2 x).1 hx with hx' | hx'
          · exact Or.inl hx'
          · right
            rw [mU2']
            have hxS1 : x ∈ S1 := (mS1' x).2 (Or.inr (Or.inr hx'))
            have hxU1 : x ∈ U1 := ((mS1 x).1 hxS1).resolve_left hx1
            have hxS : x ∈ S := (mS x).2 (Or.inr (Or.inr hxU1))
            by_cases h2 : x = a2 ∨ x = b2
            · exact Or.inr ⟨h2, Or.inr (Or.inr hx)⟩
            · push Not at h2
              exact Or.inl ⟨hxS, h2.1, h2.2⟩
    · rintro (rfl | ⟨⟨rfl | hx, h1, h2⟩ | ⟨_, hx⟩⟩)
      · exact (mS2 _).2 (Or.inr hv1U2)
      · exact (mS2 _).2 (Or.inl rfl)
      · rw [mU2'] at hx
        rcases hx with ⟨hxS, h3, h4⟩ | ⟨_, hx⟩
        · rcases (mS x).1 hxS with rfl | rfl | hxU1
          · exact absurd rfl h1
          · exact absurd rfl h2
          · have hxS1 : x ∈ S1 := (mS1 x).2 (Or.inr hxU1)
            rcases (mS1' x).1 hxS1 with rfl | rfl | hx2
            · exact absurd rfl h3
            · exact absurd rfl h4
            · exact (mS2 x).2 (Or.inr hx2)
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hx
      · exact hx

theorem klt_total {d a b d' a' b' : ℕ} (h : klt d a b d' a' b' = false) (hne : ¬ (d = d' ∧ a = a' ∧ b = b')) :
    klt d' a' b' d a b = true := by
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  simp only [klt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem fmF_min {z0 lsb0 T k : ℕ} {S : Finset ℕ} (h : ∃ d a b, FMvF z0 lsb0 T k S d a b) :
    ∃ d a b, FMvF z0 lsb0 T k S d a b ∧ ∀ d' a' b', FMvF z0 lsb0 T k S d' a' b' → klt d' a' b' d a b = false := by
  haveI : DecidablePred (fun a => ∃ d b, FMvF z0 lsb0 T k S d a b) := Classical.decPred _
  have hA : ∃ a, ∃ d b, FMvF z0 lsb0 T k S d a b := by
    obtain ⟨d, a, b, h⟩ := h; exact ⟨a, d, b, h⟩
  haveI : DecidablePred (fun b => ∃ d, FMvF z0 lsb0 T k S d (Nat.find hA) b) := Classical.decPred _
  have hB : ∃ b, ∃ d, FMvF z0 lsb0 T k S d (Nat.find hA) b := by
    obtain ⟨d, b, h⟩ := Nat.find_spec hA; exact ⟨b, d, h⟩
  haveI : DecidablePred (fun d => FMvF z0 lsb0 T k S d (Nat.find hA) (Nat.find hB)) := Classical.decPred _
  have hD : ∃ d, FMvF z0 lsb0 T k S d (Nat.find hA) (Nat.find hB) := Nat.find_spec hB
  refine ⟨Nat.find hD, Nat.find hA, Nat.find hB, Nat.find_spec hD, ?_⟩
  intro d' a' b' h'
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have e1 : Nat.find hA ≤ a' := Nat.find_min' hA ⟨d', b', h'⟩
  refine ⟨by omega, ?_⟩
  by_cases ea : a' = Nat.find hA
  · right
    have h'' : FMvF z0 lsb0 T k S d' (Nat.find hA) b' := ea ▸ h'
    have e2 : Nat.find hB ≤ b' := Nat.find_min' hB ⟨d', h''⟩
    refine ⟨by omega, ?_⟩
    by_cases eb : b' = Nat.find hB
    · right
      have h3 : FMvF z0 lsb0 T k S d' (Nat.find hA) (Nat.find hB) := eb ▸ h''
      have e3 : Nat.find hD ≤ d' := Nat.find_min' hD h3
      omega
    · left; exact eb
  · left; exact ea

def InvF (z0 lsb0 T k : ℕ) (S : Finset ℕ) (pr : ℕ × ℕ × ℕ × ℕ) : Prop :=
  pr.1 ≠ 0 → pr.1 ∈ S ∧ pr.1 = op4 z0 lsb0 pr.2.1 pr.2.2.1 pr.2.2.2 ∧
    ∀ k' d a b, k = k' + 1 → FMvF z0 lsb0 T k' S d a b → a ≠ pr.1 → b ≠ pr.1 →
      klt d a b pr.2.1 pr.2.2.1 pr.2.2.2 = false

theorem invF_child {z0 lsb0 T k : ℕ} {S S1 : Finset ℕ} {d1 a1 b1 : ℕ}
    (hst : StF z0 lsb0 S S1 d1 a1 b1)
    (hmin : ∀ d' a' b', FMvF z0 lsb0 T k S d' a' b' → klt d' a' b' d1 a1 b1 = false) :
    InvF z0 lsb0 T k S1 (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) := by
  intro _
  obtain ⟨U, hS, hS1, hc1d, hc1ab⟩ := hst
  refine ⟨by rw [hS1]; exact Finset.mem_insert_self _ _, rfl, ?_⟩
  intro k' d a b hk hfm ha hb
  obtain ⟨S2, hst2, hF2⟩ := hfm
  by_contra hlt
  simp only [Bool.not_eq_false] at hlt
  obtain ⟨S1', hs1, hs2⟩ := stF_swap ⟨U, hS, hS1, hc1d, hc1ab⟩ hst2 ha hb
  have hfm' : FMvF z0 lsb0 T k S d a b := ⟨S1', hs1, hk ▸ fm_frF ⟨S2, hs2, hF2⟩⟩
  have := hmin d a b hfm'
  rw [this] at hlt
  exact Bool.false_ne_true hlt

def RF (z0 T : ℕ) (R : List ((ℕ × ℕ) × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2 ∧ e.1.1 &&& z0 = e.1.1 ∧ e.1.1.testBit e.1.2 = true ∧
    ∀ q < e.2, ¬ RchF e.1.1 e.1.2 (canon e.1.1 e.1.2 T) q (Cl0 (ImF e.1.1 e.1.2 B))

def BInv (T : ℕ) (R : List ((ℕ × ℕ) × ℕ)) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧ ∀ e ∈ R.zip nz, ∀ q,
    RchF e.1.1.1 e.1.1.2 (canon e.1.1.1 e.1.1.2 T) q (Cl0 (ImF e.1.1.1 e.1.1.2 S)) →
    RchF e.1.1.1 e.1.1.2 (canon e.1.1.1 e.1.1.2 T) (q + e.2) (Cl0 (ImF e.1.1.1 e.1.1.2 B))

theorem zip_upd (v : ℕ) (l : List ℕ) : ∀ (R : List ((ℕ × ℕ) × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (upd R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1.1 v l = true then e.2 else e.2 + 1))
  | [], _, _ => by simp [upd]
  | _ :: _, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem len_upd (v : ℕ) (l : List ℕ) (R : List ((ℕ × ℕ) × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (upd R v l nz).length = R.length := by
  simp [upd, List.length_zip, h]

theorem zip_zero : ∀ (R : List ((ℕ × ℕ) × ℕ)) (e : ((ℕ × ℕ) × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], _, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zero R e h

theorem binv_root {T : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInv T R (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he q hr
  rw [zip_zero R e he, Nat.add_zero]
  refine hr.mono le_rfl ?_
  intro x hx
  rcases mem_ClImF.1 hx with ⟨w, hw, rfl⟩ | h0
  · exact mem_ClImF.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr h0

theorem trivz_mem_cl {rz rlsb v : ℕ} (hl : rz.testBit rlsb = true) {l : List ℕ} {S : Finset ℕ}
    (hS : l.toFinset = S) (htr : trivz rz v l = true) :
    canon rz rlsb v ∈ Cl0 (ImF rz rlsb S) := by
  simp only [trivz, and_sub_eq_xor, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at htr
  rcases htr with (h0 | h1) | ⟨w, hw, ew | ewc⟩
  · exact Or.inr ((cstz_canon_iff hl).2 (Or.inl h0))
  · exact Or.inr ((cstz_canon_iff hl).2 (Or.inr h1))
  · refine Or.inl (Finset.mem_image.2 ⟨w, by rw [← hS]; exact List.mem_toFinset.2 hw, ?_⟩)
    rw [← canon_and_eq rz rlsb w, ← canon_and_eq rz rlsb v, ew]
  · refine Or.inl (Finset.mem_image.2 ⟨w, by rw [← hS]; exact List.mem_toFinset.2 hw, ?_⟩)
    have ew : (w ^^^ rz) &&& rz = v &&& rz := by
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun t => t.testBit i) ewc
      simp only [Nat.testBit_and, Nat.testBit_xor] at hi ⊢
      revert hi; cases w.testBit i <;> cases v.testBit i <;> cases rz.testBit i <;> decide
    rw [← canon_xor rz rlsb w hl, ← canon_and_eq rz rlsb (w ^^^ rz), ew, canon_and_eq]

theorem binv_child {z0 lsb0 T v : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T R nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hRF : ∀ e ∈ R, e.1.1 &&& z0 = e.1.1 ∧ e.1.1.testBit e.1.2 = true)
    (hstep : ∀ e ∈ R, ∀ q,
      RchF e.1.1 e.1.2 (canon e.1.1 e.1.2 T) q (insert (canon e.1.1 e.1.2 v) (Cl0 (ImF e.1.1 e.1.2 S))) →
      RchF e.1.1 e.1.2 (canon e.1.1 e.1.2 T) (q + 1) (Cl0 (ImF e.1.1 e.1.2 S))) :
    BInv T R (upd R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_upd v l R nz hlen, ?_⟩
  intro e he q hr
  rw [zip_upd v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  have hrl : r.1.1.testBit r.1.2 = true := (hRF r hrR).2
  have hsub' : Cl0 (ImF r.1.1 r.1.2 S') ⊆ insert (canon r.1.1 r.1.2 v) (Cl0 (ImF r.1.1 r.1.2 S)) := by
    intro x hx
    rcases mem_ClImF.1 hx with ⟨w, hw, rfl⟩ | h0
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClImF.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr h0)
  simp only
  split_ifs with htr
  · have hvin : canon r.1.1 r.1.2 v ∈ Cl0 (ImF r.1.1 r.1.2 S) := trivz_mem_cl hrl hl htr
    refine hB _ hrn q (hr.mono le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have h2 := hB _ hrn (q + 1) (hstep r hrR q (hr.mono le_rfl hsub'))
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc, List.countP_eq_length_filter]

theorem bok_ok {z0 lsb0 T k : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF z0 T R B) (hB : BInv T R nz l.toFinset B) (hl : l.Nodup)
    (hF : FrF z0 lsb0 T (k + 1) l.toFinset) (hmin : ∀ q < k + 1, ¬ RchF z0 lsb0 T q (Cl0 l.toFinset)) :
    bok R (k + 1) l nz = true := by
  rw [bok, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL, hz, htl, himp⟩ := hRF e.1 hrR
  have hTz : canon e.1.1.1 e.1.1.2 T ≠ 0 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr rfl))
  obtain ⟨q, hq, hr⟩ := projF hz htl hTz hF hmin
  have h2 := hB.2 e he q hr
  have h3 : e.1.2 ≤ q + e.2 := by
    by_contra hlt; exact himp _ (by omega) h2
  rw [czc_card hl rfl]
  simp only [decide_eq_true_eq]
  omega

theorem srch_sound {z0 lsb0 T T1 T0 : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {B : Finset ℕ}
    (hz128 : z0 < 2 ^ 128) (hT1128 : T1 < 2 ^ 128) (hT0128 : T0 < 2 ^ 128)
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      z0.testBit p = true ∧ z0.testBit q = true ∧ (canon z0 lsb0 T1).testBit p ≠ (canon z0 lsb0 T1).testBit q)
    (hT : T = canon z0 lsb0 T1)
    (hRF : RF z0 T R B) :
    ∀ (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), l.Nodup →
      srch z0 lsb0 T T1 T0 R k l pr nz = true → InvF z0 lsb0 T k l.toFinset pr →
      BInv T R nz l.toFinset B →
      ¬ (FrF z0 lsb0 T k l.toFinset ∧ ∀ q < k, ¬ RchF z0 lsb0 T q (Cl0 l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro l pr nz hl hs _ _ ⟨hF, _⟩
    have e : srch z0 lsb0 T T1 T0 R 0 l pr nz = !(isT T l) := rfl
    rw [e] at hs
    unfold FrF at hF
    have hl1 : l = [T] := nodup_single hl hF
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro l pr nz hl hs hinv hB ⟨hF, hmin⟩
    have e : srch z0 lsb0 T T1 T0 R (k + 1) l pr nz = (prn T1 T0 R k l nz ||
        (kids z0 lsb0 R k l pr nz).all fun e => srch z0 lsb0 T T1 T0 R k e.1 e.2.1 e.2.2) := rfl
    rw [e] at hs
    have hsz := frF_size hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : covF l T1 T0 = true := by
      refine covF_ok l T1 T0 hT1128 hT0128 ?_
      intro p q hp hq
      obtain ⟨w, hw, hne⟩ := frF_sep hz128 h10 (hT ▸ hF) p q hp hq
      exact ⟨w, List.mem_toFinset.1 hw, hne⟩
    have hbk : bok R (k + 1) l nz = true := bok_ok hRF hB hl hF hmin
    have hp : prn T1 T0 R k l nz = false := by
      have hd : decide (k + 2 < l.length) = false := decide_eq_false (by omega)
      simp [prn, hd, hcv, hbk]
    rw [hp, Bool.false_or, List.all_eq_true] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fmF_min (frF_fm hF)
    obtain ⟨S1, hst1, hF1⟩ := hfm1
    have hinv1 := invF_child hst1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h0 : pr.1 = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      obtain ⟨hpv, hpe, hno⟩ := hinv h0
      by_cases hra : a1 = pr.1
      · exact Or.inl (Or.inl (Or.inr hra))
      by_cases hrb : b1 = pr.1
      · exact Or.inl (Or.inr hrb)
      right
      have hf := hno k d1 a1 b1 rfl ⟨S1, hst1, hF1⟩ hra hrb
      refine klt_total hf ?_
      rintro ⟨rfl, rfl, rfl⟩
      obtain ⟨U, hS, hS1, _, _⟩ := hst1
      have hFr : FrF z0 lsb0 T k (insert (op4 z0 lsb0 pr.2.1 pr.2.2.1 pr.2.2.2) U) := hS1 ▸ hF1
      rw [← hpe] at hFr
      have hcl : pr.1 ∈ Cl0 l.toFinset := Or.inl hpv
      apply hmin k (by omega)
      refine (hFr.rch).mono le_rfl ?_
      intro x hx
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hcl
      · exact Or.inl (by rw [hS]; simp [hx])
    obtain ⟨U, hS, hS1, hc1d, hc1ab⟩ := hst1
    subst hS1
    have hab' : a1 ≠ b1 := by omega
    rw [hS] at hmin hB
    have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x = b1 ∨ x ∈ U := by
      intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
    have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
    have hb : b1 ∈ l := (hmem b1).2 (Or.inr (Or.inl rfl))
    obtain ⟨hv, hm'⟩ := freshF hc1d hab' hmin hF1
    have hnw : nw (op4 z0 lsb0 d1 a1 b1) l = true := nw_ok hS hv
    have hvl : op4 z0 lsb0 d1 a1 b1 ∉ l :=
      fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
    have K := mem_mkB (z0 := z0) (lsb0 := lsb0) (k := k) (R := R) (nz := nz) ha hb hc1ab hc1d hnw hal
    have hszF : (insert (op4 z0 lsb0 d1 a1 b1) U).card ≤ k + 1 := frF_size hF1 hm'
    obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
      (P := fun c => c ∈ [op4 z0 lsb0 d1 a1 b1 :: rmv a1 b1 l, op4 z0 lsb0 d1 a1 b1 :: a1 :: rmv a1 b1 l,
        op4 z0 lsb0 d1 a1 b1 :: b1 :: rmv a1 b1 l, op4 z0 lsb0 d1 a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
      hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
    have hclen : c.length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup hc1, hc2]
      exact hszF
    have hc3 := K c hcmem hclen
    have hRFp : ∀ e ∈ R, e.1.1 &&& z0 = e.1.1 ∧ e.1.1.testBit e.1.2 = true :=
      fun e he => ⟨(hRF e he).2.1, (hRF e he).2.2.1⟩
    have hB' : BInv T R (upd R (op4 z0 lsb0 d1 a1 b1) l nz) c.toFinset B := by
      refine binv_child (lsb0 := lsb0) hB hS ?_ hRFp ?_
      · rw [hc2]; intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [hx])
      · intro e he q hr
        obtain ⟨_, hsub, htl, _⟩ := hRF e he
        obtain ⟨d', hd', heq⟩ := op4_proj (z1 := z0) (lsb1 := lsb0) hsub htl d1 a1 b1
        by_cases heqc : canon e.1.1 e.1.2 a1 = canon e.1.1 e.1.2 b1
        · refine hr.mono (by omega) ?_
          intro x hx
          rcases hx with rfl | hx
          · rw [heq]
            rcases op4_triv htl d' (canon e.1.1 e.1.2 a1) (canon e.1.1 e.1.2 b1)
                (canon_idem _ _ _ htl) (canon_idem _ _ _ htl) (Or.inr (Or.inr heqc)) with h | h | h
            · exact Or.inr h
            · rw [h]; exact mem_ClImF.2 (Or.inl ⟨a1, by simp, rfl⟩)
            · rw [h]; exact mem_ClImF.2 (Or.inl ⟨b1, by simp, rfl⟩)
          · exact hx
        · refine .two d' (canon e.1.1 e.1.2 a1) (canon e.1.1 e.1.2 b1) hd' heqc
            (mem_ClImF.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClImF.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← heq]; exact hr
    refine ih c (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) _ hc1 (hs _ hc3) ?_ hB'
      ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
    rw [hc2]; exact hinv1

theorem frF_no_zero {z0 lsb0 T : ℕ} (hl : z0.testBit lsb0 = true) (hT0 : T ≠ 0) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrF z0 lsb0 T k S →
      (∀ x ∈ S, canon z0 lsb0 x = x) → (∀ q < k, ¬ RchF z0 lsb0 T q (Cl0 S)) → 0 ∉ S := by
  intro k S hF
  refine FrF.rec' (M := fun k S => (∀ x ∈ S, canon z0 lsb0 x = x) →
      (∀ q < k, ¬ RchF z0 lsb0 T q (Cl0 S)) → 0 ∉ S) ?_ ?_ k S hF
  · intro _ _ h0; simp only [Finset.mem_singleton] at h0; exact hT0 h0.symm
  · intro k U d a b hd hab hF' ih hcS hm h0S
    have hca : canon z0 lsb0 a = a := hcS a (by simp)
    have hcb : canon z0 lsb0 b = b := hcS b (by simp)
    have hcS' : ∀ x ∈ insert (op4 z0 lsb0 d a b) U, canon z0 lsb0 x = x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact op4_canon z0 lsb0 d a b hl
      · exact hcS x (by simp [hx])
    obtain ⟨_, hm'⟩ := freshF hd hab hm hF'
    have h0n' : 0 ∉ insert (op4 z0 lsb0 d a b) U := ih hcS' hm'
    have h0U : 0 ∉ U := fun h => h0n' (Finset.mem_insert_of_mem h)
    have h0ab : a = 0 ∨ b = 0 := by
      rcases Finset.mem_insert.1 h0S with rfl | h1
      · exact Or.inl rfl
      · rcases Finset.mem_insert.1 h1 with rfl | h2
        · exact Or.inr rfl
        · exact absurd h2 h0U
    apply hm k (by omega)
    refine hF'.rch.mono le_rfl ?_
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rcases op4_triv hl d a b hca hcb (by rcases h0ab with rfl | rfl <;> simp) with e | e | e
      · rw [e]; exact Or.inr rfl
      · rw [e]; exact Or.inl (by simp)
      · rw [e]; exact Or.inl (by simp)
    · exact Or.inl (by simp [hx])

theorem imp_of_chk {z0 lsb0 T T1 T0 L : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {b : List ℕ}
    (hz128 : z0 < 2 ^ 128) (hT1128 : T1 < 2 ^ 128) (hT0128 : T0 < 2 ^ 128) (hl : z0.testBit lsb0 = true)
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      z0.testBit p = true ∧ z0.testBit q = true ∧ (canon z0 lsb0 T1).testBit p ≠ (canon z0 lsb0 T1).testBit q)
    (hT : T = canon z0 lsb0 T1) (hT0 : T ≠ 0)
    (hb : b.Nodup) (hbc : ∀ x ∈ b, canon z0 lsb0 x = x) (hRF : RF z0 T R b.toFinset)
    (hc : (jobs0 R b L).all (sJ z0 lsb0 T T1 T0 R) = true) :
    ∀ q < L, ¬ RchF z0 lsb0 T q (Cl0 b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => RchF z0 lsb0 T q (Cl0 b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, RchF z0 lsb0 T q0 (Cl0 b.toFinset) ∧
      ∀ q' < q0, ¬ RchF z0 lsb0 T q' (Cl0 b.toFinset) :=
    have hex : ∃ q, RchF z0 lsb0 T q (Cl0 b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, S0, hS0, hF⟩ := hr0.fr
  have hmn : ∀ q' < k, ¬ RchF z0 lsb0 T q' (Cl0 S0) := by
    intro q' hq' h'
    exact hmin q' (by omega) (h'.mono le_rfl (fun x hx => by
      rcases hx with hx | rfl
      · exact hS0 hx
      · exact Or.inr rfl))
  have hcS0 : ∀ x ∈ S0, canon z0 lsb0 x = x := by
    intro x hx
    rcases hS0 hx with h1 | rfl
    · exact hbc x (List.mem_toFinset.1 h1)
    · exact canon_zero z0 lsb0
  have h0S : 0 ∉ S0 := frF_no_zero hl hT0 hF hcS0 hmn
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl
    · exact List.mem_toFinset.1 h1
    · exact absurd hx h0S
  have hmn' : ∀ q' < k, ¬ RchF z0 lsb0 T q' (Cl0 S0) := hmn
  have hl' : b.filter (fun x => decide (x ∈ S0)) ∈ subs b := filter_subs _ b
  have hnd : (b.filter (fun x => decide (x ∈ S0))).Nodup := hb.filter _
  have hlS : (b.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSb x h, h⟩⟩
  rw [List.all_eq_true] at hc
  have hJ : (k, b.filter (fun x => decide (x ∈ S0)), ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)),
      R.map fun _ => 0) ∈ jobs0 R b L :=
    List.mem_flatMap.2 ⟨_, hl', List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T R (R.map fun _ => 0) (b.filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hz128 hT1128 hT0128 h10 hT hRF k _ _ _ hnd h3 (fun h => absurd rfl h) hB
    ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn'⟩

theorem rf_sub {z1 T z2 lsb2 : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {B : Finset ℕ}
    (hRF : RF z1 T R B) (hz2 : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true) :
    RF z2 (canon z2 lsb2 T) (R.filter fun e => decide (e.1.1 &&& z2 = e.1.1)) (ImF z2 lsb2 B) := by
  intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨hL, hsub1, htl, himp⟩ := hRF e he.1
  have hsub2 : e.1.1 &&& z2 = e.1.1 := he.2
  refine ⟨hL, hsub2, htl, fun q hq hr => himp q hq ?_⟩
  rw [canon_sub hsub2 htl T] at hr
  have eIm : ImF e.1.1 e.1.2 (ImF z2 lsb2 B) = ImF e.1.1 e.1.2 B := by
    ext x
    simp only [ImF, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, (canon_sub (lsb1 := lsb2) hsub2 htl w).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨canon z2 lsb2 w, ⟨w, hw, rfl⟩, canon_sub (lsb1 := lsb2) hsub2 htl w⟩
  rw [eIm] at hr
  exact hr

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def isNot : GateOp → Bool
  | .not => true
  | _ => false

def binCnt : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isNot g.op = true then 0 else 1) + binCnt gs

theorem binCnt_filter : ∀ gs : List Gate, binCnt gs = (gs.filter fun g => !isNot g.op).length
  | [] => rfl
  | g :: gs => by
    unfold binCnt
    rw [List.filter_cons]
    cases hg : isNot g.op
    · simp [hg, binCnt_filter gs, Nat.add_comm]
    · simp [hg, binCnt_filter gs]

theorem nv_bit {m j : ℕ} (hm : m.testBit j = true) (o : GateOp)
    (ho : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (l : List ℕ) :
    (nv m o l).testBit j = o.eval (l.map fun x => x.testBit j) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · induction l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_and, List.map_cons, List.all_cons, id] at ih ⊢
      rw [ih]
  · induction l with
    | nil => simp [nv, GateOp.eval]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_or, List.map_cons, List.any_cons, id] at ih ⊢
      rw [ih]
  · cases l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons _ _ => simp [nv, GateOp.eval, hm]

theorem getD_bit (w : List ℕ) (i j : ℕ) :
    (w.map fun x => x.testBit j).getD i false = (w.getD i 0).testBit j := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_P {p : ℕ → Prop} {w : List ℕ} (hw : ∀ x ∈ w, p x) (h0 : p 0) (i : ℕ) : p (w.getD i 0) := by
  induction w generalizing i with
  | nil => simpa using h0
  | cons x w ih =>
    cases i with
    | zero => simpa using hw x List.mem_cons_self
    | succ i => simpa using ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) i

theorem sim_bit {m j : ℕ} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (sim m gs w).map (fun x => x.testBit j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun x => x.testBit j) := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    simp only [sim, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [nv_bit hm g.op (hg g List.mem_cons_self).1]
    simp only [List.map_map, Function.comp_def, getD_bit]

theorem nv_lt {m L : ℕ} (hm : m < 2 ^ L) (o : GateOp) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ L) :
    nv m o l < 2 ^ L := by
  cases o with
  | and =>
    induction l with
    | nil => simpa [nv] using hm
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.and_lt_two_pow x (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | or =>
    induction l with
    | nil => simp [nv]
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.or_lt_two_pow (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | not =>
    simp only [nv]
    refine Nat.xor_lt_two_pow ?_ hm
    cases l with
    | nil => simp
    | cons x _ => exact hl x List.mem_cons_self
  | mod _ => simp [nv]
  | maj => simp [nv]

theorem sim_lt {m L : ℕ} (hm : m < 2 ^ L) : ∀ (gs : List Gate) (w : List ℕ), (∀ x ∈ w, x < 2 ^ L) →
    ∀ x ∈ sim m gs w, x < 2 ^ L := by
  intro gs
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih _ ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · refine nv_lt hm _ _ ?_
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact getD_P hw (Nat.two_pow_pos L) i

theorem sim_rchF {m T L : ℕ} (hm : m = 2 ^ L - 1) (hl : m.testBit 0 = true) :
    ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∀ x ∈ w, canon m 0 x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S →
    (∃ i, canon m 0 ((sim m gs w).getD i 0) = T) → RchF m 0 T (binCnt gs) S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro w S _ hw _ h0 hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw (by rw [canon_zero]; exact h0) i
  | cons g gs ih =>
    intro w S hg hw hwl h0 hT
    have hg' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, canon m 0 (w.getD i 0) ∈ S := getD_P hw (by rw [canon_zero]; exact h0)
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have hstep : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (canon m 0 v ∈ S → RchF m 0 T (binCnt gs) S) ∧
        (∀ S', S ⊆ S' → canon m 0 v ∈ S' → RchF m 0 T (binCnt gs) S') := by
      intro v hv
      have hwl' : ∀ x ∈ w ++ [v], x < 2 ^ L := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hwl x hx
        · rw [hv]; refine nv_lt hmL _ _ ?_
          intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hrl i
      have hT' : ∃ i, canon m 0 ((sim m gs (w ++ [v])).getD i 0) = T := by rw [hv]; exact hT
      constructor
      · intro hvS
        refine ih (w ++ [v]) S hg' ?_ hwl' h0 hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · intro S' hsub hvS'
        refine ih (w ++ [v]) S' hg' ?_ hwl' (hsub h0) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hsub (hw x hx)
        · exact hvS'
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hzero : canon m 0 m = 0 := canon_self m 0 hl
    have hc0 : binCnt (⟨o, ins⟩ :: gs) = (if isNot o = true then 0 else 1) + binCnt gs := rfl
    rw [hc0]
    rcases hop with rfl | rfl | rfl
    · simp only [isNot, Bool.false_eq_true, ite_false, Nat.one_add]
      match ins, hlen with
      | [], _ =>
        exact ((hstep m (by simp [nv])).1 (by rw [hzero]; exact h0)).mono (by omega) le_rfl
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact ((hstep _ e.symm).1 (hrd i)).mono (by omega) le_rfl
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = bop false (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, bop, ite_false]
          rw [hand _ (hrl j)]; simp
        obtain ⟨d, hd, ed⟩ := op4_bop hl false (w.getD i 0) (w.getD j 0)
        rw [← e] at ed
        by_cases heq : canon m 0 (w.getD i 0) = canon m 0 (w.getD j 0)
        · have hvS : canon m 0 (nv m .and ([i, j].map fun i => w.getD i 0)) ∈ S := by
            rw [ed]
            rcases op4_triv hl d _ _ (canon_idem m 0 _ hl) (canon_idem m 0 _ hl) (Or.inr (Or.inr heq))
              with h | h | h
            · rw [h]; exact h0
            · rw [h]; exact hrd i
            · rw [h]; exact hrd j
          exact ((hstep _ rfl).1 hvS).mono (by omega) le_rfl
        · refine .two d _ _ hd heq (hrd i) (hrd j) ?_
          exact (hstep _ rfl).2 _ (Set.subset_insert _ _) (by rw [ed]; exact Set.mem_insert _ _)
      | _ :: _ :: _ :: _, h => simp at h
    · simp only [isNot, Bool.false_eq_true, ite_false, Nat.one_add]
      match ins, hlen with
      | [], _ =>
        exact ((hstep 0 (by simp [nv])).1 (by rw [canon_zero]; exact h0)).mono (by omega) le_rfl
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by simp [nv]
        exact ((hstep _ e.symm).1 (hrd i)).mono (by omega) le_rfl
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = bop true (w.getD i 0) (w.getD j 0) := by
          simp [nv, bop]
        obtain ⟨d, hd, ed⟩ := op4_bop hl true (w.getD i 0) (w.getD j 0)
        rw [← e] at ed
        by_cases heq : canon m 0 (w.getD i 0) = canon m 0 (w.getD j 0)
        · have hvS : canon m 0 (nv m .or ([i, j].map fun i => w.getD i 0)) ∈ S := by
            rw [ed]
            rcases op4_triv hl d _ _ (canon_idem m 0 _ hl) (canon_idem m 0 _ hl) (Or.inr (Or.inr heq))
              with h | h | h
            · rw [h]; exact h0
            · rw [h]; exact hrd i
            · rw [h]; exact hrd j
          exact ((hstep _ rfl).1 hvS).mono (by omega) le_rfl
        · refine .two d _ _ hd heq (hrd i) (hrd j) ?_
          exact (hstep _ rfl).2 _ (Set.subset_insert _ _) (by rw [ed]; exact Set.mem_insert _ _)
      | _ :: _ :: _ :: _, h => simp at h
    · simp only [isNot, ite_true, Nat.zero_add]
      match ins, hlen with
      | [], _ =>
        exact (hstep m (by simp [nv])).1 (by rw [hzero]; exact h0)
      | i :: r, _ =>
        have e : nv m .not ((i :: r).map fun i => w.getD i 0) = w.getD i 0 ^^^ m := by simp [nv]
        exact (hstep _ e.symm).1 (by rw [canon_xor m 0 _ hl]; exact hrd i)

def enc (g : ℕ → Bool) (ps : List ℕ) : ℕ := ps.foldr (fun p acc => 2 * acc + (if g p then 1 else 0)) 0

theorem enc_bit (g : ℕ → Bool) : ∀ (ps : List ℕ) (j : ℕ),
    (enc g ps).testBit j = (decide (j < ps.length) && g (ps.getD j 0))
  | [], _ => by simp [enc]
  | p :: ps, 0 => by
    simp only [enc, List.foldr_cons, Nat.testBit_zero, List.length_cons, List.getD_cons_zero]
    cases g p <;> simp
  | p :: ps, j + 1 => by
    have ih := enc_bit g ps j
    simp only [enc, List.foldr_cons] at ih ⊢
    rw [← Nat.testBit_div_two]
    have e : (2 * List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps +
        if g p = true then 1 else 0) / 2 = List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps := by
      split <;> omega
    rw [e, ih]
    simp

theorem enc_lt (g : ℕ → Bool) : ∀ ps : List ℕ, enc g ps < 2 ^ ps.length
  | [] => by simp [enc]
  | p :: ps => by
    have ih := enc_lt g ps
    simp only [enc, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    split <;> omega



def TAB : ℕ := ofL [80806678997439807, 76934414813189105, 17]

def fT (x : Fin 7 → Bool) : Bool := TAB.testBit (tableIndex x)

def T1 : ℕ := TAB &&& mm128

def T0 : ℕ := (TAB ^^^ mm128) &&& mm128

def TT : ℕ := canon mm128 0 T1

def pts128 : List ℕ := List.range 128

def xs : List ℕ :=
  [ofL [768614336404564650, 768614336404564650, 170],
   ofL [922337203685477580, 922337203685477580, 204],
   ofL [67818912035696880, 1085102592571150095, 240],
   ofL [1081144290312257280, 4486075893411855, 255],
   ofL [1152640033925038080, 1148417973697904655, 255],
   ofL [1152921500311879680, 1152921435887370255, 255],
   ofL [0, 1152921504606846960, 255]]

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 7 => enc (fun p => p.testBit i) pts128) := by decide +kernel

def mkR (z lsb L : ℕ) : (ℕ × ℕ) × ℕ := ((z, lsb), L)

def R3 : List ((ℕ × ℕ) × ℕ) := [mkR (ofL [65535]) 0 3, mkR (ofL [4294901760]) 16 4, mkR (ofL [281470681743360]) 32 3, mkR (ofL [1152640029630136320, 15]) 48 3, mkR (ofL [0, 1048560]) 64 3, mkR (ofL [0, 68718428160]) 80 4, mkR (ofL [0, 4503530907893760]) 96 4, mkR (ofL [16711935]) 0 3, mkR (ofL [71777214277877760]) 32 3, mkR (ofL [1081144286034001920, 15]) 40 3, mkR (ofL [0, 267390960]) 64 3, mkR (ofL [0, 1148435428446044160]) 96 5, mkR (ofL [0, 4486007441326080, 255]) 104 3, mkR (ofL [1080863914847109120, 15]) 24 3, mkR (ofL [0, 17523466571760]) 64 3, mkR (ofL [0, 1148417905246863360]) 80 3, mkR (ofL [0, 68451041280, 255]) 88 3, mkR (ofL [1095216660480, 17523466567680]) 32 3, mkR (ofL [71776119061217280, 1148417904979476480]) 48 3, mkR (ofL [4042322160]) 4 3] ++ [mkR (ofL [1085102592318504960]) 32 3, mkR (ofL [67818907993374720, 15]) 36 3, mkR (ofL [0, 64677154560]) 68 3, mkR (ofL [0, 67818907993374720, 15]) 96 5, mkR (ofL [0, 1085102527893995520, 240]) 100 3, mkR (ofL [1085086035472220160]) 16 3, mkR (ofL [0, 264913582878960]) 64 3, mkR (ofL [0, 67553998452817920, 15]) 80 4, mkR (ofL [16557098926080, 264913582817280]) 32 3, mkR (ofL [1085086035219578880, 67553994410557440, 15]) 48 3, mkR (ofL [1080880403494997760]) 8 3, mkR (ofL [0, 67555025218437360]) 64 5, mkR (ofL [0, 263886817259520, 15]) 72 3, mkR (ofL [4222189075169280, 67555025202708480]) 32 5, mkR (ofL [64424509455, 1030792151280]) 0 3, mkR (ofL [4222124651642880, 67553994426286080]) 16 3, mkR (ofL [858993459]) 0 3, mkR (ofL [230584300062375936, 3]) 32 3, mkR (ofL [922337200249503744, 12]) 34 3, mkR (ofL [0, 13743895344]) 64 3] ++ [mkR (ofL [922112027140030464, 12]) 18 3, mkR (ofL [0, 3602824727153856]) 66 3, mkR (ofL [0, 229683594739580928, 51]) 80 3, mkR (ofL [0, 918734378958323712, 204]) 82 3, mkR (ofL [225176545394688, 3602824726315008]) 34 3, mkR (ofL [230528005926027264, 229683580995895299, 51]) 48 3, mkR (ofL [864915432249805824, 12]) 10 3, mkR (ofL [0, 229687085742687024]) 64 3, mkR (ofL [0, 918748342970748096]) 66 3, mkR (ofL [0, 3588860714729472, 204]) 74 3, mkR (ofL [14355442855575552, 229687085689208832]) 32 3, mkR (ofL [57421771422302208, 918748342756835328]) 34 3, mkR (ofL [876173328588, 14018773257408]) 2 3, mkR (ofL [14355223815585792, 229683581049372672]) 16 3, mkR (ofL [868082074056920076]) 2 3, mkR (ofL [0, 13563782407139376, 3]) 64 3, mkR (ofL [0, 54255129628557504, 12]) 66 4, mkR (ofL [217020518463700992, 13563781598674944, 3]) 32 3, mkR (ofL [868082073854803968, 54255126394699776, 12]) 34 3, mkR (ofL [13245679143948, 211930866303168]) 2 3] ++ [mkR (ofL [217017207094444032, 13510799690563584, 3]) 16 3, mkR (ofL [868068828377776128, 54043198762254336, 12]) 18 4, mkR (ofL [844437815230467, 13511005043687472]) 0 3, mkR (ofL [3377751260921868, 54044020174749888]) 2 3, mkR (ofL [2863311530]) 1 3, mkR (ofL [384307166770626560, 5]) 32 3, mkR (ofL [768614333541253120, 10]) 33 3, mkR (ofL [0, 45812984480]) 65 3, mkR (ofL [384213344641679360, 5]) 16 3, mkR (ofL [0, 3002353939294880]) 65 3, mkR (ofL [187647121162240, 3002353938595840]) 33 3, mkR (ofL [384213343210045440, 382805968326492165, 85]) 48 3, mkR (ofL [360381430104085760, 5]) 8 3, mkR (ofL [0, 382811809571145040]) 64 3, mkR (ofL [0, 765623619142290080]) 65 3, mkR (ofL [0, 1495358631137280, 85]) 72 3, mkR (ofL [23925738092625920, 382811809482014720]) 32 3, mkR (ofL [47851476185251840, 765623618964029440]) 33 3, mkR (ofL [730144440490, 11682311047840]) 1 3, mkR (ofL [23925373025976320, 382805968415621120]) 16 3] ++ [mkR (ofL [361700864190383365]) 0 3, mkR (ofL [0, 45212608023797920, 10]) 65 3, mkR (ofL [361700864106168320, 22606302664458240, 5]) 32 3, mkR (ofL [723401728212336640, 45212605328916480, 10]) 33 3, mkR (ofL [11038065953290, 176609055252640]) 1 3, mkR (ofL [361695345157406720, 22517999484272640, 5]) 16 3, mkR (ofL [1407396358717445, 22518341739479120]) 0 3, mkR (ofL [2814792717434890, 45036683478958240]) 1 3, mkR (ofL [307445734561825860, 4]) 2 3, mkR (ofL [0, 153722867280912928, 34]) 65 3, mkR (ofL [153722866708250624, 153722858118316034, 34]) 33 3, mkR (ofL [307445733416501248, 307445716236632068, 68]) 34 3, mkR (ofL [150117696964744, 2401883151435904]) 3 3, mkR (ofL [153685337856671744, 153122396493053954, 34]) 17 3, mkR (ofL [307370675713343488, 306244792986107908, 68]) 18 3, mkR (ofL [614741351426686976, 612489585972215816, 136]) 19 3, mkR (ofL [9570295239278626, 153124723828458016]) 1 3, mkR (ofL [19140590478557252, 306249447656916032]) 2 3, mkR (ofL [144680345676153346, 9042521604759584, 2]) 1 3, mkR (ofL [289360691352306692, 18085043209519168, 4]) 2 3]

def R2 : List ((ℕ × ℕ) × ℕ) := [mkR (ofL [4294967295]) 0 5, mkR (ofL [1152921500311879680, 15]) 32 7, mkR (ofL [0, 68719476720]) 64 5, mkR (ofL [0, 1152921435887370240, 255]) 96 6, mkR (ofL [281470681808895]) 0 3, mkR (ofL [1152640033925038080, 15]) 16 5, mkR (ofL [0, 4503530908942320]) 64 5, mkR (ofL [0, 1148417973697904640, 255]) 80 5, mkR (ofL [65535, 1048560]) 0 3, mkR (ofL [4294901760, 68718428160]) 16 4, mkR (ofL [281470681743360, 4503530907893760]) 32 5, mkR (ofL [1152640029630136320, 1148417904979476495, 255]) 48 4, mkR (ofL [71777214294589695]) 0 3, mkR (ofL [1081144290312257280, 15]) 8 4, mkR (ofL [0, 1148435428713435120]) 64 6, mkR (ofL [0, 4486075893411840, 255]) 72 4, mkR (ofL [16711935, 267390960]) 0 3, mkR (ofL [71777214277877760, 1148435428446044160]) 32 6, mkR (ofL [1081144286034001920, 4486007441326095, 255]) 40 3, mkR (ofL [1095216660735, 17523466571760]) 0 4] ++ [mkR (ofL [71776119077928960, 1148417905246863360]) 16 4, mkR (ofL [1080863914847109120, 68451041295, 255]) 24 3, mkR (ofL [1085102592571150095]) 0 4, mkR (ofL [67818912035696880, 15]) 4 3, mkR (ofL [0, 67818912035696880, 15]) 64 7, mkR (ofL [0, 1085102592571150080, 240]) 68 3, mkR (ofL [4042322160, 64677154560]) 4 3, mkR (ofL [1085102592318504960, 67818907993374720, 15]) 32 6, mkR (ofL [67818907993374720, 1085102527893995535, 240]) 36 3, mkR (ofL [16557098929935, 264913582878960]) 0 4, mkR (ofL [1085086035472220160, 67553998452817920, 15]) 16 5, mkR (ofL [4222189076152335, 67555025218437360]) 0 6, mkR (ofL [1080880403494997760, 263886817259520, 15]) 8 3, mkR (ofL [230584300921369395, 3]) 0 3, mkR (ofL [922337203685477580, 12]) 2 4, mkR (ofL [0, 230584300921369392, 51]) 64 4, mkR (ofL [0, 922337203685477568, 204]) 66 5, mkR (ofL [858993459, 13743895344]) 0 3, mkR (ofL [230584300062375936, 230584287177474051, 51]) 32 4, mkR (ofL [922337200249503744, 922337148709896204, 204]) 34 4] ++ [mkR (ofL [225176545447116, 3602824727153856]) 2 4, mkR (ofL [230528006785007616, 229683594739580931, 51]) 16 4, mkR (ofL [922112027140030464, 918734378958323724, 204]) 18 5, mkR (ofL [14355442858917939, 229687085742687024]) 0 4, mkR (ofL [57421771435671756, 918748342970748096]) 2 4, mkR (ofL [864915432249805824, 3588860714729484, 204]) 10 3, mkR (ofL [217020518514230019, 13563782407139376, 3]) 0 4, mkR (ofL [868082074056920076, 54255129628557504, 12]) 2 5, mkR (ofL [384307168202282325, 5]) 0 4, mkR (ofL [768614336404564650, 10]) 1 3, mkR (ofL [0, 384307168202282320, 85]) 64 3, mkR (ofL [0, 768614336404564640, 170]) 65 4, mkR (ofL [2863311530, 45812984480]) 1 3, mkR (ofL [384307166770626560, 384307145295790085, 85]) 32 4, mkR (ofL [768614333541253120, 768614290591580170, 170]) 33 4, mkR (ofL [187647121205930, 3002353939294880]) 1 4, mkR (ofL [384213344641679360, 382805991232634885, 85]) 16 4, mkR (ofL [768426689283358720, 765611982465269770, 170]) 17 3, mkR (ofL [23925738098196565, 382811809571145040]) 0 4, mkR (ofL [47851476196393130, 765623619142290080]) 1 4] ++ [mkR (ofL [360381430104085760, 1495358631137285, 85]) 8 3, mkR (ofL [361700864190383365, 22606304011898960, 5]) 0 4, mkR (ofL [723401728380766730, 45212608023797920, 10]) 1 4, mkR (ofL [153722867280912930, 153722867280912930, 34]) 1 4, mkR (ofL [307445734561825860, 307445734561825860, 68]) 2 4, mkR (ofL [614891469123651720, 614891469123651720, 136]) 3 3]

def R1 : List ((ℕ × ℕ) × ℕ) := [mkR (ofL [1152921504606846975, 15]) 0 8, mkR (ofL [0, 1152921504606846960, 255]) 64 8, mkR (ofL [4294967295, 68719476720]) 0 5, mkR (ofL [1152921500311879680, 1152921435887370255, 255]) 32 8, mkR (ofL [281470681808895, 4503530908942320]) 0 6, mkR (ofL [1152640033925038080, 1148417973697904655, 255]) 16 7, mkR (ofL [71777214294589695, 1148435428713435120]) 0 7, mkR (ofL [1081144290312257280, 4486075893411855, 255]) 8 4, mkR (ofL [1085102592571150095, 67818912035696880, 15]) 0 8, mkR (ofL [67818912035696880, 1085102592571150095, 240]) 4 3, mkR (ofL [230584300921369395, 230584300921369395, 51]) 0 5, mkR (ofL [922337203685477580, 922337203685477580, 204]) 2 6, mkR (ofL [384307168202282325, 384307168202282325, 85]) 0 5, mkR (ofL [768614336404564650, 768614336404564650, 170]) 1 5]

def Rf2 : List ((ℕ × ℕ) × ℕ) := [mkR (ofL [1152921500311879680, 15]) 32 7, mkR (ofL [0, 67818912035696880, 15]) 64 7, mkR (ofL [4222189076152335, 67555025218437360]) 0 6, mkR (ofL [71777214277877760, 1148435428446044160]) 32 6, mkR (ofL [0, 1148435428713435120]) 64 6, mkR (ofL [1085102592318504960, 67818907993374720, 15]) 32 6, mkR (ofL [0, 1152921435887370240, 255]) 96 6, mkR (ofL [4294967295]) 0 5, mkR (ofL [1152640033925038080, 15]) 16 5, mkR (ofL [0, 68719476720]) 64 5, mkR (ofL [281470681743360, 4503530907893760]) 32 5, mkR (ofL [0, 4503530908942320]) 64 5, mkR (ofL [868082074056920076, 54255129628557504, 12]) 2 5, mkR (ofL [1085086035472220160, 67553998452817920, 15]) 16 5, mkR (ofL [922112027140030464, 918734378958323724, 204]) 18 5, mkR (ofL [0, 922337203685477568, 204]) 66 5, mkR (ofL [0, 1148417973697904640, 255]) 80 5, mkR (ofL [1085102592571150095]) 0 4, mkR (ofL [384307168202282325, 5]) 0 4, mkR (ofL [922337203685477580, 12]) 2 4] ++ [mkR (ofL [1081144290312257280, 15]) 8 4, mkR (ofL [4294901760, 68718428160]) 16 4, mkR (ofL [1095216660735, 17523466571760]) 0 4, mkR (ofL [16557098929935, 264913582878960]) 0 4]

def Rf3 : List ((ℕ × ℕ) × ℕ) := []

def Rall : List ((ℕ × ℕ) × ℕ) := R1 ++ Rf2 ++ Rf3

def bz (z lsb : ℕ) : List ℕ := ((xs.map (canon z lsb)).filter fun w => !decide (w = 0)).dedup

def subJ (Rp Rc : List ((ℕ × ℕ) × ℕ)) :
    List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1)
    (jobs0 Rf (bz e.1.1 e.1.2) e.2).map fun j => (e, Rf, j)

def JR3 := subJ [] R3

def JR2 := subJ R3 R2

def JR1 := subJ (R2 ++ R3) R1

def sSub (x : ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1.1 x.1.1.2 (canon x.1.1.1 x.1.1.2 T1) (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2

def J0 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := jobs0 Rall xs 10

theorem xs_lt : ∀ x ∈ xs, x < 2 ^ 128 := by
  intro x hx
  rw [xs_eq] at hx
  simp only [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have := enc_lt (fun p => p.testBit i) pts128
  simpa [pts128] using this

set_option maxHeartbeats 0 in
theorem xs_nd : xs.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem xs_canon : ∀ x ∈ xs, canon mm128 0 x = x := by decide +kernel

set_option maxHeartbeats 0 in
theorem ti_ok : ∀ p : Fin 128, tableIndex (fun i : Fin 7 => (p : ℕ).testBit i) = p := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_ne0 : TT ≠ 0 := by decide +kernel

theorem mm_lt : mm128 < 2 ^ 128 := by
  simp only [mm128]; exact Nat.sub_lt (Nat.two_pow_pos 128) Nat.one_pos

theorem T1_lt : T1 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_right mm_lt

theorem T0_lt : T0 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_right mm_lt

theorem h10_mm : ∀ p q, T1.testBit p = true → T0.testBit q = true →
    mm128.testBit p = true ∧ mm128.testBit q = true ∧ TT.testBit p ≠ TT.testBit q := by
  intro p q hp hq
  simp only [T1, T0, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hp hq
  refine ⟨hp.2, hq.2, ?_⟩
  have e : TT = canon mm128 0 T1 := rfl
  rw [e]
  have hne : T1.testBit p ≠ T1.testBit q := by
    simp only [T1, Nat.testBit_and, hp.2, hq.2, Bool.and_true, hp.1]
    have htq : TAB.testBit q = false := by
      have hq1 := hq.1; rw [hq.2] at hq1; revert hq1; cases TAB.testBit q <;> decide
    rw [htq]; decide
  have hc := canon_bit_ne (z := mm128) (lsb := 0) (w := T1) hp.2 hq.2
  revert hc hne
  cases (canon mm128 0 T1).testBit p <;> cases (canon mm128 0 T1).testBit q <;>
    cases T1.testBit p <;> cases T1.testBit q <;> decide

def rok (e : (ℕ × ℕ) × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1.1 &&& mm128 = e.1.1) && decide (e.1.1.testBit e.1.2 = true) &&
    decide (canon e.1.1 e.1.2 T1 ≠ 0)

set_option maxHeartbeats 0 in
theorem r3_ok : R3.all rok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r2_ok : R2.all rok = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem r1_ok : R1.all rok = true := by decide +kernel

def SRR3 : List ℕ := [300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 224]

set_option maxHeartbeats 0 in
theorem lenRR3 : JR3.length ≤ SRR3.sum := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_0 : ((pcs SRR3 JR3).getD 0 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_1 : ((pcs SRR3 JR3).getD 1 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_2 : ((pcs SRR3 JR3).getD 2 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_3 : ((pcs SRR3 JR3).getD 3 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_4 : ((pcs SRR3 JR3).getD 4 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_5 : ((pcs SRR3 JR3).getD 5 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_6 : ((pcs SRR3 JR3).getD 6 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_7 : ((pcs SRR3 JR3).getD 7 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_8 : ((pcs SRR3 JR3).getD 8 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_9 : ((pcs SRR3 JR3).getD 9 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_10 : ((pcs SRR3 JR3).getD 10 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_11 : ((pcs SRR3 JR3).getD 11 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_12 : ((pcs SRR3 JR3).getD 12 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_13 : ((pcs SRR3 JR3).getD 13 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_14 : ((pcs SRR3 JR3).getD 14 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_15 : ((pcs SRR3 JR3).getD 15 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR3_16 : ((pcs SRR3 JR3).getD 16 []).all sSub = true := by decide +kernel

theorem okRR3 : ∀ i < SRR3.length, ((pcs SRR3 JR3).getD i []).all sSub = true := fun i h => by
  match i, h with
  | 0, _ => exact rsR3_0
  | 1, _ => exact rsR3_1
  | 2, _ => exact rsR3_2
  | 3, _ => exact rsR3_3
  | 4, _ => exact rsR3_4
  | 5, _ => exact rsR3_5
  | 6, _ => exact rsR3_6
  | 7, _ => exact rsR3_7
  | 8, _ => exact rsR3_8
  | 9, _ => exact rsR3_9
  | 10, _ => exact rsR3_10
  | 11, _ => exact rsR3_11
  | 12, _ => exact rsR3_12
  | 13, _ => exact rsR3_13
  | 14, _ => exact rsR3_14
  | 15, _ => exact rsR3_15
  | 16, _ => exact rsR3_16
  | n + 17, h => simp only [SRR3, List.length_cons, List.length_nil] at h; omega

theorem chkR3 : JR3.all sSub = true := all_pcs _ SRR3 JR3 lenRR3 okRR3


def SRR2 : List ℕ := [300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 240]

set_option maxHeartbeats 0 in
theorem lenRR2 : JR2.length ≤ SRR2.sum := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_0 : ((pcs SRR2 JR2).getD 0 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_1 : ((pcs SRR2 JR2).getD 1 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_2 : ((pcs SRR2 JR2).getD 2 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_3 : ((pcs SRR2 JR2).getD 3 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_4 : ((pcs SRR2 JR2).getD 4 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_5 : ((pcs SRR2 JR2).getD 5 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_6 : ((pcs SRR2 JR2).getD 6 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_7 : ((pcs SRR2 JR2).getD 7 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_8 : ((pcs SRR2 JR2).getD 8 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_9 : ((pcs SRR2 JR2).getD 9 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_10 : ((pcs SRR2 JR2).getD 10 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_11 : ((pcs SRR2 JR2).getD 11 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_12 : ((pcs SRR2 JR2).getD 12 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_13 : ((pcs SRR2 JR2).getD 13 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_14 : ((pcs SRR2 JR2).getD 14 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_15 : ((pcs SRR2 JR2).getD 15 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_16 : ((pcs SRR2 JR2).getD 16 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_17 : ((pcs SRR2 JR2).getD 17 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_18 : ((pcs SRR2 JR2).getD 18 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_19 : ((pcs SRR2 JR2).getD 19 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_20 : ((pcs SRR2 JR2).getD 20 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_21 : ((pcs SRR2 JR2).getD 21 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_22 : ((pcs SRR2 JR2).getD 22 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_23 : ((pcs SRR2 JR2).getD 23 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_24 : ((pcs SRR2 JR2).getD 24 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_25 : ((pcs SRR2 JR2).getD 25 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_26 : ((pcs SRR2 JR2).getD 26 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_27 : ((pcs SRR2 JR2).getD 27 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR2_28 : ((pcs SRR2 JR2).getD 28 []).all sSub = true := by decide +kernel

theorem okRR2 : ∀ i < SRR2.length, ((pcs SRR2 JR2).getD i []).all sSub = true := fun i h => by
  match i, h with
  | 0, _ => exact rsR2_0
  | 1, _ => exact rsR2_1
  | 2, _ => exact rsR2_2
  | 3, _ => exact rsR2_3
  | 4, _ => exact rsR2_4
  | 5, _ => exact rsR2_5
  | 6, _ => exact rsR2_6
  | 7, _ => exact rsR2_7
  | 8, _ => exact rsR2_8
  | 9, _ => exact rsR2_9
  | 10, _ => exact rsR2_10
  | 11, _ => exact rsR2_11
  | 12, _ => exact rsR2_12
  | 13, _ => exact rsR2_13
  | 14, _ => exact rsR2_14
  | 15, _ => exact rsR2_15
  | 16, _ => exact rsR2_16
  | 17, _ => exact rsR2_17
  | 18, _ => exact rsR2_18
  | 19, _ => exact rsR2_19
  | 20, _ => exact rsR2_20
  | 21, _ => exact rsR2_21
  | 22, _ => exact rsR2_22
  | 23, _ => exact rsR2_23
  | 24, _ => exact rsR2_24
  | 25, _ => exact rsR2_25
  | 26, _ => exact rsR2_26
  | 27, _ => exact rsR2_27
  | 28, _ => exact rsR2_28
  | n + 29, h => simp only [SRR2, List.length_cons, List.length_nil] at h; omega

theorem chkR2 : JR2.all sSub = true := all_pcs _ SRR2 JR2 lenRR2 okRR2


def SRR1 : List ℕ := [300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 40]

set_option maxHeartbeats 0 in
theorem lenRR1 : JR1.length ≤ SRR1.sum := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_0 : ((pcs SRR1 JR1).getD 0 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_1 : ((pcs SRR1 JR1).getD 1 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_2 : ((pcs SRR1 JR1).getD 2 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_3 : ((pcs SRR1 JR1).getD 3 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_4 : ((pcs SRR1 JR1).getD 4 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_5 : ((pcs SRR1 JR1).getD 5 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_6 : ((pcs SRR1 JR1).getD 6 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_7 : ((pcs SRR1 JR1).getD 7 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_8 : ((pcs SRR1 JR1).getD 8 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_9 : ((pcs SRR1 JR1).getD 9 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_10 : ((pcs SRR1 JR1).getD 10 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_11 : ((pcs SRR1 JR1).getD 11 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_12 : ((pcs SRR1 JR1).getD 12 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_13 : ((pcs SRR1 JR1).getD 13 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_14 : ((pcs SRR1 JR1).getD 14 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_15 : ((pcs SRR1 JR1).getD 15 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_16 : ((pcs SRR1 JR1).getD 16 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_17 : ((pcs SRR1 JR1).getD 17 []).all sSub = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rsR1_18 : ((pcs SRR1 JR1).getD 18 []).all sSub = true := by decide +kernel

theorem okRR1 : ∀ i < SRR1.length, ((pcs SRR1 JR1).getD i []).all sSub = true := fun i h => by
  match i, h with
  | 0, _ => exact rsR1_0
  | 1, _ => exact rsR1_1
  | 2, _ => exact rsR1_2
  | 3, _ => exact rsR1_3
  | 4, _ => exact rsR1_4
  | 5, _ => exact rsR1_5
  | 6, _ => exact rsR1_6
  | 7, _ => exact rsR1_7
  | 8, _ => exact rsR1_8
  | 9, _ => exact rsR1_9
  | 10, _ => exact rsR1_10
  | 11, _ => exact rsR1_11
  | 12, _ => exact rsR1_12
  | 13, _ => exact rsR1_13
  | 14, _ => exact rsR1_14
  | 15, _ => exact rsR1_15
  | 16, _ => exact rsR1_16
  | 17, _ => exact rsR1_17
  | 18, _ => exact rsR1_18
  | n + 19, h => simp only [SRR1, List.length_cons, List.length_nil] at h; omega

theorem chkR1 : JR1.all sSub = true := all_pcs _ SRR1 JR1 lenRR1 okRR1


theorem rf_step (Rp Rc : List ((ℕ × ℕ) × ℕ))
    (hRF : RF mm128 TT Rp xs.toFinset)
    (hok : Rc.all rok = true)
    (hchk : (subJ Rp Rc).all sSub = true) :
    RF mm128 TT Rc xs.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [rok, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hL, hz⟩, htl⟩, hne0⟩ := h1
  refine ⟨hL, hz, htl, ?_⟩
  have hz128 : e.1.1 < 2 ^ 128 := by
    rw [← hz]; exact Nat.lt_of_le_of_lt Nat.and_le_right mm_lt
  have hT1' : T1 &&& e.1.1 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_left T1_lt
  have hT0' : T0 &&& e.1.1 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_left T0_lt
  have h10' : ∀ p q, (T1 &&& e.1.1).testBit p = true → (T0 &&& e.1.1).testBit q = true →
      e.1.1.testBit p = true ∧ e.1.1.testBit q = true ∧
      (canon e.1.1 e.1.2 (T1 &&& e.1.1)).testBit p ≠ (canon e.1.1 e.1.2 (T1 &&& e.1.1)).testBit q := by
    intro p q hp hq
    simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
    have hm := h10_mm p q hp.1 hq.1
    refine ⟨hp.2, hq.2, ?_⟩
    rw [canon_and_eq]
    have hc := canon_bit_ne (z := e.1.1) (lsb := e.1.2) (w := T1) hp.2 hq.2
    have hne := hm.2.2
    have eTT : TT = canon mm128 0 T1 := rfl
    have hT1ne : T1.testBit p ≠ T1.testBit q := by
      have hc0 := canon_bit_ne (z := mm128) (lsb := 0) (w := T1) hm.1 hm.2.1
      rw [← eTT] at hc0
      revert hc0 hne
      cases TT.testBit p <;> cases TT.testBit q <;> cases T1.testBit p <;> cases T1.testBit q <;> decide
    revert hc hT1ne
    cases (canon e.1.1 e.1.2 T1).testBit p <;> cases (canon e.1.1 e.1.2 T1).testBit q <;>
      cases T1.testBit p <;> cases T1.testBit q <;> decide
  have hTeq : canon e.1.1 e.1.2 TT = canon e.1.1 e.1.2 (T1 &&& e.1.1) := by
    rw [canon_and_eq, show TT = canon mm128 0 T1 from rfl, canon_sub hz htl]
  have hTne0 : canon e.1.1 e.1.2 (T1 &&& e.1.1) ≠ 0 := by
    rw [canon_and_eq]; exact hne0
  have hsubChk : (jobs0 (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1)) (bz e.1.1 e.1.2) e.2).all
      (sJ e.1.1 e.1.2 (canon e.1.1 e.1.2 T1) (T1 &&& e.1.1) (T0 &&& e.1.1)
        (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    exact List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
  have hbc : ∀ x ∈ bz e.1.1 e.1.2, canon e.1.1 e.1.2 x = x := by
    intro x hx
    simp only [bz, List.mem_dedup, List.mem_filter, List.mem_map] at hx
    obtain ⟨⟨w, _, rfl⟩, _⟩ := hx
    exact canon_idem e.1.1 e.1.2 w htl
  have ebz : ImF e.1.1 e.1.2 xs.toFinset = insert 0 (bz e.1.1 e.1.2).toFinset ∨
      ImF e.1.1 e.1.2 xs.toFinset = (bz e.1.1 e.1.2).toFinset := by
    by_cases h0in : 0 ∈ ImF e.1.1 e.1.2 xs.toFinset
    · left; ext x
      simp only [ImF, Finset.mem_image, List.mem_toFinset, Finset.mem_insert, bz, List.mem_dedup,
        List.mem_filter, List.mem_map, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases h0w : canon e.1.1 e.1.2 w = 0
        · exact Or.inl h0w
        · exact Or.inr ⟨⟨w, hw, rfl⟩, h0w⟩
      · rintro (rfl | ⟨⟨w, hw, rfl⟩, _⟩)
        · simpa [ImF] using h0in
        · exact ⟨w, hw, rfl⟩
    · right; ext x
      simp only [ImF, Finset.mem_image, List.mem_toFinset, bz, List.mem_dedup, List.mem_filter,
        List.mem_map, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, fun h0 => h0in (Finset.mem_image.2 ⟨w, List.mem_toFinset.2 hw, h0⟩)⟩
      · rintro ⟨⟨w, hw, rfl⟩, _⟩
        exact ⟨w, hw, rfl⟩
  have hRFsub : RF e.1.1 (canon e.1.1 e.1.2 T1) (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1))
      (bz e.1.1 e.1.2).toFinset := by
    have hRFi := rf_sub hRF hz htl
    have hCl_sub : ∀ r1 r2 : ℕ, Cl0 (ImF r1 r2 (ImF e.1.1 e.1.2 xs.toFinset)) =
        Cl0 (ImF r1 r2 (bz e.1.1 e.1.2).toFinset) := by
      intro r1 r2
      rcases ebz with h | h <;> rw [h]
      ext y
      simp only [Cl0, Set.mem_ofPred_eq, ImF, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro (⟨w, rfl | hw, rfl⟩ | rfl)
        · exact Or.inr (canon_zero r1 r2)
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨w, hw, rfl⟩ | rfl)
        · exact Or.inl ⟨w, Or.inr hw, rfl⟩
        · exact Or.inr rfl
    intro r hr
    obtain ⟨a, b, c, d⟩ := hRFi r hr
    refine ⟨a, b, c, fun q hq hr' => d q hq ?_⟩
    rw [show TT = canon mm128 0 T1 from rfl, canon_sub hz htl, hCl_sub r.1.1 r.1.2]
    exact hr'
  have hImp := imp_of_chk (T := canon e.1.1 e.1.2 T1) hz128 hT1' hT0' htl h10'
    (canon_and_eq e.1.1 e.1.2 T1).symm hne0 (List.nodup_dedup _) hbc hRFsub hsubChk
  intro q hq hr
  rw [hTeq, canon_and_eq] at hr
  have eCl : Cl0 (ImF e.1.1 e.1.2 xs.toFinset) = Cl0 (bz e.1.1 e.1.2).toFinset := by
    rcases ebz with h | h <;> rw [h]
    ext x; simp only [mem_Cl0, Finset.mem_insert]; tauto
  rw [eCl] at hr
  exact hImp q hq hr

theorem rf3 : RF mm128 TT R3 xs.toFinset := by
  refine rf_step [] R3 (fun _ he => by simp at he) r3_ok ?_
  simpa [JR3] using chkR3

theorem rf2 : RF mm128 TT R2 xs.toFinset := by
  refine rf_step R3 R2 rf3 r2_ok ?_
  simpa [JR2] using chkR2

theorem rf23 : RF mm128 TT (R2 ++ R3) xs.toFinset := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact rf2 e h
  · exact rf3 e h

theorem rf1 : RF mm128 TT R1 xs.toFinset := by
  refine rf_step (R2 ++ R3) R1 rf23 r1_ok ?_
  simpa [JR1] using chkR1

set_option maxHeartbeats 0 in
theorem rf2_sub : ∀ e ∈ Rf2, e ∈ R2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem rf3_sub : ∀ e ∈ Rf3, e ∈ R3 := by decide +kernel

theorem rfAll : RF mm128 TT Rall xs.toFinset := by
  intro e he
  simp only [Rall, List.mem_append] at he
  rcases he with (h | h) | h
  · exact rf1 e h
  · exact rf2 e (rf2_sub e h)
  · exact rf3 e (rf3_sub e h)

def S0 : List ℕ := [400, 400, 400, 79, 1]

set_option maxHeartbeats 0 in
theorem len0 : J0.length ≤ S0.sum := by decide +kernel

set_option maxHeartbeats 0 in
theorem sl_0 : ((pcs S0 J0).getD 0 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem sl_1 : ((pcs S0 J0).getD 1 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem sl_2 : ((pcs S0 J0).getD 2 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem sl_3 : ((pcs S0 J0).getD 3 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

def L_4 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN mm128 0 T1 T0 Rall 1 ((pcs S0 J0).getD 4 [])

def Z_4 : List ℕ := [131, 205]

set_option maxHeartbeats 0 in
theorem len_4 : L_4.length ≤ Z_4.sum := by decide +kernel

set_option maxHeartbeats 0 in
theorem p_4_0 : ((pcs Z_4 L_4).getD 0 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem p_4_1 : ((pcs Z_4 L_4).getD 1 []).all (sJ mm128 0 TT T1 T0 Rall) = true := by decide +kernel

theorem ok_4 : ∀ j < Z_4.length, ((pcs Z_4 L_4).getD j []).all (sJ mm128 0 TT T1 T0 Rall) = true := fun i h => by
  match i, h with
  | 0, _ => exact p_4_0
  | 1, _ => exact p_4_1
  | n + 2, h => simp only [Z_4, List.length_cons, List.length_nil] at h; omega

theorem sl_4 : ((pcs S0 J0).getD 4 []).all (sJ mm128 0 TT T1 T0 Rall) = true :=
  exN_ok 1 _ (all_pcs _ Z_4 L_4 len_4 ok_4)

theorem slok : ∀ i < S0.length, ((pcs S0 J0).getD i []).all (sJ mm128 0 TT T1 T0 Rall) = true := fun i h => by
  match i, h with
  | 0, _ => exact sl_0
  | 1, _ => exact sl_1
  | 2, _ => exact sl_2
  | 3, _ => exact sl_3
  | 4, _ => exact sl_4
  | n + 5, h => simp only [S0, List.length_cons, List.length_nil] at h; omega

theorem chk : J0.all (sJ mm128 0 TT T1 T0 Rall) = true := all_pcs _ S0 J0 len0 slok


theorem bits_xs (j : ℕ) (hj : j < 128) :
    xs.map (fun x => x.testBit j) = List.ofFn (fun i : Fin 7 => (pts128.getD j 0).testBit i) := by
  rw [xs_eq]
  simp only [List.map_ofFn, Function.comp_def, enc_bit, pts128, List.length_range, hj, decide_true, Bool.true_and]

theorem bridge (C : Circuit) (hC : FanInTwo C) (hf : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = fT x) :
    RchF mm128 0 TT (binCnt C.gates) (Cl0 xs.toFinset) := by
  have hm0 : mm128.testBit 0 = true := by decide
  have hwl : ∀ x ∈ xs, x < 2 ^ 128 := xs_lt
  refine sim_rchF (m := mm128) (L := 128) rfl hm0 C.gates xs (Cl0 xs.toFinset) hC ?_ hwl (Or.inr rfl) ⟨C.output, ?_⟩
  · intro x hx; rw [xs_canon x hx]; exact Or.inl (List.mem_toFinset.2 hx)
  · have hSimEq : (sim mm128 C.gates xs).getD C.output 0 = T1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 128
      · have hmj : mm128.testBit j = true := by
          unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hj]
        rw [← getD_bit, sim_bit hmj C.gates xs hC, bits_xs j hj]
        have hpt : pts128.getD j 0 = j := by
          rw [List.getD_eq_getElem _ _ (by simp [pts128, hj])]; simp [pts128]
        have h1 := hf (fun i : Fin 7 => j.testBit i)
        simp only [Circuit.eval, Circuit.wires] at h1
        rw [hpt, h1]
        have h2 := ti_ok ⟨j, hj⟩
        simp only [Fin.val_mk] at h2
        simp only [fT, h2, T1, Nat.testBit_and, hmj, Bool.and_true]
      · have hlt : (sim mm128 C.gates xs).getD C.output 0 < 2 ^ 128 :=
          getD_P (sim_lt (by unfold mm128; exact Nat.sub_lt (Nat.two_pow_pos 128) Nat.one_pos) C.gates xs hwl)
            (Nat.two_pow_pos 128) _
        have hlt2 : (sim mm128 C.gates xs).getD C.output 0 < 2 ^ j :=
          lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_eq_false_of_lt hlt2]
        have hT1lt : T1 < 2 ^ j := lt_of_lt_of_le T1_lt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_eq_false_of_lt hT1lt]
    rw [hSimEq]; rfl

theorem lowR : ∀ q < 10, ¬ RchF mm128 0 TT q (Cl0 xs.toFinset) := by
  have hm0 : mm128.testBit 0 = true := by decide
  refine imp_of_chk mm_lt T1_lt T0_lt hm0 h10_mm rfl tt_ne0 xs_nd xs_canon rfAll ?_
  simpa [J0, sJ] using chk

theorem binCnt_le_len : ∀ gs : List Gate, binCnt gs ≤ gs.length
  | [] => Nat.le_refl 0
  | g :: gs => by unfold binCnt; simp only [List.length_cons]; split_ifs <;> have := binCnt_le_len gs <;> omega

theorem binCnt_lt_len : ∀ gs : List Gate, gs.all (fun g => !isNot g.op) = false → binCnt gs + 1 ≤ gs.length
  | [], h => by simp at h
  | g :: gs, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff, Bool.not_eq_false', binCnt, List.length_cons] at h ⊢
    rcases h with h1 | h1
    · rw [h1]; simp only [ite_true, Nat.zero_add]; have := binCnt_le_len gs; omega
    · have := binCnt_lt_len gs h1; split_ifs <;> omega

theorem getD_append_bool (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false = if i < w.length then w.getD i false else if i = w.length then b else false := by
  induction w generalizing i with
  | nil => cases i <;> simp
  | cons x w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff,
        Nat.succ_inj]
      exact ih i

theorem wires_mono : ∀ (gs : List Gate) (w1 w2 : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    w1.length = w2.length →
    (∀ i, w1.getD i false = true → w2.getD i false = true) →
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w1).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w2).getD i false = true
  | [], _, _, _, _, hle, i, hi => hle i hi
  | g :: gs, w1, w2, hg, hlen, hle, i, hi => by
    simp only [List.foldl_cons] at hi ⊢
    have hg0 := hg g List.mem_cons_self
    have hb : g.op.eval (g.inputs.map fun j => w1.getD j false) = true →
        g.op.eval (g.inputs.map fun j => w2.getD j false) = true := by
      rcases hg0 with h | h <;> rw [h]
      · intro ha
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at ha ⊢
        intro j hj
        exact hle j (ha j hj)
      · intro ha
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at ha ⊢
        obtain ⟨j, hj, h1⟩ := ha
        exact ⟨j, hj, hle j h1⟩
    refine wires_mono gs _ _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h')) (by simp [hlen]) ?_ i hi
    intro k hk
    rw [getD_append_bool] at hk ⊢
    rw [← hlen]
    by_cases h1 : k < w1.length
    · rw [if_pos h1] at hk ⊢; exact hle k hk
    · rw [if_neg h1] at hk ⊢
      by_cases h2 : k = w1.length
      · rw [if_pos h2] at hk ⊢; exact hb hk
      · rw [if_neg h2] at hk; simp at hk

set_option maxHeartbeats 0 in
theorem fT_zero : fT (fun _ => false) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem fT_all : fT (fun _ => true) = false := by decide +kernel

theorem ofFn_false_getD (i : ℕ) : (List.ofFn (fun _ : Fin 7 => false)).getD i false = false := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _ + 7 => rfl

theorem no_mono (C : Circuit) (hC : FanInTwo C) (hf : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = fT x) :
    C.gates.all (fun g => !isNot g.op) = false := by
  by_contra hm
  have hmt : C.gates.all (fun g => !isNot g.op) = true := by
    cases h : C.gates.all (fun g => !isNot g.op)
    · exact absurd h hm
    · rfl
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hgm
    have h1 := (hC g hgm).1
    have h2 := List.all_eq_true.1 hmt g hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at h2; simp [isNot] at h2
  have h0 := hf (fun _ => false)
  rw [fT_zero] at h0
  have h1 := wires_mono C.gates (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true))
    hg (by simp) (fun i hi => absurd hi (by rw [ofFn_false_getD]; decide)) C.output h0
  have h2 : C.eval (List.ofFn (fun _ : Fin 7 => true)) = true := h1
  rw [hf] at h2
  rw [fT_all] at h2
  exact absurd h2 (by decide)

def wit : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.not, [16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 7 → Bool, wit.eval (List.ofFn x) = fT x := by decide +kernel

theorem upper : HasCircuitSize 7 fT 11 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_ok⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 fT t) : 11 ≤ t := by
  obtain ⟨C, hC, hs, hf⟩ := h
  have hbin : binCnt C.gates + 1 ≤ C.size := binCnt_lt_len C.gates (no_mono C hC hf)
  have hlow : 10 ≤ binCnt C.gates := by
    by_contra hlt
    exact lowR (binCnt C.gates) (by omega) (bridge C hC hf)
  omega

end PEqualNP.Outside.V_meta_96947__k11

theorem PEqualNP.Outside.V_meta_96947__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685575269626039118398254037048694079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685575269626039118398254037048694079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96947__k11.upper, PEqualNP.Outside.V_meta_96947__k11.lower⟩
