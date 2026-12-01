import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104927__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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
  | [], o, t0 => Nat.beq o 0 || Nat.beq t0 0
  | w :: l, o, t0 =>
    if Nat.beq o 0 || Nat.beq t0 0 then true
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
    · subst ho; rfl
    · by_cases ht : t0 = 0
      · subst ht; cases o <;> rfl
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, ho64, ht64, h => by
    unfold covF
    split_ifs
    · rfl
    · simp only [Bool.and_eq_true]
      have sub_eq : ∀ u : ℕ, u < 2 ^ 128 → u - (u &&& w) = u &&& (w ^^^ mm128) := by
        intro u hu64
        rw [Nat.and_comm u w, and_sub_eq_xor w u]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_xor]
        by_cases hi : i < 128
        · have hm : mm128.testBit i = true := by
            unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
          rw [hm]; cases w.testBit i <;> cases u.testBit i <;> rfl
        · have hu : u.testBit i = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu64 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hu]
      constructor
      · refine covF_ok l (o &&& w) (t0 &&& w)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ho64)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ht64) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hne⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hp.2, hq.2] at hne; exact absurd rfl hne
        · exact ⟨w', hw', hne⟩
      · rw [sub_eq o ho64, sub_eq t0 ht64]
        refine covF_ok l (o &&& (w ^^^ mm128)) (t0 &&& (w ^^^ mm128))
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ ho64)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ ht64) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hp hq
        have hp128 : p < 128 := Nat.lt_of_not_le fun hpge => by
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho64 (Nat.pow_le_pow_right (by omega) hpge))
          rw [hp.1] at this; exact absurd this (by decide)
        have hq128 : q < 128 := Nat.lt_of_not_le fun hqge => by
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ht64 (Nat.pow_le_pow_right (by omega) hqge))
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

theorem nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

theorem nat_blt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]

theorem nat_ble_false {a b : ℕ} : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

def cstz (z w : ℕ) : Bool :=
  let x := w &&& z
  Nat.beq x 0 || Nat.beq x z

theorem cstz_op4 {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (d a b : ℕ) (ha : cstz z2 a = true) :
    canon z2 lsb2 (op4 z1 lsb1 d a b) = 0 ∨
      canon z2 lsb2 (op4 z1 lsb1 d a b) = canon z2 lsb2 b := by
  obtain ⟨d', _, heq⟩ := op4_proj (z1 := z1) (lsb1 := lsb1) hsub hl2 d a b
  rw [heq]
  have hca : canon z2 lsb2 a = 0 := by
    rw [cstz_canon_iff hl2]
    simpa [cstz, Nat.beq_eq] using ha
  rw [hca]
  rcases op4_triv hl2 d' 0 (canon z2 lsb2 b) (canon_zero z2 lsb2) (canon_idem z2 lsb2 b hl2) (Or.inl rfl)
    with h | h | h
  · left; exact h
  · left; exact h
  · right; exact h

theorem cstz_op4_2 {z1 lsb1 z2 lsb2 : ℕ} (hsub : z2 &&& z1 = z2) (hl2 : z2.testBit lsb2 = true)
    (d a b : ℕ) (ha : cstz z2 a = true) (hb : cstz z2 b = true) :
    cstz z2 (op4 z1 lsb1 d a b) = true := by
  rw [cstz, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, ← cstz_canon_iff hl2]
  rcases cstz_op4 hsub hl2 d a b ha with h | h
  · exact h
  · rw [h, cstz_canon_iff hl2]; simpa [cstz, Nat.beq_eq] using hb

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
      · have ha0 : canon z2 lsb2 a ≠ 0 := by rw [Ne, cstz_canon_iff hl2]; simpa [cstz, nat_beq_false] using hc.1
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

def nw (v : ℕ) : List ℕ → Bool
  | [] => !(Nat.beq v 0)
  | x :: xs => !(Nat.beq v 0) && !(Nat.beq x v) && nwGo v xs
where
  nwGo (v : ℕ) : List ℕ → Bool
    | [] => true
    | x :: xs => !(Nat.beq x v) && nwGo v xs

def rmv (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if Nat.beq x a || Nat.beq x b then rmv a b xs else x :: rmv a b xs

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => Nat.beq x T
  | _ => false

def klt (d a b d' a' b' : ℕ) : Bool :=
  Nat.blt a a' || (Nat.beq a a' && (Nat.blt b b' || (Nat.beq b b' && Nat.blt d d')))

def alw (pr : ℕ × ℕ × ℕ × ℕ) (d a b : ℕ) : Bool :=
  Nat.beq pr.1 0 || Nat.beq a pr.1 || Nat.beq b pr.1 || klt pr.2.1 pr.2.2.1 pr.2.2.2 d a b

def trivz (rz v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& rz
  let vzc := rz - vz
  Nat.beq vz 0 || Nat.beq vz rz || go vz vzc l
where
  go (vz vzc : ℕ) : List ℕ → Bool
    | [] => false
    | w :: ws =>
      let wz := w &&& rz
      Nat.beq wz vz || Nat.beq wz vzc || go vz vzc ws

def updGo (v : ℕ) (l : List ℕ) : List ((ℕ × ℕ) × ℕ) → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | e :: rs, n :: ns => (if trivz e.1.1 v l = true then n else n + 1) :: updGo v l rs ns

def upd (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  updGo v l R nz

def czc (rz : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if cstz rz w then 1 else 0) + czc rz ws

def bokGo (k : ℕ) (l : List ℕ) : List ((ℕ × ℕ) × ℕ) → List ℕ → Bool
  | [], _ => true
  | _, [] => true
  | e :: rs, n :: ns => Nat.ble (e.2 + czc e.1.1 l) (n + k) && bokGo k l rs ns

def bok (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  bokGo k l R nz

def mkB (d a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (k : ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  if alw pr d a b = true then
    let v := op4 z0 lsb0 d a b
    if nw v l = true then
      let r := rmv a b l
      let p2 := (v, d, a, b)
      let n2 := upd R v l nz
      ([v :: r, v :: a :: r, v :: b :: r, v :: a :: b :: r].filter fun c => Nat.ble c.length (k + 1)).map
        fun c => (c, p2, n2)
    else []
  else []

def kids (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => l.flatMap fun b =>
    if a < b then
      mkB z0 lsb0 R 0 a b l pr nz k ++ mkB z0 lsb0 R 1 a b l pr nz k ++
        mkB z0 lsb0 R 2 a b l pr nz k ++ mkB z0 lsb0 R 3 a b l pr nz k
    else []

def prn (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  if Nat.blt (k + 2) l.length then true
  else if !(bok R (k + 1) l nz) then true
  else !(covF l T1 T0)

def allPairAux (p : ℕ → ℕ → Bool) (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: ys => (if Nat.blt a b then p a b else if Nat.blt b a then p b a else true) && allPairAux p a ys

def allPair (p : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: xs => allPairAux p a xs && allPair p xs

def srch (k : ℕ) : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun l _ _ => !(isT T l))
    (fun k Rec l pr nz =>
      if prn T1 T0 R k l nz then true
      else
        let lim := k + 1
        let tryOp (a b d : ℕ) : Bool :=
          if alw pr d a b then
            let v := op4 z0 lsb0 d a b
            if nw v l then
              let r := rmv a b l
              let rl := r.length
              let p2 := (v, d, a, b)
              let n2 := upd R v l nz
              (if Nat.ble (rl + 1) lim then Rec (v :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 2) lim then Rec (v :: a :: r) p2 n2 && Rec (v :: b :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 3) lim then Rec (v :: a :: b :: r) p2 n2 else true)
            else true
          else true
        allPair (fun a b => tryOp a b 0 && tryOp a b 1 && tryOp a b 2 && tryOp a b 3) l) k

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

def skipJF (T1 T0 : ℕ) (R : List ((ℕ × ℕ) × ℕ)) (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  match j.1 with
  | 0 => true
  | k + 1 => prn T1 T0 R k j.2.1 j.2.2.2

theorem mem_of_mem_subs {a : ℕ} : ∀ {b l : List ℕ}, l ∈ subs b → a ∈ l → a ∈ b
  | [], l, hl, ha => by simp [subs] at hl; subst hl; simp at ha
  | x :: b, l, hl, ha => by
    simp only [subs, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with ⟨y, hy, rfl | rfl⟩
    · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha')

theorem sJ_of_skipF {z0 lsb0 T T1 T0 : ℕ} {R : List ((ℕ × ℕ) × ℕ)}
    {j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ}
    (hT : T ∉ j.2.1) (hs : skipJF T1 T0 R j = true) : sJ z0 lsb0 T T1 T0 R j = true := by
  rcases j with ⟨k, l, pr, nz⟩
  cases k with
  | zero =>
    change !(isT T l) = true
    cases l with
    | nil => simp [isT]
    | cons x xs =>
      cases xs with
      | nil =>
        have hnx : x ≠ T := fun h => hT (h ▸ List.mem_cons_self ..)
        simp [isT, Nat.beq_eq, hnx]
      | cons y ys => simp [isT]
  | succ k =>
    simp only [skipJF] at hs
    simp only [sJ, srch, hs, ite_true]

theorem chkF_of_live {z0 lsb0 T T1 T0 L : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0 R b L).filter (fun j => !(skipJF T1 T0 R j)) = J1)
    (hJ1 : J1.all (sJ z0 lsb0 T T1 T0 R) = true) :
    (jobs0 R b L).all (sJ z0 lsb0 T T1 T0 R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJF T1 T0 R j = true
  · have hsub : j.2.1 ∈ subs b := by
      simp only [jobs0, List.mem_flatMap, List.mem_map] at hj
      rcases hj with ⟨l, hl, _, _, rfl⟩
      exact hl
    exact sJ_of_skipF (fun h => hTb (mem_of_mem_subs hsub h)) hs
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem mem_rmv {a b x : ℕ} : ∀ {l : List ℕ}, x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b
  | [] => by simp [rmv]
  | y :: ys => by
    unfold rmv
    by_cases hy : (Nat.beq y a || Nat.beq y b) = true
    · rw [if_pos hy]
      simp only [Bool.or_eq_true, Nat.beq_eq] at hy
      rw [mem_rmv]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · rcases hy with rfl | rfl <;> contradiction
        · exact ⟨h1, h2, h3⟩
    · rw [if_neg hy]
      have hy' : (Nat.beq y a || Nat.beq y b) = false := Bool.eq_false_iff.mpr hy
      simp only [Bool.or_eq_false_iff, nat_beq_false] at hy'
      simp only [List.mem_cons, mem_rmv]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Or.inl rfl, hy'.1, hy'.2⟩
        · exact ⟨Or.inr h1, h2, h3⟩
      · rintro ⟨rfl | h1, h2, h3⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2, h3⟩

theorem allPairAux_true {p : ℕ → ℕ → Bool} {a : ℕ} :
    ∀ {ys : List ℕ}, allPairAux p a ys = true → ∀ b ∈ ys, a < b → p a b = true
  | [], _, _, hb, _ => by simp at hb
  | y :: ys, h, b, hb, hlt => by
    simp only [allPairAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hb with rfl | hmem
    · simp only [Nat.blt_eq.mpr hlt, ite_true] at h; exact h.1
    · exact allPairAux_true h.2 b hmem hlt

theorem allPairAux_true2 {p : ℕ → ℕ → Bool} {b : ℕ} :
    ∀ {ys : List ℕ}, allPairAux p b ys = true → ∀ a ∈ ys, a < b → p a b = true
  | [], _, _, ha, _ => by simp at ha
  | y :: ys, h, a, ha, hlt => by
    simp only [allPairAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | hmem
    · have hf : Nat.blt b a = false := nat_blt_false.mpr (by omega)
      simp only [hf, Bool.false_eq_true, ite_false, Nat.blt_eq.mpr hlt, ite_true] at h; exact h.1
    · exact allPairAux_true2 h.2 a hmem hlt

theorem allPair_true {p : ℕ → ℕ → Bool} :
    ∀ {l : List ℕ}, allPair p l = true → ∀ a ∈ l, ∀ b ∈ l, a < b → p a b = true
  | [], _, _, ha, _, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb, hlt => by
    simp only [allPair, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · omega
    · exact allPairAux_true h.1 b hb' hlt
    · exact allPairAux_true2 h.1 a ha' hlt
    · exact allPair_true h.2 a ha' b hb' hlt

theorem allPairAux_of_mem {p : ℕ → ℕ → Bool} {a : ℕ} :
    ∀ {ys : List ℕ}, (∀ b ∈ ys, a < b → p a b = true) → (∀ b ∈ ys, b < a → p b a = true) →
      allPairAux p a ys = true
  | [], _, _ => rfl
  | y :: ys, h1, h2 => by
    simp only [allPairAux, Bool.and_eq_true]
    refine ⟨?_, allPairAux_of_mem (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb))⟩
    by_cases hlt : a < y
    · simp [Nat.blt_eq.mpr hlt, h1 y List.mem_cons_self hlt]
    · have hf : Nat.blt a y = false := nat_blt_false.mpr hlt
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hy : y < a
      · simp [Nat.blt_eq.mpr hy, h2 y List.mem_cons_self hy]
      · have hyf : Nat.blt y a = false := nat_blt_false.mpr hy
        simp [hyf]

theorem allPair_of_mem {p : ℕ → ℕ → Bool} :
    ∀ {l : List ℕ}, (∀ a ∈ l, ∀ b ∈ l, a < b → p a b = true) → allPair p l = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allPair, Bool.and_eq_true]
    refine ⟨allPairAux_of_mem (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))
      (fun b hb => h b (List.mem_cons_of_mem _ hb) x List.mem_cons_self),
      allPair_of_mem (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩

theorem nwGo_ok {v : ℕ} : ∀ {xs : List ℕ}, v ∉ xs → nw.nwGo v xs = true
  | [], _ => rfl
  | x :: xs, hv => by
    simp only [List.mem_cons, not_or] at hv
    have hx : Nat.beq x v = false := nat_beq_false.mpr (Ne.symm hv.1)
    simp [nw.nwGo, hx, nwGo_ok hv.2]

theorem nw_ok {v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl0 S) :
    nw v l = true := by
  simp only [mem_Cl0, not_or] at h
  have hv0 : Nat.beq v 0 = false := nat_beq_false.mpr h.2
  have hvl : v ∉ l := fun hm => h.1 (hS ▸ List.mem_toFinset.2 hm)
  cases l with
  | nil => simp [nw, hv0]
  | cons x xs =>
    simp only [List.mem_cons, not_or] at hvl
    have hx : Nat.beq x v = false := nat_beq_false.mpr (Ne.symm hvl.1)
    simp [nw, hv0, hx, nwGo_ok hvl.2]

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
    simp only [mkB, hal, ite_true, hnw, List.mem_map, List.mem_filter,
      Nat.ble_eq, Prod.mk.injEq, true_and, and_true]
    refine ⟨c, ⟨?_, hlen⟩, rfl⟩
    simpa using hc
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
  · simp [hm]
  · simp [hm]
  · simp [hm]
  · simp [hm]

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
      have e : srch z0 lsb0 T T1 T0 R (k + 1) l pr nz = (if prn T1 T0 R k l nz = true then true else
          let lim := k + 1
          let tryOp (a b dd : ℕ) : Bool :=
            if alw pr dd a b then
              let v := op4 z0 lsb0 dd a b
              if nw v l then
                let r := rmv a b l
                let rl := r.length
                let p2 := (v, dd, a, b)
                let n2 := upd R v l nz
                (if Nat.ble (rl + 1) lim then srch z0 lsb0 T T1 T0 R k (v :: r) p2 n2 else true) &&
                (if Nat.ble (rl + 2) lim then srch z0 lsb0 T T1 T0 R k (v :: a :: r) p2 n2 &&
                  srch z0 lsb0 T T1 T0 R k (v :: b :: r) p2 n2 else true) &&
                (if Nat.ble (rl + 3) lim then srch z0 lsb0 T T1 T0 R k (v :: a :: b :: r) p2 n2 else true)
              else true
            else true
          allPair (fun a b => tryOp a b 0 && tryOp a b 1 && tryOp a b 2 && tryOp a b 3) l) := rfl
      rw [e]
      by_cases hp : prn T1 T0 R k l nz = true
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ite_false]
        simp only [ex1, hp, Bool.false_eq_true, if_false, List.all_map] at h2
        have hk : ∀ x ∈ kids z0 lsb0 R k l pr nz,
            srch z0 lsb0 T T1 T0 R k x.1 x.2.1 x.2.2 = true := by
          intro x hx
          simpa [Function.comp_def, sJ] using List.all_eq_true.1 h2 x hx
        refine allPair_of_mem fun a ha b hb hlt => ?_
        have hop : ∀ dd, dd < 4 → (if alw pr dd a b = true then
            if nw (op4 z0 lsb0 dd a b) l = true then
              (if Nat.ble ((rmv a b l).length + 1) (k + 1) = true then
                srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 dd a b :: rmv a b l) (op4 z0 lsb0 dd a b, dd, a, b)
                  (upd R (op4 z0 lsb0 dd a b) l nz) else true) &&
              (if Nat.ble ((rmv a b l).length + 2) (k + 1) = true then
                srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 dd a b :: a :: rmv a b l) (op4 z0 lsb0 dd a b, dd, a, b)
                  (upd R (op4 z0 lsb0 dd a b) l nz) &&
                srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 dd a b :: b :: rmv a b l) (op4 z0 lsb0 dd a b, dd, a, b)
                  (upd R (op4 z0 lsb0 dd a b) l nz) else true) &&
              (if Nat.ble ((rmv a b l).length + 3) (k + 1) = true then
                srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 dd a b :: a :: b :: rmv a b l) (op4 z0 lsb0 dd a b, dd, a, b)
                  (upd R (op4 z0 lsb0 dd a b) l nz) else true)
            else true else true) = true := by
          intro dd hdd
          by_cases hal : alw pr dd a b = true
          · simp only [hal, ite_true]
            by_cases hnw : nw (op4 z0 lsb0 dd a b) l = true
            · simp only [hnw, ite_true]
              have K := mem_mkB (z0 := z0) (lsb0 := lsb0) (k := k) (R := R) (nz := nz) ha hb hlt hdd hnw hal
              simp only [Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · by_cases hlen : Nat.ble ((rmv a b l).length + 1) (k + 1) = true
                · simp only [hlen, ite_true]
                  have hle : (rmv a b l).length + 1 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))
                · simp [hlen]
              · by_cases hlen : Nat.ble ((rmv a b l).length + 2) (k + 1) = true
                · simp only [hlen, ite_true, Bool.and_eq_true]
                  have hle : (rmv a b l).length + 2 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact ⟨hk _ (K _ (by simp) (by simp only [List.length_cons]; omega)),
                    hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))⟩
                · simp [hlen]
              · by_cases hlen : Nat.ble ((rmv a b l).length + 3) (k + 1) = true
                · simp only [hlen, ite_true]
                  have hle : (rmv a b l).length + 3 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))
                · simp [hlen]
            · simp [hnw]
          · simp [hal]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨hop 0 (by omega), hop 1 (by omega)⟩, hop 2 (by omega)⟩, hop 3 (by omega)⟩

def ex1Sub (T1 T0 : ℕ) (x : ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :
    List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  (ex1 x.1.1.1 x.1.1.2 (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2).map fun j' => (x.1, x.2.1, j')

def exNSub (T1 T0 : ℕ) : ℕ →
    List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) →
    List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
  | 0, J => J
  | d + 1, J => exNSub T1 T0 d (J.flatMap (ex1Sub T1 T0))

theorem exNSub_ok (T1 T0 : ℕ) :
    ∀ (d : ℕ) (J : List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))),
    (exNSub T1 T0 d J).all (fun x => sJ x.1.1.1 x.1.1.2 (canon x.1.1.1 x.1.1.2 T1) (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2) = true →
    J.all (fun x => sJ x.1.1.1 x.1.1.2 (canon x.1.1.1 x.1.1.2 T1) (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro x hx
    have hx1 : (ex1 x.1.1.1 x.1.1.2 (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2).all
        (sJ x.1.1.1 x.1.1.2 (canon x.1.1.1 x.1.1.2 T1) (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1) = true := by
      rw [List.all_eq_true]
      intro j' hj'
      exact h1 (x.1, x.2.1, j') (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨j', hj', rfl⟩⟩)
    have hx2 := exN_ok 1 [x.2.2] (by simpa [exN] using hx1)
    simpa using List.all_eq_true.1 hx2 x.2.2 List.mem_cons_self

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem nodup_rmv {a b : ℕ} : ∀ {l : List ℕ}, l.Nodup → (rmv a b l).Nodup
  | [], _ => List.nodup_nil
  | y :: ys, h => by
    rw [List.nodup_cons] at h
    unfold rmv
    split_ifs
    · exact nodup_rmv h.2
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (mem_rmv.1 hm).1, nodup_rmv h.2⟩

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
  have hr : (rmv a b l).Nodup := nodup_rmv hl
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
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_blt_false, nat_beq_false] at h
  simp only [klt, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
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
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_blt_false, nat_beq_false]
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
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, updGo, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem len_upd (v : ℕ) (l : List ℕ) : ∀ (R : List ((ℕ × ℕ) × ℕ)) (nz : List ℕ), nz.length = R.length →
    (upd R v l nz).length = R.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := len_upd v l R nz (by simpa using h)
    simpa [upd, updGo] using ih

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

theorem trivz_go_mem {rz v vz vzc : ℕ} (hvz : vz = v &&& rz) (hvzc : vzc = rz - vz) :
    ∀ {l : List ℕ}, trivz.go rz vz vzc l = true → ∃ w ∈ l, w &&& rz = vz ∨ w &&& rz = vzc
  | [], h => by simp [trivz.go] at h
  | w :: ws, h => by
    simp only [trivz.go, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with (hw1 | hw2) | hw3
    · exact ⟨w, List.mem_cons_self .., Or.inl hw1⟩
    · exact ⟨w, List.mem_cons_self .., Or.inr hw2⟩
    · obtain ⟨w', hw', h⟩ := trivz_go_mem hvz hvzc hw3
      exact ⟨w', List.mem_cons_of_mem _ hw', h⟩

theorem trivz_mem_cl {rz rlsb v : ℕ} (hl : rz.testBit rlsb = true) {l : List ℕ} {S : Finset ℕ}
    (hS : l.toFinset = S) (htr : trivz rz v l = true) :
    canon rz rlsb v ∈ Cl0 (ImF rz rlsb S) := by
  simp only [trivz, Bool.or_eq_true, Nat.beq_eq] at htr
  rcases htr with (h0 | h1) | hgo
  · exact Or.inr ((cstz_canon_iff hl).2 (Or.inl h0))
  · exact Or.inr ((cstz_canon_iff hl).2 (Or.inr h1))
  · obtain ⟨w, hw, ew | ewc⟩ := trivz_go_mem rfl rfl hgo
    · refine Or.inl (Finset.mem_image.2 ⟨w, by rw [← hS]; exact List.mem_toFinset.2 hw, ?_⟩)
      rw [← canon_and_eq rz rlsb w, ← canon_and_eq rz rlsb v, ew]
    · refine Or.inl (Finset.mem_image.2 ⟨w, by rw [← hS]; exact List.mem_toFinset.2 hw, ?_⟩)
      rw [and_sub_eq_xor] at ewc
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

theorem czc_eq_filter (z : ℕ) : ∀ l : List ℕ, czc z l = (l.filter (cstz z)).length
  | [] => rfl
  | w :: ws => by
    unfold czc
    rw [List.filter_cons]
    cases hw : cstz z w
    · simp [czc_eq_filter z ws]
    · simp [czc_eq_filter z ws, Nat.add_comm]

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc_eq_filter z l]

theorem bokGo_eq_all_zip (k : ℕ) (l : List ℕ) :
    ∀ (R : List ((ℕ × ℕ) × ℕ)) (nz : List ℕ),
    bokGo k l R nz = (R.zip nz).all fun e => Nat.ble (e.1.2 + czc e.1.1.1 l) (e.2 + k)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: R, n :: nz => by
    simp only [bokGo, List.zip_cons_cons, List.all_cons, bokGo_eq_all_zip k l R nz]

theorem bok_ok {z0 lsb0 T k : ℕ} {R : List ((ℕ × ℕ) × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF z0 T R B) (hB : BInv T R nz l.toFinset B) (hl : l.Nodup)
    (hF : FrF z0 lsb0 T (k + 1) l.toFinset) (hmin : ∀ q < k + 1, ¬ RchF z0 lsb0 T q (Cl0 l.toFinset)) :
    bok R (k + 1) l nz = true := by
  rw [bok, bokGo_eq_all_zip, List.all_eq_true]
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
  simp only [Nat.ble_eq]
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
    have e : srch z0 lsb0 T T1 T0 R (k + 1) l pr nz = (if prn T1 T0 R k l nz = true then true else
        let lim := k + 1
        let tryOp (a b dd : ℕ) : Bool :=
          if alw pr dd a b then
            let v := op4 z0 lsb0 dd a b
            if nw v l then
              let r := rmv a b l
              let rl := r.length
              let p2 := (v, dd, a, b)
              let n2 := upd R v l nz
              (if Nat.ble (rl + 1) lim then srch z0 lsb0 T T1 T0 R k (v :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 2) lim then srch z0 lsb0 T T1 T0 R k (v :: a :: r) p2 n2 &&
                srch z0 lsb0 T T1 T0 R k (v :: b :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 3) lim then srch z0 lsb0 T T1 T0 R k (v :: a :: b :: r) p2 n2 else true)
            else true
          else true
        allPair (fun a b => tryOp a b 0 && tryOp a b 1 && tryOp a b 2 && tryOp a b 3) l) := rfl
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
      have hd : Nat.blt (k + 2) l.length = false := nat_blt_false.mpr (by omega)
      simp [prn, hd, hcv, hbk]
    simp only [hp, Bool.false_eq_true, ite_false] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fmF_min (frF_fm hF)
    obtain ⟨S1, hst1, hF1⟩ := hfm1
    have hinv1 := invF_child hst1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, Nat.beq_eq]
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
    have hpair := allPair_true hs a1 ha b1 hb hc1ab
    simp only [Bool.and_eq_true] at hpair
    have htry : (if alw pr d1 a1 b1 = true then
        if nw (op4 z0 lsb0 d1 a1 b1) l = true then
          (if Nat.ble ((rmv a1 b1 l).length + 1) (k + 1) = true then
            srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 d1 a1 b1 :: rmv a1 b1 l)
              (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) (upd R (op4 z0 lsb0 d1 a1 b1) l nz) else true) &&
          (if Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true then
            srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 d1 a1 b1 :: a1 :: rmv a1 b1 l)
              (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) (upd R (op4 z0 lsb0 d1 a1 b1) l nz) &&
            srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 d1 a1 b1 :: b1 :: rmv a1 b1 l)
              (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) (upd R (op4 z0 lsb0 d1 a1 b1) l nz) else true) &&
          (if Nat.ble ((rmv a1 b1 l).length + 3) (k + 1) = true then
            srch z0 lsb0 T T1 T0 R k (op4 z0 lsb0 d1 a1 b1 :: a1 :: b1 :: rmv a1 b1 l)
              (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) (upd R (op4 z0 lsb0 d1 a1 b1) l nz) else true)
        else true else true) = true := by
      rcases (by omega : d1 = 0 ∨ d1 = 1 ∨ d1 = 2 ∨ d1 = 3) with rfl | rfl | rfl | rfl
      · exact hpair.1.1.1
      · exact hpair.1.1.2
      · exact hpair.1.2
      · exact hpair.2
    simp only [hal, ite_true, hnw, Bool.and_eq_true] at htry
    have hszF : (insert (op4 z0 lsb0 d1 a1 b1) U).card ≤ k + 1 := frF_size hF1 hm'
    obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
      (P := fun c => c ∈ [op4 z0 lsb0 d1 a1 b1 :: rmv a1 b1 l, op4 z0 lsb0 d1 a1 b1 :: a1 :: rmv a1 b1 l,
        op4 z0 lsb0 d1 a1 b1 :: b1 :: rmv a1 b1 l, op4 z0 lsb0 d1 a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
      hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
    have hclen : c.length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup hc1, hc2]
      exact hszF
    have hc3 : srch z0 lsb0 T T1 T0 R k c (op4 z0 lsb0 d1 a1 b1, d1, a1, b1)
        (upd R (op4 z0 lsb0 d1 a1 b1) l nz) = true := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl
      · have hle : Nat.ble ((rmv a1 b1 l).length + 1) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true] at htry; exact htry.1.1
      · have hle : Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true, Bool.and_eq_true] at htry; exact htry.1.2.1
      · have hle : Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true, Bool.and_eq_true] at htry; exact htry.1.2.2
      · have hle : Nat.ble ((rmv a1 b1 l).length + 3) (k + 1) = true :=
          Nat.ble_eq.mpr (by simp only [List.length_cons] at hclen; omega)
        simp only [hle, ite_true] at htry; exact htry.2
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
    refine ih c (op4 z0 lsb0 d1 a1 b1, d1, a1, b1) _ hc1 hc3 ?_ hB'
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



def op2 (d a b : ℕ) : ℕ :=
  if d = 0 then a &&& b else a ||| b

theorem op2_comm (d a b : ℕ) : op2 d a b = op2 d b a := by
  unfold op2
  split_ifs <;> simp [Nat.and_comm, Nat.or_comm]

theorem op2_swap (d a b : ℕ) : ∃ d', d' < 2 ∧ op2 d a b = op2 d' b a := by
  by_cases hd : d = 0
  · exact ⟨0, by omega, by simp [op2, hd, Nat.and_comm]⟩
  · exact ⟨1, by omega, by simp [op2, hd, Nat.or_comm]⟩

theorem op2_lt {L : ℕ} {d a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) : op2 d a b < 2 ^ L := by
  unfold op2
  split_ifs
  · exact Nat.and_lt_two_pow a hb
  · exact Nat.or_lt_two_pow ha hb

theorem op2_and (d a b z : ℕ) (ha : a &&& z = a) (hb : b &&& z = b) : op2 d a b &&& z = op2 d a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ea := congrArg (fun t => t.testBit i) ha
  have eb := congrArg (fun t => t.testBit i) hb
  unfold op2
  split_ifs <;> simp only [Nat.testBit_and, Nat.testBit_or] at ea eb ⊢ <;>
    revert ea eb <;> cases a.testBit i <;> cases b.testBit i <;> cases z.testBit i <;> decide

theorem op2_proj (d a b z : ℕ) : op2 d a b &&& z = op2 d (a &&& z) (b &&& z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold op2
  split_ifs <;> simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases z.testBit i <;> decide

theorem op2_bop (f : Bool) (x y z : ℕ) : ∃ d, d < 2 ∧ (bop f x y) &&& z = op2 d (x &&& z) (y &&& z) := by
  cases f
  · refine ⟨0, by omega, ?_⟩
    simpa [bop, op2] using op2_proj 0 x y z
  · refine ⟨1, by omega, ?_⟩
    simpa [bop, op2] using op2_proj 1 x y z

theorem or_eq_self_of_and {x z : ℕ} (hx : x &&& z = x) : z ||| x = z := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ex := congrArg (fun t => t.testBit i) hx
  simp only [Nat.testBit_and, Nat.testBit_or] at ex ⊢
  revert ex
  cases x.testBit i <;> cases z.testBit i <;> decide

theorem op2_triv (z d a b : ℕ) (ha : a &&& z = a) (hb : b &&& z = b)
    (hc : a = 0 ∨ a = z ∨ b = 0 ∨ b = z ∨ a = b) :
    op2 d a b = 0 ∨ op2 d a b = z ∨ op2 d a b = a ∨ op2 d a b = b := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · by_cases hd : d = 0
    · left; simp [op2, hd]
    · right; right; right; simp [op2, hd]
  · by_cases hd : d = 0
    · right; right; right; simp only [op2, hd, ite_true]; rw [Nat.and_comm]; exact hb
    · right; left; simp [op2, hd, or_eq_self_of_and hb]
  · by_cases hd : d = 0
    · left; simp [op2, hd]
    · right; right; left; simp [op2, hd]
  · by_cases hd : d = 0
    · right; right; left; simp [op2, hd, ha]
    · right; left; simp only [op2, hd, ite_false]; rw [Nat.or_comm]; exact or_eq_self_of_and ha
  · by_cases hd : d = 0
    · right; right; left; simp [op2, hd]
    · right; right; left; simp [op2, hd]

def ClM (z : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = z}

theorem mem_ClM {z x : ℕ} {S : Finset ℕ} : x ∈ ClM z S ↔ x ∈ S ∨ x = 0 ∨ x = z := Iff.rfl

def RchM (T : ℕ) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨
      (∃ d a b, d < 2 ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ RchM T q (insert (op2 d a b) S))

theorem RchM.fin {T q : ℕ} {S : Set ℕ} (h : T ∈ S) : RchM T q S := by
  cases q with
  | zero => exact h
  | succ q => unfold RchM; exact Or.inl h

theorem RchM.two {T q : ℕ} {S : Set ℕ} (d a b : ℕ) (hd : d < 2) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (h : RchM T q (insert (op2 d a b) S)) : RchM T (q + 1) S := by
  unfold RchM; exact Or.inr ⟨d, a, b, hd, hab, ha, hb, h⟩

theorem RchM.rec' {T : ℕ} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h2 : ∀ q S d a b, d < 2 → a ≠ b → a ∈ S → b ∈ S → RchM T q (insert (op2 d a b) S) →
      M q (insert (op2 d a b) S) → M (q + 1) S) :
    ∀ q S, RchM T q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold RchM at h
    rcases h with h | ⟨d, a, b, hd, hab, ha, hb, h⟩
    · exact h0 _ S h
    · exact h2 q S d a b hd hab ha hb h (ih _ h)

theorem RchM.mono {T q : ℕ} {S : Set ℕ} (h : RchM T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → RchM T q' S' := by
  refine RchM.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → RchM T q' S')
    ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S d a b hd hab ha hb _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .two d a b hd hab (hS ha) (hS hb) (ih (by omega) (Set.insert_subset_insert hS))

def FrM (T : ℕ) : ℕ → Finset ℕ → Prop
  | 0, S => S = {T}
  | k + 1, S => ∃ d a b U, d < 2 ∧ a ≠ b ∧ S = insert a (insert b U) ∧
      FrM T k (insert (op2 d a b) U)

theorem FrM.last {T : ℕ} : FrM T 0 {T} := rfl

theorem FrM.two {T k : ℕ} {U : Finset ℕ} (d a b : ℕ) (hd : d < 2) (hab : a ≠ b)
    (h : FrM T k (insert (op2 d a b) U)) : FrM T (k + 1) (insert a (insert b U)) := by
  unfold FrM; exact ⟨d, a, b, U, hd, hab, rfl, h⟩

theorem FrM.rec' {T : ℕ} {M : ℕ → Finset ℕ → Prop}
    (h0 : M 0 {T})
    (h2 : ∀ k U d a b, d < 2 → a ≠ b → FrM T k (insert (op2 d a b) U) →
      M k (insert (op2 d a b) U) → M (k + 1) (insert a (insert b U))) :
    ∀ k S, FrM T k S → M k S := by
  intro k
  induction k with
  | zero => intro S h; unfold FrM at h; subst h; exact h0
  | succ k ih =>
    intro S h
    unfold FrM at h
    rcases h with ⟨d, a, b, U, hd, hab, rfl, h⟩
    exact h2 k U d a b hd hab h (ih _ h)

theorem FrM.rch {T k : ℕ} {S : Finset ℕ} (h : FrM T k S) :
    RchM T k (S : Set ℕ) := by
  refine FrM.rec' (M := fun k S => RchM T k (S : Set ℕ)) ?_ ?_ k S h
  · exact .fin (by simp)
  · intro k U d a b hd hab _ ih
    refine .two d a b hd hab (by simp) (by simp) (ih.mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem RchM.fr {T q : ℕ} {S : Set ℕ} (h : RchM T q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ FrM T k S0 := by
  refine RchM.rec' (M := fun q S => ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ FrM T k S0)
    ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, {T}, by simpa using h, .last⟩
  · intro q S d a b hd hab ha hb _ ih
    obtain ⟨k, hk, S1, hS1, hF⟩ := ih
    by_cases hv : op2 d a b ∈ S1
    · refine ⟨k + 1, by omega, insert a (insert b (S1.erase (op2 d a b))), ?_,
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

theorem freshM {z T k d a b : ℕ} {U : Finset ℕ} (hd : d < 2) (hab : a ≠ b)
    (hm : ∀ q < k + 1, ¬ RchM T q (ClM z (insert a (insert b U))))
    (hF : FrM T k (insert (op2 d a b) U)) :
    op2 d a b ∉ ClM z (insert a (insert b U)) ∧
      ∀ q < k, ¬ RchM T q (ClM z (insert (op2 d a b) U)) := by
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
    simp only [mem_ClM, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_ClM, Finset.mem_insert]
    tauto

theorem frM_size {z T : ℕ} : ∀ {k : ℕ} {S : Finset ℕ}, FrM T k S →
    (∀ q < k, ¬ RchM T q (ClM z S)) → S.card ≤ k + 1 := by
  intro k S h
  refine FrM.rec' (M := fun k S => (∀ q < k, ¬ RchM T q (ClM z S)) → S.card ≤ k + 1) ?_ ?_ k S h
  · intro _; simp
  · intro k U d a b hd hab hF ih hm
    obtain ⟨hv, hm'⟩ := freshM hd hab hm hF
    have h1 := ih hm'
    have hvU : op2 d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

def covM : List ℕ → ℕ → ℕ → Bool
  | [], o, t0 => Nat.beq o 0 || Nat.beq t0 0
  | w :: l, o, t0 =>
    if Nat.beq o 0 || Nat.beq t0 0 then true
    else
      let ow := o &&& w
      covM l ow (t0 &&& w) && covM l (o - ow) t0

theorem covM_ok : ∀ (l : List ℕ) (o t0 : ℕ), o < 2 ^ 128 → t0 < 2 ^ 128 →
    (∀ p q, o.testBit p = true → t0.testBit q = true →
      ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) →
    covM l o t0 = true
  | [], o, t0, _, _, h => by
    unfold covM
    by_cases ho : o = 0
    · subst ho; rfl
    · by_cases ht : t0 = 0
      · subst ht; cases o <;> rfl
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, ho64, ht64, h => by
    unfold covM
    split_ifs
    · rfl
    · simp only [Bool.and_eq_true]
      have sub_eq : ∀ u : ℕ, u < 2 ^ 128 → u - (u &&& w) = u &&& (w ^^^ mm128) := by
        intro u hu64
        rw [Nat.and_comm u w, and_sub_eq_xor w u]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, Nat.testBit_xor]
        by_cases hi : i < 128
        · have hm : mm128.testBit i = true := by
            unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hi]
          rw [hm]; cases w.testBit i <;> cases u.testBit i <;> rfl
        · have hu : u.testBit i = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu64 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hu]
      constructor
      · refine covM_ok l (o &&& w) (t0 &&& w)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ho64)
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow w ht64) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hwp, hwq⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hq.2] at hwq; exact Bool.noConfusion hwq
        · exact ⟨w', hw', hwp, hwq⟩
      · rw [sub_eq o ho64]
        refine covM_ok l (o &&& (w ^^^ mm128)) t0
          (by rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ ho64) ht64 ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hp
        have hp128 : p < 128 := Nat.lt_of_not_le fun hpge => by
          have := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho64 (Nat.pow_le_pow_right (by omega) hpge))
          rw [hp.1] at this; exact absurd this (by decide)
        have hmp : mm128.testBit p = true := by
          unfold mm128; rw [Nat.testBit_two_pow_sub_one]; simp [hp128]
        have hwp0 : w.testBit p = false := by
          have hp2 := hp.2; rw [hmp] at hp2; revert hp2; cases w.testBit p <;> decide
        obtain ⟨w', hw', hwp, hwq⟩ := h p q hp.1 hq
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hwp0] at hwp; exact absurd hwp Bool.false_ne_true
        · exact ⟨w', hw', hwp, hwq⟩

theorem frM_sep {T T1 T0 : ℕ}
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      T.testBit p = true ∧ T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrM T k S →
      ∀ p q, T1.testBit p = true → T0.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S hF
  refine FrM.rec' (M := fun k S => ∀ p q, T1.testBit p = true → T0.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ k S hF
  · intro p q hp hq
    exact ⟨T, Finset.mem_singleton_self _, h10 p q hp hq⟩
  · intro k U d a b _ _ _ ih p q hp hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih p q hp hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · unfold op2 at hwp hwq
      by_cases hd0 : d = 0
      · simp only [hd0, ite_true, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hwp hwq
        rcases hwq with haq | hbq
        · exact ⟨a, by simp, hwp.1, haq⟩
        · exact ⟨b, by simp, hwp.2, hbq⟩
      · simp only [hd0, ite_false, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hwp hwq
        rcases hwp with hap | hbp
        · exact ⟨a, by simp, hap, hwq.1⟩
        · exact ⟨b, by simp, hbp, hwq.2⟩
    · exact ⟨w, by simp [hw], hwp, hwq⟩

def ImM (z : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun w => w &&& z

theorem mem_ClMImM {z x : ℕ} {S : Finset ℕ} :
    x ∈ ClM z (ImM z S) ↔ (∃ w ∈ S, w &&& z = x) ∨ x = 0 ∨ x = z := by
  simp [mem_ClM, ImM]

theorem cstz_op2 (z d a b : ℕ) (ha : cstz z a = true) :
    op2 d a b &&& z = 0 ∨ op2 d a b &&& z = z ∨ op2 d a b &&& z = b &&& z := by
  rw [op2_proj]
  simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at ha
  rcases ha with ha0 | haz
  · rw [ha0]
    by_cases hd0 : d = 0
    · left; simp [op2, hd0]
    · right; right; simp [op2, hd0]
  · rw [haz]
    by_cases hd0 : d = 0
    · right; right; simp [op2, hd0, Nat.and_comm, Nat.and_assoc]
    · right; left; simp [op2, hd0, or_eq_self_of_and (x := b &&& z) (z := z) (by simp [Nat.and_assoc])]

theorem cstz_op2_2 (z d a b : ℕ) (ha : cstz z a = true) (hb : cstz z b = true) :
    cstz z (op2 d a b) = true := by
  rw [cstz, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]
  rcases cstz_op2 z d a b ha with h | h | h
  · left; exact h
  · right; exact h
  · rw [h]; simpa [cstz, Nat.beq_eq] using hb

theorem projM {z1 T z2 : ℕ} (hsub : z2 &&& z1 = z2)
    (hTz0 : T &&& z2 ≠ 0) (hTzz : T &&& z2 ≠ z2) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrM T k S → (∀ q < k, ¬ RchM T q (ClM z1 S)) →
      ∃ q, q + (S.filter fun w => cstz z2 w = true).card ≤ k ∧
        RchM (T &&& z2) q (ClM z2 (ImM z2 S)) := by
  intro k S h hmin
  refine FrM.rec' (M := fun k S => (∀ q < k, ¬ RchM T q (ClM z1 S)) →
    ∃ q, q + (S.filter fun w => cstz z2 w = true).card ≤ k ∧
      RchM (T &&& z2) q (ClM z2 (ImM z2 S))) ?_ ?_ k S h hmin
  · intro _
    refine ⟨0, ?_, .fin (mem_ClMImM.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z2 T = false := by
      cases h : cstz z2 T
      · rfl
      · exfalso
        simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at h
        rcases h with h0 | hz
        · exact hTz0 h0
        · exact hTzz hz
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k U d a b hd hab hF ih hm
    obtain ⟨hv, hm'⟩ := freshM hd hab hm hF
    have hvU : op2 d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih hm'
    have hS : ∀ w ∈ insert (op2 d a b) U,
        w &&& z2 ∈ ClM z2 (ImM z2 (insert a (insert b U))) ∨ w = op2 d a b := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_ClMImM.2 (Or.inl ⟨w, by simp [hw], rfl⟩))
    by_cases hc : cstz z2 a = true ∨ cstz z2 b = true
    · have hvin : (op2 d a b) &&& z2 ∈ ClM z2 (ImM z2 (insert a (insert b U))) := by
        rcases hc with hca | hcb
        · rcases cstz_op2 z2 d a b hca with e | e | e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr e)
          · rw [e]; exact mem_ClMImM.2 (Or.inl ⟨b, by simp, rfl⟩)
        · rw [op2_comm]
          rcases cstz_op2 z2 d b a hcb with e | e | e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr e)
          · rw [e]; exact mem_ClMImM.2 (Or.inl ⟨a, by simp, rfl⟩)
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z2 a (insert b U)
        have h2 := card_ins_le z2 b U
        by_cases hcv : cstz z2 (op2 d a b) = true
        · rw [card_ins_c z2 _ U hcv hvU] at hq
          split_ifs at h1 h2 <;> omega
        · simp only [Bool.not_eq_true] at hcv
          rw [card_ins_nc z2 _ U hcv] at hq
          rcases hc with hca | hcb
          · by_cases hcb : cstz z2 b = true
            · exact absurd (cstz_op2_2 z2 d a b hca hcb) (by rw [hcv]; simp)
            · rw [if_pos hca] at h1; rw [if_neg hcb] at h2; omega
          · by_cases hca : cstz z2 a = true
            · exact absurd (cstz_op2_2 z2 d a b hca hcb) (by rw [hcv]; simp)
            · rw [if_neg hca] at h1; rw [if_pos hcb] at h2; omega
      · intro x hx
        rcases mem_ClMImM.1 hx with ⟨w, hw, rfl⟩ | h0 | hzz
        · rcases hS w hw with h | rfl
          · exact h
          · exact hvin
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr hzz)
    · push Not at hc
      simp only [Bool.not_eq_true] at hc
      by_cases heqc : a &&& z2 = b &&& z2
      · have hvin : (op2 d a b) &&& z2 ∈ ClM z2 (ImM z2 (insert a (insert b U))) := by
          rw [op2_proj, heqc]
          rcases op2_triv z2 d (b &&& z2) (b &&& z2) (by simp [Nat.and_assoc]) (by simp [Nat.and_assoc])
              (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · rw [h]; exact mem_ClMImM.2 (Or.inl ⟨b, by simp, rfl⟩)
          · rw [h]; exact mem_ClMImM.2 (Or.inl ⟨b, by simp, rfl⟩)
        refine ⟨q, ?_, hr.mono le_rfl ?_⟩
        · have e1 : ((insert a (insert b U)).filter fun w => cstz z2 w = true).card =
              (U.filter fun w => cstz z2 w = true).card := by
            rw [card_ins_nc z2 a _ hc.1, card_ins_nc z2 b _ hc.2]
          rw [e1]
          have := card_mono_ins z2 (op2 d a b) U
          omega
        · intro x hx
          rcases mem_ClMImM.1 hx with ⟨w, hw, rfl⟩ | h0 | hzz
          · rcases hS w hw with h | rfl
            · exact h
            · exact hvin
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr hzz)
      · refine ⟨q + 1, ?_, ?_⟩
        · have e1 : ((insert a (insert b U)).filter fun w => cstz z2 w = true).card =
              (U.filter fun w => cstz z2 w = true).card := by
            rw [card_ins_nc z2 a _ hc.1, card_ins_nc z2 b _ hc.2]
          rw [e1]
          have := card_mono_ins z2 (op2 d a b) U
          omega
        · refine .two d (a &&& z2) (b &&& z2) hd heqc
            (mem_ClMImM.2 (Or.inl ⟨a, by simp, rfl⟩)) (mem_ClMImM.2 (Or.inl ⟨b, by simp, rfl⟩))
            (hr.mono le_rfl ?_)
          intro x hx
          rcases mem_ClMImM.1 hx with ⟨w, hw, rfl⟩ | h0 | hzz
          · rcases hS w hw with h | rfl
            · exact Set.mem_insert_iff.2 (Or.inr h)
            · exact Set.mem_insert_iff.2 (Or.inl (op2_proj d a b z2))
          · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
          · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr hzz)))

section SM
variable (z0 T T1 T0 : ℕ) (R : List (ℕ × ℕ))

def nwM (v : ℕ) : List ℕ → Bool
  | [] => !(Nat.beq v 0) && !(Nat.beq v z0)
  | x :: xs => !(Nat.beq v 0) && !(Nat.beq v z0) && !(Nat.beq x v) && nwMGo v xs
where
  nwMGo (v : ℕ) : List ℕ → Bool
    | [] => true
    | x :: xs => !(Nat.beq x v) && nwMGo v xs

def trivM (rz v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& rz
  Nat.beq vz 0 || Nat.beq vz rz || go vz l
where
  go (vz : ℕ) : List ℕ → Bool
    | [] => false
    | w :: ws => Nat.beq (w &&& rz) vz || go vz ws

def updMGo (v : ℕ) (l : List ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | e :: rs, n :: ns => (if trivM e.1 v l = true then n else n + 1) :: updMGo v l rs ns

def updM (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  updMGo v l R nz

def bokMGo (k : ℕ) (l : List ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _, [] => true
  | e :: rs, n :: ns => Nat.ble (e.2 + czc e.1 l) (n + k) && bokMGo k l rs ns

def bokM (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  bokMGo k l R nz

def mkBM (d a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (k : ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  if alw pr d a b = true then
    let v := op2 d a b
    if nwM z0 v l = true then
      let r := rmv a b l
      let p2 := (v, d, a, b)
      let n2 := updM R v l nz
      ([v :: r, v :: a :: r, v :: b :: r, v :: a :: b :: r].filter fun c => Nat.ble c.length (k + 1)).map
        fun c => (c, p2, n2)
    else []
  else []

def kidsM (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => l.flatMap fun b =>
    if a < b then
      mkBM z0 R 0 a b l pr nz k ++ mkBM z0 R 1 a b l pr nz k
    else []

def prnM (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  if Nat.blt (k + 2) l.length then true
  else if !(bokM R (k + 1) l nz) then true
  else !(covM l T1 T0)

def srchM (k : ℕ) : List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun l _ _ => !(isT T l))
    (fun k Rec l pr nz =>
      if prnM T1 T0 R k l nz then true
      else
        let lim := k + 1
        let tryOp (a b dd : ℕ) : Bool :=
          if alw pr dd a b then
            let v := op2 dd a b
            if nwM z0 v l then
              let r := rmv a b l
              let rl := r.length
              let p2 := (v, dd, a, b)
              let n2 := updM R v l nz
              (if Nat.ble (rl + 1) lim then Rec (v :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 2) lim then Rec (v :: a :: r) p2 n2 && Rec (v :: b :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 3) lim then Rec (v :: a :: b :: r) p2 n2 else true)
            else true
          else true
        allPair (fun a b => tryOp a b 0 && tryOp a b 1) l) k

def sJM (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  srchM z0 T T1 T0 R j.1 j.2.1 j.2.2.1 j.2.2.2

def ex1M (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match j with
  | (0, l, pr, nz) => [(0, l, pr, nz)]
  | (k + 1, l, pr, nz) => if prnM T1 T0 R k l nz = true then [] else
      (kidsM z0 R k l pr nz).map fun e => (k, e.1, e.2.1, e.2.2)

def exNM : ℕ → List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, J => J
  | d + 1, J => exNM d (J.flatMap (ex1M z0 T1 T0 R))

end SM

def jobs0M (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs b).flatMap fun l => (List.range L).map fun k =>
    (k, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def skipJM (T1 T0 : ℕ) (R : List (ℕ × ℕ)) (j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  match j.1 with
  | 0 => true
  | k + 1 => prnM T1 T0 R k j.2.1 j.2.2.2

theorem sJM_of_skipM {z0 T T1 T0 : ℕ} {R : List (ℕ × ℕ)}
    {j : ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ}
    (hT : T ∉ j.2.1) (hs : skipJM T1 T0 R j = true) : sJM z0 T T1 T0 R j = true := by
  rcases j with ⟨k, l, pr, nz⟩
  cases k with
  | zero =>
    change !(isT T l) = true
    cases l with
    | nil => simp [isT]
    | cons x xs =>
      cases xs with
      | nil =>
        have hnx : x ≠ T := fun h => hT (h ▸ List.mem_cons_self ..)
        simp [isT, Nat.beq_eq, hnx]
      | cons y ys => simp [isT]
  | succ k =>
    simp only [skipJM] at hs
    simp only [sJM, srchM, hs, ite_true]

theorem chkM_of_live {z0 T T1 T0 L : ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0M R b L).filter (fun j => !(skipJM T1 T0 R j)) = J1)
    (hJ1 : J1.all (sJM z0 T T1 T0 R) = true) :
    (jobs0M R b L).all (sJM z0 T T1 T0 R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJM T1 T0 R j = true
  · have hsub : j.2.1 ∈ subs b := by
      simp only [jobs0M, List.mem_flatMap, List.mem_map] at hj
      rcases hj with ⟨l, hl, _, _, rfl⟩
      exact hl
    exact sJM_of_skipM (fun h => hTb (mem_of_mem_subs hsub h)) hs
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem nwMGo_ok {v : ℕ} : ∀ {xs : List ℕ}, v ∉ xs → nwM.nwMGo v xs = true
  | [], _ => rfl
  | x :: xs, hv => by
    simp only [List.mem_cons, not_or] at hv
    have hx : Nat.beq x v = false := nat_beq_false.mpr (Ne.symm hv.1)
    simp [nwM.nwMGo, hx, nwMGo_ok hv.2]

theorem nwM_ok {z0 v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ ClM z0 S) :
    nwM z0 v l = true := by
  simp only [mem_ClM, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hv0 : Nat.beq v 0 = false := nat_beq_false.mpr h2
  have hvz : Nat.beq v z0 = false := nat_beq_false.mpr h3
  have hvl : v ∉ l := fun hm => h1 (hS ▸ List.mem_toFinset.2 hm)
  cases l with
  | nil => simp [nwM, hv0, hvz]
  | cons x xs =>
    simp only [List.mem_cons, not_or] at hvl
    have hx : Nat.beq x v = false := nat_beq_false.mpr (Ne.symm hvl.1)
    simp [nwM, hv0, hvz, hx, nwMGo_ok hvl.2]

theorem mem_mkBM {z0 k d a b : ℕ} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a < b) (hd : d < 2)
    (hnw : nwM z0 (op2 d a b) l = true) (hal : alw pr d a b = true) :
    ∀ c ∈ [op2 d a b :: rmv a b l, op2 d a b :: a :: rmv a b l,
      op2 d a b :: b :: rmv a b l, op2 d a b :: a :: b :: rmv a b l],
      c.length ≤ k + 1 →
      (c, (op2 d a b, d, a, b), updM R (op2 d a b) l nz) ∈ kidsM z0 R k l pr nz := by
  intro c hc hlen
  simp only [kidsM, List.mem_flatMap]
  refine ⟨a, ha, b, hb, ?_⟩
  rw [if_pos hlt]
  have hm : (c, (op2 d a b, d, a, b), updM R (op2 d a b) l nz) ∈
      mkBM z0 R d a b l pr nz k := by
    simp only [mkBM, hal, ite_true, hnw, List.mem_map, List.mem_filter,
      Nat.ble_eq, Prod.mk.injEq, true_and, and_true]
    refine ⟨c, ⟨?_, hlen⟩, rfl⟩
    simpa using hc
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · simp [hm]
  · simp [hm]

theorem exNM_ok {z0 T T1 T0 : ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
    (exNM z0 T1 T0 R d J).all (sJM z0 T T1 T0 R) = true → J.all (sJM z0 T T1 T0 R) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro j hj
    have h2 : (ex1M z0 T1 T0 R j).all (sJM z0 T T1 T0 R) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact h1 x (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    obtain ⟨k, l, pr, nz⟩ := j
    cases k with
    | zero => simpa [ex1M] using h2
    | succ k =>
      show srchM z0 T T1 T0 R (k + 1) l pr nz = true
      have e : srchM z0 T T1 T0 R (k + 1) l pr nz = (if prnM T1 T0 R k l nz = true then true else
          let lim := k + 1
          let tryOp (a b dd : ℕ) : Bool :=
            if alw pr dd a b then
              let v := op2 dd a b
              if nwM z0 v l then
                let r := rmv a b l
                let rl := r.length
                let p2 := (v, dd, a, b)
                let n2 := updM R v l nz
                (if Nat.ble (rl + 1) lim then srchM z0 T T1 T0 R k (v :: r) p2 n2 else true) &&
                (if Nat.ble (rl + 2) lim then srchM z0 T T1 T0 R k (v :: a :: r) p2 n2 &&
                  srchM z0 T T1 T0 R k (v :: b :: r) p2 n2 else true) &&
                (if Nat.ble (rl + 3) lim then srchM z0 T T1 T0 R k (v :: a :: b :: r) p2 n2 else true)
              else true
            else true
          allPair (fun a b => tryOp a b 0 && tryOp a b 1) l) := rfl
      rw [e]
      by_cases hp : prnM T1 T0 R k l nz = true
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ite_false]
        simp only [ex1M, hp, Bool.false_eq_true, if_false, List.all_map] at h2
        have hk : ∀ x ∈ kidsM z0 R k l pr nz,
            srchM z0 T T1 T0 R k x.1 x.2.1 x.2.2 = true := by
          intro x hx
          simpa [Function.comp_def, sJM] using List.all_eq_true.1 h2 x hx
        refine allPair_of_mem fun a ha b hb hlt => ?_
        have hop : ∀ dd, dd < 2 → (if alw pr dd a b = true then
            if nwM z0 (op2 dd a b) l = true then
              (if Nat.ble ((rmv a b l).length + 1) (k + 1) = true then
                srchM z0 T T1 T0 R k (op2 dd a b :: rmv a b l) (op2 dd a b, dd, a, b)
                  (updM R (op2 dd a b) l nz) else true) &&
              (if Nat.ble ((rmv a b l).length + 2) (k + 1) = true then
                srchM z0 T T1 T0 R k (op2 dd a b :: a :: rmv a b l) (op2 dd a b, dd, a, b)
                  (updM R (op2 dd a b) l nz) &&
                srchM z0 T T1 T0 R k (op2 dd a b :: b :: rmv a b l) (op2 dd a b, dd, a, b)
                  (updM R (op2 dd a b) l nz) else true) &&
              (if Nat.ble ((rmv a b l).length + 3) (k + 1) = true then
                srchM z0 T T1 T0 R k (op2 dd a b :: a :: b :: rmv a b l) (op2 dd a b, dd, a, b)
                  (updM R (op2 dd a b) l nz) else true)
            else true else true) = true := by
          intro dd hdd
          by_cases hal : alw pr dd a b = true
          · simp only [hal, ite_true]
            by_cases hnw : nwM z0 (op2 dd a b) l = true
            · simp only [hnw, ite_true]
              have K := mem_mkBM (z0 := z0) (k := k) (R := R) (nz := nz) ha hb hlt hdd hnw hal
              simp only [Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · by_cases hlen : Nat.ble ((rmv a b l).length + 1) (k + 1) = true
                · simp only [hlen, ite_true]
                  have hle : (rmv a b l).length + 1 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))
                · simp [hlen]
              · by_cases hlen : Nat.ble ((rmv a b l).length + 2) (k + 1) = true
                · simp only [hlen, ite_true, Bool.and_eq_true]
                  have hle : (rmv a b l).length + 2 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact ⟨hk _ (K _ (by simp) (by simp only [List.length_cons]; omega)),
                    hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))⟩
                · simp [hlen]
              · by_cases hlen : Nat.ble ((rmv a b l).length + 3) (k + 1) = true
                · simp only [hlen, ite_true]
                  have hle : (rmv a b l).length + 3 ≤ k + 1 := Nat.ble_eq.mp hlen
                  exact hk _ (K _ (by simp) (by simp only [List.length_cons]; omega))
                · simp [hlen]
            · simp [hnw]
          · simp [hal]
        simp only [Bool.and_eq_true]
        exact ⟨hop 0 (by omega), hop 1 (by omega)⟩

def ex1SubM (T1 T0 : ℕ) (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  (ex1M x.1.1 (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1 x.2.2).map fun j' => (x.1, x.2.1, j')

def exNSubM (T1 T0 : ℕ) : ℕ →
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) →
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))
  | 0, J => J
  | d + 1, J => exNSubM T1 T0 d (J.flatMap (ex1SubM T1 T0))

theorem exNSubM_ok (T1 T0 : ℕ) :
    ∀ (d : ℕ) (J : List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ))),
    (exNSubM T1 T0 d J).all (fun x => sJM x.1.1 (T1 &&& x.1.1) (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1 x.2.2) = true →
    J.all (fun x => sJM x.1.1 (T1 &&& x.1.1) (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1 x.2.2) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro x hx
    have hx1 : (ex1M x.1.1 (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1 x.2.2).all
        (sJM x.1.1 (T1 &&& x.1.1) (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1) = true := by
      rw [List.all_eq_true]
      intro j' hj'
      exact h1 (x.1, x.2.1, j') (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨j', hj', rfl⟩⟩)
    have hx2 := exNM_ok 1 [x.2.2] (by simpa [exNM] using hx1)
    simpa using List.all_eq_true.1 hx2 x.2.2 List.mem_cons_self

def StM (S S' : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ U, S = insert a (insert b U) ∧ S' = insert (op2 d a b) U ∧ d < 2 ∧ a < b

def FMvM (T k : ℕ) (S : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ S', StM S S' d a b ∧ FrM T k S'

theorem frM_fm {T k : ℕ} {S : Finset ℕ} (h : FrM T (k + 1) S) :
    ∃ d a b, FMvM T k S d a b := by
  unfold FrM at h
  rcases h with ⟨d, a, b, U, hd, hab, rfl, h⟩
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨d, a, b, insert (op2 d a b) U, ⟨U, rfl, rfl, hd, hlt⟩, h⟩
  · obtain ⟨d', hd', heq⟩ := op2_swap d a b
    exact ⟨d', b, a, insert (op2 d' b a) U, ⟨U, Finset.insert_comm _ _ _, rfl, hd', hlt⟩,
      by rw [← heq]; exact h⟩

theorem fm_frM {T k : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMvM T k S d a b) :
    FrM T (k + 1) S := by
  obtain ⟨S', ⟨U, rfl, rfl, hd, hab⟩, hF⟩ := h
  exact FrM.two d a b hd (by omega) hF

theorem stM_swap {S S1 S2 : Finset ℕ} {d1 a1 b1 d2 a2 b2 : ℕ}
    (h1 : StM S S1 d1 a1 b1) (h2 : StM S1 S2 d2 a2 b2)
    (ha : a2 ≠ op2 d1 a1 b1) (hb : b2 ≠ op2 d1 a1 b1) :
    ∃ S1', StM S S1' d2 a2 b2 ∧ StM S1' S2 d1 a1 b1 := by
  classical
  obtain ⟨U1, hS, hS1, hc1d, hc1ab⟩ := h1
  obtain ⟨U2, hS1', hS2, hc2d, hc2ab⟩ := h2
  generalize hv1 : op2 d1 a1 b1 = v1 at hS1 ha hb
  generalize hv2 : op2 d2 a2 b2 = v2 at hS2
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

theorem fmM_min {T k : ℕ} {S : Finset ℕ} (h : ∃ d a b, FMvM T k S d a b) :
    ∃ d a b, FMvM T k S d a b ∧ ∀ d' a' b', FMvM T k S d' a' b' → klt d' a' b' d a b = false := by
  haveI : DecidablePred (fun a => ∃ d b, FMvM T k S d a b) := Classical.decPred _
  have hA : ∃ a, ∃ d b, FMvM T k S d a b := by
    obtain ⟨d, a, b, h⟩ := h; exact ⟨a, d, b, h⟩
  haveI : DecidablePred (fun b => ∃ d, FMvM T k S d (Nat.find hA) b) := Classical.decPred _
  have hB : ∃ b, ∃ d, FMvM T k S d (Nat.find hA) b := by
    obtain ⟨d, b, h⟩ := Nat.find_spec hA; exact ⟨b, d, h⟩
  haveI : DecidablePred (fun d => FMvM T k S d (Nat.find hA) (Nat.find hB)) := Classical.decPred _
  have hD : ∃ d, FMvM T k S d (Nat.find hA) (Nat.find hB) := Nat.find_spec hB
  refine ⟨Nat.find hD, Nat.find hA, Nat.find hB, Nat.find_spec hD, ?_⟩
  intro d' a' b' h'
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_blt_false, nat_beq_false]
  have e1 : Nat.find hA ≤ a' := Nat.find_min' hA ⟨d', b', h'⟩
  refine ⟨by omega, ?_⟩
  by_cases ea : a' = Nat.find hA
  · right
    have h'' : FMvM T k S d' (Nat.find hA) b' := ea ▸ h'
    have e2 : Nat.find hB ≤ b' := Nat.find_min' hB ⟨d', h''⟩
    refine ⟨by omega, ?_⟩
    by_cases eb : b' = Nat.find hB
    · right
      have h3 : FMvM T k S d' (Nat.find hA) (Nat.find hB) := eb ▸ h''
      have e3 : Nat.find hD ≤ d' := Nat.find_min' hD h3
      omega
    · left; exact eb
  · left; exact ea

def InvM (T k : ℕ) (S : Finset ℕ) (pr : ℕ × ℕ × ℕ × ℕ) : Prop :=
  pr.1 ≠ 0 → pr.1 ∈ S ∧ pr.1 = op2 pr.2.1 pr.2.2.1 pr.2.2.2 ∧
    ∀ k' d a b, k = k' + 1 → FMvM T k' S d a b → a ≠ pr.1 → b ≠ pr.1 →
      klt d a b pr.2.1 pr.2.2.1 pr.2.2.2 = false

theorem invM_child {T k : ℕ} {S S1 : Finset ℕ} {d1 a1 b1 : ℕ}
    (hst : StM S S1 d1 a1 b1)
    (hmin : ∀ d' a' b', FMvM T k S d' a' b' → klt d' a' b' d1 a1 b1 = false) :
    InvM T k S1 (op2 d1 a1 b1, d1, a1, b1) := by
  intro _
  obtain ⟨U, hS, hS1, hc1d, hc1ab⟩ := hst
  refine ⟨by rw [hS1]; exact Finset.mem_insert_self _ _, rfl, ?_⟩
  intro k' d a b hk hfm ha hb
  obtain ⟨S2, hst2, hF2⟩ := hfm
  by_contra hlt
  simp only [Bool.not_eq_false] at hlt
  obtain ⟨S1', hs1, hs2⟩ := stM_swap ⟨U, hS, hS1, hc1d, hc1ab⟩ hst2 ha hb
  have hfm' : FMvM T k S d a b := ⟨S1', hs1, hk ▸ fm_frM ⟨S2, hs2, hF2⟩⟩
  have := hmin d a b hfm'
  rw [this] at hlt
  exact Bool.false_ne_true hlt

def RFM (z0 T : ℕ) (R : List (ℕ × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2 ∧ e.1 &&& z0 = e.1 ∧
    ∀ q < e.2, ¬ RchM (T &&& e.1) q (ClM e.1 (ImM e.1 B))

def BInvM (T : ℕ) (R : List (ℕ × ℕ)) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧ ∀ e ∈ R.zip nz, ∀ q,
    RchM (T &&& e.1.1) q (ClM e.1.1 (ImM e.1.1 S)) →
    RchM (T &&& e.1.1) (q + e.2) (ClM e.1.1 (ImM e.1.1 B))

theorem zip_updM (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (updM R v l nz) = (R.zip nz).map (fun e => (e.1, if trivM e.1.1 v l = true then e.2 else e.2 + 1))
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_updM v l R nz (by simpa using h)
    simp only [updM, updMGo, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem len_updM (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    (updM R v l nz).length = R.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := len_updM v l R nz (by simpa using h)
    simpa [updM, updMGo] using ih

theorem zip_zeroM : ∀ (R : List (ℕ × ℕ)) (e : (ℕ × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], _, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zeroM R e h

theorem binvM_root {T : ℕ} {R : List (ℕ × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInvM T R (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he q hr
  rw [zip_zeroM R e he, Nat.add_zero]
  refine hr.mono le_rfl ?_
  intro x hx
  rcases mem_ClMImM.1 hx with ⟨w, hw, rfl⟩ | h0 | hz
  · exact mem_ClMImM.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr hz)

theorem trivM_go_mem {rz v vz : ℕ} (hvz : vz = v &&& rz) :
    ∀ {l : List ℕ}, trivM.go rz vz l = true → ∃ w ∈ l, w &&& rz = vz
  | [], h => by simp [trivM.go] at h
  | w :: ws, h => by
    simp only [trivM.go, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with hw1 | hw2
    · exact ⟨w, List.mem_cons_self .., hw1⟩
    · obtain ⟨w', hw', h⟩ := trivM_go_mem hvz hw2
      exact ⟨w', List.mem_cons_of_mem _ hw', h⟩

theorem trivM_mem_cl {rz v : ℕ} {l : List ℕ} {S : Finset ℕ}
    (hS : l.toFinset = S) (htr : trivM rz v l = true) :
    v &&& rz ∈ ClM rz (ImM rz S) := by
  simp only [trivM, Bool.or_eq_true, Nat.beq_eq] at htr
  rcases htr with (h0 | h1) | hgo
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)
  · obtain ⟨w, hw, ew⟩ := trivM_go_mem rfl hgo
    exact Or.inl (Finset.mem_image.2 ⟨w, by rw [← hS]; exact List.mem_toFinset.2 hw, ew⟩)

theorem binvM_child {T v : ℕ} {R : List (ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInvM T R nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q,
      RchM (T &&& e.1) q (insert (v &&& e.1) (ClM e.1 (ImM e.1 S))) →
      RchM (T &&& e.1) (q + 1) (ClM e.1 (ImM e.1 S))) :
    BInvM T R (updM R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_updM v l R nz hlen, ?_⟩
  intro e he q hr
  rw [zip_updM v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  have hsub' : ClM r.1 (ImM r.1 S') ⊆ insert (v &&& r.1) (ClM r.1 (ImM r.1 S)) := by
    intro x hx
    rcases mem_ClMImM.1 hx with ⟨w, hw, rfl⟩ | h0 | hz
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClMImM.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr hz))
  simp only
  split_ifs with htr
  · have hvin : v &&& r.1 ∈ ClM r.1 (ImM r.1 S) := trivM_mem_cl hl htr
    refine hB _ hrn q (hr.mono le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have h2 := hB _ hrn (q + 1) (hstep r hrR q (hr.mono le_rfl hsub'))
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem bokMGo_eq_all_zip (k : ℕ) (l : List ℕ) :
    ∀ (R : List (ℕ × ℕ)) (nz : List ℕ),
    bokMGo k l R nz = (R.zip nz).all fun e => Nat.ble (e.1.2 + czc e.1.1 l) (e.2 + k)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: R, n :: nz => by
    simp only [bokMGo, List.zip_cons_cons, List.all_cons, bokMGo_eq_all_zip k l R nz]

theorem bokM_ok {z0 T k : ℕ} {R : List (ℕ × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RFM z0 T R B) (hB : BInvM T R nz l.toFinset B) (hl : l.Nodup)
    (hF : FrM T (k + 1) l.toFinset) (hmin : ∀ q < k + 1, ¬ RchM T q (ClM z0 l.toFinset)) :
    bokM R (k + 1) l nz = true := by
  rw [bokM, bokMGo_eq_all_zip, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL, hz, himp⟩ := hRF e.1 hrR
  have hTz0 : T &&& e.1.1 ≠ 0 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inl rfl)))
  have hTzz : T &&& e.1.1 ≠ e.1.1 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inr rfl)))
  obtain ⟨q, hq, hr⟩ := projM hz hTz0 hTzz hF hmin
  have h2 := hB.2 e he q hr
  have h3 : e.1.2 ≤ q + e.2 := by
    by_contra hlt; exact himp _ (by omega) h2
  rw [czc_card hl rfl]
  simp only [Nat.ble_eq]
  omega

theorem srchM_sound {z0 T T1 T0 : ℕ} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hT1128 : T1 < 2 ^ 128) (hT0128 : T0 < 2 ^ 128)
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      T.testBit p = true ∧ T.testBit q = false)
    (hRF : RFM z0 T R B) :
    ∀ (k : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), l.Nodup →
      srchM z0 T T1 T0 R k l pr nz = true → InvM T k l.toFinset pr →
      BInvM T R nz l.toFinset B →
      ¬ (FrM T k l.toFinset ∧ ∀ q < k, ¬ RchM T q (ClM z0 l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro l pr nz hl hs _ _ ⟨hF, _⟩
    have e : srchM z0 T T1 T0 R 0 l pr nz = !(isT T l) := rfl
    rw [e] at hs
    unfold FrM at hF
    have hl1 : l = [T] := nodup_single hl hF
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro l pr nz hl hs hinv hB ⟨hF, hmin⟩
    have e : srchM z0 T T1 T0 R (k + 1) l pr nz = (if prnM T1 T0 R k l nz = true then true else
        let lim := k + 1
        let tryOp (a b dd : ℕ) : Bool :=
          if alw pr dd a b then
            let v := op2 dd a b
            if nwM z0 v l then
              let r := rmv a b l
              let rl := r.length
              let p2 := (v, dd, a, b)
              let n2 := updM R v l nz
              (if Nat.ble (rl + 1) lim then srchM z0 T T1 T0 R k (v :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 2) lim then srchM z0 T T1 T0 R k (v :: a :: r) p2 n2 &&
                srchM z0 T T1 T0 R k (v :: b :: r) p2 n2 else true) &&
              (if Nat.ble (rl + 3) lim then srchM z0 T T1 T0 R k (v :: a :: b :: r) p2 n2 else true)
            else true
          else true
        allPair (fun a b => tryOp a b 0 && tryOp a b 1) l) := rfl
    rw [e] at hs
    have hsz := frM_size hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : covM l T1 T0 = true := by
      refine covM_ok l T1 T0 hT1128 hT0128 ?_
      intro p q hp hq
      obtain ⟨w, hw, hwp, hwq⟩ := frM_sep h10 hF p q hp hq
      exact ⟨w, List.mem_toFinset.1 hw, hwp, hwq⟩
    have hbk : bokM R (k + 1) l nz = true := bokM_ok hRF hB hl hF hmin
    have hp : prnM T1 T0 R k l nz = false := by
      have hd : Nat.blt (k + 2) l.length = false := nat_blt_false.mpr (by omega)
      simp [prnM, hd, hcv, hbk]
    simp only [hp, Bool.false_eq_true, ite_false] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fmM_min (frM_fm hF)
    obtain ⟨S1, hst1, hF1⟩ := hfm1
    have hinv1 := invM_child hst1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, Nat.beq_eq]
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
      have hFr : FrM T k (insert (op2 pr.2.1 pr.2.2.1 pr.2.2.2) U) := hS1 ▸ hF1
      rw [← hpe] at hFr
      have hcl : pr.1 ∈ ClM z0 l.toFinset := Or.inl hpv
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
    obtain ⟨hv, hm'⟩ := freshM hc1d hab' hmin hF1
    have hnw : nwM z0 (op2 d1 a1 b1) l = true := nwM_ok hS hv
    have hvl : op2 d1 a1 b1 ∉ l :=
      fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
    have hpair := allPair_true hs a1 ha b1 hb hc1ab
    simp only [Bool.and_eq_true] at hpair
    have htry : (if alw pr d1 a1 b1 = true then
        if nwM z0 (op2 d1 a1 b1) l = true then
          (if Nat.ble ((rmv a1 b1 l).length + 1) (k + 1) = true then
            srchM z0 T T1 T0 R k (op2 d1 a1 b1 :: rmv a1 b1 l)
              (op2 d1 a1 b1, d1, a1, b1) (updM R (op2 d1 a1 b1) l nz) else true) &&
          (if Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true then
            srchM z0 T T1 T0 R k (op2 d1 a1 b1 :: a1 :: rmv a1 b1 l)
              (op2 d1 a1 b1, d1, a1, b1) (updM R (op2 d1 a1 b1) l nz) &&
            srchM z0 T T1 T0 R k (op2 d1 a1 b1 :: b1 :: rmv a1 b1 l)
              (op2 d1 a1 b1, d1, a1, b1) (updM R (op2 d1 a1 b1) l nz) else true) &&
          (if Nat.ble ((rmv a1 b1 l).length + 3) (k + 1) = true then
            srchM z0 T T1 T0 R k (op2 d1 a1 b1 :: a1 :: b1 :: rmv a1 b1 l)
              (op2 d1 a1 b1, d1, a1, b1) (updM R (op2 d1 a1 b1) l nz) else true)
        else true else true) = true := by
      rcases (by omega : d1 = 0 ∨ d1 = 1) with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    simp only [hal, ite_true, hnw, Bool.and_eq_true] at htry
    have hszF : (insert (op2 d1 a1 b1) U).card ≤ k + 1 := frM_size hF1 hm'
    obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
      (P := fun c => c ∈ [op2 d1 a1 b1 :: rmv a1 b1 l, op2 d1 a1 b1 :: a1 :: rmv a1 b1 l,
        op2 d1 a1 b1 :: b1 :: rmv a1 b1 l, op2 d1 a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
      hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
    have hclen : c.length ≤ k + 1 := by
      rw [← List.toFinset_card_of_nodup hc1, hc2]
      exact hszF
    have hc3 : srchM z0 T T1 T0 R k c (op2 d1 a1 b1, d1, a1, b1)
        (updM R (op2 d1 a1 b1) l nz) = true := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl
      · have hle : Nat.ble ((rmv a1 b1 l).length + 1) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true] at htry; exact htry.1.1
      · have hle : Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true, Bool.and_eq_true] at htry; exact htry.1.2.1
      · have hle : Nat.ble ((rmv a1 b1 l).length + 2) (k + 1) = true := by
          simpa [List.length, Nat.ble_eq] using hclen
        simp only [hle, ite_true, Bool.and_eq_true] at htry; exact htry.1.2.2
      · have hle : Nat.ble ((rmv a1 b1 l).length + 3) (k + 1) = true :=
          Nat.ble_eq.mpr (by simp only [List.length_cons] at hclen; omega)
        simp only [hle, ite_true] at htry; exact htry.2
    have hB' : BInvM T R (updM R (op2 d1 a1 b1) l nz) c.toFinset B := by
      refine binvM_child hB hS ?_ ?_
      · rw [hc2]; intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simp [hx])
      · intro e he q hr
        have heq := op2_proj d1 a1 b1 e.1
        by_cases heqc : a1 &&& e.1 = b1 &&& e.1
        · refine hr.mono (by omega) ?_
          intro x hx
          rcases hx with rfl | hx
          · rw [heq, heqc]
            rcases op2_triv e.1 d1 (b1 &&& e.1) (b1 &&& e.1)
                (by simp [Nat.and_assoc]) (by simp [Nat.and_assoc])
                (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · rw [h]; exact mem_ClMImM.2 (Or.inl ⟨b1, by simp, rfl⟩)
            · rw [h]; exact mem_ClMImM.2 (Or.inl ⟨b1, by simp, rfl⟩)
          · exact hx
        · refine .two d1 (a1 &&& e.1) (b1 &&& e.1) hc1d heqc
            (mem_ClMImM.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClMImM.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← heq]; exact hr
    refine ih c (op2 d1 a1 b1, d1, a1, b1) _ hc1 hc3 ?_ hB'
      ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
    rw [hc2]; exact hinv1

theorem frM_no_const {z0 T : ℕ} (hT0 : T ≠ 0) (hTz : T ≠ z0) :
    ∀ {k : ℕ} {S : Finset ℕ}, FrM T k S →
      (∀ x ∈ S, x &&& z0 = x) → (∀ q < k, ¬ RchM T q (ClM z0 S)) → 0 ∉ S ∧ z0 ∉ S := by
  intro k S hF
  refine FrM.rec' (M := fun k S => (∀ x ∈ S, x &&& z0 = x) →
      (∀ q < k, ¬ RchM T q (ClM z0 S)) → 0 ∉ S ∧ z0 ∉ S) ?_ ?_ k S hF
  · intro _ _
    simp only [Finset.mem_singleton]
    exact ⟨fun h => hT0 h.symm, fun h => hTz h.symm⟩
  · intro k U d a b hd hab hF' ih hcS hm
    have hca : a &&& z0 = a := hcS a (by simp)
    have hcb : b &&& z0 = b := hcS b (by simp)
    have hcS' : ∀ x ∈ insert (op2 d a b) U, x &&& z0 = x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact op2_and d a b z0 hca hcb
      · exact hcS x (by simp [hx])
    obtain ⟨_, hm'⟩ := freshM hd hab hm hF'
    obtain ⟨h0n', hzn'⟩ := ih hcS' hm'
    have h0U : 0 ∉ U := fun h => h0n' (Finset.mem_insert_of_mem h)
    have hzU : z0 ∉ U := fun h => hzn' (Finset.mem_insert_of_mem h)
    have hbad : ∀ c, c = 0 ∨ c = z0 → c ∈ insert a (insert b U) → False := by
      intro c hc hcS
      have hcz : a = 0 ∨ a = z0 ∨ b = 0 ∨ b = z0 := by
        rcases Finset.mem_insert.1 hcS with rfl | h1
        · rcases hc with rfl | rfl <;> simp
        · rcases Finset.mem_insert.1 h1 with rfl | h2
          · rcases hc with rfl | rfl <;> simp
          · rcases hc with rfl | rfl <;> [exact absurd h2 h0U; exact absurd h2 hzU]
      apply hm k (by omega)
      refine hF'.rch.mono le_rfl ?_
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rcases op2_triv z0 d a b hca hcb (by rcases hcz with h | h | h | h <;> simp [h])
          with e | e | e | e
        · rw [e]; exact Or.inr (Or.inl rfl)
        · rw [e]; exact Or.inr (Or.inr rfl)
        · rw [e]; exact Or.inl (by simp)
        · rw [e]; exact Or.inl (by simp)
      · exact Or.inl (by simp [hx])
    exact ⟨fun h => hbad 0 (Or.inl rfl) h, fun h => hbad z0 (Or.inr rfl) h⟩

theorem impM_of_chk {z0 T T1 T0 L : ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1128 : T1 < 2 ^ 128) (hT0128 : T0 < 2 ^ 128)
    (h10 : ∀ p q, T1.testBit p = true → T0.testBit q = true →
      T.testBit p = true ∧ T.testBit q = false)
    (hT0 : T ≠ 0) (hTz : T ≠ z0)
    (hb : b.Nodup) (hbc : ∀ x ∈ b, x &&& z0 = x) (hRF : RFM z0 T R b.toFinset)
    (hc : (jobs0M R b L).all (sJM z0 T T1 T0 R) = true) :
    ∀ q < L, ¬ RchM T q (ClM z0 b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => RchM T q (ClM z0 b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, RchM T q0 (ClM z0 b.toFinset) ∧
      ∀ q' < q0, ¬ RchM T q' (ClM z0 b.toFinset) :=
    have hex : ∃ q, RchM T q (ClM z0 b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, S0, hS0, hF⟩ := hr0.fr
  have hmn : ∀ q' < k, ¬ RchM T q' (ClM z0 S0) := by
    intro q' hq' h'
    exact hmin q' (by omega) (h'.mono le_rfl (fun x hx => by
      rcases hx with hx | rfl | rfl
      · exact hS0 hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)))
  have hcS0 : ∀ x ∈ S0, x &&& z0 = x := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact hbc x (List.mem_toFinset.1 h1)
    · simp
    · simp [Nat.and_self]
  obtain ⟨h0S, hzS⟩ := frM_no_const hT0 hTz hF hcS0 hmn
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact absurd hx h0S
    · exact absurd hx hzS
  have hl' : b.filter (fun x => decide (x ∈ S0)) ∈ subs b := filter_subs _ b
  have hnd : (b.filter (fun x => decide (x ∈ S0))).Nodup := hb.filter _
  have hlS : (b.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSb x h, h⟩⟩
  rw [List.all_eq_true] at hc
  have hJ : (k, b.filter (fun x => decide (x ∈ S0)), ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)),
      R.map fun _ => 0) ∈ jobs0M R b L :=
    List.mem_flatMap.2 ⟨_, hl', List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩
  have h3 := hc _ hJ
  have hB : BInvM T R (R.map fun _ => 0) (b.filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binvM_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srchM_sound hT1128 hT0128 h10 hRF k _ _ _ hnd h3 (fun h => absurd rfl h) hB
    ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem rfM_sub {z1 T z2 : ℕ} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hRF : RFM z1 T R B) (hz2 : z2 &&& z1 = z2) :
    RFM z2 (T &&& z2) (R.filter fun e => decide (e.1 &&& z2 = e.1)) (ImM z2 B) := by
  intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨hL, hsub1, himp⟩ := hRF e he.1
  have hsub2 : e.1 &&& z2 = e.1 := he.2
  refine ⟨hL, hsub2, fun q hq hr => himp q hq ?_⟩
  have hTe : (T &&& z2) &&& e.1 = T &&& e.1 := by
    rw [Nat.and_assoc, Nat.and_comm z2 e.1, hsub2]
  rw [hTe] at hr
  have eIm : ImM e.1 (ImM z2 B) = ImM e.1 B := by
    ext x
    simp only [ImM, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by rw [Nat.and_assoc, Nat.and_comm z2 e.1, hsub2]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w &&& z2, ⟨w, hw, rfl⟩, by rw [Nat.and_assoc, Nat.and_comm z2 e.1, hsub2]⟩
  rw [eIm] at hr
  exact hr

theorem sim_rchM {m T L : ℕ} (hm : m = 2 ^ L - 1) :
    ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → RchM T gs.length S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro w S _ hw _ _ _ hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw (by assumption) i
  | cons g gs ih =>
    intro w S hg hw hwl h0 hmS hT
    have hg' : ∀ g' ∈ gs, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 :=
      fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have hstep : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → RchM T gs.length S) ∧
        (∀ S', S ⊆ S' → v ∈ S' → RchM T gs.length S') := by
      intro v hv
      have hwl' : ∀ x ∈ w ++ [v], x < 2 ^ L := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hwl x hx
        · rw [hv]; refine nv_lt hmL _ _ ?_
          intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hrl i
      have hT' : ∃ i, (sim m gs (w ++ [v])).getD i 0 = T := by rw [hv]; exact hT
      constructor
      · intro hvS
        refine ih (w ++ [v]) S hg' ?_ hwl' h0 hmS hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · intro S' hsub hvS'
        refine ih (w ++ [v]) S' hg' ?_ hwl' (hsub h0) (hsub hmS) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hsub (hw x hx)
        · exact hvS'
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [List.length_cons]
    rcases hop with rfl | rfl
    · match ins, hlen with
      | [], _ =>
        exact ((hstep m (by simp [nv])).1 hmS).mono (by omega) le_rfl
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact ((hstep _ e.symm).1 (hrd i)).mono (by omega) le_rfl
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = op2 0 (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, op2, ite_true]
          rw [hand _ (hrl j)]
        by_cases heq : w.getD i 0 = w.getD j 0
        · have hvS : nv m .and ([i, j].map fun i => w.getD i 0) ∈ S := by
            rw [e, heq, op2, if_pos rfl, Nat.and_self]; exact hrd j
          exact ((hstep _ rfl).1 hvS).mono (by omega) le_rfl
        · refine .two 0 _ _ (by omega) heq (hrd i) (hrd j) ?_
          rw [← e]
          exact (hstep _ rfl).2 _ (Set.subset_insert _ _) (Set.mem_insert _ _)
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ =>
        exact ((hstep 0 (by simp [nv])).1 h0).mono (by omega) le_rfl
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by simp [nv]
        exact ((hstep _ e.symm).1 (hrd i)).mono (by omega) le_rfl
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = op2 1 (w.getD i 0) (w.getD j 0) := by
          simp [nv, op2]
        by_cases heq : w.getD i 0 = w.getD j 0
        · have hvS : nv m .or ([i, j].map fun i => w.getD i 0) ∈ S := by
            rw [e, heq, op2, if_neg (by decide), Nat.or_self]; exact hrd j
          exact ((hstep _ rfl).1 hvS).mono (by omega) le_rfl
        · refine .two 1 _ _ (by omega) heq (hrd i) (hrd j) ?_
          rw [← e]
          exact (hstep _ rfl).2 _ (Set.subset_insert _ _) (Set.mem_insert _ _)
      | _ :: _ :: _ :: _, h => simp at h

def ofL : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 2 ^ 60 * ofL ds

def TAB : ℕ := ofL [932469423237758976, 1152903568823402511, 255]

def fT (x : Fin 7 → Bool) : Bool := TAB.testBit (tableIndex x)

def T1 : ℕ := TAB &&& mm128

def T0 : ℕ := (TAB ^^^ mm128) &&& mm128

def TT : ℕ := canon mm128 0 T1

def pts128 : List ℕ := List.range 128

def xs : List ℕ := [ofL [768614336404564650, 768614336404564650, 170], ofL [922337203685477580, 922337203685477580, 204], ofL [67818912035696880, 1085102592571150095, 240], ofL [1081144290312257280, 4486075893411855, 255], ofL [1152640033925038080, 1148417973697904655, 255], ofL [1152921500311879680, 1152921435887370255, 255], ofL [0, 1152921504606846960, 255]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 7 => enc (fun p => p.testBit i) pts128) := by decide

def mkR (z lsb L : ℕ) : (ℕ × ℕ) × ℕ := ((z, lsb), L)

def R4 : List ((ℕ × ℕ) × ℕ) := []

def R3 : List ((ℕ × ℕ) × ℕ) := [((ofL [307445733416501248, 307445716236632068, 68], 34), 5), ((ofL [72076286020817152, 299071726227457, 17], 8), 5), ((ofL [4785147619639313, 76562361914229008], 0), 5), ((ofL [19140590478557252, 306249447656916032], 2), 5), ((ofL [18085043209519168, 289360691352306692, 64], 6), 5), ((ofL [75058848482372, 1200941575717952], 2), 5), ((ofL [88304527626320, 1412872442021120], 4), 5), ((ofL [4521260802379792, 72340172838076673, 16], 4), 5)]

def R2 : List ((ℕ × ℕ) × ℕ) := [((ofL [76861433640456465, 76861433640456465, 17], 0), 7), ((ofL [307445734561825860, 307445734561825860, 68], 2), 7), ((ofL [22606304011898960, 361700864190383365, 80], 4), 7)]

def R1 : List ((ℕ × ℕ) × ℕ) := [((ofL [384307168202282325, 384307168202282325, 85], 0), 9)]

def Rf2 : List ((ℕ × ℕ) × ℕ) := R2.filter fun e => decide (3 ≤ e.2)

def Rf3 : List ((ℕ × ℕ) × ℕ) := R3.filter fun e => decide (3 ≤ e.2)

def Rall : List ((ℕ × ℕ) × ℕ) := R1 ++ Rf2 ++ Rf3

def bz (z lsb : ℕ) : List ℕ := ((xs.map (canon z lsb)).filter fun w => !decide (w = 0)).dedup

def subJ (Rp Rc : List ((ℕ × ℕ) × ℕ)) :
    List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1)
    (jobs0 Rf (bz e.1.1 e.1.2) e.2).map fun j => (e, Rf, j)

def JR4 := subJ [] R4

def JR3 := subJ R4 R3

def JR2 := subJ R3 R2

def JR1 := subJ (R2 ++ R3) R1

def sSub (x : ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1.1 x.1.1.2 (canon x.1.1.1 x.1.1.2 T1) (T1 &&& x.1.1.1) (T0 &&& x.1.1.1) x.2.1 x.2.2

def J0 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := jobs0 Rall xs 10

def J1 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := []

def mR4 : List (ℕ × ℕ) := []

def mR3 : List (ℕ × ℕ) := [(ofL [144152572041634304, 598143452454914, 34], 6)]

def mR2 : List (ℕ × ℕ) := [(ofL [720762860208171520, 2990717262274570, 170], 8), (ofL [153722867280912930, 153722867280912930, 34], 7), (ofL [614891469123651720, 614891469123651720, 136], 7), (ofL [45212608023797920, 723401728380766730, 160], 7), (ofL [187647121205930, 3002353939294880], 7), (ofL [723401728380766730, 45212608023797920, 10], 6)]

def mR1 : List (ℕ × ℕ) := [(ofL [768614336404564650, 768614336404564650, 170], 10)]

def mRf2 : List (ℕ × ℕ) := mR2.filter fun e => decide (3 ≤ e.2)

def mRf3 : List (ℕ × ℕ) := mR3.filter fun e => decide (3 ≤ e.2)

def mRall : List (ℕ × ℕ) := mR1 ++ mRf2 ++ mRf3

def bzM (z : ℕ) : List ℕ := ((xs.map (fun x => x &&& z)).filter fun w => !decide (w = 0) && !decide (w = z)).dedup

def subJM (Rp Rc : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)
    (jobs0M Rf (bzM e.1) e.2).map fun j => (e, Rf, j)

def mJR4 := subJM [] mR4

def mJR3 := subJM mR4 mR3

def mJR2 := subJM mR3 mR2

def mJR1 := subJM (mR2 ++ mR3) mR1

def sSubM (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJM x.1.1 (T1 &&& x.1.1) (T1 &&& x.1.1) (T0 &&& x.1.1) x.2.1 x.2.2

def mJ0 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := jobs0M mRall xs 11

def mJ1 : List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := []

theorem xs_lt : ∀ x ∈ xs, x < 2 ^ 128 := by
  intro x hx
  rw [xs_eq] at hx
  simp only [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  have := enc_lt (fun p => p.testBit i) pts128
  simpa [pts128] using this

set_option maxHeartbeats 0 in
theorem xs_nd : xs.Nodup := by decide

set_option maxHeartbeats 0 in
theorem xs_canon : ∀ x ∈ xs, canon mm128 0 x = x := by decide

theorem xs_and : ∀ x ∈ xs, x &&& mm128 = x := by
  intro x hx
  have hx' := xs_lt x hx
  unfold mm128
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx']

set_option maxHeartbeats 0 in
theorem ti_ok : ∀ p : Fin 128, tableIndex (fun i : Fin 7 => (p : ℕ).testBit i) = p := by decide

set_option maxHeartbeats 0 in
theorem tt_ne0 : TT ≠ 0 := by decide

set_option maxHeartbeats 0 in
theorem tt_nb : TT ∉ xs := by decide

set_option maxHeartbeats 0 in
theorem t1_ne0 : T1 ≠ 0 := by decide

set_option maxHeartbeats 0 in
theorem t1_nem : T1 ≠ mm128 := by decide

set_option maxHeartbeats 0 in
theorem t1_nb : T1 ∉ xs := by decide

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

theorem h10_m : ∀ p q, T1.testBit p = true → T0.testBit q = true →
    T1.testBit p = true ∧ T1.testBit q = false := by
  intro p q hp hq
  refine ⟨hp, ?_⟩
  simp only [T1, T0, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hq ⊢
  by_cases hmq : mm128.testBit q = true
  · have hq1 := hq.1; rw [hmq] at hq1 ⊢; revert hq1; cases TAB.testBit q <;> decide
  · simp [hmq]

def rok (e : (ℕ × ℕ) × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1.1 &&& mm128 = e.1.1) && decide (e.1.1.testBit e.1.2 = true) &&
    decide (canon e.1.1 e.1.2 T1 ≠ 0)

set_option maxHeartbeats 0 in
theorem r4_ok : R4.all rok = true := by decide

set_option maxHeartbeats 0 in
theorem r3_ok : R3.all rok = true := by decide

set_option maxHeartbeats 0 in
theorem r2_ok : R2.all rok = true := by decide

set_option maxHeartbeats 0 in
theorem r1_ok : R1.all rok = true := by decide

theorem chkR4 : JR4.all sSub = true := rfl


def S0chkR3 : List ℕ := [300, 300, 40]
set_option maxHeartbeats 0 in
theorem len0chkR3 : JR3.length ≤ S0chkR3.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR3_0 : ((pcs S0chkR3 JR3).getD 0 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR3_1 : ((pcs S0chkR3 JR3).getD 1 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR3_2 : ((pcs S0chkR3 JR3).getD 2 []).all sSub = true := by decide +kernel
theorem slokchkR3 : ∀ i < S0chkR3.length, ((pcs S0chkR3 JR3).getD i []).all sSub = true := fun i hi =>
  match i, hi with
  | 0, _ => slchkR3_0
  | 1, _ => slchkR3_1
  | 2, _ => slchkR3_2
  | n + 3, h => absurd h (by simp only [S0chkR3, List.length_cons, List.length_nil]; omega)
theorem chkR3 : JR3.all sSub = true := all_pcs _ S0chkR3 JR3 len0chkR3 slokchkR3


def S0chkR2 : List ℕ := [300, 300, 72]
set_option maxHeartbeats 0 in
theorem len0chkR2 : JR2.length ≤ S0chkR2.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR2_0 : ((pcs S0chkR2 JR2).getD 0 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR2_1 : ((pcs S0chkR2 JR2).getD 1 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR2_2 : ((pcs S0chkR2 JR2).getD 2 []).all sSub = true := by decide +kernel
theorem slokchkR2 : ∀ i < S0chkR2.length, ((pcs S0chkR2 JR2).getD i []).all sSub = true := fun i hi =>
  match i, hi with
  | 0, _ => slchkR2_0
  | 1, _ => slchkR2_1
  | 2, _ => slchkR2_2
  | n + 3, h => absurd h (by simp only [S0chkR2, List.length_cons, List.length_nil]; omega)
theorem chkR2 : JR2.all sSub = true := all_pcs _ S0chkR2 JR2 len0chkR2 slokchkR2


def S0chkR1 : List ℕ := [300, 275, 1]
set_option maxHeartbeats 0 in
theorem len0chkR1 : JR1.length ≤ S0chkR1.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR1_0 : ((pcs S0chkR1 JR1).getD 0 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slchkR1_1 : ((pcs S0chkR1 JR1).getD 1 []).all sSub = true := by decide +kernel
def LchkR1_2 : List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) := exNSub T1 T0 1 ((pcs S0chkR1 JR1).getD 2 [])
def ZchkR1_2 : List ℕ := [203, 16, 4, 8, 9]
set_option maxHeartbeats 0 in
theorem lenchkR1_2 : LchkR1_2.length ≤ ZchkR1_2.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem pchkR1_2_0 : ((pcs ZchkR1_2 LchkR1_2).getD 0 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pchkR1_2_1 : ((pcs ZchkR1_2 LchkR1_2).getD 1 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pchkR1_2_2 : ((pcs ZchkR1_2 LchkR1_2).getD 2 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pchkR1_2_3 : ((pcs ZchkR1_2 LchkR1_2).getD 3 []).all sSub = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pchkR1_2_4 : ((pcs ZchkR1_2 LchkR1_2).getD 4 []).all sSub = true := by decide +kernel
theorem okchkR1_2 : ∀ j < ZchkR1_2.length, ((pcs ZchkR1_2 LchkR1_2).getD j []).all sSub = true := fun i hi =>
  match i, hi with
  | 0, _ => pchkR1_2_0
  | 1, _ => pchkR1_2_1
  | 2, _ => pchkR1_2_2
  | 3, _ => pchkR1_2_3
  | 4, _ => pchkR1_2_4
  | n + 5, h => absurd h (by simp only [ZchkR1_2, List.length_cons, List.length_nil]; omega)
theorem slchkR1_2 : ((pcs S0chkR1 JR1).getD 2 []).all sSub = true :=
  exNSub_ok T1 T0 1 _ (all_pcs _ ZchkR1_2 LchkR1_2 lenchkR1_2 okchkR1_2)
theorem slokchkR1 : ∀ i < S0chkR1.length, ((pcs S0chkR1 JR1).getD i []).all sSub = true := fun i hi =>
  match i, hi with
  | 0, _ => slchkR1_0
  | 1, _ => slchkR1_1
  | 2, _ => slchkR1_2
  | n + 3, h => absurd h (by simp only [S0chkR1, List.length_cons, List.length_nil]; omega)
theorem chkR1 : JR1.all sSub = true := all_pcs _ S0chkR1 JR1 len0chkR1 slokchkR1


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
    have hc1 := h10_mm p q hp.1 hq.1
    refine ⟨hp.2, hq.2, ?_⟩
    have hne : (T1 &&& e.1.1).testBit p ≠ (T1 &&& e.1.1).testBit q := by
      simp only [Nat.testBit_and, hp.1, hp.2, hq.2, Bool.and_true]
      have htq : T1.testBit q = false := by
        simp only [T1, T0, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hq ⊢
        have hq1 := hq.1.1; rw [hc1.2.1] at hq1 ⊢; revert hq1; cases TAB.testBit q <;> decide
      rw [htq]; decide
    have hc := canon_bit_ne (z := e.1.1) (lsb := e.1.2) (w := T1 &&& e.1.1) hp.2 hq.2
    revert hc hne
    cases (canon e.1.1 e.1.2 (T1 &&& e.1.1)).testBit p <;>
      cases (canon e.1.1 e.1.2 (T1 &&& e.1.1)).testBit q <;>
      cases (T1 &&& e.1.1).testBit p <;> cases (T1 &&& e.1.1).testBit q <;> decide
  have hcanon_eq : canon e.1.1 e.1.2 T1 = canon e.1.1 e.1.2 (T1 &&& e.1.1) :=
    (canon_and_eq e.1.1 e.1.2 T1).symm
  have hbnd : (bz e.1.1 e.1.2).Nodup := List.nodup_dedup _
  have hbc : ∀ x ∈ bz e.1.1 e.1.2, canon e.1.1 e.1.2 x = x := by
    intro x hx
    simp only [bz, List.mem_dedup, List.mem_filter, List.mem_map, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    obtain ⟨⟨w, _, rfl⟩, _⟩ := hx
    exact canon_idem e.1.1 e.1.2 w htl
  have him : (bz e.1.1 e.1.2).toFinset = ImF e.1.1 e.1.2 xs.toFinset \ {0} := by
    ext x
    simp only [bz, List.mem_toFinset, List.mem_dedup, List.mem_filter, List.mem_map, Bool.not_eq_true',
      decide_eq_false_iff_not, Finset.mem_sdiff, Finset.mem_singleton, ImF, Finset.mem_image]
  have hRFsub := rf_sub hRF hz htl
  have hcl : Cl0 (bz e.1.1 e.1.2).toFinset = Cl0 (ImF e.1.1 e.1.2 xs.toFinset) := by
    rw [him]; ext x; simp only [mem_Cl0, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) Or.inr,
      fun h => h.elim (fun h1 => if h0 : x = 0 then Or.inr h0 else Or.inl ⟨h1, h0⟩) Or.inr⟩
  have hsub1 : (jobs0 (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1)) (bz e.1.1 e.1.2) e.2).all
      (sJ e.1.1 e.1.2 (canon e.1.1 e.1.2 (T1 &&& e.1.1)) (T1 &&& e.1.1) (T0 &&& e.1.1)
        (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hm := List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
    simpa [sSub, ← hcanon_eq] using hm
  have htt : canon e.1.1 e.1.2 TT = canon e.1.1 e.1.2 T1 := canon_sub hz htl T1
  have hRF' : RF e.1.1 (canon e.1.1 e.1.2 (T1 &&& e.1.1))
      (Rp.filter fun r => decide (r.1.1 &&& e.1.1 = r.1.1)) (bz e.1.1 e.1.2).toFinset := by
    rw [← hcanon_eq, ← htt]
    intro r hr
    have hrs := hRFsub r hr
    refine ⟨hrs.1, hrs.2.1, hrs.2.2.1, fun q hq hrr => hrs.2.2.2 q hq (hrr.mono le_rfl fun x hx => ?_)⟩
    rcases hx with hx | rfl
    · rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      rw [him] at hy
      exact Or.inl (Finset.mem_image.2 ⟨y, (Finset.mem_sdiff.1 hy).1, rfl⟩)
    · exact Or.inr rfl
  intro q hq hr
  apply imp_of_chk hz128 hT1' hT0' htl h10' rfl (hcanon_eq ▸ hne0) hbnd hbc hRF' hsub1 q hq
  rw [htt, hcanon_eq] at hr
  rw [hcl]
  exact hr

theorem rf4 : RF mm128 TT R4 xs.toFinset := by
  refine rf_step [] R4 (fun _ he => by simp at he) r4_ok ?_
  simpa [JR4] using chkR4

theorem rf3 : RF mm128 TT R3 xs.toFinset := by
  refine rf_step R4 R3 rf4 r3_ok ?_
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

theorem rf2_sub : ∀ e ∈ Rf2, e ∈ R2 := fun _ h => (List.mem_filter.1 h).1

theorem rf3_sub : ∀ e ∈ Rf3, e ∈ R3 := fun _ h => (List.mem_filter.1 h).1

theorem rfAll : RF mm128 TT Rall xs.toFinset := by
  intro e he
  simp only [Rall, List.mem_append] at he
  rcases he with (h | h) | h
  · exact rf1 e h
  · exact rf2 e (rf2_sub e h)
  · exact rf3 e (rf3_sub e h)

set_option maxHeartbeats 0 in
theorem j1_eq : (J0.filter (fun j => !(skipJF T1 T0 Rall j)) == J1) = true := by decide +kernel

theorem chk1 : J1.all (sJ mm128 0 TT T1 T0 Rall) = true := rfl


theorem chk : J0.all (sJ mm128 0 TT T1 T0 Rall) = true :=
  chkF_of_live tt_nb (beq_iff_eq.1 j1_eq) chk1

def mrok (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm128 = e.1) && decide (T1 &&& e.1 ≠ 0) && decide (T1 &&& e.1 ≠ e.1)

set_option maxHeartbeats 0 in
theorem mr4_ok : mR4.all mrok = true := by decide

set_option maxHeartbeats 0 in
theorem mr3_ok : mR3.all mrok = true := by decide

set_option maxHeartbeats 0 in
theorem mr2_ok : mR2.all mrok = true := by decide

set_option maxHeartbeats 0 in
theorem mr1_ok : mR1.all mrok = true := by decide

theorem mchkR4 : mJR4.all sSubM = true := rfl


set_option maxHeartbeats 0 in
theorem mchkR3 : mJR3.all sSubM = true := by decide +kernel


def S0mchkR2 : List ℕ := [255, 1, 300, 147, 161, 63, 130, 165, 122]
set_option maxHeartbeats 0 in
theorem len0mchkR2 : mJR2.length ≤ S0mchkR2.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_0 : ((pcs S0mchkR2 mJR2).getD 0 []).all sSubM = true := by decide +kernel
def LmchkR2_1 : List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) := exNSubM T1 T0 1 ((pcs S0mchkR2 mJR2).getD 1 [])
def ZmchkR2_1 : List ℕ := [47, 17, 16]
set_option maxHeartbeats 0 in
theorem lenmchkR2_1 : LmchkR2_1.length ≤ ZmchkR2_1.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR2_1_0 : ((pcs ZmchkR2_1 LmchkR2_1).getD 0 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR2_1_1 : ((pcs ZmchkR2_1 LmchkR2_1).getD 1 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR2_1_2 : ((pcs ZmchkR2_1 LmchkR2_1).getD 2 []).all sSubM = true := by decide +kernel
theorem okmchkR2_1 : ∀ j < ZmchkR2_1.length, ((pcs ZmchkR2_1 LmchkR2_1).getD j []).all sSubM = true := fun i hi =>
  match i, hi with
  | 0, _ => pmchkR2_1_0
  | 1, _ => pmchkR2_1_1
  | 2, _ => pmchkR2_1_2
  | n + 3, h => absurd h (by simp only [ZmchkR2_1, List.length_cons, List.length_nil]; omega)
theorem slmchkR2_1 : ((pcs S0mchkR2 mJR2).getD 1 []).all sSubM = true :=
  exNSubM_ok T1 T0 1 _ (all_pcs _ ZmchkR2_1 LmchkR2_1 lenmchkR2_1 okmchkR2_1)
set_option maxHeartbeats 0 in
theorem slmchkR2_2 : ((pcs S0mchkR2 mJR2).getD 2 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_3 : ((pcs S0mchkR2 mJR2).getD 3 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_4 : ((pcs S0mchkR2 mJR2).getD 4 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_5 : ((pcs S0mchkR2 mJR2).getD 5 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_6 : ((pcs S0mchkR2 mJR2).getD 6 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_7 : ((pcs S0mchkR2 mJR2).getD 7 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR2_8 : ((pcs S0mchkR2 mJR2).getD 8 []).all sSubM = true := by decide +kernel
theorem slokmchkR2 : ∀ i < S0mchkR2.length, ((pcs S0mchkR2 mJR2).getD i []).all sSubM = true := fun i hi =>
  match i, hi with
  | 0, _ => slmchkR2_0
  | 1, _ => slmchkR2_1
  | 2, _ => slmchkR2_2
  | 3, _ => slmchkR2_3
  | 4, _ => slmchkR2_4
  | 5, _ => slmchkR2_5
  | 6, _ => slmchkR2_6
  | 7, _ => slmchkR2_7
  | 8, _ => slmchkR2_8
  | n + 9, h => absurd h (by simp only [S0mchkR2, List.length_cons, List.length_nil]; omega)
theorem mchkR2 : mJR2.all sSubM = true := all_pcs _ S0mchkR2 mJR2 len0mchkR2 slokmchkR2


def S0mchkR1 : List ℕ := [300, 300, 39, 1]
set_option maxHeartbeats 0 in
theorem len0mchkR1 : mJR1.length ≤ S0mchkR1.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR1_0 : ((pcs S0mchkR1 mJR1).getD 0 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR1_1 : ((pcs S0mchkR1 mJR1).getD 1 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem slmchkR1_2 : ((pcs S0mchkR1 mJR1).getD 2 []).all sSubM = true := by decide +kernel
def LmchkR1_3 : List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) := exNSubM T1 T0 2 ((pcs S0mchkR1 mJR1).getD 3 [])
def ZmchkR1_3 : List ℕ := [114, 53, 15, 13, 37, 2, 19, 10, 9, 5, 5, 15, 5, 6, 3, 13, 8]
set_option maxHeartbeats 0 in
theorem lenmchkR1_3 : LmchkR1_3.length ≤ ZmchkR1_3.sum := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_0 : ((pcs ZmchkR1_3 LmchkR1_3).getD 0 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_1 : ((pcs ZmchkR1_3 LmchkR1_3).getD 1 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_2 : ((pcs ZmchkR1_3 LmchkR1_3).getD 2 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_3 : ((pcs ZmchkR1_3 LmchkR1_3).getD 3 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_4 : ((pcs ZmchkR1_3 LmchkR1_3).getD 4 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_5 : ((pcs ZmchkR1_3 LmchkR1_3).getD 5 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_6 : ((pcs ZmchkR1_3 LmchkR1_3).getD 6 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_7 : ((pcs ZmchkR1_3 LmchkR1_3).getD 7 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_8 : ((pcs ZmchkR1_3 LmchkR1_3).getD 8 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_9 : ((pcs ZmchkR1_3 LmchkR1_3).getD 9 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_10 : ((pcs ZmchkR1_3 LmchkR1_3).getD 10 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_11 : ((pcs ZmchkR1_3 LmchkR1_3).getD 11 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_12 : ((pcs ZmchkR1_3 LmchkR1_3).getD 12 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_13 : ((pcs ZmchkR1_3 LmchkR1_3).getD 13 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_14 : ((pcs ZmchkR1_3 LmchkR1_3).getD 14 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_15 : ((pcs ZmchkR1_3 LmchkR1_3).getD 15 []).all sSubM = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pmchkR1_3_16 : ((pcs ZmchkR1_3 LmchkR1_3).getD 16 []).all sSubM = true := by decide +kernel
theorem okmchkR1_3 : ∀ j < ZmchkR1_3.length, ((pcs ZmchkR1_3 LmchkR1_3).getD j []).all sSubM = true := fun i hi =>
  match i, hi with
  | 0, _ => pmchkR1_3_0
  | 1, _ => pmchkR1_3_1
  | 2, _ => pmchkR1_3_2
  | 3, _ => pmchkR1_3_3
  | 4, _ => pmchkR1_3_4
  | 5, _ => pmchkR1_3_5
  | 6, _ => pmchkR1_3_6
  | 7, _ => pmchkR1_3_7
  | 8, _ => pmchkR1_3_8
  | 9, _ => pmchkR1_3_9
  | 10, _ => pmchkR1_3_10
  | 11, _ => pmchkR1_3_11
  | 12, _ => pmchkR1_3_12
  | 13, _ => pmchkR1_3_13
  | 14, _ => pmchkR1_3_14
  | 15, _ => pmchkR1_3_15
  | 16, _ => pmchkR1_3_16
  | n + 17, h => absurd h (by simp only [ZmchkR1_3, List.length_cons, List.length_nil]; omega)
theorem slmchkR1_3 : ((pcs S0mchkR1 mJR1).getD 3 []).all sSubM = true :=
  exNSubM_ok T1 T0 2 _ (all_pcs _ ZmchkR1_3 LmchkR1_3 lenmchkR1_3 okmchkR1_3)
theorem slokmchkR1 : ∀ i < S0mchkR1.length, ((pcs S0mchkR1 mJR1).getD i []).all sSubM = true := fun i hi =>
  match i, hi with
  | 0, _ => slmchkR1_0
  | 1, _ => slmchkR1_1
  | 2, _ => slmchkR1_2
  | 3, _ => slmchkR1_3
  | n + 4, h => absurd h (by simp only [S0mchkR1, List.length_cons, List.length_nil]; omega)
theorem mchkR1 : mJR1.all sSubM = true := all_pcs _ S0mchkR1 mJR1 len0mchkR1 slokmchkR1


theorem mrf_step (Rp Rc : List (ℕ × ℕ))
    (hRF : RFM mm128 T1 Rp xs.toFinset)
    (hok : Rc.all mrok = true)
    (hchk : (subJM Rp Rc).all sSubM = true) :
    RFM mm128 T1 Rc xs.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [mrok, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hL, hz⟩, hne0⟩, hnez⟩ := h1
  refine ⟨hL, hz, ?_⟩
  have hT1' : T1 &&& e.1 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_left T1_lt
  have hT0' : T0 &&& e.1 < 2 ^ 128 := Nat.lt_of_le_of_lt Nat.and_le_left T0_lt
  have h10' : ∀ p q, (T1 &&& e.1).testBit p = true → (T0 &&& e.1).testBit q = true →
      (T1 &&& e.1).testBit p = true ∧ (T1 &&& e.1).testBit q = false := by
    intro p q hp hq
    simp only [Nat.testBit_and, Bool.and_eq_true] at hq
    have hm := (h10_m p q (by simp only [Nat.testBit_and, Bool.and_eq_true] at hp; exact hp.1) hq.1).2
    refine ⟨hp, ?_⟩
    simp only [Nat.testBit_and, hm, Bool.false_and]
  have hbnd : (bzM e.1).Nodup := List.nodup_dedup _
  have hbc : ∀ x ∈ bzM e.1, x &&& e.1 = x := by
    intro x hx
    simp only [bzM, List.mem_dedup, List.mem_filter, List.mem_map, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hx
    obtain ⟨⟨w, _, rfl⟩, _⟩ := hx
    simp [Nat.and_assoc]
  have him : (bzM e.1).toFinset = (ImM e.1 xs.toFinset \ {0}) \ {e.1} := by
    ext x
    simp only [bzM, List.mem_toFinset, List.mem_dedup, List.mem_filter, List.mem_map, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_sdiff, Finset.mem_singleton, ImM, Finset.mem_image]
    tauto
  have hRFsub := rfM_sub hRF hz
  have hcl : ClM e.1 (bzM e.1).toFinset = ClM e.1 (ImM e.1 xs.toFinset) := by
    rw [him]; ext x; simp only [mem_ClM, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨⟨h1, _⟩, _⟩ | rfl | rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h1 | rfl | rfl)
      · by_cases hx0 : x = 0
        · exact Or.inr (Or.inl hx0)
        · by_cases hxz : x = e.1
          · exact Or.inr (Or.inr hxz)
          · exact Or.inl ⟨⟨h1, hx0⟩, hxz⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hsub1 : (jobs0M (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bzM e.1) e.2).all
      (sJM e.1 (T1 &&& e.1) (T1 &&& e.1) (T0 &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hm := List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1 &&& e.1 = r.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
    simpa [sSubM] using hm
  have hRF' : RFM e.1 (T1 &&& e.1)
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bzM e.1).toFinset := by
    intro r hr
    have hrs := hRFsub r hr
    refine ⟨hrs.1, hrs.2.1, fun q hq hrr => hrs.2.2 q hq (hrr.mono le_rfl fun x hx => ?_)⟩
    rcases hx with hx | rfl | rfl
    · rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
      rw [him] at hy
      exact Or.inl (Finset.mem_image.2 ⟨y, (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hy).1).1, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  intro q hq hr
  apply impM_of_chk hT1' hT0' h10' hne0 hnez hbnd hbc hRF' hsub1 q hq
  rw [hcl]
  exact hr

theorem mrf4 : RFM mm128 T1 mR4 xs.toFinset := by
  refine mrf_step [] mR4 (fun _ he => by simp at he) mr4_ok ?_
  simpa [mJR4] using mchkR4

theorem mrf3 : RFM mm128 T1 mR3 xs.toFinset := by
  refine mrf_step mR4 mR3 mrf4 mr3_ok ?_
  simpa [mJR3] using mchkR3

theorem mrf2 : RFM mm128 T1 mR2 xs.toFinset := by
  refine mrf_step mR3 mR2 mrf3 mr2_ok ?_
  simpa [mJR2] using mchkR2

theorem mrf23 : RFM mm128 T1 (mR2 ++ mR3) xs.toFinset := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact mrf2 e h
  · exact mrf3 e h

theorem mrf1 : RFM mm128 T1 mR1 xs.toFinset := by
  refine mrf_step (mR2 ++ mR3) mR1 mrf23 mr1_ok ?_
  simpa [mJR1] using mchkR1

theorem mrf2_sub : ∀ e ∈ mRf2, e ∈ mR2 := fun _ h => (List.mem_filter.1 h).1

theorem mrf3_sub : ∀ e ∈ mRf3, e ∈ mR3 := fun _ h => (List.mem_filter.1 h).1

theorem mrfAll : RFM mm128 T1 mRall xs.toFinset := by
  intro e he
  simp only [mRall, List.mem_append] at he
  rcases he with (h | h) | h
  · exact mrf1 e h
  · exact mrf2 e (mrf2_sub e h)
  · exact mrf3 e (mrf3_sub e h)

set_option maxHeartbeats 0 in
theorem mj1_eq : (mJ0.filter (fun j => !(skipJM T1 T0 mRall j)) == mJ1) = true := by decide +kernel

theorem mchk1 : mJ1.all (sJM mm128 T1 T1 T0 mRall) = true := rfl


theorem mchk : mJ0.all (sJM mm128 T1 T1 T0 mRall) = true :=
  chkM_of_live t1_nb (beq_iff_eq.1 mj1_eq) mchk1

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

theorem bridgeM (C : Circuit) (hC : FanInTwo C) (hno : C.gates.all (fun g => !isNot g.op) = true)
    (hf : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = fT x) :
    RchM T1 C.gates.length (ClM mm128 xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 128 := xs_lt
  have hg : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg'
    obtain ⟨hop, hlen⟩ := hC g hg'
    have hnn := List.all_eq_true.1 hno g hg'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp [h, isNot] at hnn
  refine sim_rchM (m := mm128) (L := 128) rfl C.gates xs (ClM mm128 xs.toFinset) hg ?_ hwl
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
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

theorem lowR : ∀ q < 10, ¬ RchF mm128 0 TT q (Cl0 xs.toFinset) := by
  have hm0 : mm128.testBit 0 = true := by decide
  refine imp_of_chk mm_lt T1_lt T0_lt hm0 h10_mm rfl tt_ne0 xs_nd xs_canon rfAll ?_
  simpa [J0, sJ] using chk

theorem lowRM : ∀ q < 11, ¬ RchM T1 q (ClM mm128 xs.toFinset) := by
  refine impM_of_chk T1_lt T0_lt h10_m t1_ne0 t1_nem xs_nd xs_and mrfAll ?_
  simpa [mJ0, sJM] using mchk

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

def wit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 7 → Bool, wit.eval (List.ofFn x) = fT x := by decide +kernel

theorem upper : HasCircuitSize 7 fT 11 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, wit_ok⟩

theorem lower (t : ℕ) (h : HasCircuitSize 7 fT t) : 11 ≤ t := by
  obtain ⟨C, hC, hsz, hf⟩ := h
  change C.gates.length ≤ t at hsz
  by_cases hnot : C.gates.all (fun g => !isNot g.op) = true
  · have hlow : 11 ≤ C.gates.length := by
      by_contra hlt
      exact lowRM C.gates.length (by omega) (bridgeM C hC hnot hf)
    exact le_trans hlow hsz
  · have hbin : binCnt C.gates + 1 ≤ C.gates.length :=
      binCnt_lt_len C.gates (Bool.eq_false_iff.2 hnot)
    have hlow : 11 - 1 ≤ binCnt C.gates := by
      by_contra hlt
      exact lowR (binCnt C.gates) (by omega) (bridge C hC hf)
    omega

end PEqualNP.Outside.V_meta_104927__k11

theorem PEqualNP.Outside.V_meta_104927__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346242388028369142856030556782592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346242388028369142856030556782592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104927__k11.upper, PEqualNP.Outside.V_meta_104927__k11.lower⟩
