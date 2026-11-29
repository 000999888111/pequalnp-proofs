import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2264_aux

open scoped Classical

private def cOf (s b : Nat) (j : Fin s) : Nat := j.val * (b + 2) + b + 1
private def DOf (s b : Nat) : Nat := s * (b + 2) + b
private def keepOf (s b : Nat) (x y : Nat) : Prop :=
  ¬ ∃ j i : Fin s, cOf s b j = x ∧ cOf s b i = y
private def ink (n : Nat) : Fin 3 := Fin.ofNat 3 n
private def step (u v : Fin 3) : Int := if (u.val + 1) % 3 = v.val then (1 : Int) else -1

private def hstep (f : Nat → Nat → Fin 3) (x y : Nat) : Int := step (f x y) (f (x + 1) y)
private def vstep (f : Nat → Nat → Fin 3) (x y : Nat) : Int := step (f x y) (f x (y + 1))

private def cell (f : Nat → Nat → Fin 3) (x y : Nat) : Int :=
  hstep f x y + vstep f (x + 1) y - hstep f x (y + 1) - vstep f x y

private def windOf (s b : Nat) (f : Nat → Nat → Fin 3) (a : Fin s × Fin s) : Int :=
  let x := cOf s b a.1 - 1
  let y := cOf s b a.2 - 1
  ∑ t ∈ Finset.range 2,
    (step (f (x + t) y) (f (x + t + 1) y) +
     step (f (x + 2) (y + t)) (f (x + 2) (y + t + 1)) -
     step (f (x + t) (y + 2)) (f (x + t + 1) (y + 2)) -
     step (f x (y + t)) (f x (y + t + 1)))

private def preOf {s : Nat} (A : Finset (Fin s)) (q : Nat) : Nat :=
  (A.filter (fun j => j.val < q)).card

private def botOf {s : Nat} (b : Nat) (B : Finset (Fin s)) (x : Nat) : Nat :=
  if ∃ j ∈ B, x = cOf s b j then 1 else if ∃ j ∈ B, x = cOf s b j + 1 then 2 else 0

private def topOf {s : Nat} (b : Nat) (T : Finset (Fin s)) (x : Nat) : Nat :=
  if ∃ j ∈ T, x + 1 = cOf s b j then 1 else if ∃ j ∈ T, x = cOf s b j then 2 else 0

private def goodOf {s : Nat} (b : Nat) (B T : Finset (Fin s)) (f : Nat → Nat → Fin 3) : Prop :=
  (∀ x, x ≤ DOf s b → f x 0 = ink (x + botOf b B x) ∧ f x (DOf s b) = ink (x + DOf s b + topOf b T x)) ∧
  (∀ y, y ≤ DOf s b → f 0 y = ink y ∧ f (DOf s b) y = ink (DOf s b + y)) ∧
  (∀ x y, x < DOf s b → y ≤ DOf s b → keepOf s b x y → keepOf s b (x + 1) y → f x y ≠ f (x + 1) y) ∧
  (∀ x y, x ≤ DOf s b → y < DOf s b → keepOf s b x y → keepOf s b x (y + 1) → f x y ≠ f x (y + 1))

private lemma step_le_one (u v : Fin 3) : step u v ≤ 1 := by
  fin_cases u <;> fin_cases v <;> decide

private lemma step_ink_add_one (n : Nat) : step (ink n) (ink (n + 1)) = 1 := by
  dsimp [step, ink, Fin.ofNat]
  rw [if_pos]; omega

private lemma step_ink_add_two (n : Nat) : step (ink n) (ink (n + 2)) = -1 := by
  dsimp [step, ink, Fin.ofNat]
  rw [if_neg]; omega

private lemma ink_eq_of_mod3 (n m : Nat) (h : n % 3 = m % 3) : ink n = ink m := by
  simp [ink, Fin.ofNat, h]

private lemma ink_ne_of_step (n m d : Nat) (hd : d = 0 ∨ d = 1) (hm : m % 3 = (n + 1 + d) % 3) :
    ink n ≠ ink m := by
  intro heq
  simp [ink, Fin.ext_iff, Fin.ofNat] at heq
  omega

private lemma step_ink_of_step (n m d : Nat) (hd : d = 0 ∨ d = 1) (hm : m % 3 = (n + 1 + d) % 3) :
    step (ink n) (ink m) = 1 - 2 * (d : Int) := by
  have h1 : ink m = ink (n + 1 + d) := ink_eq_of_mod3 m (n + 1 + d) hm
  rw [h1]
  rcases hd with rfl | rfl
  · simp [step_ink_add_one]
  · simp [show n + 1 + 1 = n + 2 by omega, step_ink_add_two]

private lemma cell_zero (a b c d : Fin 3) (hab : a ≠ b) (hbd : b ≠ d) (hcd : c ≠ d) (hac : a ≠ c) :
    step a b + step b d - step c d - step a c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step]

private lemma cOf_ge (s b : Nat) (j : Fin s) : b + 1 ≤ cOf s b j := by
  dsimp [cOf]; omega

private lemma cOf_le (s b : Nat) (j : Fin s) : cOf s b j + b + 1 ≤ DOf s b := by
  dsimp [cOf, DOf]
  have hj : j.val + 1 ≤ s := j.isLt
  have hmul : (j.val + 1) * (b + 2) ≤ s * (b + 2) := Nat.mul_le_mul_right (b + 2) hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma cOf_sep (s b : Nat) {j1 j2 : Fin s} (hlt : j1 < j2) :
    cOf s b j1 + (b + 2) ≤ cOf s b j2 := by
  dsimp [cOf]
  have hj : j1.val + 1 ≤ j2.val := hlt
  have hmul : (j1.val + 1) * (b + 2) ≤ j2.val * (b + 2) := Nat.mul_le_mul_right (b + 2) hj
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma cOf_inj (s b : Nat) {j1 j2 : Fin s} (h : cOf s b j1 = cOf s b j2) : j1 = j2 := by
  rcases lt_trichotomy j1 j2 with hlt | heq | hgt
  · have := cOf_sep s b hlt; omega
  · exact heq
  · have := cOf_sep s b hgt; omega

private lemma cOf_dist_ge4 (s b : Nat) (hb : 2 ≤ b) {j1 j2 : Fin s} (hne : j1 ≠ j2) :
    cOf s b j1 + 4 ≤ cOf s b j2 ∨ cOf s b j2 + 4 ≤ cOf s b j1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; have := cOf_sep s b hlt; omega
  · right; have := cOf_sep s b hgt; omega

private def XOf (s b q : Nat) : Nat :=
  if q = 0 then 0 else if q = s then DOf s b else q * (b + 2) + 1

private lemma XOf_le_D (s b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s) : XOf s b q ≤ DOf s b := by
  dsimp [XOf, DOf]
  split_ifs with h1 h2
  · omega
  · omega
  · have : q * (b + 2) ≤ s * (b + 2) := Nat.mul_le_mul_right (b + 2) hq
    omega

private lemma cOf_lt_XOf (s b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s) (j : Fin s) (hj : j.val < q) :
    cOf s b j + 2 ≤ XOf s b q := by
  dsimp [XOf, cOf, DOf]
  split_ifs with h1 h2
  · omega
  · have hmul : (j.val + 1) * (b + 2) ≤ s * (b + 2) := Nat.mul_le_mul_right (b + 2) j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · have hmul : (j.val + 1) * (b + 2) ≤ q * (b + 2) := Nat.mul_le_mul_right (b + 2) hj
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private lemma XOf_lt_cOf (s b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s) (j : Fin s) (hj : q ≤ j.val) :
    XOf s b q + 2 ≤ cOf s b j := by
  dsimp [XOf, cOf, DOf]
  split_ifs with h1 h2
  · omega
  · omega
  · have hmul : q * (b + 2) ≤ j.val * (b + 2) := Nat.mul_le_mul_right (b + 2) hj
    omega

private lemma sum_cell_col (f : Nat → Nat → Fin 3) (x Y : Nat) :
    ∑ y ∈ Finset.range Y, cell f x y =
      hstep f x 0 + (∑ y ∈ Finset.range Y, vstep f (x + 1) y) -
      hstep f x Y - (∑ y ∈ Finset.range Y, vstep f x y) := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    dsimp [cell]
    ring

private lemma sum_cell_rect (f : Nat → Nat → Fin 3) (X Y : Nat) :
    ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y, cell f x y =
      (∑ x ∈ Finset.range X, hstep f x 0) +
      (∑ y ∈ Finset.range Y, vstep f X y) -
      (∑ x ∈ Finset.range X, hstep f x Y) -
      (∑ y ∈ Finset.range Y, vstep f 0 y) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, sum_cell_col]
    ring

private lemma sum_cell_box (f : Nat → Nat → Fin 3) (x0 y0 : Nat) :
    cell f x0 y0 + cell f (x0 + 1) y0 + cell f x0 (y0 + 1) + cell f (x0 + 1) (y0 + 1) =
      ∑ t ∈ Finset.range 2,
        (step (f (x0 + t) y0) (f (x0 + t + 1) y0) +
         step (f (x0 + 2) (y0 + t)) (f (x0 + 2) (y0 + t + 1)) -
         step (f (x0 + t) (y0 + 2)) (f (x0 + t + 1) (y0 + 2)) -
         step (f x0 (y0 + t)) (f x0 (y0 + t + 1))) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, cell, hstep, vstep]
  ring

private def holeBox (s b : Nat) (a : Fin s × Fin s) : Finset (Nat × Nat) :=
  {(cOf s b a.1 - 1, cOf s b a.2 - 1),
   (cOf s b a.1, cOf s b a.2 - 1),
   (cOf s b a.1 - 1, cOf s b a.2),
   (cOf s b a.1, cOf s b a.2)}

private lemma sum_holeBox (s b : Nat) (hb : 2 ≤ b) (f : Nat → Nat → Fin 3) (a : Fin s × Fin s) :
    ∑ p ∈ holeBox s b a, cell f p.1 p.2 = windOf s b f a := by
  have hx : 1 ≤ cOf s b a.1 := by have := cOf_ge s b a.1; omega
  have hy : 1 ≤ cOf s b a.2 := by have := cOf_ge s b a.2; omega
  have h1 : cOf s b a.1 - 1 + 1 = cOf s b a.1 := by omega
  have h2 : cOf s b a.2 - 1 + 1 = cOf s b a.2 := by omega
  dsimp [holeBox]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have hb' := sum_cell_box f (cOf s b a.1 - 1) (cOf s b a.2 - 1)
    rw [h1, h2] at hb'
    dsimp [windOf]
    linarith
  · simp; omega
  · simp; omega
  · simp; omega

private lemma holeBox_subset (s b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s)
    (a : Fin s × Fin s) (ha : a.1.val < q) :
    holeBox s b a ⊆ Finset.range (XOf s b q) ×ˢ Finset.range (DOf s b) := by
  intro p hp
  have hx1 := cOf_ge s b a.1
  have hx2 := cOf_lt_XOf s b q hb hq a.1 ha
  have hy1 := cOf_ge s b a.2
  have hy2 := cOf_le s b a.2
  dsimp [holeBox] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_range] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl <;> constructor <;> omega

private lemma holeBox_disjoint (s b : Nat) (hb : 2 ≤ b) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin s × Fin s)) (holeBox s b) := by
  intro a1 _ a2 _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  dsimp [holeBox] at hp1 hp2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
  have hx1 : p.1 = cOf s b a1.1 - 1 ∨ p.1 = cOf s b a1.1 := by
    rcases hp1 with rfl | rfl | rfl | rfl <;> simp
  have hy1 : p.2 = cOf s b a1.2 - 1 ∨ p.2 = cOf s b a1.2 := by
    rcases hp1 with rfl | rfl | rfl | rfl <;> simp
  have hx2 : p.1 = cOf s b a2.1 - 1 ∨ p.1 = cOf s b a2.1 := by
    rcases hp2 with rfl | rfl | rfl | rfl <;> simp
  have hy2 : p.2 = cOf s b a2.2 - 1 ∨ p.2 = cOf s b a2.2 := by
    rcases hp2 with rfl | rfl | rfl | rfl <;> simp
  have h1 : a1.1 = a2.1 := by
    by_contra h
    have hd := cOf_dist_ge4 s b hb h
    have hg1 := cOf_ge s b a1.1
    have hg2 := cOf_ge s b a2.1
    omega
  have h2 : a1.2 = a2.2 := by
    by_contra h
    have hd := cOf_dist_ge4 s b hb h
    have hg1 := cOf_ge s b a1.2
    have hg2 := cOf_ge s b a2.2
    omega
  exact hne (Prod.ext h1 h2)

private lemma sum_wind_prefix {s : Nat} (b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s)
    (B T : Finset (Fin s)) (f : Nat → Nat → Fin 3) (hf : goodOf b B T f) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin s × Fin s => a.1.val < q), windOf s b f a =
      (∑ x ∈ Finset.range (XOf s b q), hstep f x 0) +
      (∑ y ∈ Finset.range (DOf s b), vstep f (XOf s b q) y) -
      (∑ x ∈ Finset.range (XOf s b q), hstep f x (DOf s b)) -
      (∑ y ∈ Finset.range (DOf s b), vstep f 0 y) := by
  let S := Finset.univ.filter (fun a : Fin s × Fin s => a.1.val < q)
  let R := Finset.range (XOf s b q) ×ˢ Finset.range (DOf s b)
  let U := S.biUnion (holeBox s b)
  have hU_sub : U ⊆ R := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, ha, hpa⟩
    exact holeBox_subset s b q hb hq a (Finset.mem_filter.mp ha).2 hpa
  have hsum_U : ∑ p ∈ U, cell f p.1 p.2 = ∑ a ∈ S, windOf s b f a := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => sum_holeBox s b hb f a
    · intro a1 _ a2 _ hne
      exact holeBox_disjoint s b hb (Set.mem_univ a1) (Set.mem_univ a2) hne
  have hsum_R : ∑ p ∈ R, cell f p.1 p.2 = ∑ p ∈ U, cell f p.1 p.2 := by
    symm
    refine Finset.sum_subset hU_sub fun p hpR hpU => ?_
    simp only [R, Finset.mem_product, Finset.mem_range] at hpR
    have hXle := XOf_le_D s b q hb hq
    have hkeep : ∀ dx dy : Nat, dx ≤ 1 → dy ≤ 1 → keepOf s b (p.1 + dx) (p.2 + dy) := by
      intro dx dy hdx hdy ⟨j, i, hj, hi⟩
      apply hpU
      have hjq : j.val < q := by
        by_contra hge
        have hlt := XOf_lt_cOf s b q hb hq j (by omega)
        omega
      refine Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjq⟩, ?_⟩
      dsimp [holeBox]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcg1 := cOf_ge s b j
      have hcg2 := cOf_ge s b i
      have hpx : p.1 = cOf s b j - 1 ∨ p.1 = cOf s b j := by omega
      have hpy : p.2 = cOf s b i - 1 ∨ p.2 = cOf s b i := by omega
      rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy
      · left; exact Prod.ext hpx hpy
      · right; right; left; exact Prod.ext hpx hpy
      · right; left; exact Prod.ext hpx hpy
      · right; right; right; exact Prod.ext hpx hpy
    have hk00 := hkeep 0 0 (by omega) (by omega)
    have hk10 := hkeep 1 0 (by omega) (by omega)
    have hk01 := hkeep 0 1 (by omega) (by omega)
    have hk11 := hkeep 1 1 (by omega) (by omega)
    simp only [Nat.add_zero] at hk00 hk10 hk01
    rcases hf with ⟨_, _, hH, hV⟩
    exact cell_zero (f p.1 p.2) (f (p.1 + 1) p.2) (f p.1 (p.2 + 1)) (f (p.1 + 1) (p.2 + 1))
      (hH p.1 p.2 (by omega) (by omega) hk00 hk10)
      (hV (p.1 + 1) p.2 (by omega) (by omega) hk10 hk11)
      (hH p.1 (p.2 + 1) (by omega) (by omega) hk01 hk11)
      (hV p.1 p.2 (by omega) (by omega) hk00 hk01)
  have hprod : ∑ p ∈ R, cell f p.1 p.2 =
      ∑ x ∈ Finset.range (XOf s b q), ∑ y ∈ Finset.range (DOf s b), cell f x y := by
    rw [Finset.sum_product]
  rw [← hsum_U, ← hsum_R, hprod, sum_cell_rect]

private lemma sum_hstep_bot {s : Nat} (b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s)
    (B T : Finset (Fin s)) (f : Nat → Nat → Fin 3) (hf : goodOf b B T f) :
    ∑ x ∈ Finset.range (XOf s b q), hstep f x 0 =
      (XOf s b q : Int) - 6 * (preOf B q : Int) := by
  have hXle := XOf_le_D s b q hb hq
  let bad := (B.filter (fun j => j.val < q)).biUnion (fun j => {cOf s b j - 1, cOf s b j, cOf s b j + 1})
  have hbad_sub : bad ⊆ Finset.range (XOf s b q) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hjq := (Finset.mem_filter.mp hj).2
    have h1 := cOf_ge s b j
    have h2 := cOf_lt_XOf s b q hb hq j hjq
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hxj ⊢
    omega
  have hbad_card : bad.card = 3 * preOf B q := by
    rw [Finset.card_biUnion]
    · have h3 : ∀ j ∈ B.filter (fun j => j.val < q),
          ({cOf s b j - 1, cOf s b j, cOf s b j + 1} : Finset Nat).card = 3 := by
        intro j _
        have h1 := cOf_ge s b j
        have hne1 : cOf s b j - 1 ∉ ({cOf s b j, cOf s b j + 1} : Finset Nat) := by simp; omega
        have hne2 : cOf s b j ∉ ({cOf s b j + 1} : Finset Nat) := by simp
        rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
      dsimp [preOf]; omega
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hd := cOf_dist_ge4 s b hb hne
      have hg1 := cOf_ge s b j1
      have hg2 := cOf_ge s b j2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
  have hval : ∀ x ∈ Finset.range (XOf s b q),
      hstep f x 0 = 1 - if x ∈ bad then (2 : Int) else 0 := by
    intro x hx
    have hxlt : x < XOf s b q := Finset.mem_range.mp hx
    have hf0 := (hf.1 x (by omega)).1
    have hf1 := (hf.1 (x + 1) (by omega)).1
    dsimp [hstep]
    rw [hf0, hf1]
    by_cases hxb : x ∈ bad
    · rw [if_pos hxb]
      rcases Finset.mem_biUnion.mp hxb with ⟨j, hj, hxj⟩
      have hjB : j ∈ B := (Finset.mem_filter.mp hj).1
      have hge := cOf_ge s b j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
      have hno : ∀ j' ∈ B, j' ≠ j → cOf s b j' ≠ x ∧ cOf s b j' + 1 ≠ x ∧
          cOf s b j' ≠ x + 1 ∧ cOf s b j' + 1 ≠ x + 1 := by
        intro j' _ hne
        have hd := cOf_dist_ge4 s b hb hne
        omega
      rcases hxj with rfl | rfl | rfl
      · have hb0 : botOf b B (cOf s b j - 1) = 0 := by
          dsimp [botOf]
          split_ifs with h1 h2
          · rcases h1 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).1 hEq.symm)
          · rcases h2 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.1 hEq.symm)
          · rfl
        have hb1 : botOf b B (cOf s b j - 1 + 1) = 1 := by
          dsimp [botOf]
          rw [if_pos ⟨j, hjB, by omega⟩]
        rw [hb0, hb1]
        have hstep2 := step_ink_add_two (cOf s b j - 1)
        have harg1 : cOf s b j - 1 + 0 = cOf s b j - 1 := by omega
        have harg2 : cOf s b j - 1 + 1 + 1 = cOf s b j - 1 + 2 := by omega
        rw [harg1, harg2, hstep2]; norm_num
      · have hb0 : botOf b B (cOf s b j) = 1 := by
          dsimp [botOf]; rw [if_pos ⟨j, hjB, rfl⟩]
        have hb1 : botOf b B (cOf s b j + 1) = 2 := by
          dsimp [botOf]
          rw [if_neg, if_pos ⟨j, hjB, rfl⟩]
          rintro ⟨j', hj', hEq⟩
          by_cases hjj : j' = j
          · subst hjj; omega
          · exact (hno j' hj' hjj).2.2.1 hEq.symm
        rw [hb0, hb1]
        have hstep2 := step_ink_add_two (cOf s b j + 1)
        have harg : cOf s b j + 1 + 2 = cOf s b j + 1 + 2 := rfl
        rw [harg, hstep2]; norm_num
      · have hb0 : botOf b B (cOf s b j + 1) = 2 := by
          dsimp [botOf]
          rw [if_neg, if_pos ⟨j, hjB, rfl⟩]
          rintro ⟨j', hj', hEq⟩
          by_cases hjj : j' = j
          · subst hjj; omega
          · exact (hno j' hj' hjj).1 hEq.symm
        have hb1 : botOf b B (cOf s b j + 1 + 1) = 0 := by
          dsimp [botOf]
          split_ifs with h1 h2
          · rcases h1 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.2.1 hEq.symm)
          · rcases h2 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.2.2 hEq.symm)
          · rfl
        rw [hb0, hb1]
        have heq1 : ink (cOf s b j + 1 + 1 + 0) = ink (cOf s b j + 1 + 2 + 2) :=
          ink_eq_of_mod3 _ _ (by omega)
        rw [heq1, step_ink_add_two]; norm_num
    · rw [if_neg hxb]
      have hnone : ∀ j ∈ B, x ≠ cOf s b j - 1 ∧ x ≠ cOf s b j ∧ x ≠ cOf s b j + 1 := by
        intro j hjB
        by_cases hjq : j.val < q
        · refine ⟨?_, ?_, ?_⟩ <;> intro h1 <;> apply hxb <;>
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjB, hjq⟩, by simp [h1]⟩
        · have hlt := XOf_lt_cOf s b q hb hq j (by omega)
          omega
      have hb0 : botOf b B x = 0 := by
        dsimp [botOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjB, hEq⟩; exact False.elim ((hnone j hjB).2.1 hEq)
        · rcases h2 with ⟨j, hjB, hEq⟩; exact False.elim ((hnone j hjB).2.2 hEq)
        · rfl
      have hb1 : botOf b B (x + 1) = 0 := by
        dsimp [botOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjB, hEq⟩
          have hge := cOf_ge s b j
          exact False.elim ((hnone j hjB).1 (by omega))
        · rcases h2 with ⟨j, hjB, hEq⟩
          exact False.elim ((hnone j hjB).2.1 (by omega))
        · rfl
      rw [hb0, hb1, Nat.add_zero, Nat.add_zero, step_ink_add_one]
      norm_num
  rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hbad_sub,
    Finset.sum_const, nsmul_eq_mul, hbad_card]
  push_cast
  ring

private lemma sum_hstep_top {s : Nat} (b q : Nat) (hb : 2 ≤ b) (hq : q ≤ s)
    (B T : Finset (Fin s)) (f : Nat → Nat → Fin 3) (hf : goodOf b B T f) :
    ∑ x ∈ Finset.range (XOf s b q), hstep f x (DOf s b) =
      (XOf s b q : Int) - 6 * (preOf T q : Int) := by
  have hXle := XOf_le_D s b q hb hq
  let bad := (T.filter (fun j => j.val < q)).biUnion (fun j => {cOf s b j - 2, cOf s b j - 1, cOf s b j})
  have hbad_sub : bad ⊆ Finset.range (XOf s b q) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hjq := (Finset.mem_filter.mp hj).2
    have h1 := cOf_ge s b j
    have h2 := cOf_lt_XOf s b q hb hq j hjq
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hxj ⊢
    omega
  have hbad_card : bad.card = 3 * preOf T q := by
    rw [Finset.card_biUnion]
    · have h3 : ∀ j ∈ T.filter (fun j => j.val < q),
          ({cOf s b j - 2, cOf s b j - 1, cOf s b j} : Finset Nat).card = 3 := by
        intro j _
        have h1 := cOf_ge s b j
        have hne1 : cOf s b j - 2 ∉ ({cOf s b j - 1, cOf s b j} : Finset Nat) := by simp; omega
        have hne2 : cOf s b j - 1 ∉ ({cOf s b j} : Finset Nat) := by simp; omega
        rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul]
      dsimp [preOf]; omega
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hd := cOf_dist_ge4 s b hb hne
      have hg1 := cOf_ge s b j1
      have hg2 := cOf_ge s b j2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
  have hval : ∀ x ∈ Finset.range (XOf s b q),
      hstep f x (DOf s b) = 1 - if x ∈ bad then (2 : Int) else 0 := by
    intro x hx
    have hxlt : x < XOf s b q := Finset.mem_range.mp hx
    have hf0 := (hf.1 x (by omega)).2
    have hf1 := (hf.1 (x + 1) (by omega)).2
    dsimp [hstep]
    rw [hf0, hf1]
    by_cases hxb : x ∈ bad
    · rw [if_pos hxb]
      rcases Finset.mem_biUnion.mp hxb with ⟨j, hj, hxj⟩
      have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
      have hge := cOf_ge s b j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
      have hno : ∀ j' ∈ T, j' ≠ j → x + 1 ≠ cOf s b j' ∧ x ≠ cOf s b j' ∧
          x + 1 + 1 ≠ cOf s b j' ∧ x + 1 ≠ cOf s b j' := by
        intro j' _ hne
        have hd := cOf_dist_ge4 s b hb hne
        omega
      rcases hxj with rfl | rfl | rfl
      · have ht0 : topOf b T (cOf s b j - 2) = 0 := by
          dsimp [topOf]
          split_ifs with h1 h2
          · rcases h1 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).1 hEq)
          · rcases h2 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.1 hEq)
          · rfl
        have ht1 : topOf b T (cOf s b j - 2 + 1) = 1 := by
          dsimp [topOf]; rw [if_pos ⟨j, hjT, by omega⟩]
        rw [ht0, ht1]
        have heq1 : ink (cOf s b j - 2 + 1 + DOf s b + 1) = ink (cOf s b j - 2 + DOf s b + 0 + 2) :=
          ink_eq_of_mod3 _ _ (by omega)
        rw [heq1, step_ink_add_two]; norm_num
      · have ht0 : topOf b T (cOf s b j - 1) = 1 := by
          dsimp [topOf]; rw [if_pos ⟨j, hjT, by omega⟩]
        have ht1 : topOf b T (cOf s b j - 1 + 1) = 2 := by
          dsimp [topOf]
          rw [if_neg, if_pos ⟨j, hjT, by omega⟩]
          rintro ⟨j', hj', hEq⟩
          by_cases hjj : j' = j
          · subst hjj; omega
          · exact (hno j' hj' hjj).2.2.1 hEq
        rw [ht0, ht1]
        have heq1 : ink (cOf s b j - 1 + 1 + DOf s b + 2) = ink (cOf s b j - 1 + DOf s b + 1 + 2) :=
          ink_eq_of_mod3 _ _ (by omega)
        rw [heq1, step_ink_add_two]; norm_num
      · have ht0 : topOf b T (cOf s b j) = 2 := by
          dsimp [topOf]
          rw [if_neg, if_pos ⟨j, hjT, rfl⟩]
          rintro ⟨j', hj', hEq⟩
          by_cases hjj : j' = j
          · subst hjj; omega
          · exact (hno j' hj' hjj).1 hEq
        have ht1 : topOf b T (cOf s b j + 1) = 0 := by
          dsimp [topOf]
          split_ifs with h1 h2
          · rcases h1 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.2.1 hEq)
          · rcases h2 with ⟨j', hj', hEq⟩
            by_cases hjj : j' = j
            · subst hjj; omega
            · exact False.elim ((hno j' hj' hjj).2.2.2 hEq)
          · rfl
        rw [ht0, ht1]
        have heq1 : ink (cOf s b j + 1 + DOf s b + 0) = ink (cOf s b j + DOf s b + 2 + 2) :=
          ink_eq_of_mod3 _ _ (by omega)
        rw [heq1, step_ink_add_two]; norm_num
    · rw [if_neg hxb]
      have hnone : ∀ j ∈ T, x ≠ cOf s b j - 2 ∧ x ≠ cOf s b j - 1 ∧ x ≠ cOf s b j := by
        intro j hjT
        by_cases hjq : j.val < q
        · refine ⟨?_, ?_, ?_⟩ <;> intro h1 <;> apply hxb <;>
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hjT, hjq⟩, by simp [h1]⟩
        · have hlt := XOf_lt_cOf s b q hb hq j (by omega)
          omega
      have ht0 : topOf b T x = 0 := by
        dsimp [topOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjT, hEq⟩
          have hge := cOf_ge s b j
          exact False.elim ((hnone j hjT).2.1 (by omega))
        · rcases h2 with ⟨j, hjT, hEq⟩
          exact False.elim ((hnone j hjT).2.2 hEq)
        · rfl
      have ht1 : topOf b T (x + 1) = 0 := by
        dsimp [topOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjT, hEq⟩
          have hge := cOf_ge s b j
          exact False.elim ((hnone j hjT).1 (by omega))
        · rcases h2 with ⟨j, hjT, hEq⟩
          have hge := cOf_ge s b j
          exact False.elim ((hnone j hjT).2.1 (by omega))
        · rfl
      rw [ht0, ht1]
      have heq1 : ink (x + 1 + DOf s b + 0) = ink (x + DOf s b + 0 + 1) :=
        ink_eq_of_mod3 _ _ (by omega)
      rw [heq1, step_ink_add_one]; norm_num
  rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hbad_sub,
    Finset.sum_const, nsmul_eq_mul, hbad_card]
  push_cast
  ring

private lemma sum_vstep_left {s : Nat} (b : Nat) (B T : Finset (Fin s))
    (f : Nat → Nat → Fin 3) (hf : goodOf b B T f) :
    ∑ y ∈ Finset.range (DOf s b), vstep f 0 y = (DOf s b : Int) := by
  have h1 : ∀ y ∈ Finset.range (DOf s b), vstep f 0 y = 1 := by
    intro y hy
    have hlt := Finset.mem_range.mp hy
    dsimp [vstep]
    rw [(hf.2.1 y (by omega)).1, (hf.2.1 (y + 1) (by omega)).1]
    exact step_ink_add_one y
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_vstep_right {s : Nat} (b : Nat) (B T : Finset (Fin s))
    (f : Nat → Nat → Fin 3) (hf : goodOf b B T f) :
    ∑ y ∈ Finset.range (DOf s b), vstep f (DOf s b) y = (DOf s b : Int) := by
  have h1 : ∀ y ∈ Finset.range (DOf s b), vstep f (DOf s b) y = 1 := by
    intro y hy
    have hlt := Finset.mem_range.mp hy
    dsimp [vstep]
    rw [(hf.2.1 y (by omega)).2, (hf.2.1 (y + 1) (by omega)).2]
    have harg : DOf s b + (y + 1) = DOf s b + y + 1 := by omega
    rw [harg]
    exact step_ink_add_one (DOf s b + y)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_vstep_le (f : Nat → Nat → Fin 3) (X D : Nat) :
    ∑ y ∈ Finset.range D, vstep f X y ≤ (D : Int) := by
  calc ∑ y ∈ Finset.range D, vstep f X y
      ≤ ∑ _y ∈ Finset.range D, (1 : Int) := Finset.sum_le_sum fun y _ => step_le_one _ _
    _ = (D : Int) := by simp

private lemma preOf_sdiff {s : Nat} (A P : Finset (Fin s)) (hP : P ⊆ A) (q : Nat) :
    preOf (A \ P) q + preOf P q = preOf A q := by
  dsimp [preOf]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hjA, _⟩, hlt⟩ | ⟨hjP, hlt⟩)
      · exact ⟨hjA, hlt⟩
      · exact ⟨hP hjP, hlt⟩
    · rintro ⟨hjA, hlt⟩
      by_cases hjP : j ∈ P
      · right; exact ⟨hjP, hlt⟩
      · left; exact ⟨⟨hjA, hjP⟩, hlt⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj1).1).2 (Finset.mem_filter.mp hj2).1

private lemma forward_dir {s b : Nat} (hs : 1 ≤ s) (hb : 2 ≤ b)
    (B T : Finset (Fin s)) (hdisj : Disjoint B T) (hBT : B.card = T.card)
    (P Q : Finset (Fin s)) (hPB : P ⊆ B) (hQT : Q ⊆ T) (row : Fin s → Fin s)
    (f : Nat → Nat → Fin 3) (hf : goodOf b B T f)
    (hwind : ∀ a : Fin s × Fin s,
      windOf s b f a = (if a.2 = row a.1 ∧ a.1 ∈ P then (-6 : Int)
        else if a.2 = row a.1 ∧ a.1 ∈ Q then 6 else 0)) :
    P.card = Q.card ∧ ∀ q, q ≤ s → preOf (B \ P) q ≤ preOf (T \ Q) q := by
  have hPQdisj : Disjoint P Q := Disjoint.mono hPB hQT hdisj
  have hsum_wind_eval : ∀ q : Nat,
      ∑ a ∈ Finset.univ.filter (fun a : Fin s × Fin s => a.1.val < q), windOf s b f a =
        -6 * (preOf P q : Int) + 6 * (preOf Q q : Int) := by
    intro q
    have hsplit : Finset.univ.filter (fun a : Fin s × Fin s => a.1.val < q) =
        (Finset.univ.filter (fun j : Fin s => j.val < q)) ×ˢ (Finset.univ : Finset (Fin s)) := by
      ext ⟨j, i⟩; simp
    rw [hsplit, Finset.sum_product]
    have hinner : ∀ j : Fin s,
        ∑ i : Fin s, windOf s b f (j, i) =
          (if j ∈ P then (-6 : Int) else 0) + (if j ∈ Q then (6 : Int) else 0) := by
      intro j
      have h1 : ∀ i : Fin s, windOf s b f (j, i) =
          if i = row j then (if j ∈ P then (-6 : Int) else if j ∈ Q then 6 else 0) else 0 := by
        intro i
        rw [hwind (j, i)]
        by_cases hi : i = row j <;> simp [hi]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      by_cases hjP : j ∈ P
      · have hjQ : j ∉ Q := Finset.disjoint_left.mp hPQdisj hjP
        simp [hjP, hjQ]
      · by_cases hjQ : j ∈ Q <;> simp [hjP, hjQ]
    rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_add_distrib]
    have hPsum : ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < q),
        (if j ∈ P then (-6 : Int) else 0) = -6 * (preOf P q : Int) := by
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have heq : (Finset.univ.filter (fun j : Fin s => j.val < q) ∩ P) =
          P.filter (fun j => j.val < q) := by
        ext j; simp [and_comm]
      rw [heq]; dsimp [preOf]; ring
    have hQsum : ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.val < q),
        (if j ∈ Q then (6 : Int) else 0) = 6 * (preOf Q q : Int) := by
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have heq : (Finset.univ.filter (fun j : Fin s => j.val < q) ∩ Q) =
          Q.filter (fun j => j.val < q) := by
        ext j; simp [and_comm]
      rw [heq]; dsimp [preOf]; ring
    rw [hPsum, hQsum]
  constructor
  · have htot := sum_wind_prefix b s hb (le_refl s) B T f hf
    rw [sum_hstep_bot b s hb (le_refl s) B T f hf,
        sum_hstep_top b s hb (le_refl s) B T f hf,
        sum_vstep_left b B T f hf] at htot
    have hXs : XOf s b s = DOf s b := by
      dsimp [XOf]; rw [if_neg (by omega), if_pos rfl]
    rw [hXs, sum_vstep_right b B T f hf] at htot
    rw [hsum_wind_eval s] at htot
    have hpBs : preOf B s = B.card := by
      dsimp [preOf]; congr 1; ext j; simp [j.isLt]
    have hpTs : preOf T s = T.card := by
      dsimp [preOf]; congr 1; ext j; simp [j.isLt]
    have hpPs : preOf P s = P.card := by
      dsimp [preOf]; congr 1; ext j; simp [j.isLt]
    have hpQs : preOf Q s = Q.card := by
      dsimp [preOf]; congr 1; ext j; simp [j.isLt]
    rw [hpBs, hpTs, hpPs, hpQs, hBT] at htot
    omega
  · intro q hq
    have hpref := sum_wind_prefix b q hb hq B T f hf
    rw [sum_hstep_bot b q hb hq B T f hf,
        sum_hstep_top b q hb hq B T f hf,
        sum_vstep_left b B T f hf,
        hsum_wind_eval q] at hpref
    have hvle := sum_vstep_le f (XOf s b q) (DOf s b)
    have h1 := preOf_sdiff B P hPB q
    have h2 := preOf_sdiff T Q hQT q
    omega

-- Construction helpers for backward direction

private def cleanEdge (b k : Nat) : Nat := (k / 2) * (b + 2) + (k % 2)

private lemma cleanEdge_strictMono (b : Nat) : StrictMono (cleanEdge b) := by
  intro k1 k2 hlt
  dsimp [cleanEdge]
  have h1 : k1 / 2 ≤ k2 / 2 := Nat.div_le_div_right (le_of_lt hlt)
  by_cases heq : k1 / 2 = k2 / 2
  · rw [heq]; omega
  · have hlt2 : k1 / 2 + 1 ≤ k2 / 2 := by omega
    have hmul : (k1 / 2 + 1) * (b + 2) ≤ (k2 / 2) * (b + 2) := Nat.mul_le_mul_right (b + 2) hlt2
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private lemma cleanEdge_lt_D (s b k : Nat) (hb : 2 ≤ b) (hk : k < 2 * s) :
    cleanEdge b k < DOf s b := by
  dsimp [cleanEdge, DOf]
  have hd : k / 2 + 1 ≤ s := by omega
  have hmul : (k / 2 + 1) * (b + 2) ≤ s * (b + 2) := Nat.mul_le_mul_right (b + 2) hd
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private lemma cleanEdge_ne_cOf (s b k : Nat) (hb : 2 ≤ b) (i : Fin s) :
    cleanEdge b k ≠ cOf s b i ∧ cleanEdge b k + 1 ≠ cOf s b i := by
  dsimp [cleanEdge, cOf]
  have hpos : 0 < b + 2 := by omega
  have h1 : ((k / 2) * (b + 2) + k % 2) % (b + 2) = k % 2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((k / 2) * (b + 2) + k % 2 + 1) % (b + 2) = k % 2 + 1 := by
    have : (k / 2) * (b + 2) + k % 2 + 1 = (k % 2 + 1) + (k / 2) * (b + 2) := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : (i.val * (b + 2) + b + 1) % (b + 2) = b + 1 := by
    have : i.val * (b + 2) + b + 1 = (b + 1) + i.val * (b + 2) := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro heq; have := congrArg (· % (b + 2)) heq; rw [h1, h3] at this; omega
  · intro heq; have := congrArg (· % (b + 2)) heq; rw [h2, h3] at this; omega

private def APart (s b : Nat) (br : Fin s) (x : Nat) : Nat := min 3 (x - (cOf s b br - 1))
private def BPart (s b : Nat) (tr : Fin s) (x : Nat) : Nat := min 3 (x - (cOf s b tr - 2))
private def CPart (b r y : Nat) : Nat :=
  (if cleanEdge b (3 * r) < y then 1 else 0) +
  (if cleanEdge b (3 * r + 1) < y then 1 else 0) +
  (if cleanEdge b (3 * r + 2) < y then 1 else 0)

private def psiPair (s b : Nat) (tr br : Fin s) (r x y : Nat) : Nat :=
  max (APart s b br x) (min (BPart s b tr x) (CPart b r y))

private def dxPsi (s b : Nat) (tr br : Fin s) (r x y : Nat) : Nat :=
  psiPair s b tr br r (x + 1) y - psiPair s b tr br r x y

private def dyPsi (s b : Nat) (tr br : Fin s) (r x y : Nat) : Nat :=
  psiPair s b tr br r x (y + 1) - psiPair s b tr br r x y

private def phiBot (s b : Nat) (p i : Fin s) (x y : Nat) : Nat :=
  if y < cOf s b i then (if x = cOf s b p then 1 else if x = cOf s b p + 1 then 2 else 0) else 0

private def dxBot (s b : Nat) (p i : Fin s) (x y : Nat) : Nat :=
  if y < cOf s b i ∧ (x + 1 = cOf s b p ∨ x = cOf s b p ∨ x = cOf s b p + 1) then 1 else 0

private def dyBot (s b : Nat) (p i : Fin s) (x y : Nat) : Nat :=
  if x = cOf s b p + 1 ∧ y + 1 = cOf s b i then 1 else 0

private def phiTop (s b : Nat) (q i : Fin s) (x y : Nat) : Nat :=
  if cOf s b i < y then (if x + 1 = cOf s b q then 1 else if x = cOf s b q then 2 else 0) else 0

private def dxTop (s b : Nat) (q i : Fin s) (x y : Nat) : Nat :=
  if cOf s b i < y ∧ (x + 2 = cOf s b q ∨ x + 1 = cOf s b q ∨ x = cOf s b q) then 1 else 0

private def dyTop (s b : Nat) (q i : Fin s) (x y : Nat) : Nat :=
  if x + 1 = cOf s b q ∧ y = cOf s b i then 1 else 0

private lemma psiPair_step_x (s b : Nat) (hb : 2 ≤ b) (tr br : Fin s) (r x y : Nat) :
    psiPair s b tr br r x y ≤ psiPair s b tr br r (x + 1) y ∧
    dxPsi s b tr br r x y ≤ 1 ∧
    (dxPsi s b tr br r x y ≠ 0 →
      (x + 1 = cOf s b br ∨ x = cOf s b br ∨ x = cOf s b br + 1) ∨
      (x + 2 = cOf s b tr ∨ x + 1 = cOf s b tr ∨ x = cOf s b tr)) := by
  have h1 := cOf_ge s b br
  have h2 := cOf_ge s b tr
  dsimp [dxPsi, psiPair, APart, BPart]
  refine ⟨by omega, by omega, ?_⟩
  intro hne
  by_contra hnot
  push_neg at hnot
  have hA : min 3 (x + 1 - (cOf s b br - 1)) = min 3 (x - (cOf s b br - 1)) := by omega
  have hB : min 3 (x + 1 - (cOf s b tr - 2)) = min 3 (x - (cOf s b tr - 2)) := by omega
  rw [hA, hB] at hne
  omega

private lemma psiPair_step_y (s b : Nat) (tr br : Fin s) (r x y : Nat) :
    psiPair s b tr br r x y ≤ psiPair s b tr br r x (y + 1) ∧
    dyPsi s b tr br r x y ≤ 1 ∧
    (dyPsi s b tr br r x y ≠ 0 →
      y = cleanEdge b (3 * r) ∨ y = cleanEdge b (3 * r + 1) ∨ y = cleanEdge b (3 * r + 2)) := by
  have h01 : cleanEdge b (3 * r) < cleanEdge b (3 * r + 1) :=
    cleanEdge_strictMono b (by omega)
  have h12 : cleanEdge b (3 * r + 1) < cleanEdge b (3 * r + 2) :=
    cleanEdge_strictMono b (by omega)
  dsimp [dyPsi, psiPair, CPart]
  have hC : (if cleanEdge b (3 * r) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y then 1 else 0) ≤
      (if cleanEdge b (3 * r) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y + 1 then 1 else 0) ∧
      (if cleanEdge b (3 * r) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y + 1 then 1 else 0) ≤
      (if cleanEdge b (3 * r) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y then 1 else 0) + 1 := by
    split_ifs <;> omega
  refine ⟨by omega, by omega, ?_⟩
  intro hne
  by_contra hnot
  push_neg at hnot
  have hCeq : (if cleanEdge b (3 * r) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y + 1 then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y + 1 then 1 else 0) =
      (if cleanEdge b (3 * r) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 1) < y then 1 else 0) +
      (if cleanEdge b (3 * r + 2) < y then 1 else 0) := by
    split_ifs <;> omega
  rw [hCeq] at hne
  omega

private lemma phiBot_step_x (s b : Nat) (hb : 2 ≤ b) (p i : Fin s) (x y : Nat) :
    phiBot s b p i (x + 1) y % 3 = (phiBot s b p i x y + dxBot s b p i x y) % 3 := by
  have hge := cOf_ge s b p
  dsimp [phiBot, dxBot]
  split_ifs <;> omega

private lemma phiBot_step_y (s b : Nat) (p i : Fin s) (x y : Nat)
    (hk : keepOf s b x (y + 1)) :
    phiBot s b p i x (y + 1) % 3 = (phiBot s b p i x y + dyBot s b p i x y) % 3 := by
  have hno : ¬ (x = cOf s b p ∧ y + 1 = cOf s b i) := by
    rintro ⟨hx, hy⟩; exact hk ⟨p, i, hx.symm, hy.symm⟩
  dsimp [phiBot, dyBot]
  split_ifs <;> omega

private lemma phiTop_step_x (s b : Nat) (hb : 2 ≤ b) (q i : Fin s) (x y : Nat) :
    phiTop s b q i (x + 1) y % 3 = (phiTop s b q i x y + dxTop s b q i x y) % 3 := by
  have hge := cOf_ge s b q
  dsimp [phiTop, dxTop]
  split_ifs <;> omega

private lemma phiTop_step_y (s b : Nat) (q i : Fin s) (x y : Nat)
    (hk : keepOf s b x y) :
    phiTop s b q i x (y + 1) % 3 = (phiTop s b q i x y + dyTop s b q i x y) % 3 := by
  have hno : ¬ (x = cOf s b q ∧ y = cOf s b i) := by
    rintro ⟨hx, hy⟩; exact hk ⟨q, i, hx.symm, hy.symm⟩
  dsimp [phiTop, dyTop]
  split_ifs <;> omega

private lemma sum_mod3_congr {α : Type*} (S : Finset α) (f g : α → Nat)
    (h : ∀ a ∈ S, f a % 3 = g a % 3) :
    (∑ a ∈ S, f a) % 3 = (∑ a ∈ S, g a) % 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private lemma sum_le_one_of_pairwise {α : Type*} (S : Finset α) (g : α → Nat)
    (hle : ∀ a ∈ S, g a ≤ 1)
    (huniq : ∀ a ∈ S, ∀ a' ∈ S, g a ≠ 0 → g a' ≠ 0 → a = a') :
    ∑ a ∈ S, g a ≤ 1 := by
  by_cases hex : ∃ a ∈ S, g a ≠ 0
  · rcases hex with ⟨a, ha, hga⟩
    rw [Finset.sum_eq_single a]
    · exact hle a ha
    · intro b hb hba
      by_contra hgb
      exact hba (huniq b hb a ha hgb hga)
    · intro hna; exact False.elim (hna ha)
  · push_neg at hex
    rw [Finset.sum_eq_zero hex]
    omega

private def loopSum (dx dy : Nat → Nat → Nat) (x0 y0 : Nat) : Int :=
  ∑ t ∈ Finset.range 2,
    ((dx (x0 + t) y0 : Int) + (dy (x0 + 2) (y0 + t) : Int) -
     (dx (x0 + t) (y0 + 2) : Int) - (dy x0 (y0 + t) : Int))

private lemma loopSum_psi (s b : Nat) (hb : 2 ≤ b) (tr br : Fin s) (r x0 y0 : Nat) :
    loopSum (dxPsi s b tr br r) (dyPsi s b tr br r) x0 y0 = 0 := by
  have hx : ∀ x y, (dxPsi s b tr br r x y : Int) =
      (psiPair s b tr br r (x + 1) y : Int) - (psiPair s b tr br r x y : Int) := by
    intro x y
    have h := (psiPair_step_x s b hb tr br r x y).1
    dsimp [dxPsi]; omega
  have hy : ∀ x y, (dyPsi s b tr br r x y : Int) =
      (psiPair s b tr br r x (y + 1) : Int) - (psiPair s b tr br r x y : Int) := by
    intro x y
    have h := (psiPair_step_y s b tr br r x y).1
    dsimp [dyPsi]; omega
  dsimp [loopSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, hx, hy]
  ring

private lemma loopSum_bot (s b : Nat) (hb : 2 ≤ b) (p i j k : Fin s) :
    loopSum (dxBot s b p i) (dyBot s b p i) (cOf s b j - 1) (cOf s b k - 1) =
      if j = p ∧ k = i then (3 : Int) else 0 := by
  have hgp := cOf_ge s b p
  have hgi := cOf_ge s b i
  have hgj := cOf_ge s b j
  have hgk := cOf_ge s b k
  dsimp [loopSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, dxBot, dyBot]
  by_cases hjp : j = p
  · subst hjp
    by_cases hki : k = i
    · subst hki
      simp only [and_self, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hki, and_false, ↓reduceIte]
      have hd := cOf_dist_ge4 s b hb hki
      split_ifs <;> omega
  · simp only [hjp, false_and, ↓reduceIte]
    have hd := cOf_dist_ge4 s b hb hjp
    split_ifs <;> omega

private lemma loopSum_top (s b : Nat) (hb : 2 ≤ b) (q i j k : Fin s) :
    loopSum (dxTop s b q i) (dyTop s b q i) (cOf s b j - 1) (cOf s b k - 1) =
      if j = q ∧ k = i then (-3 : Int) else 0 := by
  have hgq := cOf_ge s b q
  have hgi := cOf_ge s b i
  have hgj := cOf_ge s b j
  have hgk := cOf_ge s b k
  dsimp [loopSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, dxTop, dyTop]
  by_cases hjq : j = q
  · subst hjq
    by_cases hki : k = i
    · subst hki
      simp only [and_self, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hki, and_false, ↓reduceIte]
      have hd := cOf_dist_ge4 s b hb hki
      split_ifs <;> omega
  · simp only [hjq, false_and, ↓reduceIte]
    have hd := cOf_dist_ge4 s b hb hjq
    split_ifs <;> omega

private lemma backward_dir {s b : Nat} (hs : 1 ≤ s) (hb : 2 ≤ b)
    (B T : Finset (Fin s)) (hdisj : Disjoint B T) (hBT : B.card = T.card)
    (P Q : Finset (Fin s)) (hPB : P ⊆ B) (hQT : Q ⊆ T) (row : Fin s → Fin s)
    (hPQ : P.card = Q.card) (hpref : ∀ q, q ≤ s → preOf (B \ P) q ≤ preOf (T \ Q) q) :
    ∃ f : Nat → Nat → Fin 3, goodOf b B T f ∧ ∀ a : Fin s × Fin s,
      windOf s b f a = (if a.2 = row a.1 ∧ a.1 ∈ P then (-6 : Int)
        else if a.2 = row a.1 ∧ a.1 ∈ Q then 6 else 0) := by
  let B' := B \ P
  let T' := T \ Q
  let m := B'.card
  have hTcard : T'.card = m := by
    have h1 := Finset.card_sdiff_add_card_eq_card hPB
    have h2 := Finset.card_sdiff_add_card_eq_card hQT
    dsimp [m, B', T']
    omega
  have hdisj' : Disjoint B' T' := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
  have hPQdisj : Disjoint P Q := Disjoint.mono hPB hQT hdisj
  have hm2 : 2 * m ≤ s := by
    have hu : (B' ∪ T').card ≤ s := by
      simpa using Finset.card_le_univ (B' ∪ T')
    rw [Finset.card_union_of_disjoint hdisj', hTcard] at hu
    omega
  let bOrd : Fin m ↪o Fin s := B'.orderEmbOfFin rfl
  let tOrd : Fin m ↪o Fin s := T'.orderEmbOfFin hTcard
  have hbOrd_mem : ∀ r : Fin m, bOrd r ∈ B' := fun r => Finset.orderEmbOfFin_mem B' rfl r
  have htOrd_mem : ∀ r : Fin m, tOrd r ∈ T' := fun r => Finset.orderEmbOfFin_mem T' hTcard r
  have htb : ∀ r : Fin m, tOrd r < bOrd r := by
    intro r
    by_contra hnot
    have hle : bOrd r ≤ tOrd r := not_lt.mp hnot
    have hne : bOrd r ≠ tOrd r := fun heq =>
      Finset.disjoint_left.mp hdisj' (hbOrd_mem r) (heq ▸ htOrd_mem r)
    have hlt : bOrd r < tOrd r := lt_of_le_of_ne hle hne
    let q := (bOrd r).val + 1
    have hqs : q ≤ s := (bOrd r).isLt
    have hBge : r.val + 1 ≤ preOf B' q := by
      let g : Fin (r.val + 1) → Fin s := fun k => bOrd ⟨k.val, by omega⟩
      have hginj : Function.Injective g := by
        intro k1 k2 heq
        have h1 : (⟨k1.val, by omega⟩ : Fin m) = ⟨k2.val, by omega⟩ := bOrd.injective heq
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      have hsub : Finset.univ.image g ⊆ B'.filter (fun j => j.val < q) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨hbOrd_mem _, ?_⟩
        have hkm : (⟨k.val, by omega⟩ : Fin m) ≤ r := by
          change k.val ≤ r.val; omega
        have hord := bOrd.monotone hkm
        change (bOrd ⟨k.val, by omega⟩).val < (bOrd r).val + 1
        have : (bOrd ⟨k.val, by omega⟩).val ≤ (bOrd r).val := hord
        omega
      calc r.val + 1 = (Finset.univ : Finset (Fin (r.val + 1))).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ preOf B' q := Finset.card_le_card hsub
    have hTle : preOf T' q ≤ r.val := by
      let g : Fin r.val → Fin s := fun k => tOrd ⟨k.val, by omega⟩
      have hsub : T'.filter (fun j => j.val < q) ⊆ Finset.univ.image g := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjT, hjlt⟩
        have hmem : j ∈ Set.range tOrd := by
          rw [Finset.range_orderEmbOfFin T' hTcard]; exact hjT
        rcases hmem with ⟨k, rfl⟩
        have hkr : k < r := by
          by_contra hkge
          have hle2 : r ≤ k := not_lt.mp hkge
          have hord := tOrd.monotone hle2
          have : (bOrd r).val < (tOrd r).val := hlt
          have : (tOrd r).val ≤ (tOrd k).val := hord
          omega
        exact Finset.mem_image.mpr ⟨⟨k.val, hkr⟩, Finset.mem_univ _, rfl⟩
      calc preOf T' q ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin r.val)).card := Finset.card_image_le
        _ = r.val := by simp
    have hpr := hpref q hqs
    dsimp [B', T'] at hBge hTle
    omega
  let phi : Nat → Nat → Nat := fun x y =>
    (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x y) +
    (∑ p ∈ P, phiBot s b p (row p) x y) +
    (∑ q ∈ Q, phiTop s b q (row q) x y)
  let dx : Nat → Nat → Nat := fun x y =>
    (∑ r : Fin m, dxPsi s b (tOrd r) (bOrd r) r.val x y) +
    (∑ p ∈ P, dxBot s b p (row p) x y) +
    (∑ q ∈ Q, dxTop s b q (row q) x y)
  let dy : Nat → Nat → Nat := fun x y =>
    (∑ r : Fin m, dyPsi s b (tOrd r) (bOrd r) r.val x y) +
    (∑ p ∈ P, dyBot s b p (row p) x y) +
    (∑ q ∈ Q, dyTop s b q (row q) x y)
  let f : Nat → Nat → Fin 3 := fun x y => ink (x + y + phi x y)
  have hcol_sep_x : ∀ (x : Nat) (j1 j2 : Fin s), j1 ≠ j2 →
      ¬ ((x + 1 = cOf s b j1 ∨ x = cOf s b j1 ∨ x = cOf s b j1 + 1 ∨ x + 2 = cOf s b j1) ∧
         (x + 1 = cOf s b j2 ∨ x = cOf s b j2 ∨ x = cOf s b j2 + 1 ∨ x + 2 = cOf s b j2)) := by
    intro x j1 j2 hne ⟨h1, h2⟩
    have hd := cOf_dist_ge4 s b hb hne
    omega
  -- Active owner uniqueness for dx
  have hdx_le1 : ∀ x y, dx x y ≤ 1 := by
    intro x y
    have h1_le : ∑ r : Fin m, dxPsi s b (tOrd r) (bOrd r) r.val x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun r _ => (psiPair_step_x s b hb _ _ _ _ _).2.1) ?_
      intro r1 _ r2 _ hne1 hne2
      by_contra hrr
      have ha1 := (psiPair_step_x s b hb _ _ _ _ _).2.2 hne1
      have ha2 := (psiPair_step_x s b hb _ _ _ _ _).2.2 hne2
      have hb_ne : bOrd r1 ≠ bOrd r2 := fun h => hrr (bOrd.injective h)
      have ht_ne : tOrd r1 ≠ tOrd r2 := fun h => hrr (tOrd.injective h)
      have hbt12 : bOrd r1 ≠ tOrd r2 := fun h =>
        Finset.disjoint_left.mp hdisj' (hbOrd_mem r1) (h ▸ htOrd_mem r2)
      have htb12 : tOrd r1 ≠ bOrd r2 := fun h =>
        Finset.disjoint_left.mp hdisj' (hbOrd_mem r2) (h ▸ htOrd_mem r1)
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
      · exact hcol_sep_x x _ _ hb_ne ⟨by omega, by omega⟩
      · exact hcol_sep_x x _ _ hbt12 ⟨by omega, by omega⟩
      · exact hcol_sep_x x _ _ htb12 ⟨by omega, by omega⟩
      · exact hcol_sep_x x _ _ ht_ne ⟨by omega, by omega⟩
    have h2_le : ∑ p ∈ P, dxBot s b p (row p) x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun p _ => by dsimp [dxBot]; split_ifs <;> omega) ?_
      intro p1 _ p2 _ hne1 hne2
      by_contra hpp
      dsimp [dxBot] at hne1 hne2
      split_ifs at hne1 with h1
      · split_ifs at hne2 with h2
        · exact hcol_sep_x x p1 p2 hpp ⟨by omega, by omega⟩
        · exact hne2 rfl
      · exact hne1 rfl
    have h3_le : ∑ q ∈ Q, dxTop s b q (row q) x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun q _ => by dsimp [dxTop]; split_ifs <;> omega) ?_
      intro q1 _ q2 _ hne1 hne2
      by_contra hqq
      dsimp [dxTop] at hne1 hne2
      split_ifs at hne1 with h1
      · split_ifs at hne2 with h2
        · exact hcol_sep_x x q1 q2 hqq ⟨by omega, by omega⟩
        · exact hne2 rfl
      · exact hne1 rfl
    have h12 : ¬ ((∑ r : Fin m, dxPsi s b (tOrd r) (bOrd r) r.val x y) ≠ 0 ∧
                  (∑ p ∈ P, dxBot s b p (row p) x y) ≠ 0) := by
      rintro ⟨h1, h2⟩
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have ha1 := (psiPair_step_x s b hb _ _ _ _ _).2.2 hr
      dsimp [dxBot] at hp0
      split_ifs at hp0 with hp1
      · have hbp : bOrd r ≠ p := fun h => (Finset.mem_sdiff.mp (hbOrd_mem r)).2 (h ▸ hp)
        have htp : tOrd r ≠ p := fun h =>
          Finset.disjoint_left.mp hdisj (hPB hp) (h ▸ (Finset.mem_sdiff.mp (htOrd_mem r)).1)
        rcases ha1 with h1a | h1a
        · exact hcol_sep_x x _ _ hbp ⟨by omega, by omega⟩
        · exact hcol_sep_x x _ _ htp ⟨by omega, by omega⟩
      · exact hp0 rfl
    have h13 : ¬ ((∑ r : Fin m, dxPsi s b (tOrd r) (bOrd r) r.val x y) ≠ 0 ∧
                  (∑ q ∈ Q, dxTop s b q (row q) x y) ≠ 0) := by
      rintro ⟨h1, h3⟩
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      have ha1 := (psiPair_step_x s b hb _ _ _ _ _).2.2 hr
      dsimp [dxTop] at hq0
      split_ifs at hq0 with hq1
      · have hbq : bOrd r ≠ q := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp (hbOrd_mem r)).1 (h ▸ hQT hq)
        have htq : tOrd r ≠ q := fun h => (Finset.mem_sdiff.mp (htOrd_mem r)).2 (h ▸ hq)
        rcases ha1 with h1a | h1a
        · exact hcol_sep_x x _ _ hbq ⟨by omega, by omega⟩
        · exact hcol_sep_x x _ _ htq ⟨by omega, by omega⟩
      · exact hq0 rfl
    have h23 : ¬ ((∑ p ∈ P, dxBot s b p (row p) x y) ≠ 0 ∧
                  (∑ q ∈ Q, dxTop s b q (row q) x y) ≠ 0) := by
      rintro ⟨h2, h3⟩
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      dsimp [dxBot] at hp0; dsimp [dxTop] at hq0
      split_ifs at hp0 with hp1
      · split_ifs at hq0 with hq1
        · have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hPQdisj hp (h ▸ hq)
          exact hcol_sep_x x p q hpq ⟨by omega, by omega⟩
        · exact hq0 rfl
      · exact hp0 rfl
    dsimp [dx]
    omega
  -- Active owner uniqueness for dy
  have hdy_le1 : ∀ x y, dy x y ≤ 1 := by
    intro x y
    have h1_le : ∑ r : Fin m, dyPsi s b (tOrd r) (bOrd r) r.val x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun r _ => (psiPair_step_y s b _ _ _ _ _).2.1) ?_
      intro r1 _ r2 _ hne1 hne2
      by_contra hrr
      have ha1 := (psiPair_step_y s b _ _ _ _ _).2.2 hne1
      have ha2 := (psiPair_step_y s b _ _ _ _ _).2.2 hne2
      have hinj := (cleanEdge_strictMono b).injective
      rcases ha1 with h1 | h1 | h1 <;> rcases ha2 with h2 | h2 | h2
      all_goals
        have hEq := hinj (h1.symm.trans h2)
        exact hrr (Fin.ext (by omega))
    have h2_le : ∑ p ∈ P, dyBot s b p (row p) x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun p _ => by dsimp [dyBot]; split_ifs <;> omega) ?_
      intro p1 _ p2 _ hne1 hne2
      by_contra hpp
      dsimp [dyBot] at hne1 hne2
      split_ifs at hne1 with h1
      · split_ifs at hne2 with h2
        · have : cOf s b p1 = cOf s b p2 := by omega
          exact hpp (cOf_inj s b this)
        · exact hne2 rfl
      · exact hne1 rfl
    have h3_le : ∑ q ∈ Q, dyTop s b q (row q) x y ≤ 1 := by
      refine sum_le_one_of_pairwise _ _ (fun q _ => by dsimp [dyTop]; split_ifs <;> omega) ?_
      intro q1 _ q2 _ hne1 hne2
      by_contra hqq
      dsimp [dyTop] at hne1 hne2
      split_ifs at hne1 with h1
      · split_ifs at hne2 with h2
        · have : cOf s b q1 = cOf s b q2 := by omega
          exact hqq (cOf_inj s b this)
        · exact hne2 rfl
      · exact hne1 rfl
    have h12 : ¬ ((∑ r : Fin m, dyPsi s b (tOrd r) (bOrd r) r.val x y) ≠ 0 ∧
                  (∑ p ∈ P, dyBot s b p (row p) x y) ≠ 0) := by
      rintro ⟨h1, h2⟩
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨p, _, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have ha1 := (psiPair_step_y s b _ _ _ _ _).2.2 hr
      dsimp [dyBot] at hp0
      split_ifs at hp0 with hp1
      · rcases ha1 with h1a | h1a | h1a
        · exact (cleanEdge_ne_cOf s b (3 * r.val) hb (row p)).2 (by omega)
        · exact (cleanEdge_ne_cOf s b (3 * r.val + 1) hb (row p)).2 (by omega)
        · exact (cleanEdge_ne_cOf s b (3 * r.val + 2) hb (row p)).2 (by omega)
      · exact hp0 rfl
    have h13 : ¬ ((∑ r : Fin m, dyPsi s b (tOrd r) (bOrd r) r.val x y) ≠ 0 ∧
                  (∑ q ∈ Q, dyTop s b q (row q) x y) ≠ 0) := by
      rintro ⟨h1, h3⟩
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨q, _, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      have ha1 := (psiPair_step_y s b _ _ _ _ _).2.2 hr
      dsimp [dyTop] at hq0
      split_ifs at hq0 with hq1
      · rcases ha1 with h1a | h1a | h1a
        · exact (cleanEdge_ne_cOf s b (3 * r.val) hb (row q)).1 (by omega)
        · exact (cleanEdge_ne_cOf s b (3 * r.val + 1) hb (row q)).1 (by omega)
        · exact (cleanEdge_ne_cOf s b (3 * r.val + 2) hb (row q)).1 (by omega)
      · exact hq0 rfl
    have h23 : ¬ ((∑ p ∈ P, dyBot s b p (row p) x y) ≠ 0 ∧
                  (∑ q ∈ Q, dyTop s b q (row q) x y) ≠ 0) := by
      rintro ⟨h2, h3⟩
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
      dsimp [dyBot] at hp0; dsimp [dyTop] at hq0
      split_ifs at hp0 with hp1
      · split_ifs at hq0 with hq1
        · have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hPQdisj hp (h ▸ hq)
          have hd := cOf_dist_ge4 s b hb hpq
          omega
        · exact hq0 rfl
      · exact hp0 rfl
    dsimp [dy]
    omega
  -- Mod 3 step relations for phi
  have hphi_x : ∀ x y, phi (x + 1) y % 3 = (phi x y + dx x y) % 3 := by
    intro x y
    have h1 : (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val (x + 1) y) % 3 =
        (∑ r : Fin m, (psiPair s b (tOrd r) (bOrd r) r.val x y +
          dxPsi s b (tOrd r) (bOrd r) r.val x y)) % 3 := by
      refine sum_mod3_congr _ _ _ fun r _ => ?_
      have hle := (psiPair_step_x s b hb (tOrd r) (bOrd r) r.val x y).1
      dsimp [dxPsi]; omega
    have h2 : (∑ p ∈ P, phiBot s b p (row p) (x + 1) y) % 3 =
        (∑ p ∈ P, (phiBot s b p (row p) x y + dxBot s b p (row p) x y)) % 3 :=
      sum_mod3_congr _ _ _ fun p _ => phiBot_step_x s b hb p (row p) x y
    have h3 : (∑ q ∈ Q, phiTop s b q (row q) (x + 1) y) % 3 =
        (∑ q ∈ Q, (phiTop s b q (row q) x y + dxTop s b q (row q) x y)) % 3 :=
      sum_mod3_congr _ _ _ fun q _ => phiTop_step_x s b hb q (row q) x y
    rw [Finset.sum_add_distrib] at h1 h2 h3
    dsimp [phi, dx]
    omega
  have hphi_y : ∀ x y, keepOf s b x y → keepOf s b x (y + 1) →
      phi x (y + 1) % 3 = (phi x y + dy x y) % 3 := by
    intro x y hk0 hk1
    have h1 : (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x (y + 1)) % 3 =
        (∑ r : Fin m, (psiPair s b (tOrd r) (bOrd r) r.val x y +
          dyPsi s b (tOrd r) (bOrd r) r.val x y)) % 3 := by
      refine sum_mod3_congr _ _ _ fun r _ => ?_
      have hle := (psiPair_step_y s b (tOrd r) (bOrd r) r.val x y).1
      dsimp [dyPsi]; omega
    have h2 : (∑ p ∈ P, phiBot s b p (row p) x (y + 1)) % 3 =
        (∑ p ∈ P, (phiBot s b p (row p) x y + dyBot s b p (row p) x y)) % 3 :=
      sum_mod3_congr _ _ _ fun p _ => phiBot_step_y s b p (row p) x y hk1
    have h3 : (∑ q ∈ Q, phiTop s b q (row q) x (y + 1)) % 3 =
        (∑ q ∈ Q, (phiTop s b q (row q) x y + dyTop s b q (row q) x y)) % 3 :=
      sum_mod3_congr _ _ _ fun q _ => phiTop_step_y s b q (row q) x y hk0
    rw [Finset.sum_add_distrib] at h1 h2 h3
    dsimp [phi, dy]
    omega
  -- hstep and vstep formulas
  have hhstep : ∀ x y, hstep f x y = 1 - 2 * (dx x y : Int) := by
    intro x y
    dsimp [hstep, f]
    have hle := hdx_le1 x y
    have hmod := hphi_x x y
    exact step_ink_of_step _ _ (dx x y) (by omega) (by omega)
  have hvstep : ∀ x y, keepOf s b x y → keepOf s b x (y + 1) →
      vstep f x y = 1 - 2 * (dy x y : Int) := by
    intro x y hk0 hk1
    dsimp [vstep, f]
    have hle := hdy_le1 x y
    have hmod := hphi_y x y hk0 hk1
    exact step_ink_of_step _ _ (dy x y) (by omega) (by omega)
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Top and bottom boundaries
    intro x hx
    constructor
    · -- y = 0
      dsimp [f]
      apply ink_eq_of_mod3
      have hpsi0 : ∀ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x 0 % 3 =
          (if x = cOf s b (bOrd r) then 1 else if x = cOf s b (bOrd r) + 1 then 2 else 0) % 3 := by
        intro r
        have hge := cOf_ge s b (bOrd r)
        dsimp [psiPair, APart, CPart]
        split_ifs <;> omega
      have hbot0 : ∀ p ∈ P, phiBot s b p (row p) x 0 =
          if x = cOf s b p then 1 else if x = cOf s b p + 1 then 2 else 0 := by
        intro p _
        dsimp [phiBot]
        have hge := cOf_ge s b (row p)
        rw [if_pos (by omega)]
      have htop0 : ∀ q ∈ Q, phiTop s b q (row q) x 0 = 0 := by
        intro q _
        simp [phiTop]
      have hsum_psi : (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x 0) % 3 =
          (∑ j ∈ B', if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0) % 3 := by
        rw [sum_mod3_congr _ _ _ (fun r _ => hpsi0 r)]
        congr 1
        have hbij : ∑ j ∈ B', (if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0) =
            ∑ r : Fin m, (if x = cOf s b (bOrd r) then 1 else if x = cOf s b (bOrd r) + 1 then 2 else 0) := by
          refine (Finset.sum_nbij (fun r => bOrd r) ?_ ?_ ?_ ?_).symm
          · intro r _; exact hbOrd_mem r
          · intro r1 _ r2 _ h; exact bOrd.injective h
          · intro j hj
            have hmem : j ∈ Set.range bOrd := by
              rw [Finset.range_orderEmbOfFin B' rfl]; exact hj
            rcases hmem with ⟨r, rfl⟩
            exact ⟨r, Finset.mem_univ r, rfl⟩
          · intro r _; rfl
        exact hbij.symm
      have hsum_P : ∑ p ∈ P, phiBot s b p (row p) x 0 =
          ∑ p ∈ P, (if x = cOf s b p then 1 else if x = cOf s b p + 1 then 2 else 0) :=
        Finset.sum_congr rfl hbot0
      have hsum_Q : ∑ q ∈ Q, phiTop s b q (row q) x 0 = 0 := Finset.sum_eq_zero htop0
      have hsum_B : (∑ j ∈ B', (if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0)) +
          (∑ j ∈ P, (if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0)) =
          ∑ j ∈ B, (if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hPB]
      have hbot_eq : ∑ j ∈ B, (if x = cOf s b j then 1 else if x = cOf s b j + 1 then 2 else 0) =
          botOf b B x := by
        dsimp [botOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjB, hEq⟩
          rw [Finset.sum_eq_single j]
          · simp [hEq]
          · intro j' _ hne
            have hd := cOf_dist_ge4 s b hb hne
            split_ifs <;> omega
          · intro hna; exact False.elim (hna hjB)
        · rcases h2 with ⟨j, hjB, hEq⟩
          rw [Finset.sum_eq_single j]
          · split_ifs with h3
            · omega
            · rfl
          · intro j' _ hne
            have hd := cOf_dist_ge4 s b hb hne
            split_ifs <;> omega
          · intro hna; exact False.elim (hna hjB)
        · refine Finset.sum_eq_zero fun j hjB => ?_
          split_ifs with h3 h4
          · exact False.elim (h1 ⟨j, hjB, h3⟩)
          · exact False.elim (h2 ⟨j, hjB, h4⟩)
          · rfl
      dsimp [phi]
      rw [hsum_P, hsum_Q]
      omega
    · -- y = DOf s b
      dsimp [f]
      apply ink_eq_of_mod3
      have hpsiD : ∀ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x (DOf s b) % 3 =
          (if x + 1 = cOf s b (tOrd r) then 1 else if x = cOf s b (tOrd r) then 2 else 0) % 3 := by
        intro r
        have hgeT := cOf_ge s b (tOrd r)
        have hgeB := cOf_ge s b (bOrd r)
        have hsep := cOf_sep s b (htb r)
        have hlt0 : cleanEdge b (3 * r.val) < DOf s b :=
          cleanEdge_lt_D s b _ hb (by omega)
        have hlt1 : cleanEdge b (3 * r.val + 1) < DOf s b :=
          cleanEdge_lt_D s b _ hb (by omega)
        have hlt2 : cleanEdge b (3 * r.val + 2) < DOf s b :=
          cleanEdge_lt_D s b _ hb (by omega)
        dsimp [psiPair, APart, BPart, CPart]
        rw [if_pos hlt0, if_pos hlt1, if_pos hlt2]
        split_ifs <;> omega
      have hbotD : ∀ p ∈ P, phiBot s b p (row p) x (DOf s b) = 0 := by
        intro p _
        dsimp [phiBot]
        have hle := cOf_le s b (row p)
        rw [if_neg (by omega)]
      have htopD : ∀ q ∈ Q, phiTop s b q (row q) x (DOf s b) =
          if x + 1 = cOf s b q then 1 else if x = cOf s b q then 2 else 0 := by
        intro q _
        dsimp [phiTop]
        have hle := cOf_le s b (row q)
        rw [if_pos (by omega)]
      have hsum_psi : (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val x (DOf s b)) % 3 =
          (∑ j ∈ T', if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0) % 3 := by
        rw [sum_mod3_congr _ _ _ (fun r _ => hpsiD r)]
        congr 1
        have hbij : ∑ j ∈ T', (if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0) =
            ∑ r : Fin m, (if x + 1 = cOf s b (tOrd r) then 1 else if x = cOf s b (tOrd r) then 2 else 0) := by
          refine (Finset.sum_nbij (fun r => tOrd r) ?_ ?_ ?_ ?_).symm
          · intro r _; exact htOrd_mem r
          · intro r1 _ r2 _ h; exact tOrd.injective h
          · intro j hj
            have hmem : j ∈ Set.range tOrd := by
              rw [Finset.range_orderEmbOfFin T' hTcard]; exact hj
            rcases hmem with ⟨r, rfl⟩
            exact ⟨r, Finset.mem_univ r, rfl⟩
          · intro r _; rfl
        exact hbij.symm
      have hsum_P : ∑ p ∈ P, phiBot s b p (row p) x (DOf s b) = 0 := Finset.sum_eq_zero hbotD
      have hsum_Q : ∑ q ∈ Q, phiTop s b q (row q) x (DOf s b) =
          ∑ q ∈ Q, (if x + 1 = cOf s b q then 1 else if x = cOf s b q then 2 else 0) :=
        Finset.sum_congr rfl htopD
      have hsum_T : (∑ j ∈ T', (if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0)) +
          (∑ j ∈ Q, (if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0)) =
          ∑ j ∈ T, (if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hQT]
      have htop_eq : ∑ j ∈ T, (if x + 1 = cOf s b j then 1 else if x = cOf s b j then 2 else 0) =
          topOf b T x := by
        dsimp [topOf]
        split_ifs with h1 h2
        · rcases h1 with ⟨j, hjT, hEq⟩
          rw [Finset.sum_eq_single j]
          · simp [hEq]
          · intro j' _ hne
            have hd := cOf_dist_ge4 s b hb hne
            split_ifs <;> omega
          · intro hna; exact False.elim (hna hjT)
        · rcases h2 with ⟨j, hjT, hEq⟩
          rw [Finset.sum_eq_single j]
          · split_ifs with h3
            · omega
            · rfl
          · intro j' _ hne
            have hd := cOf_dist_ge4 s b hb hne
            split_ifs <;> omega
          · intro hna; exact False.elim (hna hjT)
        · refine Finset.sum_eq_zero fun j hjT => ?_
          split_ifs with h3 h4
          · exact False.elim (h1 ⟨j, hjT, h3⟩)
          · exact False.elim (h2 ⟨j, hjT, h4⟩)
          · rfl
      dsimp [phi]
      rw [hsum_P, hsum_Q]
      omega
  · -- Left and right boundaries
    intro y hy
    constructor
    · dsimp [f]
      apply ink_eq_of_mod3
      have h1 : ∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val 0 y = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hgeB := cOf_ge s b (bOrd r)
        have hgeT := cOf_ge s b (tOrd r)
        dsimp [psiPair, APart, BPart]; omega
      have h2 : ∑ p ∈ P, phiBot s b p (row p) 0 y = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hge := cOf_ge s b p
        dsimp [phiBot]; split_ifs <;> omega
      have h3 : ∑ q ∈ Q, phiTop s b q (row q) 0 y = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        have hge := cOf_ge s b q
        dsimp [phiTop]; split_ifs <;> omega
      dsimp [phi]; rw [h1, h2, h3]; omega
    · dsimp [f]
      apply ink_eq_of_mod3
      have h1 : (∑ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val (DOf s b) y) % 3 = 0 := by
        have h3 : ∀ r : Fin m, psiPair s b (tOrd r) (bOrd r) r.val (DOf s b) y = 3 := by
          intro r
          have hleB := cOf_le s b (bOrd r)
          have hleT := cOf_le s b (tOrd r)
          dsimp [psiPair, APart, BPart, CPart]
          split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun r _ => h3 r), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        omega
      have h2 : ∑ p ∈ P, phiBot s b p (row p) (DOf s b) y = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hle := cOf_le s b p
        dsimp [phiBot]; split_ifs <;> omega
      have h3 : ∑ q ∈ Q, phiTop s b q (row q) (DOf s b) y = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        have hle := cOf_le s b q
        dsimp [phiTop]; split_ifs <;> omega
      dsimp [phi]; rw [h2, h3]; omega
  · -- Horizontal adjacency
    intro x y _ _ _ _
    dsimp [f]
    have hle := hdx_le1 x y
    have hmod := hphi_x x y
    exact ink_ne_of_step _ _ (dx x y) (by omega) (by omega)
  · -- Vertical adjacency
    intro x y _ _ hk0 hk1
    dsimp [f]
    have hle := hdy_le1 x y
    have hmod := hphi_y x y hk0 hk1
    exact ink_ne_of_step _ _ (dy x y) (by omega) (by omega)
  · -- Winding calculation at every hole a = (j, k)
    intro ⟨j, k⟩
    have hgj := cOf_ge s b j
    have hgk := cOf_ge s b k
    have hkeep_ring : ∀ t : Nat, t < 2 →
        keepOf s b (cOf s b j - 1) (cOf s b k - 1 + t) ∧
        keepOf s b (cOf s b j - 1) (cOf s b k - 1 + t + 1) ∧
        keepOf s b (cOf s b j - 1 + 2) (cOf s b k - 1 + t) ∧
        keepOf s b (cOf s b j - 1 + 2) (cOf s b k - 1 + t + 1) := by
      intro t ht
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨j', _, hj', _⟩
      all_goals
        by_cases hjj : j' = j
        · subst hjj; omega
        · have hd := cOf_dist_ge4 s b hb hjj; omega
    have hwind_eq : windOf s b f (j, k) = -2 * loopSum dx dy (cOf s b j - 1) (cOf s b k - 1) := by
      dsimp [windOf, loopSum]
      have hterm : ∀ t ∈ Finset.range 2,
          step (f (cOf s b j - 1 + t) (cOf s b k - 1)) (f (cOf s b j - 1 + t + 1) (cOf s b k - 1)) +
          step (f (cOf s b j - 1 + 2) (cOf s b k - 1 + t)) (f (cOf s b j - 1 + 2) (cOf s b k - 1 + t + 1)) -
          step (f (cOf s b j - 1 + t) (cOf s b k - 1 + 2)) (f (cOf s b j - 1 + t + 1) (cOf s b k - 1 + 2)) -
          step (f (cOf s b j - 1) (cOf s b k - 1 + t)) (f (cOf s b j - 1) (cOf s b k - 1 + t + 1)) =
          -2 * ((dx (cOf s b j - 1 + t) (cOf s b k - 1) : Int) +
                (dy (cOf s b j - 1 + 2) (cOf s b k - 1 + t) : Int) -
                (dx (cOf s b j - 1 + t) (cOf s b k - 1 + 2) : Int) -
                (dy (cOf s b j - 1) (cOf s b k - 1 + t) : Int)) := by
        intro t ht
        have hkr := hkeep_ring t (Finset.mem_range.mp ht)
        change hstep f _ _ + vstep f _ _ - hstep f _ _ - vstep f _ _ = _
        rw [hhstep, hvstep _ _ hkr.2.2.1 hkr.2.2.2, hhstep, hvstep _ _ hkr.1 hkr.2.1]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hloop_split : loopSum dx dy (cOf s b j - 1) (cOf s b k - 1) =
        (∑ r : Fin m, loopSum (dxPsi s b (tOrd r) (bOrd r) r.val)
          (dyPsi s b (tOrd r) (bOrd r) r.val) (cOf s b j - 1) (cOf s b k - 1)) +
        (∑ p ∈ P, loopSum (dxBot s b p (row p)) (dyBot s b p (row p))
          (cOf s b j - 1) (cOf s b k - 1)) +
        (∑ q ∈ Q, loopSum (dxTop s b q (row q)) (dyTop s b q (row q))
          (cOf s b j - 1) (cOf s b k - 1)) := by
      dsimp [loopSum, dx, dy]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, Nat.cast_add,
        Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hwind_eq, hloop_split]
    have hL1 : ∑ r : Fin m, loopSum (dxPsi s b (tOrd r) (bOrd r) r.val)
        (dyPsi s b (tOrd r) (bOrd r) r.val) (cOf s b j - 1) (cOf s b k - 1) = 0 :=
      Finset.sum_eq_zero fun r _ => loopSum_psi s b hb (tOrd r) (bOrd r) r.val _ _
    have hL2 : ∑ p ∈ P, loopSum (dxBot s b p (row p)) (dyBot s b p (row p))
        (cOf s b j - 1) (cOf s b k - 1) =
        if k = row j ∧ j ∈ P then (3 : Int) else 0 := by
      rw [Finset.sum_congr rfl fun p _ => loopSum_bot s b hb p (row p) j k]
      by_cases hjP : j ∈ P
      · rw [Finset.sum_eq_single j]
        · by_cases hk : k = row j <;> simp [hjP, hk]
        · intro p _ hne; simp [Ne.symm hne]
        · intro hna; exact False.elim (hna hjP)
      · rw [Finset.sum_eq_zero]
        · simp [hjP]
        · intro p hp; have hne : j ≠ p := fun h => hjP (h ▸ hp); simp [hne]
    have hL3 : ∑ q ∈ Q, loopSum (dxTop s b q (row q)) (dyTop s b q (row q))
        (cOf s b j - 1) (cOf s b k - 1) =
        if k = row j ∧ j ∈ Q then (-3 : Int) else 0 := by
      rw [Finset.sum_congr rfl fun q _ => loopSum_top s b hb q (row q) j k]
      by_cases hjQ : j ∈ Q
      · rw [Finset.sum_eq_single j]
        · by_cases hk : k = row j <;> simp [hjQ, hk]
        · intro q _ hne; simp [Ne.symm hne]
        · intro hna; exact False.elim (hna hjQ)
      · rw [Finset.sum_eq_zero]
        · simp [hjQ]
        · intro q hq; have hne : j ≠ q := fun h => hjQ (h ▸ hq); simp [hne]
    rw [hL1, hL2, hL3]
    by_cases h1 : k = row j ∧ j ∈ P
    · have h2 : ¬ (k = row j ∧ j ∈ Q) := fun h =>
        Finset.disjoint_left.mp hPQdisj h1.2 h.2
      rw [if_pos h1, if_neg h2, if_pos h1]; norm_num
    · by_cases h2 : k = row j ∧ j ∈ Q
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; norm_num
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; norm_num

private lemma main_res (s b : Nat) (hs : 1 ≤ s) (hb : 2 ≤ b)
    (B T : Finset (Fin s)) (hdisj : Disjoint B T) (hBT : B.card = T.card)
    (P Q : Finset (Fin s)) (hPB : P ⊆ B) (hQT : Q ⊆ T) (row : Fin s → Fin s) :
    (∃ f : Nat → Nat → Fin 3, goodOf b B T f ∧ ∀ a : Fin s × Fin s,
      windOf s b f a = (if a.2 = row a.1 ∧ a.1 ∈ P then (-6 : Int)
        else if a.2 = row a.1 ∧ a.1 ∈ Q then 6 else 0)) ↔
      P.card = Q.card ∧ ∀ q, q ≤ s → preOf (B \ P) q ≤ preOf (T \ Q) q :=
  ⟨fun ⟨f, hf, hw⟩ => forward_dir hs hb B T hdisj hBT P Q hPB hQT row f hf hw,
   fun ⟨hPQ, hpref⟩ => backward_dir hs hb B T hdisj hBT P Q hPB hQT row hPQ hpref⟩

private lemma ite2_dec_eq {α : Type*} (p q : Prop)
    (dp1 dp2 : Decidable p) (dq1 dq2 : Decidable q) (a b c : α) :
    @ite α p dp1 a (@ite α q dq1 b c) = @ite α p dp2 a (@ite α q dq2 b c) := by
  cases dp1 <;> cases dp2 <;> cases dq1 <;> cases dq2 <;> first | rfl | contradiction

end PEqualNP.Outside.L_lib_2264_aux

theorem PEqualNP.Outside.L_lib_2264 :
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  ∀ (s b : Nat), 1 ≤ s → 2 ≤ b →
    let c := fun (j : Fin s) => j.val*(b+2)+b+1
    let D := s*(b+2)+b
    let C := Nat → Nat → Fin 3
    let keep := fun (x y : Nat) => ¬ ∃ j i : Fin s, c j = x ∧ c i = y
    let ink := fun n : Nat => Fin.ofNat 3 n
    let step := fun (u v : Fin 3) => if (u.val+1)%3=v.val then (1:Int) else -1
    let wind := fun (f : C) (a : Fin s × Fin s) =>
      let x := c a.1 - 1
      let y := c a.2 - 1
      ∑ t ∈ Finset.range 2,
        (step (f (x+t) y) (f (x+t+1) y) +
         step (f (x+2) (y+t)) (f (x+2) (y+t+1)) -
         step (f (x+t) (y+2)) (f (x+t+1) (y+2)) -
         step (f x (y+t)) (f x (y+t+1)))
    let pre := fun (A : Finset (Fin s)) (q : Nat) => (A.filter (fun j => j.val < q)).card
    ∀ B T : Finset (Fin s), Disjoint B T → B.card = T.card →
      let bot := fun (x : Nat) =>
        if ∃ j ∈ B, x = c j then 1 else if ∃ j ∈ B, x = c j+1 then 2 else 0
      let top := fun (x : Nat) =>
        if ∃ j ∈ T, x+1 = c j then 1 else if ∃ j ∈ T, x = c j then 2 else 0
      let good := fun (f : C) =>
        (∀ x, x ≤ D → f x 0 = ink (x+bot x) ∧ f x D = ink (x+D+top x)) ∧
        (∀ y, y ≤ D → f 0 y = ink y ∧ f D y = ink (D+y)) ∧
        (∀ x y, x < D → y ≤ D → keep x y → keep (x+1) y → f x y ≠ f (x+1) y) ∧
        (∀ x y, x ≤ D → y < D → keep x y → keep x (y+1) → f x y ≠ f x (y+1))
      ∀ P Q : Finset (Fin s), P ⊆ B → Q ⊆ T →
        ∀ row : Fin s → Fin s,
          (∃ f : C, good f ∧ ∀ a : Fin s × Fin s,
            wind f a = (if a.2 = row a.1 ∧ a.1 ∈ P then (-6:Int)
              else if a.2 = row a.1 ∧ a.1 ∈ Q then 6 else 0)) ↔
            P.card = Q.card ∧ ∀ q, q ≤ s → pre (B \ P) q ≤ pre (T \ Q) q := by
  intro s b hs hb c D C keep ink step wind pre B T hdisj hBT bot top good P Q hPB hQT row
  have hstep : step = PEqualNP.Outside.L_lib_2264_aux.step := by
    funext u v
    dsimp only [step, PEqualNP.Outside.L_lib_2264_aux.step]
    convert rfl
  have hwind : wind = PEqualNP.Outside.L_lib_2264_aux.windOf s b := by
    funext f a
    dsimp [wind, PEqualNP.Outside.L_lib_2264_aux.windOf, c, PEqualNP.Outside.L_lib_2264_aux.cOf]
    rw [hstep]
  have hpre : ∀ A q, pre A q = PEqualNP.Outside.L_lib_2264_aux.preOf A q := by
    intro A q
    dsimp [pre, PEqualNP.Outside.L_lib_2264_aux.preOf]
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  have hbot : bot = PEqualNP.Outside.L_lib_2264_aux.botOf b B := by
    funext x
    exact PEqualNP.Outside.L_lib_2264_aux.ite2_dec_eq _ _ _ _ _ _ _ _ _
  have htop : top = PEqualNP.Outside.L_lib_2264_aux.topOf b T := by
    funext x
    exact PEqualNP.Outside.L_lib_2264_aux.ite2_dec_eq _ _ _ _ _ _ _ _ _
  have hgood : good = PEqualNP.Outside.L_lib_2264_aux.goodOf b B T := by
    funext f
    dsimp [good, PEqualNP.Outside.L_lib_2264_aux.goodOf, D, PEqualNP.Outside.L_lib_2264_aux.DOf,
      keep, PEqualNP.Outside.L_lib_2264_aux.keepOf, c, PEqualNP.Outside.L_lib_2264_aux.cOf,
      ink, PEqualNP.Outside.L_lib_2264_aux.ink]
    rw [hbot, htop]
  rw [hgood, hwind]
  simp_rw [hpre]
  convert PEqualNP.Outside.L_lib_2264_aux.main_res s b hs hb B T hdisj hBT P Q hPB hQT row
  all_goals exact Subsingleton.elim _ _
