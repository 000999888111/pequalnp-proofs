import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2825_aux

abbrev I := Fin 2
abbrev J := I ⊕ I
abbrev F := ZMod 2
abbrev X := Matrix I I F
abbrev Y := Matrix I J F

def leftM (y : Y) : X := Matrix.of (fun i j : I => y i (Sum.inl j))
def rightM (y : Y) : X := Matrix.of (fun i j : I => y i (Sum.inr j))

def obs (A x : X) (y : Y) : F :=
  let B := Matrix.fromBlocks A x (leftM y) (rightM y)
  ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i, B i (π i) ≠ 0)).card : F)

def meets (A : X) (q d : Nat) (f : Fin q → Y) : Prop :=
  ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => obs A x (f j) ≠ obs A z (f j))).card

def multiplicity (d : Nat) (f : Fin (2 * d) → Y) (S : X) : Nat :=
  (Finset.univ.filter (fun j => leftM (f j) * S = rightM (f j))).card

lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_eq_one_of_ne_zero {a : F} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact (h rfl).elim
  · rfl

lemma prod_zmod2_eq_ite {α : Type*} [Fintype α] (g : α → F) :
    (∏ a : α, g a) = if ∀ a, g a ≠ 0 then (1 : F) else 0 := by
  classical
  by_cases h : ∀ a, g a ≠ 0
  · rw [if_pos h]
    exact Finset.prod_eq_one fun a _ => zmod2_eq_one_of_ne_zero (h a)
  · rw [if_neg h]
    have hex : ∃ a, g a = 0 := by
      by_contra hno
      apply h; intro a ha; exact hno ⟨a, ha⟩
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) ha

lemma zmod2_units_smul (u : ℤˣ) (a : F) : u • a = a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    fin_cases a <;> rfl

lemma obs_eq_det' (A x : X) (y : Y) :
    obs A x y = (Matrix.fromBlocks A x (leftM y) (rightM y)).det := by
  unfold obs
  dsimp only
  set B := Matrix.fromBlocks A x (leftM y) (rightM y)
  rw [Matrix.det_apply]
  have h1 : ∑ π : Equiv.Perm J, Equiv.Perm.sign π • (∏ i : J, B (π i) i) =
      ∑ π : Equiv.Perm J, (∏ i : J, B (π i) i) := by
    refine Finset.sum_congr rfl fun π _ => zmod2_units_smul _ _
  rw [h1]
  have h2 : ∑ π : Equiv.Perm J, (∏ i : J, B (π i) i) =
      ∑ π : Equiv.Perm J, (∏ i : J, B i (π i)) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm J)) _ _ fun π => ?_
    refine Fintype.prod_equiv π _ _ fun i => ?_
    simp
  rw [h2]
  have h3 : ∑ π : Equiv.Perm J, (∏ i : J, B i (π i)) =
      ∑ π : Equiv.Perm J, (if ∀ i : J, B i (π i) ≠ 0 then (1 : F) else 0) :=
    Finset.sum_congr rfl fun π _ => prod_zmod2_eq_ite _
  rw [h3, Finset.sum_boole]

def adj2 (M : X) : X :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => M 1 1
    | 0, 1 => M 0 1
    | 1, 0 => M 1 0
    | 1, 1 => M 0 0

lemma zmod2_sub_eq_add (a b : F) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma zmod2_add_self (a : F) : a + a = 0 := by
  fin_cases a <;> rfl

lemma mul_adj2_eq_one {M : X} (hd : M.det = 1) : M * adj2 M = 1 := by
  ext i j
  rw [Matrix.det_fin_two, zmod2_sub_eq_add] at hd
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, adj2, Matrix.of_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue]
  · exact hd
  · change M 0 0 * M 0 1 + M 0 1 * M 0 0 = 0
    rw [mul_comm (M 0 1) (M 0 0), zmod2_add_self]
  · change M 1 0 * M 1 1 + M 1 1 * M 1 0 = 0
    rw [mul_comm (M 1 1) (M 1 0), zmod2_add_self]
  · change M 1 0 * M 0 1 + M 1 1 * M 0 0 = 1
    rw [mul_comm (M 1 0) (M 0 1), mul_comm (M 1 1) (M 0 0), add_comm]; exact hd

lemma adj2_mul_eq_one {M : X} (hd : M.det = 1) : adj2 M * M = 1 := by
  ext i j
  rw [Matrix.det_fin_two, zmod2_sub_eq_add] at hd
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, adj2, Matrix.of_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue]
  · change M 1 1 * M 0 0 + M 0 1 * M 1 0 = 1
    rw [mul_comm (M 1 1) (M 0 0)]; exact hd
  · change M 1 1 * M 0 1 + M 0 1 * M 1 1 = 0
    rw [mul_comm (M 1 1) (M 0 1), zmod2_add_self]
  · change M 1 0 * M 0 0 + M 0 0 * M 1 0 = 0
    rw [mul_comm (M 0 0) (M 1 0), zmod2_add_self]
  · change M 1 0 * M 0 1 + M 0 0 * M 1 1 = 1
    rw [mul_comm (M 1 0) (M 0 1), add_comm]; exact hd

lemma obs_eq_schur (A x : X) (y : Y) (hA : A.det = 1) :
    obs A x y = (leftM y * (adj2 A * x) + rightM y).det := by
  rw [obs_eq_det']
  letI : Invertible A := ⟨adj2 A, adj2_mul_eq_one hA, mul_adj2_eq_one hA⟩
  rw [Matrix.det_fromBlocks₁₁, hA, one_mul]
  change (rightM y - leftM y * adj2 A * x).det = _
  rw [Matrix.mul_assoc]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [zmod2_sub_eq_add, add_comm]

def toX (a b c d : F) : X :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

def det2 (M : X) : F := M 0 0 * M 1 1 + M 0 1 * M 1 0

lemma det_eq_det2 (M : X) : M.det = det2 M := by
  rw [Matrix.det_fin_two]
  unfold det2
  have : ∀ a b : F, a - b = a + b := fun a b => by fin_cases a <;> fin_cases b <;> decide
  exact this _ _

def val (x : X) (y : Y) : F := (leftM y * x + rightM y).det

def Bform (Z W : X) : F :=
  Z 0 0 * W 1 1 + Z 1 1 * W 0 0 + Z 0 1 * W 1 0 + Z 1 0 * W 0 1

lemma det_add_eq (W Z : X) : (W + Z).det = W.det + Z.det + Bform Z W := by
  rw [det_eq_det2, det_eq_det2, det_eq_det2]
  unfold det2 Bform
  simp only [Matrix.add_apply]
  ring

lemma Bform_add_right (Z W1 W2 : X) : Bform Z (W1 + W2) = Bform Z W1 + Bform Z W2 := by
  unfold Bform; simp only [Matrix.add_apply]; ring

lemma Bform_symm (Z W : X) : Bform Z W = Bform W Z := by
  unfold Bform; ring

lemma Bform_zero (W : X) : Bform 0 W = 0 := by
  unfold Bform; simp

def xToFin4 (M : X) : F × F × F × F := (M 0 0, M 0 1, M 1 0, M 1 1)
def fin4ToX (t : F × F × F × F) : X := toX t.1 t.2.1 t.2.2.1 t.2.2.2

def equivX : X ≃ F × F × F × F where
  toFun := xToFin4
  invFun := fin4ToX
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := fun ⟨a, b, c, d⟩ => rfl

lemma card_X : Fintype.card X = 16 := by
  rw [Fintype.card_congr equivX]
  decide

def R1 : Finset X := Finset.univ.filter (fun Z : X => Z ≠ 0 ∧ Z.det = 0)

def score (y : Y) : Nat :=
  (Finset.univ.filter (fun p : X × X => p.2 ∈ R1 ∧ val p.1 y ≠ val (p.1 + p.2) y)).card

def shiftX (d : X) : X ≃ X where
  toFun := fun x => x + d
  invFun := fun x => x + d
  left_inv := fun x => by ext i j; simp [add_assoc, zmod2_add_self]
  right_inv := fun x => by ext i j; simp [add_assoc, zmod2_add_self]

lemma Bform_card_eq_eight {Z : X} (hZ : Z ≠ 0) (c : F) :
    (Finset.univ.filter (fun x : X => Bform Z x = c)).card = 8 := by
  have hex : Z 0 0 ≠ 0 ∨ Z 0 1 ≠ 0 ∨ Z 1 0 ≠ 0 ∨ Z 1 1 ≠ 0 := by
    by_contra hno
    apply hZ; ext i j; fin_cases i <;> fin_cases j <;> (by_contra h; exact hno (by tauto))
  let d : X :=
    if Z 0 0 ≠ 0 then toX 0 0 0 1
    else if Z 0 1 ≠ 0 then toX 0 0 1 0
    else if Z 1 0 ≠ 0 then toX 0 1 0 0
    else toX 1 0 0 0
  let e : X ≃ X := shiftX d
  have hflip : ∀ x : X, Bform Z (e x) = Bform Z x + 1 := by
    intro x
    change Bform Z (x + d) = Bform Z x + 1
    rw [Bform_add_right]
    congr 1
    dsimp only [d]
    split_ifs with h1 h2 h3
    · have h1' : Z 0 0 = 1 := zmod2_eq_one_of_ne_zero h1
      simp [Bform, toX, h1']
    · have h2' : Z 0 1 = 1 := zmod2_eq_one_of_ne_zero h2
      simp [Bform, toX, h2']
    · have h3' : Z 1 0 = 1 := zmod2_eq_one_of_ne_zero h3
      simp [Bform, toX, h3']
    · have h4' : Z 1 1 = 1 := zmod2_eq_one_of_ne_zero (by tauto)
      simp [Bform, toX, h4']
  have hcard_eq : (Finset.univ.filter (fun x : X => Bform Z x = c)).card =
      (Finset.univ.filter (fun x : X => Bform Z x = c + 1)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip x, hx]
    · intro x1 _ x2 _ heq; exact e.injective heq
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨e.symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hf := hflip (e.symm y)
      simp only [Equiv.apply_symm_apply] at hf
      rw [hy] at hf
      have hcc : ∀ a b : F, a + 1 = b + 1 → b = a := fun a b h => by
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all
      exact hcc c (Bform Z (e.symm y)) hf
  have hsum : (Finset.univ.filter (fun x : X => Bform Z x = c)).card +
      (Finset.univ.filter (fun x : X => Bform Z x = c + 1)).card = 16 := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : X => Bform Z x = c))
        (Finset.univ.filter (fun x : X => Bform Z x = c + 1)) := by
      refine Finset.disjoint_left.2 fun x h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      rcases zmod2_cases c with rfl | rfl <;> exact absurd h2 (by decide)
    have hunion : Finset.univ.filter (fun x : X => Bform Z x = c) ∪
        Finset.univ.filter (fun x : X => Bform Z x = c + 1) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases zmod2_cases (Bform Z x) with h | h <;> rcases zmod2_cases c with rfl | rfl <;>
        simp [h] <;> decide
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_X]
  omega

lemma R1_card_eq_nine : R1.card = 9 := by
  have hbi : R1.card = (Finset.univ.filter (fun t : F × F × F × F =>
      t ≠ (0, 0, 0, 0) ∧ t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 0)).card := by
    refine Finset.card_bij (fun M _ => equivX M) ?_ ?_ ?_
    · intro M hM
      simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      refine ⟨fun h => hM.1 (equivX.injective h), ?_⟩
      rw [det_eq_det2] at hM; exact hM.2
    · intro M1 _ M2 _ h; exact equivX.injective h
    · intro t ht
      simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨equivX.symm t, ⟨fun h => ht.1 (by rw [← equivX.apply_symm_apply t, h]; rfl), ?_⟩, equivX.apply_symm_apply t⟩
      rw [det_eq_det2]; exact ht.2
  rw [hbi]; decide

lemma det_mul_add_rank1 (L R : X) :
    let sc := (Finset.univ.filter (fun p : X × X =>
      p.2 ≠ 0 ∧ p.2.det = 0 ∧ (L * p.1 + R).det ≠ (L * (p.1 + p.2) + R).det)).card
    (L.det = 1 → sc = 72) ∧ (L.det ≠ 1 → sc ≤ 64) := by
  dsimp only
  have hB_half := @Bform_card_eq_eight
  have hR1_card := R1_card_eq_nine
  constructor
  · intro hL

    have hsum : (Finset.univ.filter (fun p : X × X =>
        p.2 ≠ 0 ∧ p.2.det = 0 ∧ (L * p.1 + R).det ≠ (L * (p.1 + p.2) + R).det)).card =
        ∑ Z ∈ R1, (Finset.univ.filter (fun x : X => (L * x + R).det ≠ (L * (x + Z) + R).det)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have h1 : ∀ Z : X, (Finset.univ.filter (fun x : X => (L * x + R).det ≠ (L * (x + Z) + R).det)).card =
          ∑ x : X, if (L * x + R).det ≠ (L * (x + Z) + R).det then 1 else 0 := fun Z => by
        rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [h1]
      rw [Fintype.sum_prod_type_right]
      simp only [R1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Z _ => ?_
      split_ifs with hZ
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp [hZ]
      · refine Finset.sum_eq_zero fun x _ => ?_
        have hnot : ¬(Z ≠ 0 ∧ Z.det = 0 ∧ (L * x + R).det ≠ (L * (x + Z) + R).det) :=
          fun h => hZ ⟨h.1, h.2.1⟩
        simp [hnot]
    rw [hsum]
    have heach : ∀ Z ∈ R1, (Finset.univ.filter (fun x : X => (L * x + R).det ≠ (L * (x + Z) + R).det)).card = 8 := by
      intro Z hZ
      simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      let S := adj2 L * R
      have hLS : L * S = R := by rw [← Matrix.mul_assoc, mul_adj2_eq_one hL, Matrix.one_mul]
      have heqv : ∀ x : X, ((L * x + R).det ≠ (L * (x + Z) + R).det) ↔ Bform Z (x + S) = 1 := by
        intro x
        have hA1 : (L * x + R).det = (x + S).det := by
          rw [← hLS, ← Matrix.mul_add, Matrix.det_mul, hL, one_mul]
        have hA2 : (L * (x + Z) + R).det = (x + S + Z).det := by
          have : L * (x + Z) + R = L * (x + S + Z) := by rw [← hLS]; noncomm_ring
          rw [this, Matrix.det_mul, hL, one_mul]
        rw [hA1, hA2, det_add_eq (x + S) Z, hZ.2, add_zero]
        have : ∀ a b : F, a ≠ a + b ↔ b = 1 := fun a b => by
          rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
        exact this _ _
      simp_rw [heqv]
      have hshift : (Finset.univ.filter (fun x : X => Bform Z (x + S) = 1)).card =
          (Finset.univ.filter (fun x : X => Bform Z x = 1)).card := by
        refine Finset.card_bij (fun x _ => x + S) ?_ ?_ ?_
        · intro x hx; simpa using hx
        · intro x1 _ x2 _ h; exact add_right_cancel h
        · intro y hy; exact ⟨y + S, by
            have hSS : S + S = 0 := by ext i j; simp [zmod2_add_self]
            simpa [add_assoc, hSS] using hy, by
            have hSS : S + S = 0 := by ext i j; simp [zmod2_add_self]
            simp [add_assoc, hSS]⟩
      rw [hshift, hB_half hZ.1 1]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hR1_card]
    rfl
  ·

    intro hL
    have hL0 : L.det = 0 := by
      by_contra hne
      exact hL (zmod2_eq_one_of_ne_zero hne)
    have hdiff : ∀ x Z : X, (L * (x + Z) + R).det = (L * x + R).det + Bform R (L * Z) := by
      intro x Z
      have h1 : (L * x + R).det = R.det + Bform R (L * x) := by
        rw [det_add_eq (L * x) R, Matrix.det_mul, hL0, zero_mul, zero_add, add_comm, Bform_symm]
      have h2 : (L * (x + Z) + R).det = R.det + Bform R (L * (x + Z)) := by
        rw [det_add_eq (L * (x + Z)) R, Matrix.det_mul, hL0, zero_mul, zero_add, add_comm, Bform_symm]
      rw [h1, h2, Matrix.mul_add, Bform_add_right, add_assoc]
    have hsum : (Finset.univ.filter (fun p : X × X =>
        p.2 ≠ 0 ∧ p.2.det = 0 ∧ (L * p.1 + R).det ≠ (L * (p.1 + p.2) + R).det)).card =
        16 * (R1.filter (fun Z : X => Bform R (L * Z) = 1)).card := by
      have heqv : ∀ x Z : X, ((L * x + R).det ≠ (L * (x + Z) + R).det) ↔ Bform R (L * Z) = 1 := by
        intro x Z
        rw [hdiff x Z]
        have : ∀ a b : F, a ≠ a + b ↔ b = 1 := fun a b => by
          rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
        exact this _ _
      simp_rw [heqv]
      have hprod : Finset.univ.filter (fun p : X × X => p.2 ≠ 0 ∧ p.2.det = 0 ∧ Bform R (L * p.2) = 1) =
          (Finset.univ : Finset X) ×ˢ (R1.filter (fun Z : X => Bform R (L * Z) = 1)) := by
        ext ⟨x, Z⟩
        simp [R1, and_assoc]
      rw [hprod, Finset.card_product, Finset.card_univ, card_X]
    rw [hsum]

    let W : X := toX
      (R 0 0 * L 1 1 + R 1 0 * L 0 1)
      (R 0 1 * L 1 1 + R 1 1 * L 0 1)
      (R 1 0 * L 0 0 + R 0 0 * L 1 0)
      (R 1 1 * L 0 0 + R 0 1 * L 1 0)
    have hBW : ∀ Z : X, Bform R (L * Z) = Bform W Z := by
      intro Z
      unfold Bform W toX
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one]
      ring
    have hWdet : W.det = 0 := by
      rw [det_eq_det2]; unfold det2 W toX
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
      rw [det_eq_det2] at hL0; unfold det2 at hL0
      have hfac : (R 0 0 * L 1 1 + R 1 0 * L 0 1) * (R 1 1 * L 0 0 + R 0 1 * L 1 0) +
          (R 0 1 * L 1 1 + R 1 1 * L 0 1) * (R 1 0 * L 0 0 + R 0 0 * L 1 0) =
          (R 0 0 * R 1 1 + R 0 1 * R 1 0) * (L 0 0 * L 1 1 + L 0 1 * L 1 0) := by
        have hchar : (2 : F) = 0 := rfl
        ring_nf
        simp [hchar]
      rw [hfac, hL0, mul_zero]
    simp_rw [hBW]
    have hle4 : ∀ M : X, M.det = 0 → (R1.filter (fun Z : X => Bform M Z = 1)).card ≤ 4 := by
      intro M hM
      have hbi : (R1.filter (fun Z : X => Bform M Z = 1)).card =
          (Finset.univ.filter (fun t : F × F × F × F =>
            t ≠ (0, 0, 0, 0) ∧ t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 0 ∧
            M 0 0 * t.2.2.2 + M 1 1 * t.1 + M 0 1 * t.2.2.1 + M 1 0 * t.2.1 = 1)).card := by
        refine Finset.card_bij (fun Z _ => equivX Z) ?_ ?_ ?_
        · intro Z hZ
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
          refine ⟨fun h => hZ.1.1 (equivX.injective h), ?_, hZ.2⟩
          rw [det_eq_det2] at hZ; exact hZ.1.2
        · intro Z1 _ Z2 _ h; exact equivX.injective h
        · intro t ht
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          refine ⟨equivX.symm t, ⟨⟨fun h => ht.1 (by rw [← equivX.apply_symm_apply t, h]; rfl), ?_⟩, ht.2.2⟩, equivX.apply_symm_apply t⟩
          rw [det_eq_det2]; exact ht.2.1
      rw [hbi]
      rw [det_eq_det2] at hM; unfold det2 at hM
      generalize M 0 0 = a at hM ⊢
      generalize M 0 1 = b at hM ⊢
      generalize M 1 0 = c at hM ⊢
      generalize M 1 1 = d at hM ⊢
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
      first | (exfalso; revert hM; decide) | decide
    have := hle4 W hWdet
    omega

lemma sum_walsh_Bform (W : X) :
    ∑ Z : X, (if Bform Z W = 0 then (1 : Int) else -1) = if W = 0 then 16 else 0 := by
  by_cases hW : W = 0
  · subst hW
    rw [if_pos rfl]
    have h0 : ∀ Z : X, Bform Z 0 = 0 := fun Z => by rw [Bform_symm]; exact Bform_zero Z
    simp [h0, card_X]
  · rw [if_neg hW]
    have hdisj : Disjoint (Finset.univ.filter (fun Z : X => Bform Z W = 0))
        (Finset.univ.filter (fun Z : X => Bform Z W = 1)) := by
      refine Finset.disjoint_left.2 fun Z h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact absurd h2 (by decide)
    have hunion : Finset.univ.filter (fun Z : X => Bform Z W = 0) ∪
        Finset.univ.filter (fun Z : X => Bform Z W = 1) = Finset.univ := by
      ext Z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_cases (Bform Z W)
    rw [← hunion, Finset.sum_union hdisj]
    have hA : ∑ Z ∈ Finset.univ.filter (fun Z : X => Bform Z W = 0),
        (if Bform Z W = 0 then (1 : Int) else -1) =
        ((Finset.univ.filter (fun Z : X => Bform Z W = 0)).card : Int) := by
      have hc : ∀ Z ∈ Finset.univ.filter (fun Z : X => Bform Z W = 0),
          (if Bform Z W = 0 then (1 : Int) else -1) = 1 := fun Z hZ => by simp [(Finset.mem_filter.1 hZ).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ Z ∈ Finset.univ.filter (fun Z : X => Bform Z W = 1),
        (if Bform Z W = 0 then (1 : Int) else -1) =
        -((Finset.univ.filter (fun Z : X => Bform Z W = 1)).card : Int) := by
      have hc : ∀ Z ∈ Finset.univ.filter (fun Z : X => Bform Z W = 1),
          (if Bform Z W = 0 then (1 : Int) else -1) = -1 := fun Z hZ => by
        have h1 := (Finset.mem_filter.1 hZ).2; have hne : Bform Z W ≠ 0 := by rw [h1]; decide
        simp [hne]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    have hc0 : (Finset.univ.filter (fun Z : X => Bform Z W = 0)).card = 8 := by
      have : Finset.univ.filter (fun Z : X => Bform Z W = 0) = Finset.univ.filter (fun Z : X => Bform W Z = 0) := by
        ext Z; simp [Bform_symm]
      rw [this]; exact Bform_card_eq_eight hW 0
    have hc1 : (Finset.univ.filter (fun Z : X => Bform Z W = 1)).card = 8 := by
      have : Finset.univ.filter (fun Z : X => Bform Z W = 1) = Finset.univ.filter (fun Z : X => Bform W Z = 1) := by
        ext Z; simp [Bform_symm]
      rw [this]; exact Bform_card_eq_eight hW 1
    rw [hA, hB, hc0, hc1]; rfl

theorem main_for_A (A : X) (hA : A.det = 1) (d : Nat) :
    (∀ q : Nat, ∀ f : Fin q → Y, meets A q d f → 2 * d ≤ q) ∧
    (∀ f : Fin (2 * d) → Y,
      meets A (2 * d) d f ↔
        (∀ j, (leftM (f j)).det = 1) ∧ ∀ S T : X, multiplicity d f S = multiplicity d f T) ∧
    ((∃ f : Fin (2 * d) → Y, meets A (2 * d) d f) ↔ 8 ∣ d) := by
  have hobs : ∀ x y, obs A (A * x) y = val x y := by
    intro x y
    rw [obs_eq_schur A (A * x) y hA, ← Matrix.mul_assoc (adj2 A) A x, adj2_mul_eq_one hA, Matrix.one_mul]
    rfl
  have hA_inj : Function.Injective (fun x : X => A * x) := by
    intro x1 x2 h
    have := congrArg (adj2 A * ·) h
    simpa [← Matrix.mul_assoc, adj2_mul_eq_one hA] using this
  have hA_surj : Function.Surjective (fun x : X => A * x) := by
    intro x
    exact ⟨adj2 A * x, by dsimp only; rw [← Matrix.mul_assoc, mul_adj2_eq_one hA, Matrix.one_mul]⟩
  have hmeets_iff : ∀ q (f : Fin q → Y),
      meets A q d f ↔ ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => val x (f j) ≠ val z (f j))).card := by
    intro q f
    constructor
    · intro hm x z hne
      have := hm (A * x) (A * z) (fun h => hne (hA_inj h))
      simpa [hobs] using this
    · intro hm x z hne
      obtain ⟨x', rfl⟩ := hA_surj x
      obtain ⟨z', rfl⟩ := hA_surj z
      have := hm x' z' (fun h => hne (congrArg (A * ·) h))
      simpa [hobs] using this
  have hR1_card : R1.card = 9 := R1_card_eq_nine
  have hdc : ∀ q (f : Fin q → Y), meets A q d f →
      144 * d ≤ ∑ j : Fin q, score (f j) := by
    intro q f hm
    rw [hmeets_iff] at hm
    have h1 : 144 * d = ∑ _p ∈ (Finset.univ : Finset X) ×ˢ R1, d := by
      rw [Finset.sum_const, Finset.card_product, Finset.card_univ, card_X, hR1_card]; ring
    rw [h1]
    have hle : ∑ _p ∈ (Finset.univ : Finset X) ×ˢ R1, d ≤
        ∑ p ∈ (Finset.univ : Finset X) ×ˢ R1,
          (Finset.univ.filter (fun j : Fin q => val p.1 (f j) ≠ val (p.1 + p.2) (f j))).card := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hZ : p.2 ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2.1
      have hne : p.1 ≠ p.1 + p.2 := by
        intro h
        apply hZ
        have hpp : p.1 + p.1 = 0 := by ext a b; simp [zmod2_add_self]
        have h2 := congrArg (p.1 + ·) h
        rw [← add_assoc, hpp, zero_add] at h2
        exact h2.symm
      exact hm p.1 (p.1 + p.2) hne
    refine le_trans hle ?_
    have hswap : ∑ p ∈ (Finset.univ : Finset X) ×ˢ R1,
        (Finset.univ.filter (fun j : Fin q => val p.1 (f j) ≠ val (p.1 + p.2) (f j))).card =
        ∑ j : Fin q, score (f j) := by
      have hL : ∀ p : X × X, (Finset.univ.filter (fun j : Fin q => val p.1 (f j) ≠ val (p.1 + p.2) (f j))).card =
          ∑ j : Fin q, if val p.1 (f j) ≠ val (p.1 + p.2) (f j) then 1 else 0 := fun p => by
        rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      exact congrArg Finset.card (Finset.ext fun ⟨x, Z⟩ => by simp [score])
    rw [hswap]
  have hscore_spec : ∀ y : Y, ((leftM y).det = 1 → score y = 72) ∧ ((leftM y).det ≠ 1 → score y ≤ 64) := by
    intro y
    have hs := det_mul_add_rank1 (leftM y) (rightM y)
    have heq : score y = (Finset.univ.filter (fun p : X × X =>
        p.2 ≠ 0 ∧ p.2.det = 0 ∧ (leftM y * p.1 + rightM y).det ≠ (leftM y * (p.1 + p.2) + rightM y).det)).card := by
      exact congrArg Finset.card (Finset.ext fun ⟨x, Z⟩ => by simp [score, val, R1, and_assoc])
    rw [heq]; exact hs

  have hP1 : ∀ q : Nat, ∀ f : Fin q → Y, meets A q d f → 2 * d ≤ q := by
    intro q f hm
    have h1 := hdc q f hm
    have h2 : ∑ j : Fin q, score (f j) ≤ ∑ _j : Fin q, 72 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hd : (leftM (f j)).det = 1
      · rw [(hscore_spec (f j)).1 hd]
      · exact le_trans ((hscore_spec (f j)).2 hd) (by omega)
    simp at h2
    omega

  have hP2 : ∀ f : Fin (2 * d) → Y,
      meets A (2 * d) d f ↔
        (∀ j, (leftM (f j)).det = 1) ∧ ∀ S T : X, multiplicity d f S = multiplicity d f T := by
    intro f
    constructor
    · intro hm
      have h1 := hdc (2 * d) f hm
      have hdet : ∀ j, (leftM (f j)).det = 1 := by
        intro j0
        by_contra hne
        have hpos : 0 < 2 * d := Fin.pos j0
        have hlt : score (f j0) ≤ 64 := (hscore_spec (f j0)).2 hne
        have hsum_le : ∑ j : Fin (2 * d), score (f j) ≤ 72 * (2 * d) - 8 := by
          have hall : ∀ j : Fin (2 * d), score (f j) ≤ if j = j0 then 64 else 72 := by
            intro j
            split_ifs with hj
            · subst hj; exact hlt
            · by_cases hdj : (leftM (f j)).det = 1
              · rw [(hscore_spec (f j)).1 hdj]
              · exact le_trans ((hscore_spec (f j)).2 hdj) (by omega)
          have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hall j
          have hrhs : ∑ j : Fin (2 * d), (if j = j0 then (64 : Nat) else 72) = 72 * (2 * d) - 8 := by
            have := Finset.add_sum_erase Finset.univ (fun j : Fin (2 * d) => if j = j0 then (64 : Nat) else 72) (Finset.mem_univ j0)
            rw [← this]
            simp only [↓reduceIte]
            have hrest : ∑ j ∈ Finset.univ.erase j0, (if j = j0 then (64 : Nat) else 72) = (2 * d - 1) * 72 := by
              have hc : ∀ j ∈ Finset.univ.erase j0, (if j = j0 then (64 : Nat) else 72) = 72 := by
                intro j hj; rw [ite_eq_right (Finset.mem_erase.1 hj).1]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
              rfl
            rw [hrest]
            omega
          omega
        omega
      refine ⟨hdet, ?_⟩

      let Sj : Fin (2 * d) → X := fun j => adj2 (leftM (f j)) * rightM (f j)
      have hSj_iff : ∀ j S, leftM (f j) * S = rightM (f j) ↔ Sj j = S := by
        intro j S
        constructor
        · intro heq; dsimp [Sj]; rw [← heq, ← Matrix.mul_assoc, adj2_mul_eq_one (hdet j), Matrix.one_mul]
        · rintro rfl; dsimp [Sj]; rw [← Matrix.mul_assoc, mul_adj2_eq_one (hdet j), Matrix.one_mul]
      have hval_S : ∀ x j, val x (f j) = (x + Sj j).det := by
        intro x j
        unfold val
        have hLS : leftM (f j) * Sj j = rightM (f j) := (hSj_iff j (Sj j)).2 rfl
        rw [← hLS, ← Matrix.mul_add, Matrix.det_mul, hdet j, one_mul]
      have hm_sum : ∑ S : X, multiplicity d f S = 2 * d := by
        have h1 : ∀ S : X, multiplicity d f S = (Finset.univ.filter (fun j => Sj j = S)).card := fun S =>
          congrArg Finset.card (Finset.ext fun j => by simp [multiplicity, hSj_iff j S])
        simp_rw [h1]
        have := Finset.card_eq_sum_card_fiberwise (f := Sj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa using this.symm

      have hfourier : ∀ Z : X, Z ≠ 0 →
          ∑ S : X, (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1) = 0 := by
        intro Z hZ
        rw [hmeets_iff] at hm

        have hex : ∀ c : F, ∃ x : X, Bform Z x = c := by
          intro c
          have hpos : 0 < (Finset.univ.filter (fun x : X => Bform Z x = c)).card := by
            rw [Bform_card_eq_eight hZ c]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
          exact ⟨x, (Finset.mem_filter.1 hx).2⟩
        have hdis : ∀ x : X,
            (Finset.univ.filter (fun j => val x (f j) ≠ val (x + Z) (f j))).card =
            ∑ S ∈ Finset.univ.filter (fun S : X => Z.det + Bform Z x + Bform Z S = 1), multiplicity d f S := by
          intro x
          have hpred : ∀ j : Fin (2 * d),
              (val x (f j) ≠ val (x + Z) (f j)) ↔ Z.det + Bform Z x + Bform Z (Sj j) = 1 := by
            intro j
            rw [hval_S x j, hval_S (x + Z) j]
            have hadd : x + Z + Sj j = (x + Sj j) + Z := by abel
            rw [hadd, det_add_eq (x + Sj j) Z, Bform_add_right]
            have : ∀ a b c e : F, a ≠ a + b + (c + e) ↔ b + c + e = 1 := by
              intro a b c e
              rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
              rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases e with rfl | rfl <;> decide
            exact this _ _ _ _
          simp_rw [hpred]
          have hfib := Finset.card_eq_sum_card_fiberwise (f := Sj)
            (s := Finset.univ.filter (fun j => Z.det + Bform Z x + Bform Z (Sj j) = 1))
            (t := Finset.univ.filter (fun S : X => Z.det + Bform Z x + Bform Z S = 1))
            (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩)
          rw [hfib]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hS' := (Finset.mem_filter.1 hS).2
          refine congrArg Finset.card (Finset.ext fun j => ?_)
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, hSj_iff j S]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨hS', rfl⟩
        obtain ⟨x0, hx0⟩ := hex Z.det
        obtain ⟨x1, hx1⟩ := hex (Z.det + 1)
        have hne0 : x0 ≠ x0 + Z := fun h => hZ (by simpa using (add_left_cancel (a := x0) (by simpa using h.symm)))
        have hne1 : x1 ≠ x1 + Z := fun h => hZ (by simpa using (add_left_cancel (a := x1) (by simpa using h.symm)))
        have hd0 := hm x0 (x0 + Z) hne0
        have hd1 := hm x1 (x1 + Z) hne1
        rw [hdis x0] at hd0
        rw [hdis x1] at hd1
        have hsum0 : Z.det + Bform Z x0 = 0 := by rw [hx0, zmod2_add_self]
        have hsum1 : Z.det + Bform Z x1 = 1 := by rw [hx1, ← add_assoc, zmod2_add_self, zero_add]
        have hF1 : Finset.univ.filter (fun S : X => Z.det + Bform Z x0 + Bform Z S = 1) =
            Finset.univ.filter (fun S : X => Bform Z S = 1) := by
          ext S; simp [hsum0]
        have hF0 : Finset.univ.filter (fun S : X => Z.det + Bform Z x1 + Bform Z S = 1) =
            Finset.univ.filter (fun S : X => Bform Z S = 0) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum1]
          have : ∀ a : F, 1 + a = 1 ↔ a = 0 := fun a => by rcases zmod2_cases a with rfl | rfl <;> decide
          exact this _
        rw [hF1] at hd0; rw [hF0] at hd1
        have hpart : (∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 0), multiplicity d f S) +
            (∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1), multiplicity d f S) = 2 * d := by
          rw [← hm_sum]
          have hdisj : Disjoint (Finset.univ.filter (fun S : X => Bform Z S = 0))
              (Finset.univ.filter (fun S : X => Bform Z S = 1)) := by
            refine Finset.disjoint_left.2 fun S h1 h2 => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h1] at h2; exact absurd h2 (by decide)
          have hunion : Finset.univ.filter (fun S : X => Bform Z S = 0) ∪
              Finset.univ.filter (fun S : X => Bform Z S = 1) = Finset.univ := by
            ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases h0 : Bform Z S = 0
            · exact Or.inl h0
            · exact Or.inr (zmod2_eq_one_of_ne_zero h0)
          rw [← Finset.sum_union hdisj, hunion]
        have heq01 : ∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 0), multiplicity d f S =
            ∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1), multiplicity d f S := by omega
        have hsplit : ∑ S : X, (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1) =
            ((∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 0), multiplicity d f S : Nat) : Int) -
            ((∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1), multiplicity d f S : Nat) : Int) := by
          have hdisj : Disjoint (Finset.univ.filter (fun S : X => Bform Z S = 0))
              (Finset.univ.filter (fun S : X => Bform Z S = 1)) := by
            refine Finset.disjoint_left.2 fun S h1 h2 => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h1] at h2; exact absurd h2 (by decide)
          have hunion : Finset.univ.filter (fun S : X => Bform Z S = 0) ∪
              Finset.univ.filter (fun S : X => Bform Z S = 1) = Finset.univ := by
            ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases h0 : Bform Z S = 0
            · exact Or.inl h0
            · exact Or.inr (zmod2_eq_one_of_ne_zero h0)
          conv_lhs => rw [← hunion, Finset.sum_union hdisj]
          have hA : ∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 0),
              (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1) =
              ((∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 0), multiplicity d f S : Nat) : Int) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            have h0 := (Finset.mem_filter.1 hS).2; simp [h0]
          have hB : ∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1),
              (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1) =
              -((∑ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1), multiplicity d f S : Nat) : Int) := by
            rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            have h1 := (Finset.mem_filter.1 hS).2
            have hne : Bform Z S ≠ 0 := by rw [h1]; decide
            simp [hne]
          rw [hA, hB]; ring
        rw [hsplit, heq01, sub_self]

      have hinv : ∀ T : X, 16 * multiplicity d f T = 2 * d := by
        intro T
        have hLHS : ∑ Z : X, (if Bform Z T = 0 then (1 : Int) else -1) *
            (∑ S : X, (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1)) = (2 * d : Int) := by
          rw [Finset.sum_eq_single (0 : X)]
          · simp [Bform_zero, ← Nat.cast_sum, hm_sum]
          · intro Z _ hZ0; rw [hfourier Z hZ0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hRHS : ∑ Z : X, (if Bform Z T = 0 then (1 : Int) else -1) *
            (∑ S : X, (multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1)) =
            16 * (multiplicity d f T : Int) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ S : X,
              ∑ Z : X, (if Bform Z T = 0 then (1 : Int) else -1) *
                ((multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1)) =
              (multiplicity d f S : Int) * (if T + S = 0 then 16 else 0) := by
            intro S
            rw [← sum_walsh_Bform (T + S), Finset.mul_sum]
            refine Finset.sum_congr rfl fun Z _ => ?_
            rw [Bform_add_right]
            have : ∀ a b : F, (if a = 0 then (1 : Int) else -1) * (if b = 0 then 1 else -1) =
                if a + b = 0 then 1 else -1 := fun a b => by
              rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
            calc (if Bform Z T = 0 then (1 : Int) else -1) * ((multiplicity d f S : Int) * (if Bform Z S = 0 then 1 else -1))
                = (multiplicity d f S : Int) * ((if Bform Z T = 0 then 1 else -1) * (if Bform Z S = 0 then 1 else -1)) := by ring
              _ = (multiplicity d f S : Int) * (if Bform Z T + Bform Z S = 0 then 1 else -1) := by rw [this]
          simp_rw [hinner]
          rw [Finset.sum_eq_single T]
          · have hTT : T + T = 0 := by ext i j; simp [zmod2_add_self]
            simp [hTT]; ring
          · intro S _ hST
            have hne : T + S ≠ 0 := by
              intro h0
              have hTT : T + T = 0 := by ext i j; simp [zmod2_add_self]
              apply hST
              calc S = 0 + S := (zero_add S).symm
                _ = (T + T) + S := by rw [hTT]
                _ = T + (T + S) := add_assoc T T S
                _ = T + 0 := by rw [h0]
                _ = T := add_zero T
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hEq : 16 * (multiplicity d f T : Int) = (2 * d : Int) := hRHS.symm.trans hLHS
        omega
      intro S T
      have hS := hinv S; have hT := hinv T; omega
    ·
      rintro ⟨hdet, hconst⟩
      rw [hmeets_iff]
      let Sj : Fin (2 * d) → X := fun j => adj2 (leftM (f j)) * rightM (f j)
      have hSj_iff : ∀ j S, leftM (f j) * S = rightM (f j) ↔ Sj j = S := by
        intro j S
        constructor
        · intro heq; dsimp [Sj]; rw [← heq, ← Matrix.mul_assoc, adj2_mul_eq_one (hdet j), Matrix.one_mul]
        · rintro rfl; dsimp [Sj]; rw [← Matrix.mul_assoc, mul_adj2_eq_one (hdet j), Matrix.one_mul]
      have hval_S : ∀ x j, val x (f j) = (x + Sj j).det := by
        intro x j; unfold val
        have hLS : leftM (f j) * Sj j = rightM (f j) := (hSj_iff j (Sj j)).2 rfl
        rw [← hLS, ← Matrix.mul_add, Matrix.det_mul, hdet j, one_mul]
      let k := multiplicity d f 0
      have hk : ∀ S : X, multiplicity d f S = k := fun S => hconst S 0
      have hm_sum : 16 * k = 2 * d := by
        have h1 : ∀ S : X, multiplicity d f S = (Finset.univ.filter (fun j => Sj j = S)).card := fun S =>
          congrArg Finset.card (Finset.ext fun j => by simp [hSj_iff j S])
        have htot := Finset.card_eq_sum_card_fiberwise (f := Sj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        rw [htot]
        simp_rw [← h1, hk, Finset.sum_const, Finset.card_univ, card_X]
        rfl
      intro x z hne
      let Z := x + z
      have hZ : Z ≠ 0 := by
        intro h0; apply hne
        have hxx : x + x = 0 := by ext i j; simp [zmod2_add_self]
        calc x = x + 0 := (add_zero x).symm
          _ = x + (x + z) := congrArg (x + ·) h0.symm
          _ = (x + x) + z := (add_assoc x x z).symm
          _ = z := by rw [hxx, zero_add]
      have hz_eq : z = x + Z := by
        dsimp [Z]
        have hxx : x + x = 0 := by ext i j; simp [zmod2_add_self]
        rw [← add_assoc, hxx, zero_add]
      rw [hz_eq]
      have hpred : ∀ j : Fin (2 * d),
          (val x (f j) ≠ val (x + Z) (f j)) ↔ Bform Z (Sj j) = 1 + Z.det + Bform Z x := by
        intro j
        rw [hval_S x j, hval_S (x + Z) j]
        have hadd : x + Z + Sj j = (x + Sj j) + Z := by abel
        rw [hadd, det_add_eq (x + Sj j) Z, Bform_add_right]
        have : ∀ a b c e : F, a ≠ a + b + (c + e) ↔ e = 1 + b + c := by
          intro a b c e
          rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
          rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases e with rfl | rfl <;> decide
        exact this _ _ _ _
      simp_rw [hpred]
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Sj)
        (s := Finset.univ.filter (fun j => Bform Z (Sj j) = 1 + Z.det + Bform Z x))
        (t := Finset.univ.filter (fun S : X => Bform Z S = 1 + Z.det + Bform Z x))
        (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩)
      rw [hfib]
      have hterm : ∀ S ∈ Finset.univ.filter (fun S : X => Bform Z S = 1 + Z.det + Bform Z x),
          (Finset.filter (fun j => Sj j = S) (Finset.filter (fun j => Bform Z (Sj j) = 1 + Z.det + Bform Z x) Finset.univ)).card = k := by
        intro S hS
        rw [← hk S]
        have hS' := (Finset.mem_filter.1 hS).2
        refine congrArg Finset.card (Finset.ext fun j => ?_)
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hSj_iff j S]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨hS', rfl⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Bform_card_eq_eight hZ _]
      dsimp; omega

  have hP3 : (∃ f : Fin (2 * d) → Y, meets A (2 * d) d f) ↔ 8 ∣ d := by
    constructor
    · rintro ⟨f, hm⟩
      obtain ⟨hdet, hconst⟩ := (hP2 f).1 hm
      let Sj : Fin (2 * d) → X := fun j => adj2 (leftM (f j)) * rightM (f j)
      have hSj_iff : ∀ j S, leftM (f j) * S = rightM (f j) ↔ Sj j = S := by
        intro j S
        constructor
        · intro heq; dsimp [Sj]; rw [← heq, ← Matrix.mul_assoc, adj2_mul_eq_one (hdet j), Matrix.one_mul]
        · rintro rfl; dsimp [Sj]; rw [← Matrix.mul_assoc, mul_adj2_eq_one (hdet j), Matrix.one_mul]
      have h1 : ∀ S : X, multiplicity d f S = (Finset.univ.filter (fun j => Sj j = S)).card := fun S =>
        congrArg Finset.card (Finset.ext fun j => by simp [hSj_iff j S])
      have htot := Finset.card_eq_sum_card_fiberwise (f := Sj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hsum : 16 * multiplicity d f 0 = 2 * d := by
        rw [htot]
        simp_rw [← h1, fun S => hconst S 0, Finset.sum_const, Finset.card_univ, card_X]
        rfl
      exact ⟨multiplicity d f 0, by omega⟩
    · rintro ⟨k, rfl⟩
      let eX : Fin 16 ≃ X := (Fintype.equivFinOfCardEq card_X).symm
      let mkY : X → Y := fun S => Matrix.of fun i j =>
        match j with
        | Sum.inl c => (1 : X) i c
        | Sum.inr c => S i c
      let f : Fin (2 * (8 * k)) → Y := fun j => mkY (eX ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩)
      refine ⟨f, (hP2 f).2 ⟨?_, ?_⟩⟩
      · intro j
        have hL : leftM (f j) = 1 := by ext a b; rfl
        rw [hL, Matrix.det_one]
      · have hmult : ∀ S : X, multiplicity (8 * k) f S = k := by
          intro S
          unfold multiplicity
          have hL : ∀ j, leftM (f j) = 1 := fun j => by ext a b; rfl
          have hR : ∀ j, rightM (f j) = eX ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩ := fun j => by ext a b; rfl
          simp_rw [hL, Matrix.one_mul, hR]
          let idx := eX.symm S
          have hiff : ∀ j : Fin (2 * (8 * k)),
              eX ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩ = S ↔ j.val % 16 = idx.val := by
            intro j
            constructor
            · intro h
              have := congrArg eX.symm h
              simp only [Equiv.symm_apply_apply] at this
              exact congrArg Fin.val this
            · intro h
              have hfin : (⟨j.val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = idx := Fin.ext h
              rw [hfin]; exact eX.apply_symm_apply S
          have heq : (Finset.univ.filter (fun j : Fin (2 * (8 * k)) =>
              S = eX ⟨j.val % 16, Nat.mod_lt _ (by omega)⟩)).card =
              (Finset.univ.filter (fun j : Fin (2 * (8 * k)) => j.val % 16 = idx.val)).card :=
            congrArg Finset.card (Finset.ext fun j => by
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              exact eq_comm.trans (hiff j))
          rw [heq]
          trans (Finset.univ : Finset (Fin k)).card
          swap
          · simp
          refine Finset.card_bij (fun (j : Fin (2 * (8 * k))) _ => (⟨j.val / 16, by omega⟩ : Fin k)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 h1 j2 h2 heq
            have hm1 := (Finset.mem_filter.1 h1).2
            have hm2 := (Finset.mem_filter.1 h2).2
            have hd : j1.val / 16 = j2.val / 16 := congrArg Fin.val heq
            apply Fin.ext; omega
          · intro q _
            refine ⟨⟨16 * q.val + idx.val, by have := q.isLt; have := idx.isLt; omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hlt := idx.isLt
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
            · apply Fin.ext
              have hlt := idx.isLt
              dsimp only
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
        intro S T; rw [hmult S, hmult T]
  exact ⟨hP1, hP2, hP3⟩

theorem main :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin 2
  let J := I ⊕ I
  let F := ZMod 2
  let X := Matrix I I F
  let Y := Matrix I J F
  let left := fun (y : Y) => Matrix.of (fun i j : I => y i (Sum.inl j))
  let right := fun (y : Y) => Matrix.of (fun i j : I => y i (Sum.inr j))
  ∀ A : X, A.det = 1 →
    let obs := fun (x : X) (y : Y) =>
      let B := Matrix.fromBlocks A x (left y) (right y)
      ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i, B i (π i) ≠ 0)).card : F)
    let meets := fun (q d : Nat) (f : Fin q → Y) =>
      ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => obs x (f j) ≠ obs z (f j))).card
    ∀ d : Nat,
      (∀ q : Nat, ∀ f : Fin q → Y, meets q d f → 2*d ≤ q) ∧
      (∀ f : Fin (2*d) → Y,
        let multiplicity := fun (S : X) =>
          (Finset.univ.filter (fun j => left (f j) * S = right (f j))).card
        (meets (2*d) d f ↔
          (∀ j, (left (f j)).det = 1) ∧ ∀ S T : X, multiplicity S = multiplicity T)) ∧
      ((∃ f : Fin (2*d) → Y, meets (2*d) d f) ↔ 8 ∣ d) := by
  intro I J F X Y left right A hA obs meets d
  have hmf : ∀ {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α},
      a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := fun {_ _ d _ _} => @Finset.mem_filter _ _ d _ _
  have hdet_eq : ∀ M : X,
      @Matrix.det I (fun a b => Classical.propDecidable (a = b)) (Fin.fintype 2) F (ZMod.commRing 2) M =
      @Matrix.det I (instDecidableEqFin 2) (Fin.fintype 2) F (ZMod.commRing 2) M := fun M => by
    congr 1
  have hobs_eq : ∀ x y, obs x y = L_lib_2825_aux.obs A x y := fun x y => by
    dsimp only [obs, L_lib_2825_aux.obs]
    exact congrArg (fun n : Nat => (n : F))
      (congrArg Finset.card (Finset.ext fun π => by
        rw [hmf, hmf]
        simp only [Finset.mem_univ, true_and, left, right, leftM, rightM]
        exact Iff.rfl))
  have hmeets_eq : ∀ q (f : Fin q → Y), meets q d f ↔ L_lib_2825_aux.meets A q d f := fun q f => by
    dsimp only [meets, L_lib_2825_aux.meets]
    refine forall_congr' fun x => forall_congr' fun z => imp_congr_right fun _ => ?_
    exact iff_of_eq (congrArg (d ≤ ·) (congrArg Finset.card (Finset.ext fun j => by
      rw [hmf, hmf]; simp only [Finset.mem_univ, true_and, hobs_eq])))
  have hA' : @Matrix.det L_lib_2825_aux.I (instDecidableEqFin 2) (Fin.fintype 2) L_lib_2825_aux.F (ZMod.commRing 2) A = 1 :=
    (hdet_eq A).symm.trans hA
  obtain ⟨h1, h2, h3⟩ := main_for_A A hA' d
  refine ⟨fun q f hm => h1 q f ((hmeets_eq q f).1 hm), ?_, ?_⟩
  · intro f
    dsimp only
    refine Iff.trans (hmeets_eq (2 * d) f) (Iff.trans (h2 f) (and_congr ?_ ?_))
    · refine forall_congr' fun j => ?_
      exact iff_of_eq (congrArg (· = 1) (hdet_eq (left (f j))).symm)
    · refine forall_congr' fun S => forall_congr' fun T => ?_
      refine iff_of_eq (congrArg₂ Eq ?_ ?_) <;>
        exact congrArg Finset.card (Finset.ext fun j => by
          rw [hmf, hmf]; simp only [Finset.mem_univ, true_and, left, right, leftM, rightM]; exact Iff.rfl)
  · simp_rw [hmeets_eq (2 * d)]
    exact h3

end PEqualNP.Outside.L_lib_2825_aux

theorem PEqualNP.Outside.L_lib_2825 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let I := Fin 2
let J := I ⊕ I
let F := ZMod 2
let X := Matrix I I F
let Y := Matrix I J F
let left := fun (y : Y) => Matrix.of (fun i j : I => y i (Sum.inl j))
let right := fun (y : Y) => Matrix.of (fun i j : I => y i (Sum.inr j))
∀ A : X, A.det = 1 →
  let obs := fun (x : X) (y : Y) =>
    let B := Matrix.fromBlocks A x (left y) (right y)
    ((Finset.univ.filter (fun π : Equiv.Perm J => ∀ i, B i (π i) ≠ 0)).card : F)
  let meets := fun (q d : Nat) (f : Fin q → Y) =>
    ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => obs x (f j) ≠ obs z (f j))).card
  ∀ d : Nat,
    (∀ q : Nat, ∀ f : Fin q → Y, meets q d f → 2*d ≤ q) ∧
    (∀ f : Fin (2*d) → Y,
      let multiplicity := fun (S : X) =>
        (Finset.univ.filter (fun j => left (f j) * S = right (f j))).card
      (meets (2*d) d f ↔
        (∀ j, (left (f j)).det = 1) ∧ ∀ S T : X, multiplicity S = multiplicity T)) ∧
    ((∃ f : Fin (2*d) → Y, meets (2*d) d f) ↔ 8 ∣ d) :=
  PEqualNP.Outside.L_lib_2825_aux.main
