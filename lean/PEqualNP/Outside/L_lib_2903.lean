import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2903

abbrev X := Matrix (Fin 2) (Fin 2) (ZMod 2)
abbrev Y := Matrix (Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2)

abbrev lft (y : Y) : X := Matrix.of (fun i j => y i (Sum.inl j))
abbrev rgt (y : Y) : X := Matrix.of (fun i j => y i (Sum.inr j))

theorem z2add (t : ZMod 2) : t + t = 0 := by revert t; decide
theorem z2neg (t : ZMod 2) : -t = t := by revert t; decide
theorem z2ne (t : ZMod 2) (h : t ≠ 0) : t = 1 := by revert t h; decide
theorem two_zero (M : X) : M + M = 0 := by ext i j; exact z2add _
theorem neg_self (M : X) : -M = M := by ext i j; exact z2neg _

/-! ## The permutation count is the determinant, and the block determinant -/

theorem permCount (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))
    (ft : Fintype (Equiv.Perm (Fin 2 ⊕ Fin 2)))
    (inst : DecidablePred (fun π : Equiv.Perm (Fin 2 ⊕ Fin 2) => ∀ i, B i (π i) ≠ 0)) :
    (((@Finset.filter _ (fun π : Equiv.Perm (Fin 2 ⊕ Fin 2) => ∀ i, B i (π i) ≠ 0) inst (@Finset.univ _ ft)).card : ℕ) : ZMod 2)
      = B.det := by
  obtain rfl : ft = Equiv.instFintype := Subsingleton.elim _ _
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hs : (Equiv.Perm.sign σ : ℤ) = 1 ∨ (Equiv.Perm.sign σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hsg : (Equiv.Perm.sign σ) • (∏ i, (Matrix.transpose B) (σ i) i) = ∏ i, (Matrix.transpose B) (σ i) i := by
    rw [Units.smul_def]
    rcases hs with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul]; exact z2neg _
  rw [hsg]
  simp only [Matrix.transpose_apply]
  by_cases h : ∀ i, B i (σ i) ≠ 0
  · rw [if_pos h]; exact (Finset.prod_eq_one (fun i _ => z2ne _ (h i))).symm
  · rw [if_neg h]
    simp only [not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

theorem detBlocks (A x L R : X) (hA : A.det = 1) :
    (Matrix.fromBlocks A x L R).det = (R - L * A⁻¹ * x).det := by
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hi : Invertible A := Matrix.invertibleOfIsUnitDet A hu
  rw [Matrix.det_fromBlocks₁₁, hA, one_mul, Matrix.invOf_eq_nonsing_inv]

theorem key (A x L R S : X) :
    R - L * A⁻¹ * x = (R + L * S) + L * (A⁻¹ * x + S) := by
  calc R - L * A⁻¹ * x = R + L * (A⁻¹ * x) := by rw [sub_eq_add_neg, neg_self, Matrix.mul_assoc]
    _ = R + L * (A⁻¹ * x) + (L * S + L * S) := by rw [two_zero, add_zero]
    _ = _ := by rw [mul_add]; abel

/-! ## The change of variables y ↦ (L, R + L S) -/

def phi (S : X) (y : Y) : Y :=
  Matrix.of (fun i j => Sum.elim (fun k => lft y i k) (fun k => (rgt y + lft y * S) i k) j)

theorem lft_phi (S : X) (y : Y) : lft (phi S y) = lft y := by ext i j; rfl
theorem rgt_phi (S : X) (y : Y) : rgt (phi S y) = rgt y + lft y * S := by ext i j; rfl
theorem phi_phi (S : X) (y : Y) : phi S (phi S y) = y := by
  ext i j
  cases j with
  | inl k => rfl
  | inr k =>
    show (rgt (phi S y) + lft (phi S y) * S) i k = y i (Sum.inr k)
    rw [rgt_phi, lft_phi, add_assoc, two_zero, add_zero]; rfl

/-! ## The reading at A = 1, S = 0, as a polynomial in the entries -/

def obsP (x : X) (y : Y) : ZMod 2 :=
  (y 0 (Sum.inr 0) + (y 0 (Sum.inl 0) * x 0 0 + y 0 (Sum.inl 1) * x 1 0)) *
      (y 1 (Sum.inr 1) + (y 1 (Sum.inl 0) * x 0 1 + y 1 (Sum.inl 1) * x 1 1))
    - (y 0 (Sum.inr 1) + (y 0 (Sum.inl 0) * x 0 1 + y 0 (Sum.inl 1) * x 1 1)) *
      (y 1 (Sum.inr 0) + (y 1 (Sum.inl 0) * x 0 0 + y 1 (Sum.inl 1) * x 1 0))

theorem obsP_eq (x : X) (y : Y) : (rgt y + lft y * x).det = obsP x y := by
  simp [obsP, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, lft, rgt]

abbrev matchP (y : Y) : Prop :=
  y 0 (Sum.inl 0) * y 1 (Sum.inl 1) - y 0 (Sum.inl 1) * y 1 (Sum.inl 0) = 1 ∧ rgt y = 0

theorem det_lft (y : Y) : (lft y).det = y 0 (Sum.inl 0) * y 1 (Sum.inl 1) - y 0 (Sum.inl 1) * y 1 (Sum.inl 0) := by
  simp [Matrix.det_fin_two, lft]

/-- The reading of the statement, reduced. -/
theorem obs_red (A x S : X) (y : Y) (hA : A.det = 1)
    (ft : Fintype (Equiv.Perm (Fin 2 ⊕ Fin 2)))
    (inst : DecidablePred (fun π : Equiv.Perm (Fin 2 ⊕ Fin 2) =>
      ∀ i, (Matrix.fromBlocks A x (lft y) (rgt y)) i (π i) ≠ 0)) :
    (((@Finset.filter _ (fun π : Equiv.Perm (Fin 2 ⊕ Fin 2) =>
      ∀ i, (Matrix.fromBlocks A x (lft y) (rgt y)) i (π i) ≠ 0) inst (@Finset.univ _ ft)).card : ℕ) : ZMod 2)
      = obsP (A⁻¹ * x + S) (phi S y) := by
  rw [permCount, detBlocks _ _ _ _ hA, key A x (lft y) (rgt y) S, ← obsP_eq, lft_phi, rgt_phi]

theorem match_phi (S : X) (y : Y) :
    matchP (phi S y) ↔ (lft y).det = 1 ∧ lft y * S = rgt y := by
  unfold matchP
  rw [← det_lft, lft_phi, rgt_phi]
  have : ∀ M N : X, M + N = 0 ↔ N = M := by
    intro M N; constructor
    · intro h; have := congrArg (· + N) h; simp only [zero_add, add_assoc, two_zero, add_zero] at this; exact this.symm
    · intro h; rw [h, two_zero]
  rw [this]

/-! ## Certificates (found by a search program, checked here by evaluation) -/

def mkY (a b c d e f g h : ZMod 2) : Y :=
  Matrix.of (fun i j => Sum.elim (fun k => (!![a, b; c, d] : X) i k) (fun k => (!![e, f; g, h] : X) i k) j)

theorem y_eta (y : Y) : y = mkY (y 0 (Sum.inl 0)) (y 0 (Sum.inl 1)) (y 1 (Sum.inl 0)) (y 1 (Sum.inl 1))
    (y 0 (Sum.inr 0)) (y 0 (Sum.inr 1)) (y 1 (Sum.inr 0)) (y 1 (Sum.inr 1)) := by
  ext i j
  fin_cases i <;> rcases j with k | k <;> fin_cases k <;> rfl

def P0L : List (X × X) := [(!![0, 1; 1, 0], !![0, 1; 1, 1]), (!![0, 1; 1, 0], !![1, 0; 0, 0]), (!![0, 1; 1, 0], !![1, 0; 0, 1]), (!![0, 1; 1, 0], !![1, 0; 1, 0]), (!![0, 1; 1, 0], !![1, 0; 1, 0]), (!![0, 1; 1, 0], !![1, 1; 0, 0]), (!![0, 1; 1, 0], !![1, 1; 0, 0]), (!![0, 1; 1, 0], !![1, 1; 1, 0]), (!![0, 1; 1, 0], !![1, 1; 1, 1]), (!![0, 1; 1, 1], !![1, 0; 0, 0]), (!![0, 1; 1, 1], !![1, 0; 0, 0]), (!![0, 1; 1, 1], !![1, 0; 1, 0]), (!![0, 1; 1, 1], !![1, 0; 1, 1]), (!![0, 1; 1, 1], !![1, 1; 0, 0]), (!![0, 1; 1, 1], !![1, 1; 0, 1]), (!![0, 1; 1, 1], !![1, 1; 1, 1]), (!![0, 1; 1, 1], !![1, 1; 1, 1]), (!![1, 0; 0, 1], !![1, 0; 1, 0]), (!![1, 0; 0, 1], !![1, 0; 1, 0]), (!![1, 0; 0, 1], !![1, 0; 1, 1]), (!![1, 0; 0, 1], !![1, 1; 0, 0]), (!![1, 0; 0, 1], !![1, 1; 0, 0]), (!![1, 0; 0, 1], !![1, 1; 0, 1]), (!![1, 0; 0, 1], !![1, 1; 1, 1]), (!![1, 0; 1, 1], !![1, 1; 0, 0]), (!![1, 0; 1, 1], !![1, 1; 1, 0]), (!![1, 0; 1, 1], !![1, 1; 1, 1]), (!![1, 0; 1, 1], !![1, 1; 1, 1]), (!![1, 1; 0, 1], !![1, 1; 1, 0]), (!![1, 1; 0, 1], !![1, 1; 1, 1]), (!![1, 1; 0, 1], !![1, 1; 1, 1]), (!![1, 1; 1, 0], !![1, 1; 1, 1]), (!![1, 1; 1, 0], !![1, 1; 1, 1])]
def P0 (k : Fin 33) : X × X := P0L.getD k.val (0, 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem P0_ne : ∀ k : Fin 33, (P0 k).1 ≠ (P0 k).2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkL : ∀ a b c d e f g h : ZMod 2,
    (Finset.univ.filter (fun k : Fin 33 => obsP (P0 k).1 (mkY a b c d e f g h) ≠ obsP (P0 k).2 (mkY a b c d e f g h))).card
      ≤ 16 + 8 * (if matchP (mkY a b c d e f g h) then 1 else 0) := by decide +kernel

theorem chk (y : Y) :
    (Finset.univ.filter (fun k : Fin 33 => obsP (P0 k).1 y ≠ obsP (P0 k).2 y)).card
      ≤ 16 + 8 * (if matchP y then 1 else 0) := by
  rw [y_eta y]; exact chkL _ _ _ _ _ _ _ _

def B16 : List Y := [mkY 1 1 1 0 0 0 0 0, mkY 1 1 1 0 0 0 0 1, mkY 1 1 1 0 0 0 1 0, mkY 1 1 1 0 0 0 1 1, mkY 1 1 1 0 0 1 0 0, mkY 1 1 1 0 0 1 0 1, mkY 1 1 1 0 0 1 1 0, mkY 1 1 1 0 0 1 1 1, mkY 1 1 1 0 1 0 0 0, mkY 1 1 1 0 1 0 0 1, mkY 1 1 1 0 1 0 1 0, mkY 1 1 1 0 1 0 1 1, mkY 1 1 1 0 1 1 0 0, mkY 1 1 1 0 1 1 0 1, mkY 1 1 1 0 1 1 1 0, mkY 1 1 1 0 1 1 1 1]
def B33 : List Y := [mkY 0 1 0 1 1 0 0 0, mkY 0 1 0 1 1 0 0 1, mkY 0 1 0 1 1 0 1 1, mkY 1 0 1 0 1 0 0 0, mkY 1 0 1 0 1 0 0 1, mkY 1 0 1 0 1 0 1 1, mkY 1 1 0 1 0 0 0 1, mkY 1 1 0 1 0 0 0 1, mkY 1 1 0 1 0 0 1 0, mkY 1 1 0 1 0 0 1 0, mkY 1 1 0 1 0 0 1 1, mkY 1 1 0 1 0 0 1 1, mkY 1 1 0 1 0 1 0 0, mkY 1 1 0 1 0 1 0 0, mkY 1 1 0 1 0 1 0 1, mkY 1 1 0 1 0 1 0 1, mkY 1 1 0 1 0 1 1 0, mkY 1 1 0 1 0 1 1 1, mkY 1 1 0 1 1 0 0 0, mkY 1 1 0 1 1 0 0 0, mkY 1 1 0 1 1 0 0 1, mkY 1 1 0 1 1 0 1 0, mkY 1 1 0 1 1 0 1 0, mkY 1 1 0 1 1 0 1 1, mkY 1 1 0 1 1 1 0 0, mkY 1 1 0 1 1 1 0 0, mkY 1 1 0 1 1 1 0 1, mkY 1 1 0 1 1 1 1 0, mkY 1 1 0 1 1 1 1 1, mkY 1 1 0 1 1 1 1 1, mkY 1 1 1 1 1 0 0 0, mkY 1 1 1 1 1 0 0 1, mkY 1 1 1 1 1 0 1 1]
def T16 : List (List (ZMod 2)) := [[0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0]]
def T33 : List (List (ZMod 2)) := [[0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1], [1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1], [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1]]
def enc (x : X) : ℕ := (x 0 0).val + 2 * (x 0 1).val + 4 * (x 1 0).val + 8 * (x 1 1).val
def cdiff (l m : List (ZMod 2)) : ℕ := (l.zip m).countP (fun p => decide (p.1 ≠ p.2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tab16 : ∀ a b c d : ZMod 2, B16.map (obsP !![a, b; c, d]) = T16.getD (enc !![a, b; c, d]) [] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tab33 : ∀ a b c d : ZMod 2, B33.map (obsP !![a, b; c, d]) = T33.getD (enc !![a, b; c, d]) [] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair16 : ∀ i j : Fin 16, i ≠ j → 8 ≤ cdiff (T16.getD i []) (T16.getD j []) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair33 : ∀ i j : Fin 16, i ≠ j → 16 ≤ cdiff (T33.getD i []) (T33.getD j []) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enc_lt : ∀ a b c d : ZMod 2, enc !![a, b; c, d] < 16 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem enc_inj : ∀ a b c d a' b' c' d' : ZMod 2, (!![a, b; c, d] : X) ≠ !![a', b'; c', d'] →
    enc !![a, b; c, d] ≠ enc !![a', b'; c', d'] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m16 : B16.countP (fun y => decide (matchP y)) = 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem m33 : B33.countP (fun y => decide (matchP y)) = 0 := by decide +kernel
theorem len16 : B16.length = 16 := by decide
theorem len33 : B33.length = 33 := by decide

/-! ## Counting -/

theorem countP_sep (B : List Y) (x z : X) :
    B.countP (fun y => decide (obsP x y ≠ obsP z y)) = cdiff (B.map (obsP x)) (B.map (obsP z)) := by
  induction B with
  | nil => rfl
  | cons a t ih =>
    simp only [cdiff, List.map_cons, List.zip_cons_cons, List.countP_cons] at ih ⊢
    rw [ih]

theorem d16 (x z : X) (h : x ≠ z) : 8 ≤ B16.countP (fun y => decide (obsP x y ≠ obsP z y)) := by
  rw [countP_sep, Matrix.eta_fin_two x, Matrix.eta_fin_two z, tab16, tab16]
  have hx := enc_lt (x 0 0) (x 0 1) (x 1 0) (x 1 1)
  have hz := enc_lt (z 0 0) (z 0 1) (z 1 0) (z 1 1)
  have hne := enc_inj (x 0 0) (x 0 1) (x 1 0) (x 1 1) (z 0 0) (z 0 1) (z 1 0) (z 1 1)
    (by rw [← Matrix.eta_fin_two x, ← Matrix.eta_fin_two z]; exact h)
  exact pair16 ⟨_, hx⟩ ⟨_, hz⟩ (fun e => hne (congrArg Fin.val e))

theorem d33 (x z : X) (h : x ≠ z) : 16 ≤ B33.countP (fun y => decide (obsP x y ≠ obsP z y)) := by
  rw [countP_sep, Matrix.eta_fin_two x, Matrix.eta_fin_two z, tab33, tab33]
  have hx := enc_lt (x 0 0) (x 0 1) (x 1 0) (x 1 1)
  have hz := enc_lt (z 0 0) (z 0 1) (z 1 0) (z 1 1)
  have hne := enc_inj (x 0 0) (x 0 1) (x 1 0) (x 1 1) (z 0 0) (z 0 1) (z 1 0) (z 1 1)
    (by rw [← Matrix.eta_fin_two x, ← Matrix.eta_fin_two z]; exact h)
  exact pair33 ⟨_, hx⟩ ⟨_, hz⟩ (fun e => hne (congrArg Fin.val e))

theorem card_getD (L : List Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun j : Fin L.length => P (L.getD j.val 0))).card = L.countP (fun y => decide (P y)) := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if P (L.getD i 0) then 1 else 0)]
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, List.countP_cons]
    split_ifs with h1 <;> simp_all

theorem countP_rep (B : List Y) (u : ℕ) (p : Y → Bool) :
    ((List.replicate u B).flatten).countP p = u * B.countP p := by
  induction u with
  | zero => simp
  | succ u ih => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]; ring

theorem len_rep (B : List Y) (u : ℕ) : ((List.replicate u B).flatten).length = u * B.length := by
  induction u with
  | zero => simp
  | succ u ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; ring

/-! ## The two directions at A = 1, S = 0 -/

theorem lower0 (q d : ℕ) (g : Fin q → Y)
    (hm : ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => obsP x (g j) ≠ obsP z (g j))).card) :
    33 * d ≤ 16 * q + 8 * (Finset.univ.filter (fun j => matchP (g j))).card := by
  calc 33 * d = ∑ _k : Fin 33, d := by simp
    _ ≤ ∑ k : Fin 33, (Finset.univ.filter (fun j => obsP (P0 k).1 (g j) ≠ obsP (P0 k).2 (g j))).card :=
        Finset.sum_le_sum (fun k _ => hm _ _ (P0_ne k))
    _ = ∑ j, (Finset.univ.filter (fun k : Fin 33 => obsP (P0 k).1 (g j) ≠ obsP (P0 k).2 (g j))).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ j, (16 + 8 * (if matchP (g j) then 1 else 0)) := Finset.sum_le_sum (fun j _ => chk (g j))
    _ = 16 * q + 8 * (Finset.univ.filter (fun j => matchP (g j))).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter]; simp [mul_comm]

def word (u v : ℕ) : List Y := (List.replicate u B16).flatten ++ (List.replicate v B33).flatten

theorem len_word (u v : ℕ) : (word u v).length = 16 * u + 33 * v := by
  rw [word, List.length_append, len_rep, len_rep, len16, len33]; ring

theorem upper0 (u v : ℕ) : ∃ g : Fin (16 * u + 33 * v) → Y,
    (Finset.univ.filter (fun j => matchP (g j))).card = u ∧
    ∀ x z : X, x ≠ z → 8 * u + 16 * v ≤ (Finset.univ.filter (fun j => obsP x (g j) ≠ obsP z (g j))).card := by
  have hl := len_word u v
  refine ⟨fun j => (word u v).getD j.val 0, ?_, ?_⟩
  · have := card_getD (word u v) matchP
    rw [hl] at this
    rw [this, word, List.countP_append, countP_rep, countP_rep, m16, m33]; ring
  · intro x z h
    have := card_getD (word u v) (fun y => obsP x y ≠ obsP z y)
    rw [hl] at this
    rw [this, word, List.countP_append, countP_rep, countP_rep]
    have h1 := d16 x z h; have h2 := d33 x z h
    nlinarith

/-! ## The statement -/

theorem psi_inj (A S : X) (hA : A.det = 1) (x z : X) (h : A⁻¹ * x + S = A⁻¹ * z + S) : x = z := by
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
  have h1 : A⁻¹ * x = A⁻¹ * z := add_right_cancel h
  have := congrArg (A * ·) h1
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hu, Matrix.one_mul] at this
  exact this

theorem psi_inv (A S x' : X) (hA : A.det = 1) : A⁻¹ * (A * (x' + S)) + S = x' := by
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul, add_assoc, two_zero, add_zero]

end PEqualNP.Outside.L_lib_2903

set_option maxHeartbeats 4000000 in
open PEqualNP.Outside.L_lib_2903 in
theorem PEqualNP.Outside.L_lib_2903 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let freq := fun (q : Nat) (f : Fin q → Y) (S : X) =>
    (Finset.univ.filter (fun j => (left (f j)).det = 1 ∧ left (f j) * S = right (f j))).card
  ∀ S : X,
    (∀ q d : Nat, ∀ f : Fin q → Y, meets q d f → 33*d ≤ 16*q+8*freq q f S) ∧
    (∀ u v : Nat, ∃ f : Fin (16*u+33*v) → Y,
      freq (16*u+33*v) f S = u ∧ meets (16*u+33*v) (8*u+16*v) f) := by
  intro I J F X' Y' left right A hA obs meets freq S
  have hA' : Matrix.det (A : X) = 1 := by convert hA
  have e : ∀ (x : X) (y : Y), obs x y = obsP (A⁻¹ * x + S) (phi S y) := fun x y => obs_red A x S y hA' _ _
  refine ⟨fun q d f hm => ?_, fun u v => ?_⟩
  · -- lower bound: read f through y ↦ phi S y
    have hm' : ∀ x z : X, x ≠ z → d ≤ (Finset.univ.filter (fun j => obsP x (phi S (f j)) ≠ obsP z (phi S (f j)))).card := by
      intro x' z' hxz
      have hne : A * (x' + S) ≠ A * (z' + S) := by
        intro h; apply hxz
        have := congrArg (fun w => A⁻¹ * w + S) h
        simp only [psi_inv A S _ hA'] at this; exact this
      have h0 := hm (A * (x' + S)) (A * (z' + S)) hne
      simp only [e, psi_inv A S _ hA'] at h0
      convert h0 using 1
    have := lower0 q d (fun j => phi S (f j)) hm'
    convert this using 3
    simp only [freq]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [match_phi]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> convert h1 using 2
  · -- construction: read the block word through y ↦ phi S y
    obtain ⟨g, hg1, hg2⟩ := upper0 u v
    refine ⟨fun j => phi S (g j), ?_, ?_⟩
    · simp only [freq]
      refine Eq.trans ?_ hg1
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← phi_phi S (g j), match_phi, phi_phi]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> convert h1 using 2
    · intro x z hxz
      have := hg2 (A⁻¹ * x + S) (A⁻¹ * z + S) (fun h => hxz (psi_inj A S hA' x z h))
      simp only [e, phi_phi]
      convert this using 1
