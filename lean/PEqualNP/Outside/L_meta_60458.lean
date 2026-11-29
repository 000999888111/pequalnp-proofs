import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60458_aux

noncomputable section

abbrev F := ZMod 2
abbrev E4 := Fin 4 → F

private def qDet (v : E4) : F :=
  v 0 + v 3 + v 0 * v 3 + v 1 * v 2

private def bil (x y : E4) : F :=
  x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1

private lemma qDet_add (x y : E4) : qDet (x + y) = qDet x + qDet y + bil x y := by
  unfold qDet bil
  simp only [Pi.add_apply]
  have h2 : ∀ a : F, a + a = 0 := by decide
  have hr : (x 0 + y 0) + (x 3 + y 3) + (x 0 + y 0) * (x 3 + y 3) + (x 1 + y 1) * (x 2 + y 2) =
      (x 0 + x 3 + x 0 * x 3 + x 1 * x 2) + (y 0 + y 3 + y 0 * y 3 + y 1 * y 2) +
      (x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1) := by ring
  exact hr

private lemma bil_add_left (a b c : E4) : bil (a + b) c = bil a c + bil b c := by
  unfold bil; simp only [Pi.add_apply]; ring

private lemma bil_add_right (a b c : E4) : bil a (b + c) = bil a b + bil a c := by
  unfold bil; simp only [Pi.add_apply]; ring

private lemma qDet_sum4 (a b c d : E4) :
    qDet (a + b + c + d) =
      qDet a + qDet b + qDet c + qDet d +
      bil a b + bil a c + bil a d + bil b c + bil b d + bil c d := by
  rw [qDet_add (a + b + c) d, qDet_add (a + b) c, qDet_add a b]
  rw [bil_add_left (a + b) c d, bil_add_left a b d, bil_add_left a b c]
  ring

private lemma zmod2_add_self (a : F) : a + a = 0 := by
  revert a; decide

private lemma zmod2_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

private def wt2 (v : E4) : Bool :=
  let w := (if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 1 else 0) +
           (if v 2 = 1 then 1 else 0) + (if v 3 = 1 then 1 else 0)
  decide (w = 1 ∨ w = 2)

private def W2 : Finset E4 :=
  Finset.univ.filter (fun v => wt2 v = true)

private lemma W2_card : W2.card = 10 := by decide

private lemma W2_ne_zero : ∀ w ∈ W2, w ≠ 0 := by decide

private def s3 : E4 := ![1, 0, 0, 0]
private def s5 : E4 := ![0, 1, 0, 0]
private def s6 : E4 := ![1, 1, 0, 0]
private def s9 : E4 := ![0, 0, 1, 0]
private def s15 : E4 := ![1, 1, 1, 0]
private def s17 : E4 := ![0, 0, 0, 1]

private def S4 : Finset E4 := {s5, s6, s9, s17}

private lemma S4_card : S4.card = 4 := by decide
private lemma S4_ne_zero : ∀ s ∈ S4, s ≠ 0 := by decide
private lemma s3_ne_zero : s3 ≠ 0 := by decide
private lemma s15_ne_zero : s15 ≠ 0 := by decide
private lemma s3_ne_s15 : s3 ≠ s15 := by decide
private lemma s3_not_mem_S4 : s3 ∉ S4 := by decide
private lemma s15_not_mem_S4 : s15 ∉ S4 := by decide

private lemma shift_restrict :
    ∀ v : E4, (∀ s ∈ S4, wt2 (v + s) = true) → v = 0 ∨ v = s3 := by
  decide

private lemma shift_select_false :
    ∀ v : E4, (v = 0 ∨ v = s3) → wt2 (v + s3) = true → v = 0 := by
  decide

private lemma shift_select_true :
    ∀ v : E4, (v = 0 ∨ v = s3) → wt2 (v + s15) = true → v = s3 := by
  decide

private lemma shift_forward :
    ∀ (a : F) (s : E4), s ∈ S4 → wt2 (a • s3 + s) = true := by
  decide

private lemma pin_forward :
    ∀ a : F, wt2 (a • s3 + (if decide (a ≠ 0) then s15 else s3)) = true := by
  decide

private lemma wt2_s3 : wt2 s3 = true := by decide
private lemma wt2_zero : wt2 0 = false := by decide

private lemma qDet_zero_of_quad (L : E4 →ₗ[F] E4)
    (hW : ∀ w : E4, wt2 w = true → qDet (L w) = 1)
    (w1 w2 w3 w4 : E4)
    (h1 : wt2 w1 = true) (h2 : wt2 w2 = true) (h3 : wt2 w3 = true) (h4 : wt2 w4 = true)
    (h12 : wt2 (w1 + w2) = true) (h13 : wt2 (w1 + w3) = true) (h14 : wt2 (w1 + w4) = true)
    (h23 : wt2 (w2 + w3) = true) (h24 : wt2 (w2 + w4) = true) (h34 : wt2 (w3 + w4) = true) :
    qDet (L (w1 + w2 + w3 + w4)) = 0 := by
  have hbil : ∀ u v : E4, wt2 u = true → wt2 v = true → wt2 (u + v) = true →
      bil (L u) (L v) = 1 := by
    intro u v hu hv huv
    have hq := qDet_add (L u) (L v)
    rw [← map_add, hW _ huv, hW _ hu, hW _ hv] at hq
    have : (1 : F) + 1 = 0 := by decide
    rw [this, zero_add] at hq
    exact hq.symm
  rw [map_add, map_add, map_add, qDet_sum4]
  rw [hW _ h1, hW _ h2, hW _ h3, hW _ h4]
  rw [hbil _ _ h1 h2 h12, hbil _ _ h1 h3 h13, hbil _ _ h1 h4 h14,
      hbil _ _ h2 h3 h23, hbil _ _ h2 h4 h24, hbil _ _ h3 h4 h34]
  decide

private lemma qDet_eq_zero_of_not_wt2 (L : E4 →ₗ[F] E4)
    (hW : ∀ w : E4, wt2 w = true → qDet (L w) = 1) :
    ∀ v : E4, wt2 v = false → qDet (L v) = 0 := by
  intro v hv
  have hcases : v = 0 ∨ v = ![1, 1, 1, 0] ∨ v = ![1, 1, 0, 1] ∨
      v = ![1, 0, 1, 1] ∨ v = ![0, 1, 1, 1] ∨ v = ![1, 1, 1, 1] := by
    revert v hv; decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [map_zero]; decide
  · have heq : (![1, 1, 1, 0] : E4) = s17 + (s3 + s17) + (s5 + s17) + (s9 + s17) := by decide
    rw [heq]
    exact qDet_zero_of_quad L hW _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : (![1, 1, 0, 1] : E4) = s9 + (s3 + s9) + (s5 + s9) + (s17 + s9) := by decide
    rw [heq]
    exact qDet_zero_of_quad L hW _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : (![1, 0, 1, 1] : E4) = s5 + (s3 + s5) + (s9 + s5) + (s17 + s5) := by decide
    rw [heq]
    exact qDet_zero_of_quad L hW _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : (![0, 1, 1, 1] : E4) = s3 + (s5 + s3) + (s9 + s3) + (s17 + s3) := by decide
    rw [heq]
    exact qDet_zero_of_quad L hW _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : (![1, 1, 1, 1] : E4) = s3 + s5 + s9 + s17 := by decide
    rw [heq]
    exact qDet_zero_of_quad L hW _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ker_contradiction (L : E4 →ₗ[F] E4)
    (hW : ∀ w : E4, wt2 w = true → qDet (L w) = 1)
    (v a b c : E4) (hv : L v = 0) (hbc : b + c = v)
    (ha : wt2 a = true) (hb : wt2 b = true) (hc : wt2 c = true)
    (hab : wt2 (a + b) = true) (hac : wt2 (a + c) = false) : False := by
  have hLbLc : L b = L c := by
    have h0 : L b + L c = 0 := by rw [← map_add, hbc, hv]
    have h1 : L b + L c + L c = L c := by rw [h0, zero_add]
    have h2 : L c + L c = 0 := by ext i; exact zmod2_add_self _
    rw [add_assoc, h2, add_zero] at h1
    exact h1
  have h1 : bil (L a) (L b) = 1 := by
    have hq := qDet_add (L a) (L b)
    rw [← map_add, hW _ hab, hW _ ha, hW _ hb] at hq
    have : (1 : F) + 1 = 0 := by decide
    rw [this, zero_add] at hq
    exact hq.symm
  have h2 : bil (L a) (L c) = 0 := by
    have hq := qDet_add (L a) (L c)
    rw [← map_add, qDet_eq_zero_of_not_wt2 L hW _ hac, hW _ ha, hW _ hc] at hq
    have : (1 : F) + 1 = 0 := by decide
    rw [this, zero_add] at hq
    exact hq.symm
  rw [hLbLc, h2] at h1
  exact absurd h1 (by decide)

private lemma iso_rigidity (L : E4 →ₗ[F] E4)
    (hW : ∀ w : E4, wt2 w = true → qDet (L w) = 1) :
    Function.Bijective L ∧ ∀ v : E4, qDet (L v) = 1 ↔ wt2 v = true := by
  have hiff : ∀ v : E4, qDet (L v) = 1 ↔ wt2 v = true := by
    intro v
    cases h : wt2 v
    · simp only [Bool.false_eq_true, iff_false]
      rw [qDet_eq_zero_of_not_wt2 L hW v h]
      decide
    · simp only [iff_true]
      exact hW v h
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    cases hwt : wt2 v
    · have hcases_all : ∀ u : E4, u ≠ 0 → wt2 u = false →
          u = ![1, 1, 1, 0] ∨ u = ![1, 1, 0, 1] ∨
          u = ![1, 0, 1, 1] ∨ u = ![0, 1, 1, 1] ∨ u = ![1, 1, 1, 1] := by
        decide
      have hcases := hcases_all v hne hwt
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ker_contradiction L hW _ s17 s3 (s5 + s9) hv (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact ker_contradiction L hW _ s9 s3 (s5 + s17) hv (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact ker_contradiction L hW _ s5 s3 (s9 + s17) hv (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact ker_contradiction L hW _ s3 s5 (s9 + s17) hv (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact ker_contradiction L hW _ s3 (s3 + s5) (s9 + s17) hv (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
    · have h1 := hW v hwt
      rw [hv] at h1
      exact absurd h1 (by decide)
  exact ⟨⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hiff⟩

private def L0 : E4 →ₗ[F] E4 where
  toFun v :=
    ![v 0 + v 2 + v 3, v 2, v 3, v 1 + v 2 + v 3]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

private lemma L0_isometry : ∀ v : E4, qDet (L0 v) = 1 ↔ wt2 v = true := by
  decide

private lemma minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    qDet ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] = 1 := by
  let a : Fin 1 × Fin 2 := (0, 0)
  let b : Fin 1 × Fin 2 := (0, 1)
  have hU_only : ∀ U : Finset (Fin 1), U.Nonempty → U = {0} := by
    intro U hne
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim x 0
    · intro hx; subst hx
      obtain ⟨y, hy⟩ := hne
      rw [Subsingleton.elim (0 : Fin 1) y]
      exact hy
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})) = {{a}, {b}, {a, b}} := by
    decide
  have hdet_a : Matrix.det (Matrix.submatrix H (fun i : ↥({a} : Finset _) => i.val)
      (fun j : ↥({a} : Finset _) => j.val)) = H a a := by
    rw [Matrix.det_unique]
    rfl
  have hdet_b : Matrix.det (Matrix.submatrix H (fun i : ↥({b} : Finset _) => i.val)
      (fun j : ↥({b} : Finset _) => j.val)) = H b b := by
    rw [Matrix.det_unique]
    rfl
  have hdet_ab : Matrix.det (Matrix.submatrix H (fun i : ↥({a, b} : Finset _) => i.val)
      (fun j : ↥({a, b} : Finset _) => j.val)) = H a a * H b b + H a b * H b a := by
    let e : Fin 2 ≃ ↥({a, b} : Finset (Fin 1 × Fin 2)) :=
      { toFun := fun i => if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
        invFun := fun x => if x.val = a then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [a, b]
        right_inv := fun ⟨x, hx⟩ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> apply Subtype.ext <;> simp [a, b] }
    rw [← Matrix.det_reindex_self e.symm]
    have hre : Matrix.reindex e.symm e.symm
        (Matrix.submatrix H (fun i : ↥({a, b} : Finset _) => i.val)
          (fun j : ↥({a, b} : Finset _) => j.val)) =
        !![H a a, H a b; H b a, H b b] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, a, b]
    rw [hre, Matrix.det_fin_two]
    have hneg : ∀ t : F, -t = t := by decide
    rw [sub_eq_add_neg, hneg]
    rfl
  have hsum : (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
      qDet ![H a a, H a b, H b a, H b b] := by
    rw [hfilt]
    have hne1 : ({a} : Finset (Fin 1 × Fin 2)) ∉ ({({b} : Finset _), {a, b}} : Finset _) := by decide
    have hne2 : ({b} : Finset (Fin 1 × Fin 2)) ∉ ({{a, b}} : Finset _) := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    rw [hdet_a, hdet_b, hdet_ab]
    unfold qDet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  constructor
  · rintro ⟨U, hne, hsum_ne⟩
    rw [hU_only U hne, hsum] at hsum_ne
    rcases zmod2_cases (qDet ![H a a, H a b, H b a, H b b]) with h0 | h1
    · exact absurd h0 hsum_ne
    · exact h1
  · intro h1
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_⟩
    rw [hsum, h1]
    decide

private def evalQuad {K : Type} [Field K] [Algebra F K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)) : K →ₗ[F] E4 where
  toFun w :=
    ![f (0, 0) (w * u (0, 0)), f (0, 0) (w * u (0, 1)),
      f (0, 1) (w * u (0, 0)), f (0, 1) (w * u (0, 1))]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_mul, map_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [smul_mul_assoc, map_smul]

private lemma neg_eq_self_K {K : Type} [Field K] [Algebra F K] (x : K) : -x = x := by
  have h2F : (1 : F) + 1 = 0 := by decide
  have h2K : (1 : K) + 1 = 0 := by
    have := congrArg (algebraMap F K) h2F
    simpa only [map_add, map_one, map_zero] using this
  have hxx : x + x = 0 := by
    calc x + x = (1 + 1) * x := by ring
      _ = 0 * x := by rw [h2K]
      _ = 0 := zero_mul x
  exact (add_eq_zero_iff_eq_neg.mp hxx).symm

private lemma exists_pencil_on_subspace {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] (W : Submodule F K)
    (hdim : 2 * Module.finrank F W < Module.finrank F K)
    (θ : W →ₗ[F] E4) :
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
      ∀ (w : K) (hw : w ∈ W), evalQuad u f w = θ ⟨w, hw⟩ := by
  haveI : Finite K := Module.finite_of_finite F
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype W := Fintype.ofFinite W
  have hcardK : Fintype.card K = 2 ^ Module.finrank F K := by
    have h := Module.card_eq_pow_finrank (K := F) (V := K)
    simpa [F, ZMod.card] using h
  have hcardW : Fintype.card W = 2 ^ Module.finrank F W := by
    have h := Module.card_eq_pow_finrank (K := F) (V := W)
    simpa [F, ZMod.card] using h
  let Bad : Finset K :=
    ((Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W)).image (fun p => (p.1 : K) * (p.2 : K)⁻¹)
  have hBad_lt : Bad.card < Fintype.card K := by
    have h1 : Bad.card ≤ ((Finset.univ : Finset W) ×ˢ (Finset.univ : Finset W)).card :=
      Finset.card_image_le
    rw [Finset.card_product, Finset.card_univ, hcardW] at h1
    rw [hcardK]
    have h2 : 2 ^ Module.finrank F W * 2 ^ Module.finrank F W = 2 ^ (2 * Module.finrank F W) := by
      rw [← Nat.pow_add, two_mul]
    rw [h2] at h1
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by omega) hdim)
  have hex_u1 : ∃ u1 : K, u1 ∉ Bad := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset K) ⊆ Bad := fun x _ => hall x
    have hle : Fintype.card K ≤ Bad.card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card hsub
    omega
  obtain ⟨u1, hu1⟩ := hex_u1
  let pairMap : (W × W) →ₗ[F] K :=
    { toFun := fun p => (p.1 : K) + (p.2 : K) * u1
      map_add' := fun p q => by simp [add_mul]; ring
      map_smul' := fun c p => by simp [smul_mul_assoc] }
  have hpair_inj : Function.Injective pairMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w1, w2⟩ h0
    dsimp only [pairMap, LinearMap.coe_mk, AddHom.coe_mk] at h0
    by_cases hw2 : (w2 : K) = 0
    · rw [hw2, zero_mul, add_zero] at h0
      exact Prod.ext (Subtype.ext h0) (Subtype.ext hw2)
    · exfalso
      have hu1_eq : u1 = (w1 : K) * (w2 : K)⁻¹ := by
        have h1 : (w2 : K) * u1 = -(w1 : K) := eq_neg_of_add_eq_zero_right h0
        rw [neg_eq_self_K] at h1
        calc u1 = (w2 : K)⁻¹ * ((w2 : K) * u1) := by rw [inv_mul_cancel_left₀ hw2]
          _ = (w2 : K)⁻¹ * (w1 : K) := by rw [h1]
          _ = (w1 : K) * (w2 : K)⁻¹ := mul_comm _ _
      apply hu1
      rw [hu1_eq]
      exact Finset.mem_image.mpr ⟨(w1, w2), Finset.mem_univ _, rfl⟩
  let eqv : (W × W) ≃ₗ[F] pairMap.range := LinearEquiv.ofInjective pairMap hpair_inj
  let g0_sub : pairMap.range →ₗ[F] F :=
    { toFun := fun z =>
        let p := eqv.symm z
        θ p.1 0 + θ p.2 1
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun c x => by simp [map_smul]; ring }
  let g1_sub : pairMap.range →ₗ[F] F :=
    { toFun := fun z =>
        let p := eqv.symm z
        θ p.1 2 + θ p.2 3
      map_add' := fun x y => by simp [map_add]; ring
      map_smul' := fun c x => by simp [map_smul]; ring }
  obtain ⟨f0, hf0⟩ := g0_sub.exists_extend
  obtain ⟨f1, hf1⟩ := g1_sub.exists_extend
  let u : Fin 1 × Fin 2 → K := fun p => if p.2 = 0 then (1 : K) else u1
  let f : Fin 1 × Fin 2 → (K →ₗ[F] F) := fun p => if p.2 = 0 then f0 else f1
  refine ⟨u, f, fun w hw => ?_⟩
  have heval0 : ∀ p : W × W, f0 (pairMap p) = θ p.1 0 + θ p.2 1 := by
    intro p
    have hmem : pairMap p ∈ pairMap.range := ⟨p, rfl⟩
    have h1 := LinearMap.congr_fun hf0 ⟨pairMap p, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    have hsym : eqv.symm ⟨pairMap p, hmem⟩ = p := eqv.symm_apply_apply p
    simp [g0_sub, hsym]
  have heval1 : ∀ p : W × W, f1 (pairMap p) = θ p.1 2 + θ p.2 3 := by
    intro p
    have hmem : pairMap p ∈ pairMap.range := ⟨p, rfl⟩
    have h1 := LinearMap.congr_fun hf1 ⟨pairMap p, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    have hsym : eqv.symm ⟨pairMap p, hmem⟩ = p := eqv.symm_apply_apply p
    simp [g1_sub, hsym]
  have hpair_l : pairMap (⟨w, hw⟩, 0) = w * 1 := by simp [pairMap]
  have hpair_r : pairMap (0, ⟨w, hw⟩) = w * u1 := by simp [pairMap]
  ext i
  fin_cases i
  · simp only [evalQuad, LinearMap.coe_mk, AddHom.coe_mk, u, f, Fin.isValue, ↓reduceIte,
      Matrix.cons_val_zero]
    rw [← hpair_l, heval0, map_zero]; simp
  · simp only [evalQuad, LinearMap.coe_mk, AddHom.coe_mk, u, f, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hpair_r, heval0, map_zero]; simp
  · simp only [evalQuad, LinearMap.coe_mk, AddHom.coe_mk, u, f, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.cons_val]
    rw [← hpair_l, heval1, map_zero]; simp
  · simp only [evalQuad, LinearMap.coe_mk, AddHom.coe_mk, u, f, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Matrix.cons_val]
    rw [← hpair_r, heval1, map_zero]; simp

private def nonlinearDef (g : PEqualNP.CircuitLowerBounds.Gate) : Bool :=
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))

private def depthsDef (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) : List ℕ :=
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinearDef g).toNat])
    (List.replicate width 0)

private def fitsDef (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinearDef ≤ t ∧
    ∀ j : Fin q, (depthsDef (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

private def servesDef {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F) (Y : Finset K) : Prop :=
  let k := Module.finrank F K
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    fitsDef n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      fitsDef n n 1 (fun _ => residual T S z) (k/2)

private lemma servesDef_iff_pencil {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (hkodd : Module.finrank F K % 2 = 1) (Y : Finset K) (h0Y : (0 : K) ∉ Y) :
    servesDef basis bit Y ↔
      ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
        ∀ z ∈ Y, qDet (evalQuad u f z⁻¹) = 1 := by
  have h29768 := PEqualNP.Outside.L_meta_29768 K (Module.finrank F K) basis bit hbit hkodd 1 Y h0Y
  refine Iff.trans h29768 ?_
  constructor
  · rintro ⟨u, f, hz⟩
    exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mp (hz z hzm)⟩
  · rintro ⟨u, f, hz⟩
    exact ⟨u, f, fun z hzm => (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mpr (hz z hzm)⟩

private lemma main_proof
    (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (hkodd : Module.finrank F K % 2 = 1) (r : ℕ) (hdim : 2 * (r + 4) ≤ Module.finrank F K)
    (ι : (Fin r → F) →ₗ[F] K) (hι : Function.Injective ι) :
    let k := Module.finrank F K
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        let ask := fun (X : Finset (Fin r → F)) (a : Fin r → F) (d : ℕ) =>
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
          ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ servesDef basis bit ((Z \ D) ∪ T)
        ∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X → ∀ (a : Fin r → F) (d : ℕ),
          (ask X a d ↔ (X.filter (fun x => (∑ i, a i * x i) = 0)).card ≤ d) := by
  intro k
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl ι.range
  have hfin_ι : Module.finrank F ι.range = r := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hfin_sum : Module.finrank F ι.range + Module.finrank F P = k :=
    Submodule.finrank_add_eq_of_isCompl hP
  have h4_le_P : 4 ≤ Module.finrank F P := by omega
  let bP : Module.Basis (Fin (Module.finrank F P)) F P := Module.finBasis F P
  let α : E4 →ₗ[F] K :=
    { toFun := fun y => ∑ j : Fin 4, y j • (bP ⟨j.val, by omega⟩ : K)
      map_add' := fun y1 y2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [mul_smul, Finset.smul_sum] }
  have hα_mem : ∀ y : E4, α y ∈ P := by
    intro y
    dsimp only [α, LinearMap.coe_mk, AddHom.coe_mk]
    exact Submodule.sum_mem P (fun (j : Fin 4) _ => P.smul_mem _ (bP ⟨j.val, by omega⟩).2)
  have hα_inj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hP0 : (∑ j : Fin 4, y j • bP ⟨j.val, by omega⟩ : P) = 0 := by
      apply Subtype.ext
      simpa [α] using hy
    have hlin := Fintype.linearIndependent_iff.mp bP.linearIndependent
    ext j
    let cP : Fin (Module.finrank F P) → F := fun idx =>
      if h : idx.val < 4 then y ⟨idx.val, h⟩ else 0
    have hsumP : ∑ idx : Fin (Module.finrank F P), cP idx • bP idx = 0 := by
      let f4 : Fin 4 → Fin (Module.finrank F P) := fun j => ⟨j.val, by omega⟩
      have hf4_inj : Function.Injective f4 := by
        intro a b hEq
        exact Fin.ext (by simpa [f4] using congrArg Fin.val hEq)
      have heq1 : ∑ idx : Fin (Module.finrank F P), cP idx • bP idx =
          ∑ idx ∈ (Finset.univ : Finset (Fin 4)).image f4, cP idx • bP idx := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro idx _ hnot
        have hge : ¬ idx.val < 4 := by
          intro hlt
          exact hnot (Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [cP, hge]
      rw [heq1, Finset.sum_image (fun a _ b _ h => hf4_inj h)]
      have heq2 : ∑ j : Fin 4, cP (f4 j) • bP (f4 j) = ∑ j : Fin 4, y j • bP ⟨j.val, by omega⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [cP, f4]
      rw [heq2, hP0]
    have h0 := hlin cP hsumP ⟨j.val, by omega⟩
    simpa [cP] using h0
  let emb : ((Fin r → F) × E4) →ₗ[F] K :=
    { toFun := fun p => ι p.1 + α p.2
      map_add' := fun p q => by simp [map_add]; ring
      map_smul' := fun c p => by simp [map_smul] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h0
    dsimp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at h0
    have heq : ι x = α y := by
      have := eq_neg_of_add_eq_zero_left h0
      rw [neg_eq_self_K] at this
      exact this
    have hmem : ι x ∈ ι.range ⊓ P := ⟨⟨x, rfl⟩, heq ▸ hα_mem y⟩
    rw [hP.inf_eq_bot, Submodule.mem_bot] at hmem
    have hx : x = 0 := hι (by rw [hmem, map_zero])
    have hy : y = 0 := hα_inj (by rw [← heq, hmem, map_zero])
    exact Prod.ext hx hy
  have hemb_not_range : ∀ x : Fin r → F, ∀ y : E4, y ≠ 0 → emb (x, y) ≠ 0 ∧ emb (x, y) ∉ ι.range := by
    intro x y hy
    constructor
    · intro h0
      have := hemb_inj (h0.trans (map_zero emb).symm)
      exact hy (congrArg Prod.snd this)
    · rintro ⟨x', hx'⟩
      have hEq : emb (x', 0) = emb (x, y) := by simp [emb, hx']
      have := hemb_inj hEq
      exact hy (congrArg Prod.snd this).symm
  let eV : Fin r → (Fin r → F) := fun i => Pi.single i 1
  have heV_ne : ∀ i : Fin r, eV i ≠ 0 := by
    intro i h0
    have h1 : eV i i = 0 := congrFun h0 i
    simp only [eV, Pi.single_eq_same] at h1
    exact absurd h1 (by decide)
  have heV_inj : Function.Injective eV := by
    intro i j hEq
    by_contra hne
    have h1 := congrFun hEq i
    simp only [eV, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact absurd h1 (by decide)
  let C_anchor : Finset K := W2.image (fun w => (emb (0, w))⁻¹)
  let C_shifts : Finset K :=
    ((Finset.univ : Finset (Fin r)) ×ˢ S4).image (fun p => (emb (eV p.1, p.2))⁻¹)
  let C : Finset K := C_anchor ∪ C_shifts
  let pin : Fin r × Bool → K := fun p => (emb (eV p.1, if p.2 then s15 else s3))⁻¹
  have hC_disj : Disjoint C_anchor C_shifts := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨⟨i, s⟩, _, hEq⟩
    have hinv := inv_injective hEq
    have hprod := hemb_inj hinv
    exact heV_ne i (congrArg Prod.fst hprod)
  have hC_anchor_card : C_anchor.card = 10 := by
    rw [Finset.card_image_of_injective, W2_card]
    intro w1 w2 hEq
    exact congrArg Prod.snd (hemb_inj (inv_injective hEq))
  have hC_shifts_card : C_shifts.card = 4 * r := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, S4_card]; ring
    · rintro ⟨i1, s1⟩ ⟨i2, s2⟩ hEq
      have hp := hemb_inj (inv_injective hEq)
      dsimp only at hp
      have h1 : eV i1 = eV i2 := congrArg Prod.fst hp
      have h2 : s1 = s2 := congrArg Prod.snd hp
      exact Prod.ext (heV_inj h1) h2
  have hC_card : C.card = 10 + 4 * r := by
    rw [Finset.card_union_of_disjoint hC_disj, hC_anchor_card, hC_shifts_card]
  have hC_ok : ∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨w, hw, rfl⟩
      have ⟨hne, hnr⟩ := hemb_not_range 0 w (W2_ne_zero w hw)
      exact ⟨inv_ne_zero hne, by simpa using hnr⟩
    · rcases Finset.mem_image.mp h2 with ⟨⟨i, s⟩, hs, rfl⟩
      have hs' : s ∈ S4 := (Finset.mem_product.mp hs).2
      have ⟨hne, hnr⟩ := hemb_not_range (eV i) s (S4_ne_zero s hs')
      exact ⟨inv_ne_zero hne, by simpa using hnr⟩
  have hpin_inj : Function.Injective pin := by
    rintro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
    have hp := hemb_inj (inv_injective hEq)
    dsimp only at hp
    have hi : i1 = i2 := heV_inj (congrArg Prod.fst hp)
    have hs : (if b1 then s15 else s3) = (if b2 then s15 else s3) := congrArg Prod.snd hp
    have hb : b1 = b2 := by
      cases b1 <;> cases b2 <;> simp_all [s3_ne_s15, s3_ne_s15.symm]
    exact Prod.ext hi hb
  have hpin_ok : ∀ p : Fin r × Bool, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range := by
    rintro ⟨i, b⟩
    have hs_ne : (if b then s15 else s3) ≠ 0 := by
      cases b <;> simp [s3_ne_zero, s15_ne_zero]
    have ⟨hne, hnr⟩ := hemb_not_range (eV i) (if b then s15 else s3) hs_ne
    refine ⟨inv_ne_zero hne, ?_, by simpa [pin] using hnr⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨w, _, hEq⟩
      have hp := hemb_inj (inv_injective hEq)
      exact heV_ne i (congrArg Prod.fst hp).symm
    · rcases Finset.mem_image.mp h2 with ⟨⟨j, s⟩, hs, hEq⟩
      have hp := hemb_inj (inv_injective hEq)
      dsimp only at hp
      have hs_eq : s = (if b then s15 else s3) := congrArg Prod.snd hp
      have hs_mem : s ∈ S4 := (Finset.mem_product.mp hs).2
      rw [hs_eq] at hs_mem
      cases b
      · exact s3_not_mem_S4 hs_mem
      · exact s15_not_mem_S4 hs_mem
  refine ⟨C, pin, hC_card, hC_ok, hpin_inj, hpin_ok, ?_⟩
  intro basis bit hbit ask X h0X a d
  let Z : Finset K := X.image (fun x => (ι x)⁻¹)
  let T : Finset K := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
  have h0Z : (0 : K) ∉ Z := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨x, hx, hEq⟩
    have hix0 : ι x = 0 := inv_eq_zero.mp hEq
    exact h0X ((hι (hix0.trans (map_zero ι).symm)) ▸ hx)
  have h0T : (0 : K) ∉ T := by
    intro h0
    rcases Finset.mem_union.mp h0 with hC | hP
    · exact (hC_ok 0 hC).1 rfl
    · rcases Finset.mem_image.mp hP with ⟨i, _, hEq⟩
      exact (hpin_ok (i, decide (a i ≠ 0))).1 hEq
  have hserves_iff : ∀ Y : Finset K, (0 : K) ∉ Y →
      (servesDef basis bit Y ↔
        ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
          ∀ z ∈ Y, qDet (evalQuad u f z⁻¹) = 1) :=
    fun Y h0Y => servesDef_iff_pencil basis bit hbit hkodd Y h0Y
  constructor
  ·
    rintro ⟨D, hDZ, hDd, hserv⟩
    have h0Y : (0 : K) ∉ (Z \ D) ∪ T := by
      intro h0
      rcases Finset.mem_union.mp h0 with h1 | h2
      · exact h0Z (Finset.mem_sdiff.mp h1).1
      · exact h0T h2
    obtain ⟨u, f, hq⟩ := (hserves_iff _ h0Y).mp hserv
    let φ : K →ₗ[F] E4 := evalQuad u f
    let L : E4 →ₗ[F] E4 := φ.comp α
    have hLW : ∀ w : E4, wt2 w = true → qDet (L w) = 1 := by
      intro w hw
      have hmem : (emb (0, w))⁻¹ ∈ (Z \ D) ∪ T :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)))
      have h1 := hq _ hmem
      simp only [inv_inv, emb, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add] at h1
      exact h1
    obtain ⟨hLbij, hLiff⟩ := iso_rigidity L hLW
    let Leqv : E4 ≃ₗ[F] E4 := LinearEquiv.ofBijective L hLbij
    let ψ : K →ₗ[F] E4 := Leqv.symm.toLinearMap.comp φ
    have hψ_α : ∀ y : E4, ψ (α y) = y := fun y => Leqv.symm_apply_apply y
    have hψ_qDet : ∀ y : K, qDet (φ y) = 1 ↔ wt2 (ψ y) = true := by
      intro y
      have h1 : φ y = L (ψ y) := (Leqv.apply_symm_apply (φ y)).symm
      rw [h1]
      exact hLiff (ψ y)
    have hψ_eV : ∀ i : Fin r, ψ (ι (eV i)) = a i • s3 := by
      intro i
      have hsh : ∀ s ∈ S4, wt2 (ψ (ι (eV i)) + s) = true := by
        intro s hs
        have hmem : (emb (eV i, s))⁻¹ ∈ (Z \ D) ∪ T :=
          Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(i, s), Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)))
        have h1 := (hψ_qDet _).mp (hq _ hmem)
        simp only [inv_inv, emb, LinearMap.coe_mk, AddHom.coe_mk, map_add, hψ_α] at h1
        exact h1
      have h03 : ψ (ι (eV i)) = 0 ∨ ψ (ι (eV i)) = s3 := shift_restrict _ hsh
      have hpin_mem : pin (i, decide (a i ≠ 0)) ∈ (Z \ D) ∪ T :=
        Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      have hpin_wt := (hψ_qDet _).mp (hq _ hpin_mem)
      simp only [pin, inv_inv, emb, LinearMap.coe_mk, AddHom.coe_mk, map_add, hψ_α] at hpin_wt
      rcases zmod2_cases (a i) with ha0 | ha1
      · rw [ha0] at hpin_wt ⊢
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          zero_smul] at hpin_wt ⊢
        exact shift_select_false _ h03 hpin_wt
      · rw [ha1] at hpin_wt ⊢
        have hne10 : (1 : F) ≠ 0 := by decide
        simp only [hne10, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, one_smul] at hpin_wt ⊢
        exact shift_select_true _ h03 hpin_wt
    have hψ_ι : ∀ x : Fin r → F, ψ (ι x) = (∑ i : Fin r, a i * x i) • s3 := by
      intro x
      have hx_eq : x = ∑ i : Fin r, x i • eV i := by
        funext j
        rw [Finset.sum_apply]
        simp [eV, Pi.single_apply]
      conv_lhs => rw [hx_eq]
      rw [map_sum, map_sum]
      simp only [map_smul, hψ_eV, smul_smul, ← Finset.sum_smul]
      have hcomm : (∑ i : Fin r, x i * a i) = (∑ i : Fin r, a i * x i) :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [hcomm]
    let Kx : Finset (Fin r → F) := X.filter (fun x => (∑ i : Fin r, a i * x i) = 0)
    have hsubD : Kx.image (fun x => (ι x)⁻¹) ⊆ D := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hdot : (∑ i : Fin r, a i * x i) = 0 := (Finset.mem_filter.mp hx).2
      have hzZ : (ι x)⁻¹ ∈ Z := Finset.mem_image.mpr ⟨x, hxX, rfl⟩
      by_contra hnotD
      have hmem : (ι x)⁻¹ ∈ (Z \ D) ∪ T :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzZ, hnotD⟩)
      have hwt := (hψ_qDet _).mp (hq _ hmem)
      rw [inv_inv, hψ_ι x, hdot, zero_smul, wt2_zero] at hwt
      exact Bool.false_ne_true hwt
    have hinj_inv : Function.Injective (fun x : Fin r → F => (ι x)⁻¹) :=
      inv_injective.comp hι
    calc Kx.card = (Kx.image (fun x => (ι x)⁻¹)).card :=
            (Finset.card_image_of_injective Kx hinj_inv).symm
      _ ≤ D.card := Finset.card_le_card hsubD
      _ ≤ d := hDd
  ·
    intro hle
    let Kx : Finset (Fin r → F) := X.filter (fun x => (∑ i : Fin r, a i * x i) = 0)
    let D : Finset K := Kx.image (fun x => (ι x)⁻¹)
    have hDZ : D ⊆ Z := Finset.image_subset_image (Finset.filter_subset _ X)
    have hDd : D.card ≤ d := le_trans Finset.card_image_le hle
    have h0Y : (0 : K) ∉ (Z \ D) ∪ T := by
      intro h0
      rcases Finset.mem_union.mp h0 with h1 | h2
      · exact h0Z (Finset.mem_sdiff.mp h1).1
      · exact h0T h2
    refine ⟨D, hDZ, hDd, (hserves_iff _ h0Y).mpr ?_⟩
    let ψ0 : ((Fin r → F) × E4) →ₗ[F] E4 :=
      { toFun := fun p => (∑ i : Fin r, a i * p.1 i) • s3 + p.2
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
            Finset.sum_add_distrib, add_smul]
          ext j; simp; ring
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsum : (∑ i : Fin r, a i * (c * p.1 i)) = c * (∑ i : Fin r, a i * p.1 i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _; ring
          rw [hsum, mul_smul, smul_add] }
    let eqvW : ((Fin r → F) × E4) ≃ₗ[F] emb.range := LinearEquiv.ofInjective emb hemb_inj
    let θW : emb.range →ₗ[F] E4 := (L0.comp ψ0).comp eqvW.symm.toLinearMap
    have hdimW : Module.finrank F emb.range = r + 4 := by
      rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_prod,
          Module.finrank_fin_fun, Module.finrank_fin_fun]
    have hdim_lt : 2 * Module.finrank F emb.range < Module.finrank F K := by
      rw [hdimW]; omega
    obtain ⟨u, f, hpen⟩ := exists_pencil_on_subspace emb.range hdim_lt θW
    have hpen_emb : ∀ p : (Fin r → F) × E4, evalQuad u f (emb p) = L0 (ψ0 p) := by
      intro p
      have hmem : emb p ∈ emb.range := ⟨p, rfl⟩
      rw [hpen (emb p) hmem]
      simp only [θW, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hsym : eqvW.symm ⟨emb p, hmem⟩ = p := eqvW.symm_apply_apply p
      rw [hsym]
    refine ⟨u, f, fun z hz => ?_⟩
    rcases Finset.mem_union.mp hz with hZD | hT
    · have ⟨hzZ, hzNotD⟩ := Finset.mem_sdiff.mp hZD
      rcases Finset.mem_image.mp hzZ with ⟨x, hxX, rfl⟩
      have hdot_ne : (∑ i : Fin r, a i * x i) ≠ 0 := by
        intro hdot0
        apply hzNotD
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hdot0⟩, rfl⟩
      have hdot1 : (∑ i : Fin r, a i * x i) = 1 := by
        rcases zmod2_cases (∑ i : Fin r, a i * x i) with h0 | h1
        · exact absurd h0 hdot_ne
        · exact h1
      have hinv : ((ι x)⁻¹)⁻¹ = emb (x, 0) := by simp [emb]
      rw [hinv, hpen_emb, L0_isometry]
      simp only [ψ0, LinearMap.coe_mk, AddHom.coe_mk, hdot1, one_smul, add_zero, wt2_s3]
    · rcases Finset.mem_union.mp hT with hC | hPin
      · rcases Finset.mem_union.mp hC with hAnc | hSh
        · rcases Finset.mem_image.mp hAnc with ⟨w, hw, rfl⟩
          rw [inv_inv, hpen_emb, L0_isometry]
          simp only [ψ0, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, zero_smul, zero_add]
          exact (Finset.mem_filter.mp hw).2
        · rcases Finset.mem_image.mp hSh with ⟨⟨i, s⟩, hs, rfl⟩
          rw [inv_inv, hpen_emb, L0_isometry]
          have hdot : (∑ j : Fin r, a j * eV i j) = a i := by
            simp [eV, Pi.single_apply]
          simp only [ψ0, LinearMap.coe_mk, AddHom.coe_mk, hdot]
          exact shift_forward (a i) s (Finset.mem_product.mp hs).2
      · rcases Finset.mem_image.mp hPin with ⟨i, _, rfl⟩
        simp only [pin, inv_inv]
        rw [hpen_emb, L0_isometry]
        have hdot : (∑ j : Fin r, a j * eV i j) = a i := by
          simp [eV, Pi.single_apply]
        simp only [ψ0, LinearMap.coe_mk, AddHom.coe_mk, hdot]
        exact pin_forward (a i)

private def dotV {r : ℕ} (a x : Fin r → F) : F :=
  ∑ i : Fin r, a i * x i

private lemma dotV_add_left {r : ℕ} (a b x : Fin r → F) :
    dotV (a + b) x = dotV a x + dotV b x := by
  simp only [dotV, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dotV_add_right {r : ℕ} (a x y : Fin r → F) :
    dotV a (x + y) = dotV a x + dotV a y := by
  simp only [dotV, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dotV_comm {r : ℕ} (a x : Fin r → F) : dotV a x = dotV x a := by
  simp only [dotV]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private lemma dotV_zero_left {r : ℕ} (x : Fin r → F) : dotV 0 x = 0 := by
  simp [dotV]

private lemma dotV_zero_right {r : ℕ} (a : Fin r → F) : dotV a 0 = 0 := by
  simp [dotV]

private def chiV {r : ℕ} (a x : Fin r → F) : ℤ :=
  if dotV a x = 0 then 1 else -1

private lemma chiV_add_left {r : ℕ} (a b x : Fin r → F) :
    chiV (a + b) x = chiV a x * chiV b x := by
  unfold chiV
  rw [dotV_add_left]
  rcases zmod2_cases (dotV a x) with ha | ha <;>
  rcases zmod2_cases (dotV b x) with hb | hb <;>
  rw [ha, hb] <;> decide

private lemma chiV_add_right {r : ℕ} (a x y : Fin r → F) :
    chiV a (x + y) = chiV a x * chiV a y := by
  unfold chiV
  rw [dotV_add_right]
  rcases zmod2_cases (dotV a x) with hx | hx <;>
  rcases zmod2_cases (dotV a y) with hy | hy <;>
  rw [hx, hy] <;> decide

private lemma chiV_zero_left {r : ℕ} (x : Fin r → F) : chiV 0 x = 1 := by
  simp [chiV, dotV_zero_left]

private lemma chiV_zero_right {r : ℕ} (a : Fin r → F) : chiV a 0 = 1 := by
  simp [chiV, dotV_zero_right]

private lemma sum_chiV_eq {r : ℕ} (y : Fin r → F) :
    (∑ a : Fin r → F, chiV a y) = if y = 0 then (2 ^ r : ℤ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [chiV_zero_right, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, ZMod.card, Finset.prod_const, nsmul_eq_mul, mul_one, ↓reduceIte]
    norm_cast
  · rw [if_neg hy]
    have hex : ∃ i : Fin r, y i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hy (funext h)
    obtain ⟨i, hi⟩ := hex
    have hyi : y i = 1 := by
      rcases zmod2_cases (y i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : Fin r → F := Pi.single i 1
    have hdot : dotV e y = 1 := by
      simp [dotV, e, Pi.single_apply, hyi]
    have hchie : chiV e y = -1 := by
      unfold chiV; rw [hdot]; decide
    have hshift : (∑ a : Fin r → F, chiV a y) = ∑ a : Fin r → F, chiV (a + e) y :=
      (Equiv.sum_comp (Equiv.addRight e) (fun a => chiV a y)).symm
    have hneg : (∑ a : Fin r → F, chiV (a + e) y) = -(∑ a : Fin r → F, chiV a y) := by
      have h1 : ∀ a : Fin r → F, chiV (a + e) y = -chiV a y := by
        intro a; rw [chiV_add_left, hchie]; ring
      simp_rw [h1, Finset.sum_neg_distrib]
    linarith

private def walshV {r : ℕ} (f : (Fin r → F) → ℤ) (a : Fin r → F) : ℤ :=
  ∑ x : Fin r → F, f x * chiV a x

private lemma walshV_inv {r : ℕ} (f : (Fin r → F) → ℤ) (x : Fin r → F) :
    (2 ^ r : ℤ) * f x = ∑ a : Fin r → F, walshV f a * chiV a x := by
  simp only [walshV, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Fin r → F,
      (∑ a : Fin r → F, f y * chiV a y * chiV a x) = if y = x then (2 ^ r : ℤ) * f x else 0 := by
    intro y
    have h1 : ∀ a : Fin r → F, f y * chiV a y * chiV a x = f y * chiV a (y + x) := by
      intro a; rw [chiV_add_right]; ring
    simp_rw [h1, ← Finset.mul_sum, sum_chiV_eq]
    have hiff : y + x = 0 ↔ y = x := by
      constructor
      · intro h0
        funext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_cases (y i) with hy | hy <;>
        rcases zmod2_cases (x i) with hx | hx <;>
        rw [hy, hx] at hi ⊢ <;> revert hi <;> decide
      · rintro rfl
        funext i; exact zmod2_add_self _
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos (hiff.mpr rfl), if_pos rfl]; ring
    · rw [if_neg (mt hiff.mp hyx), if_neg hyx, mul_zero]
  simp_rw [hterm]
  simp

private def indV {r : ℕ} (X : Finset (Fin r → F)) (x : Fin r → F) : ℤ :=
  if x ∈ X then 1 else 0

private lemma walshV_ind {r : ℕ} (X : Finset (Fin r → F)) (a : Fin r → F) :
    walshV (indV X) a = 2 * ((X.filter (fun x => dotV a x = 0)).card : ℤ) - (X.card : ℤ) := by
  have h1 : walshV (indV X) a = ∑ x ∈ X, chiV a x := by
    unfold walshV indV
    rw [← Finset.sum_subset (Finset.subset_univ X)]
    · apply Finset.sum_congr rfl
      intro x hx; simp [hx]
    · intro x _ hx; simp [hx]
  rw [h1]
  have hsplit := Finset.sum_filter_add_sum_filter_not X (fun x => dotV a x = 0) (fun x => chiV a x)
  have h0 : ∑ x ∈ X.filter (fun x => dotV a x = 0), chiV a x =
      ((X.filter (fun x => dotV a x = 0)).card : ℤ) := by
    have : ∀ x ∈ X.filter (fun x => dotV a x = 0), chiV a x = 1 := by
      intro x hx; simp [chiV, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1s : ∑ x ∈ X.filter (fun x => ¬ dotV a x = 0), chiV a x =
      -((X.filter (fun x => ¬ dotV a x = 0)).card : ℤ) := by
    have : ∀ x ∈ X.filter (fun x => ¬ dotV a x = 0), chiV a x = -1 := by
      intro x hx; simp [chiV, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have hcard : (X.filter (fun x => dotV a x = 0)).card +
      (X.filter (fun x => ¬ dotV a x = 0)).card = X.card :=
    Finset.card_filter_add_card_filter_not _
  rw [← hsplit, h0, h1s]
  omega

private lemma linearForm_eq_dotV {r : ℕ} (ℓ : (Fin r → F) →ₗ[F] F) :
    ∃ u : Fin r → F, ∀ x : Fin r → F, dotV x u = ℓ x := by
  refine ⟨fun i => ℓ (Pi.single i 1), fun x => ?_⟩
  have hx : x = ∑ i : Fin r, x i • (Pi.single i (1 : F) : Fin r → F) := by
    funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  simp only [dotV, map_smul, smul_eq_mul]

private def annSub {r : ℕ} (H : Submodule F (Fin r → F)) : Submodule F (Fin r → F) :=
  { carrier := { u | ∀ v ∈ H, dotV v u = 0 }, add_mem' := fun ha hb v hv => by rw [dotV_add_right, ha v hv, hb v hv, add_zero],
    zero_mem' := fun v _ => dotV_zero_right v,
    smul_mem' := fun c u hu v hv => by
      rcases zmod2_cases c with rfl | rfl
      · simp [dotV_zero_right]
      · simpa using hu v hv }

private lemma exists_ann_dotV_one {r : ℕ} (H : Submodule F (Fin r → F))
    (a : Fin r → F) (ha : a ∉ H) : ∃ u ∈ annSub H, dotV a u = 1 := by
  obtain ⟨Q, hHQ⟩ := Submodule.exists_isCompl H
  let projQ : (Fin r → F) →ₗ[F] Q := Q.linearProjOfIsCompl H hHQ.symm
  have hproj_ne : projQ a ≠ 0 := by
    have ha_top : a ∈ Q ⊔ H := by rw [hHQ.symm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨aQ, haQ, aH, haH, rfl⟩ := Submodule.mem_sup.mp ha_top
    intro h0
    have h1 : projQ (aQ + aH) = ⟨aQ, haQ⟩ := by
      have hL : projQ aQ = ⟨aQ, haQ⟩ := Submodule.linearProjOfIsCompl_apply_left hHQ.symm ⟨aQ, haQ⟩
      have hR : projQ aH = 0 := Submodule.linearProjOfIsCompl_apply_right hHQ.symm ⟨aH, haH⟩
      rw [map_add, hL, hR, add_zero]
    rw [h1] at h0
    have haQ0 : aQ = 0 := congrArg Subtype.val h0
    rw [haQ0, zero_add] at ha
    exact ha haH
  let bQ : Module.Basis (Fin (Module.finrank F Q)) F Q := Module.finBasis F Q
  have hex_j : ∃ j : Fin (Module.finrank F Q), bQ.repr (projQ a) j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hr0 : bQ.repr (projQ a) = 0 := by
      ext j; exact hall j
    exact hproj_ne (bQ.repr.injective (hr0.trans (map_zero _).symm))
  obtain ⟨j0, hj0⟩ := hex_j
  let ℓ : (Fin r → F) →ₗ[F] F :=
    { toFun := fun x => bQ.repr (projQ x) j0
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  obtain ⟨u, hu⟩ := linearForm_eq_dotV ℓ
  refine ⟨u, ?_, ?_⟩
  · intro v hv
    rw [hu v]
    have h0 : projQ v = 0 := Submodule.linearProjOfIsCompl_apply_right hHQ.symm ⟨v, hv⟩
    simp [ℓ, h0]
  · rw [hu a]
    have hv1 : bQ.repr (projQ a) j0 = 1 := by
      rcases zmod2_cases (bQ.repr (projQ a) j0) with h0 | h1
      · exact absurd h0 hj0
      · exact h1
    simpa [ℓ] using hv1

private lemma finrank_annSub {r : ℕ} (H : Submodule F (Fin r → F)) :
    Module.finrank F (annSub H) = r - Module.finrank F H := by
  let h := Module.finrank F H
  let bH : Module.Basis (Fin h) F H := Module.finBasis F H
  let Φ : (Fin r → F) →ₗ[F] (Fin h → F) :=
    { toFun := fun u j => dotV (bH j : Fin r → F) u
      map_add' := fun u v => by funext j; exact dotV_add_right _ _ _
      map_smul' := fun c u => by
        funext j
        rcases zmod2_cases c with rfl | rfl <;> simp [dotV_zero_right] }
  have hker : LinearMap.ker Φ = annSub H := by
    ext u
    simp only [LinearMap.mem_ker, annSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro h0 v hv
      have hlin : (⟨v, hv⟩ : H) = ∑ j : Fin h, bH.repr ⟨v, hv⟩ j • bH j :=
        (bH.sum_repr ⟨v, hv⟩).symm
      have hv_eq : v = ∑ j : Fin h, bH.repr ⟨v, hv⟩ j • (bH j : Fin r → F) := by
        have h1 : (⟨v, hv⟩ : H).val = (∑ j : Fin h, bH.repr ⟨v, hv⟩ j • bH j : H).val :=
          congrArg Subtype.val hlin
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [hv_eq]
      have hdot_sum : ∀ (s : Finset (Fin h)) (c : Fin h → F),
          dotV (∑ j ∈ s, c j • (bH j : Fin r → F)) u =
            ∑ j ∈ s, c j * dotV (bH j : Fin r → F) u := by
        intro s c
        induction s using Finset.cons_induction with
        | empty => simp [dotV_zero_left]
        | cons a s has ih =>
          rw [Finset.sum_cons, Finset.sum_cons, dotV_add_left, ih]
          congr 1
          rcases zmod2_cases (c a) with hca | hca <;> simp [hca, dotV_zero_left]
      rw [hdot_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hj := congrFun h0 j
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      rw [hj, mul_zero]
    · intro hu
      funext j
      exact hu (bH j : Fin r → F) (bH j).2
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨Q, hHQ⟩ := Submodule.exists_isCompl H
    let ℓH : H →ₗ[F] F := bH.constr F y
    let ℓ : (Fin r → F) →ₗ[F] F := ℓH.comp (H.linearProjOfIsCompl Q hHQ)
    obtain ⟨u, hu⟩ := linearForm_eq_dotV ℓ
    refine ⟨u, ?_⟩
    funext j
    change dotV (bH j : Fin r → F) u = y j
    rw [hu (bH j : Fin r → F)]
    have hp : H.linearProjOfIsCompl Q hHQ (bH j : Fin r → F) = bH j :=
      Submodule.linearProjOfIsCompl_apply_left hHQ (bH j)
    simp [ℓ, hp, ℓH]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  omega

private lemma sum_powerset_X_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ A ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ A.card) =
      (1 + (Polynomial.X : Polynomial ℤ)) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image,
        Finset.card_insert_of_notMem has, pow_succ']
    · have him : (∑ A ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ (insert a A).card) =
          (Polynomial.X : Polynomial ℤ) * (∑ A ∈ s.powerset, (Polynomial.X : Polynomial ℤ) ^ A.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        have haA : a ∉ A := fun ha => has (Finset.mem_powerset.mp hA ha)
        rw [Finset.card_insert_of_notMem haA, pow_succ']
      rw [him, ih]; ring
    · intro A hA B hB hEq
      have haA : a ∉ A := fun ha => has (Finset.mem_powerset.mp hA ha)
      have haB : a ∉ B := fun ha => has (Finset.mem_powerset.mp hB ha)
      ext x
      have hx := Finset.ext_iff.mp hEq x
      by_cases hxa : x = a
      · subst hxa; simp [haA, haB]
      · simpa [Finset.mem_insert, hxa] using hx
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact has (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

private lemma coeff_sum_X_pow {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ) (s : ℕ) :
    (∑ x ∈ S, (Polynomial.X : Polynomial ℤ) ^ (w x)).coeff s =
      ((S.filter (fun x => w x = s)).card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_X_pow, ih,
        Finset.filter_insert]
    by_cases hwa : w a = s
    · rw [if_pos hwa.symm, if_pos hwa,
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
      push_cast; ring
    · rw [if_neg (Ne.symm hwa), if_neg hwa, zero_add]

open Classical in
private lemma walsh_coset_count (r : ℕ) (H : Submodule F (Fin r → F)) (q : Fin r → F) (hq : q ∉ H) :
    let h := Module.finrank F H
    let m := 2 ^ h
    let n := 2 ^ (r - h)
    let z := (Polynomial.X : Polynomial ℤ)
    let equiv := fun (X Y : Finset (Fin r → F)) =>
      (0 : Fin r → F) ∉ Y ∧ ∀ a : Fin r → F, a - q ∉ H →
        (X.filter (fun x => dotV a x = 0)).card = (Y.filter (fun x => dotV a x = 0)).card
    let count := fun (X : Finset (Fin r → F)) => Nat.card {Y : Finset (Fin r → F) // equiv X Y}
    (∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X → ∃ j : ℕ, j < m ∧ count X = 2 ^ j) ∧
      ∀ s j : ℕ, j < m →
        (Nat.card {X : Finset (Fin r → F) // (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2 ^ j} : ℤ) =
          (Nat.choose (m - 1) j : ℤ) * 2 ^ j *
            (z ^ ((n / 2) * j) * (1 + z) ^ (n - 1) *
              ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j)).coeff s := by
  intro h m n z equiv count
  let K : Submodule F (Fin r → F) := annSub H
  have hfinK : Module.finrank F K = r - h := finrank_annSub H
  have hh_lt_r : h < r := by
    have hle : h ≤ r := by
      simpa [h, Module.finrank_fin_fun] using Submodule.finrank_le H
    by_contra hge
    have heq : h = r := by omega
    have htop : H = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
    exact hq (htop ▸ Submodule.mem_top)
  obtain ⟨Csub, hCsub⟩ := Submodule.exists_isCompl K
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype Csub := Fintype.ofFinite Csub
  have hfinC : Module.finrank F Csub = h := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hCsub
    rw [Module.finrank_fin_fun, hfinK] at hsum
    omega
  have hcardK : Fintype.card K = n := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := K)
    simpa [F, ZMod.card, hfinK, n] using hc
  have hcardC : Fintype.card Csub = m := by
    have hc := Module.card_eq_pow_finrank (K := F) (V := Csub)
    simpa [F, ZMod.card, hfinC, m] using hc

  obtain ⟨uq_val, huq_mem, huq_dot⟩ := exists_ann_dotV_one H q hq
  let uq : K := ⟨uq_val, huq_mem⟩
  let K0 : Finset K := Finset.univ.filter (fun u : K => dotV q (u : Fin r → F) = 0)
  let K1 : Finset K := Finset.univ.filter (fun u : K => dotV q (u : Fin r → F) = 1)
  have hK0_disj_K1 : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    simp only [K0, K1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hK0_union_K1 : K0 ∪ K1 = Finset.univ := by
    ext u
    simp only [K0, K1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_cases _
  have hK0_eq_K1_card : K0.card = K1.card := by
    refine Finset.card_bij (fun u _ => u + uq) ?_ ?_ ?_
    · intro u hu
      simp only [K0, K1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      change dotV q ((u : Fin r → F) + uq_val) = 1
      rw [dotV_add_right, hu, huq_dot, zero_add]
    · intro u1 _ u2 _ hEq
      exact add_right_cancel hEq
    · intro v hv
      refine ⟨v + uq, ?_, ?_⟩
      · simp only [K0, K1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        change dotV q ((v : Fin r → F) + uq_val) = 0
        rw [dotV_add_right, hv, huq_dot]
        decide
      · apply Subtype.ext
        change (v : Fin r → F) + uq_val + uq_val = v
        funext i
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
  have hn_even : K0.card = n / 2 ∧ K1.card = n / 2 := by
    have hsum : K0.card + K1.card = n := by
      rw [← Finset.card_union_of_disjoint hK0_disj_K1, hK0_union_K1, Finset.card_univ, hcardK]
    omega
  have h0_mem_K0 : (0 : K) ∈ K0 := by
    simp [K0, dotV_zero_right]
  have h0_not_mem_K1 : (0 : K) ∉ K1 := by
    simp only [K1, Finset.mem_filter, Finset.mem_univ, true_and]
    change ¬ dotV q 0 = 1
    rw [dotV_zero_right]; decide
  have hK0_ne_K1 : K0 ≠ K1 := fun hEq => h0_not_mem_K1 (hEq ▸ h0_mem_K0)

  let addMap : (Csub × K) →ₗ[F] (Fin r → F) :=
    { toFun := fun p => (p.1 : Fin r → F) + (p.2 : Fin r → F)
      map_add' := fun p q => by simp; ring
      map_smul' := fun c p => by simp }
  have hadd_bij : Function.Bijective addMap := by
    have hinj : Function.Injective addMap := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨c, u⟩ h0
      dsimp only [addMap, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hneg : ∀ x : Fin r → F, -x = x := by
        intro x; funext i; exact (add_eq_zero_iff_eq_neg.mp (zmod2_add_self (x i))).symm
      have heq : (c : Fin r → F) = (u : Fin r → F) := by
        have := eq_neg_of_add_eq_zero_left h0
        rw [hneg] at this; exact this
      have hmem : (u : Fin r → F) ∈ K ⊓ Csub := ⟨u.2, heq ▸ c.2⟩
      rw [hCsub.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Prod.ext (Subtype.ext (heq.trans hmem)) (Subtype.ext hmem)
    have hsurj : Function.Surjective addMap := by
      intro x
      have hx : x ∈ K ⊔ Csub := by rw [hCsub.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨c, hc⟩, ⟨u, hu⟩), by simp [addMap, add_comm]⟩
    exact ⟨hinj, hsurj⟩
  let eSplit : (Csub × K) ≃ (Fin r → F) := Equiv.ofBijective addMap hadd_bij

  let splitX : Finset (Fin r → F) → (Csub → Finset K) := fun X c =>
    Finset.univ.filter (fun u : K => (c : Fin r → F) + (u : Fin r → F) ∈ X)
  let joinX : (Csub → Finset K) → Finset (Fin r → F) := fun f =>
    Finset.univ.filter (fun x : Fin r → F => (eSplit.symm x).2 ∈ f (eSplit.symm x).1)
  have heSplit_apply : ∀ c u, eSplit (c, u) = (c : Fin r → F) + (u : Fin r → F) := fun _ _ => rfl
  have hsplit_join : ∀ f : Csub → Finset K, splitX (joinX f) = f := by
    intro f
    funext c
    ext u
    simp only [splitX, joinX, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heSplit_apply c u, eSplit.symm_apply_apply]
  have hjoin_split : ∀ X : Finset (Fin r → F), joinX (splitX X) = X := by
    intro X
    ext x
    simp only [joinX, splitX, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heSplit_apply, Prod.mk.eta, eSplit.apply_symm_apply]
  let eSet : Finset (Fin r → F) ≃ (Csub → Finset K) :=
    ⟨splitX, joinX, hjoin_split, hsplit_join⟩
  have hzero_iff : ∀ X : Finset (Fin r → F), ((0 : Fin r → F) ∉ X) ↔ ((0 : K) ∉ splitX X 0) := by
    intro X; simp [splitX]
  have hcard_split : ∀ X : Finset (Fin r → F), X.card = ∑ c : Csub, (splitX X c).card := by
    intro X
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (⟨(eSplit.symm x).1, (eSplit.symm x).2⟩ : Σ _ : Csub, K)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← heSplit_apply, Prod.mk.eta, eSplit.apply_symm_apply]
      exact hx
    · intro x1 _ x2 _ hEq
      have h1 : (eSplit.symm x1).1 = (eSplit.symm x2).1 := congrArg Sigma.fst hEq
      have h2 : (eSplit.symm x1).2 = (eSplit.symm x2).2 := eq_of_heq (Sigma.mk.inj hEq).2
      exact eSplit.symm.injective (Prod.ext h1 h2)
    · rintro ⟨c, u⟩ hcu
      rw [Finset.mem_sigma] at hcu
      have hmem : eSplit (c, u) ∈ X := (Finset.mem_filter.mp hcu.2).2
      refine ⟨eSplit (c, u), hmem, ?_⟩
      simp [eSplit.symm_apply_apply]

  have hequiv_iff : ∀ X Y : Finset (Fin r → F), (0 : Fin r → F) ∉ X →
      (equiv X Y ↔
        (0 : K) ∉ splitX Y 0 ∧
        ∀ (x : Fin r → F) (u : K),
          indV Y (x + u) - indV X (x + u) = chiV q u * (indV Y x - indV X x)) := by
    intro X Y h0X
    constructor
    · rintro ⟨h0Y, hcnt⟩
      refine ⟨(hzero_iff Y).mp h0Y, ?_⟩
      have h0q : (0 : Fin r → F) - q ∉ H := by
        intro hmem
        have heq : (0 : Fin r → F) - q = q := by
          funext i; simp only [Pi.sub_apply, Pi.zero_apply]
          exact (add_eq_zero_iff_eq_neg.mp (zmod2_add_self (q i))).symm
        exact hq (heq ▸ hmem)
      have hcardXY : X.card = Y.card := by
        have h0 := hcnt 0 h0q
        simpa [dotV_zero_left] using h0
      let δ : (Fin r → F) → ℤ := fun x => indV Y x - indV X x
      have hW0 : ∀ a : Fin r → F, a - q ∉ H → walshV δ a = 0 := by
        intro a ha
        have hlin : walshV δ a = walshV (indV Y) a - walshV (indV X) a := by
          simp only [walshV, δ, sub_mul, Finset.sum_sub_distrib]
        rw [hlin, walshV_ind, walshV_ind, hcnt a ha, hcardXY, sub_self]
      have hinv_H : ∀ x : Fin r → F,
          (2 ^ r : ℤ) * δ x = chiV q x * ∑ b ∈ (Finset.univ.filter (fun b : Fin r → F => b ∈ H)),
            walshV δ (q + b) * chiV b x := by
        intro x
        rw [walshV_inv δ x]
        let flat : Finset (Fin r → F) := Finset.univ.filter (fun a : Fin r → F => a - q ∈ H)
        have hsub : ∑ a : Fin r → F, walshV δ a * chiV a x = ∑ a ∈ flat, walshV δ a * chiV a x := by
          symm
          apply Finset.sum_subset (Finset.subset_univ flat)
          intro a _ ha
          have ha' : a - q ∉ H := by simpa [flat] using ha
          rw [hW0 a ha', zero_mul]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a - q) ?_ ?_ ?_ ?_
        · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        · intro a1 _ a2 _ hEq; exact sub_left_inj.mp hEq
        · intro b hb
          refine ⟨q + b, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsubq : q + b - q = b := by ring
            rw [hsubq]
            exact (Finset.mem_filter.mp hb).2
          · ring
        · intro a _
          have hqa : q + (a - q) = a := by ring
          rw [hqa, show chiV a x = chiV (q + (a - q)) x by rw [hqa], chiV_add_left]
          ring
      intro x u
      have h2r_pos : (0 : ℤ) < 2 ^ r := by positivity
      have hsum_inv :
          (∑ b ∈ Finset.univ.filter (fun b : Fin r → F => b ∈ H), walshV δ (q + b) * chiV b (x + u)) =
          (∑ b ∈ Finset.univ.filter (fun b : Fin r → F => b ∈ H), walshV δ (q + b) * chiV b x) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbH : b ∈ H := (Finset.mem_filter.mp hb).2
        have hdot0 : dotV b u = 0 := u.2 b hbH
        have hchi1 : chiV b u = 1 := by simp [chiV, hdot0]
        rw [chiV_add_right, hchi1, mul_one]
      have heq2r : (2 ^ r : ℤ) * δ (x + u) = (2 ^ r : ℤ) * (chiV q u * δ x) := by
        rw [hinv_H (x + u), hsum_inv, chiV_add_right]
        have hx := hinv_H x
        calc chiV q x * chiV q u *
              (∑ b ∈ Finset.univ.filter (fun b : Fin r → F => b ∈ H), walshV δ (q + b) * chiV b x)
            = chiV q u * (chiV q x *
              (∑ b ∈ Finset.univ.filter (fun b : Fin r → F => b ∈ H), walshV δ (q + b) * chiV b x)) := by ring
          _ = chiV q u * ((2 ^ r : ℤ) * δ x) := by rw [← hx]
          _ = (2 ^ r : ℤ) * (chiV q u * δ x) := by ring
      exact mul_left_cancel₀ (ne_of_gt h2r_pos) heq2r
    · rintro ⟨h0Y', hprop⟩
      have h0Y : (0 : Fin r → F) ∉ Y := (hzero_iff Y).mpr h0Y'
      refine ⟨h0Y, ?_⟩
      let δ : (Fin r → F) → ℤ := fun x => indV Y x - indV X x
      have hW0 : ∀ a : Fin r → F, a - q ∉ H → walshV δ a = 0 := by
        intro a ha
        obtain ⟨u, huK, hu_dot⟩ := exists_ann_dotV_one H (a - q) ha
        have hchi_prod : chiV q u * chiV a u = -1 := by
          have ha_eq : a = q + (a - q) := by ring
          rw [ha_eq, chiV_add_left]
          have h1 : chiV q u * chiV q u = 1 := by
            unfold chiV; split_ifs <;> decide
          have h2 : chiV (a - q) u = -1 := by
            unfold chiV; rw [hu_dot]; decide
          calc chiV q u * (chiV q u * chiV (a - q) u)
              = (chiV q u * chiV q u) * chiV (a - q) u := by ring
            _ = 1 * (-1) := by rw [h1, h2]
            _ = -1 := by ring
        have hshift : walshV δ a = ∑ x : Fin r → F, δ (x + u) * chiV a (x + u) :=
          (Equiv.sum_comp (Equiv.addRight u) (fun x => δ x * chiV a x)).symm
        have hneg : ∑ x : Fin r → F, δ (x + u) * chiV a (x + u) = -walshV δ a := by
          have hterm : ∀ x : Fin r → F, δ (x + u) * chiV a (x + u) = -(δ x * chiV a x) := by
            intro x
            dsimp only [δ]
            rw [hprop x ⟨u, huK⟩, chiV_add_right]
            calc chiV q u * (indV Y x - indV X x) * (chiV a x * chiV a u)
                = (chiV q u * chiV a u) * ((indV Y x - indV X x) * chiV a x) := by ring
              _ = -1 * ((indV Y x - indV X x) * chiV a x) := by rw [hchi_prod]
              _ = -((indV Y x - indV X x) * chiV a x) := by ring
          simp_rw [hterm, Finset.sum_neg_distrib]
          rfl
        linarith
      have h0q : (0 : Fin r → F) - q ∉ H := by
        intro hmem
        have heq : (0 : Fin r → F) - q = q := by
          funext i; simp only [Pi.sub_apply, Pi.zero_apply]
          exact (add_eq_zero_iff_eq_neg.mp (zmod2_add_self (q i))).symm
        exact hq (heq ▸ hmem)
      have hcardXY : X.card = Y.card := by
        have h0 := hW0 0 h0q
        have hlin : walshV δ 0 = walshV (indV Y) 0 - walshV (indV X) 0 := by
          simp only [walshV, δ, sub_mul, Finset.sum_sub_distrib]
        rw [hlin, walshV_ind, walshV_ind] at h0
        simp only [dotV_zero_left, Finset.filter_true] at h0
        omega
      intro a ha
      have h0 := hW0 a ha
      have hlin : walshV δ a = walshV (indV Y) a - walshV (indV X) a := by
        simp only [walshV, δ, sub_mul, Finset.sum_sub_distrib]
      rw [hlin, walshV_ind, walshV_ind, hcardXY] at h0
      omega

  have hcoset_equiv : ∀ X Y : Finset (Fin r → F), (0 : Fin r → F) ∉ X →
      (equiv X Y ↔
        splitX Y 0 = splitX X 0 ∧
        ∀ c : Csub, c ≠ 0 →
          (if splitX X c = K0 ∨ splitX X c = K1
           then splitX Y c = K0 ∨ splitX Y c = K1
           else splitX Y c = splitX X c)) := by
    intro X Y h0X
    rw [hequiv_iff X Y h0X]
    have hcoset_one : ∀ c : Csub,
        (∀ u : K, indV Y ((c : Fin r → F) + u) - indV X ((c : Fin r → F) + u) =
          chiV q u * (indV Y (c : Fin r → F) - indV X (c : Fin r → F))) ↔
        (splitX Y c = splitX X c ∨
          (splitX X c = K0 ∧ splitX Y c = K1) ∨
          (splitX X c = K1 ∧ splitX Y c = K0)) := by
      intro c
      have hind_c : ∀ u : K, indV X ((c : Fin r → F) + u) = if u ∈ splitX X c then 1 else 0 := by
        intro u; simp [indV, splitX]
      have hind_cY : ∀ u : K, indV Y ((c : Fin r → F) + u) = if u ∈ splitX Y c then 1 else 0 := by
        intro u; simp [indV, splitX]
      have h0_eq : indV Y (c : Fin r → F) - indV X (c : Fin r → F) =
          (if (0 : K) ∈ splitX Y c then (1 : ℤ) else 0) - (if (0 : K) ∈ splitX X c then 1 else 0) := by
        have h1 := hind_c 0
        have h2 := hind_cY 0
        simp only [Submodule.coe_zero, add_zero] at h1 h2
        rw [h1, h2]
      constructor
      · intro hall
        set t := indV Y (c : Fin r → F) - indV X (c : Fin r → F)
        have ht : t = 0 ∨ t = 1 ∨ t = -1 := by
          rw [show t = _ from h0_eq]; split_ifs <;> omega
        rcases ht with ht0 | ht1 | htm1
        · left
          ext u
          have hu := hall u
          rw [hind_cY u, hind_c u, ht0, mul_zero] at hu
          by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte] at hu; omega
          · simp only [h1, h2, ↓reduceIte] at hu; omega
          · simp [h1, h2]
        · right; right
          constructor
          · ext u
            have hu := hall u
            rw [hind_cY u, hind_c u, ht1, mul_one] at hu
            simp only [K1, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (dotV q u) with hq0 | hq1
            · have hchi : chiV q u = 1 := by simp [chiV, hq0]
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h2, hq0]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
            · have hchi : chiV q u = -1 := by unfold chiV; rw [hq1]; decide
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h2, hq1]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
          · ext u
            have hu := hall u
            rw [hind_cY u, hind_c u, ht1, mul_one] at hu
            simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (dotV q u) with hq0 | hq1
            · have hchi : chiV q u = 1 := by simp [chiV, hq0]
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h1, hq0]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
            · have hchi : chiV q u = -1 := by unfold chiV; rw [hq1]; decide
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h1, hq1]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
        · right; left
          constructor
          · ext u
            have hu := hall u
            rw [hind_cY u, hind_c u, htm1] at hu
            simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (dotV q u) with hq0 | hq1
            · have hchi : chiV q u = 1 := by simp [chiV, hq0]
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h2, hq0]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
            · have hchi : chiV q u = -1 := by unfold chiV; rw [hq1]; decide
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h2, hq1]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
          · ext u
            have hu := hall u
            rw [hind_cY u, hind_c u, htm1] at hu
            simp only [K1, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases zmod2_cases (dotV q u) with hq0 | hq1
            · have hchi : chiV q u = 1 := by simp [chiV, hq0]
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h1, hq0]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
            · have hchi : chiV q u = -1 := by unfold chiV; rw [hq1]; decide
              rw [hchi] at hu
              by_cases h1 : u ∈ splitX Y c <;> by_cases h2 : u ∈ splitX X c
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp [h1, hq1]
              · simp only [h1, h2, ↓reduceIte] at hu; omega
              · simp only [h1, h2, ↓reduceIte] at hu; omega
      · rintro (heq | ⟨hX0, hY1⟩ | ⟨hX1, hY0⟩) u
        · rw [hind_cY u, hind_c u, h0_eq, heq, sub_self, sub_self, mul_zero]
        · rw [hind_cY u, hind_c u, h0_eq, hX0, hY1, if_neg h0_not_mem_K1, if_pos h0_mem_K0]
          unfold chiV
          rcases zmod2_cases (dotV q u) with hq0 | hq1
          · have hu0 : u ∈ K0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0⟩
            have hu1 : u ∉ K1 := Finset.disjoint_left.mp hK0_disj_K1 hu0
            simp [hq0, hu0, hu1]
          · have hu1 : u ∈ K1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩
            have hu0 : u ∉ K0 := Finset.disjoint_right.mp hK0_disj_K1 hu1
            simp [hq1, hu0, hu1, show (1 : F) ≠ 0 by decide]
        · rw [hind_cY u, hind_c u, h0_eq, hX1, hY0, if_pos h0_mem_K0, if_neg h0_not_mem_K1]
          unfold chiV
          rcases zmod2_cases (dotV q u) with hq0 | hq1
          · have hu0 : u ∈ K0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0⟩
            have hu1 : u ∉ K1 := Finset.disjoint_left.mp hK0_disj_K1 hu0
            simp [hq0, hu0, hu1]
          · have hu1 : u ∈ K1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1⟩
            have hu0 : u ∉ K0 := Finset.disjoint_right.mp hK0_disj_K1 hu1
            simp [hq1, hu0, hu1, show (1 : F) ≠ 0 by decide]
    constructor
    · rintro ⟨h0Y, hall⟩
      have h0X' : (0 : K) ∉ splitX X 0 := (hzero_iff X).mp h0X
      have hc0 := (hcoset_one 0).mp (fun u => hall (0 : Csub) u)
      have hY0_eq : splitX Y 0 = splitX X 0 := by
        rcases hc0 with heq | ⟨hX0, _⟩ | ⟨_, hY0⟩
        · exact heq
        · exact absurd (hX0 ▸ h0_mem_K0) h0X'
        · exact absurd (hY0 ▸ h0_mem_K0) h0Y
      refine ⟨hY0_eq, fun c hc => ?_⟩
      have hcc := (hcoset_one c).mp (fun u => hall (c : Csub) u)
      split_ifs with hex
      · rcases hcc with heq | ⟨_, hY1⟩ | ⟨_, hY0⟩
        · rw [heq]; exact hex
        · exact Or.inr hY1
        · exact Or.inl hY0
      · rcases hcc with heq | ⟨hX0, _⟩ | ⟨hX1, _⟩
        · exact heq
        · exact absurd (Or.inl hX0) hex
        · exact absurd (Or.inr hX1) hex
    · rintro ⟨hY0_eq, hrest⟩
      refine ⟨hY0_eq.symm ▸ (hzero_iff X).mp h0X, fun x u => ?_⟩
      obtain ⟨⟨c, v⟩, rfl⟩ := eSplit.surjective x
      have hcc : splitX Y c = splitX X c ∨ (splitX X c = K0 ∧ splitX Y c = K1) ∨
          (splitX X c = K1 ∧ splitX Y c = K0) := by
        by_cases hc : c = 0
        · subst hc; exact Or.inl hY0_eq
        · have hr := hrest c hc
          split_ifs at hr with hex
          · rcases hex with hX0 | hX1 <;> rcases hr with hY0 | hY1
            · exact Or.inl (hY0.trans hX0.symm)
            · exact Or.inr (Or.inl ⟨hX0, hY1⟩)
            · exact Or.inr (Or.inr ⟨hX1, hY0⟩)
            · exact Or.inl (hY1.trans hX1.symm)
          · exact Or.inl hr
      have h1 := (hcoset_one c).mpr hcc
      have hvu := h1 (v + u)
      have hv := h1 v
      have hadd_assoc : eSplit (c, v) + (u : Fin r → F) = (c : Fin r → F) + ((v + u : K) : Fin r → F) := by
        simp [heSplit_apply, add_assoc]
      rw [hadd_assoc, hvu, heSplit_apply, hv]
      have hchi_vu : chiV q ((v + u : K) : Fin r → F) = chiV q u * chiV q v := by
        change chiV q ((v : Fin r → F) + (u : Fin r → F)) = _
        rw [chiV_add_right, mul_comm]
      rw [hchi_vu]; ring

  let Jset : Finset (Fin r → F) → Finset Csub := fun X =>
    (Finset.univ.erase (0 : Csub)).filter (fun c => splitX X c = K0 ∨ splitX X c = K1)
  have hcount_eq : ∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X → count X = 2 ^ (Jset X).card := by
    intro X h0X
    dsimp only [count]
    rw [Nat.card_eq_fintype_card]
    let opt : Csub → Finset (Finset K) := fun c =>
      if c ≠ 0 ∧ (splitX X c = K0 ∨ splitX X c = K1) then {K0, K1} else {splitX X c}
    have hcard_sub : Fintype.card {Y : Finset (Fin r → F) // equiv X Y} =
        (Fintype.piFinset opt).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun y _ => splitX y.val) ?_ ?_ ?_
      · intro ⟨Y, hY⟩ _
        rw [Fintype.mem_piFinset]
        obtain ⟨hY0, hrest⟩ := (hcoset_equiv X Y h0X).mp hY
        intro c
        dsimp only [opt]
        by_cases hc : c = 0
        · subst hc; simp [hY0]
        · have hr := hrest c hc
          by_cases hex : splitX X c = K0 ∨ splitX X c = K1
          · rw [if_pos ⟨hc, hex⟩]; rw [if_pos hex] at hr; simpa using hr
          · rw [if_neg (fun h => hex h.2)]; rw [if_neg hex] at hr; simpa using hr
      · intro ⟨Y1, _⟩ _ ⟨Y2, _⟩ _ hEq
        exact Subtype.ext (eSet.injective hEq)
      · intro f hf
        rw [Fintype.mem_piFinset] at hf
        have hY : equiv X (joinX f) := by
          rw [hcoset_equiv X (joinX f) h0X, hsplit_join]
          refine ⟨?_, fun c hc => ?_⟩
          · have h0 := hf 0; simpa [opt] using h0
          · have hfc := hf c
            split_ifs with hex
            · simp only [opt, hc, hex, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                Finset.mem_insert, Finset.mem_singleton] at hfc
              exact hfc
            · simp only [opt, hex, and_false, ↓reduceIte, Finset.mem_singleton] at hfc
              exact hfc
        exact ⟨⟨joinX f, hY⟩, Finset.mem_univ _, hsplit_join f⟩
    rw [hcard_sub, Fintype.card_piFinset]
    have hprod : (∏ c : Csub, (opt c).card) = ∏ c : Csub, if c ∈ Jset X then 2 else 1 := by
      apply Finset.prod_congr rfl
      intro c _
      dsimp only [opt, Jset]
      by_cases hmem : c ∈ (Finset.univ.erase (0 : Csub)).filter (fun c => splitX X c = K0 ∨ splitX X c = K1)
      · rw [if_pos hmem]
        have ⟨hc0, hex⟩ := Finset.mem_filter.mp hmem
        have hne0 : c ≠ 0 := (Finset.mem_erase.mp hc0).1
        rw [if_pos ⟨hne0, hex⟩, Finset.card_pair hK0_ne_K1]
      · rw [if_neg hmem]
        have hnot : ¬ (c ≠ 0 ∧ (splitX X c = K0 ∨ splitX X c = K1)) := by
          rintro ⟨hne0, hex⟩
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩, hex⟩)
        rw [if_neg hnot, Finset.card_singleton]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun c : Csub => c ∈ Jset X)) = Jset X := by
      ext c; simp
    rw [hfilt]

  have hpart1 : ∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X → ∃ j : ℕ, j < m ∧ count X = 2 ^ j := by
    intro X h0X
    refine ⟨(Jset X).card, ?_, hcount_eq X h0X⟩
    have hle : (Jset X).card ≤ (Finset.univ.erase (0 : Csub)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have herase : (Finset.univ.erase (0 : Csub)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardC]
    have hm_pos : 1 ≤ m := Nat.one_le_pow h 2 (by omega)
    omega

  refine ⟨hpart1, ?_⟩
  intro s j hj
  rw [Nat.card_eq_fintype_card]
  let nonZeroC : Finset Csub := Finset.univ.erase (0 : Csub)
  have hnonZeroC_card : nonZeroC.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardC]

  let famOf (S : Finset Csub) : Csub → Finset (Finset K) := fun c =>
    if c = 0 then (Finset.univ.erase (0 : K)).powerset
    else if c ∈ S then {K0, K1}
    else Finset.univ \ {K0, K1}
  have hfiber_poly : ∀ S ∈ nonZeroC.powersetCard j,
      ((Fintype.piFinset (famOf S)).filter (fun f => (∑ c : Csub, (f c).card) = s)).card =
        (2 ^ j * (z ^ ((n / 2) * j) * (1 + z) ^ (n - 1) *
          ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j)).coeff s) := by
    intro S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    have h0notS : (0 : Csub) ∉ S := fun h0 => (Finset.mem_erase.mp (hSsub h0)).1 rfl
    have hpoly_eq :
        (∑ f ∈ Fintype.piFinset (famOf S), z ^ (∑ c : Csub, (f c).card)) =
        (2 : Polynomial ℤ) ^ j * (z ^ ((n / 2) * j) * (1 + z) ^ (n - 1) *
          ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j)) := by
      have hprod_sum : (∏ c : Csub, ∑ A ∈ famOf S c, z ^ A.card) =
          ∑ f ∈ Fintype.piFinset (famOf S), z ^ (∑ c : Csub, (f c).card) := by
        rw [Finset.prod_univ_sum]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.prod_pow_eq_pow_sum]
      rw [← hprod_sum]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Csub))]
      have hfactor0 : (∑ A ∈ famOf S 0, z ^ A.card) = (1 + z) ^ (n - 1) := by
        simp only [famOf, ↓reduceIte]
        rw [sum_powerset_X_pow_card, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcardK]
      rw [hfactor0]
      have hsplit_nz : (∏ c ∈ nonZeroC, ∑ A ∈ famOf S c, z ^ A.card) =
          (∏ c ∈ S, ∑ A ∈ famOf S c, z ^ A.card) *
          (∏ c ∈ nonZeroC \ S, ∑ A ∈ famOf S c, z ^ A.card) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
      change (1 + z) ^ (n - 1) * (∏ c ∈ nonZeroC, ∑ A ∈ famOf S c, z ^ A.card) = _
      rw [hsplit_nz]
      have hfactorS : (∏ c ∈ S, ∑ A ∈ famOf S c, z ^ A.card) =
          (2 : Polynomial ℤ) ^ j * z ^ ((n / 2) * j) := by
        have h1 : ∀ c ∈ S, (∑ A ∈ famOf S c, z ^ A.card) = 2 * z ^ (n / 2) := by
          intro c hc
          have hc0 : c ≠ 0 := fun hEq => h0notS (hEq ▸ hc)
          simp only [famOf, hc0, ↓reduceIte, hc]
          rw [Finset.sum_pair hK0_ne_K1, hn_even.1, hn_even.2]
          ring
        rw [Finset.prod_congr rfl h1, Finset.prod_const, hScard, mul_pow, ← pow_mul]
      have hfactorR : (∏ c ∈ nonZeroC \ S, ∑ A ∈ famOf S c, z ^ A.card) =
          ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j) := by
        have h1 : ∀ c ∈ nonZeroC \ S,
            (∑ A ∈ famOf S c, z ^ A.card) = (1 + z) ^ n - 2 * z ^ (n / 2) := by
          intro c hc
          have ⟨hcnz, hcnotS⟩ := Finset.mem_sdiff.mp hc
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcnz).1
          simp only [famOf, hc0, ↓reduceIte, hcnotS]
          have hsub_u : ({K0, K1} : Finset (Finset K)) ⊆ Finset.univ := Finset.subset_univ _
          have hadd := Finset.sum_sdiff hsub_u (f := fun A : Finset K => z ^ A.card)
          have htot : (∑ A : Finset K, z ^ A.card) = (1 + z) ^ n := by
            have hu : (Finset.univ : Finset (Finset K)) = (Finset.univ : Finset K).powerset := by
              ext A; simp
            rw [hu, sum_powerset_X_pow_card, Finset.card_univ, hcardK]
          have hpair : (∑ A ∈ ({K0, K1} : Finset (Finset K)), z ^ A.card) = 2 * z ^ (n / 2) := by
            rw [Finset.sum_pair hK0_ne_K1, hn_even.1, hn_even.2]; ring
          rw [htot, hpair] at hadd
          exact eq_sub_of_add_eq hadd
        have hcardR : (nonZeroC \ S).card = m - 1 - j := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hnonZeroC_card, hScard]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, hcardR]
      rw [hfactorS, hfactorR]
      ring
    have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff s) hpoly_eq
    rw [coeff_sum_X_pow] at hcoeff
    have hconst_mul : ((2 : Polynomial ℤ) ^ j * (z ^ ((n / 2) * j) * (1 + z) ^ (n - 1) *
        ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j))).coeff s =
        (2 : ℤ) ^ j * (z ^ ((n / 2) * j) * (1 + z) ^ (n - 1) *
        ((1 + z) ^ n - 2 * z ^ (n / 2)) ^ (m - 1 - j)).coeff s := by
      rw [show (2 : Polynomial ℤ) ^ j = Polynomial.C ((2 : ℤ) ^ j) by simp]
      rw [Polynomial.coeff_C_mul]
    rw [hconst_mul] at hcoeff
    exact hcoeff

  let targetSet : Finset (Finset (Fin r → F)) :=
    Finset.univ.filter (fun X => (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2 ^ j)
  have hcard_target : Fintype.card {X : Finset (Fin r → F) // (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2 ^ j} =
      targetSet.card := by
    rw [Fintype.card_subtype]
  rw [hcard_target]
  have hbij_sigma : targetSet.card =
      ∑ S ∈ nonZeroC.powersetCard j,
        ((Fintype.piFinset (famOf S)).filter (fun f => (∑ c : Csub, (f c).card) = s)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun X _ => ⟨Jset X, splitX X⟩) ?_ ?_ ?_
    · intro X hX
      obtain ⟨h0X, hXs, hXcnt⟩ : (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2 ^ j := by
        simpa [targetSet] using hX
      have hJcard : (Jset X).card = j := by
        rw [hcount_eq X h0X] at hXcnt
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) hXcnt
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hJcard⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, (hcard_split X).symm.trans hXs⟩
      rw [Fintype.mem_piFinset]
      intro c
      dsimp only [famOf]
      by_cases hc0 : c = 0
      · subst hc0
        rw [if_pos rfl, Finset.mem_powerset]
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hu0; subst hu0
        exact (hzero_iff X).mp h0X hu
      · rw [if_neg hc0]
        by_cases hcJ : c ∈ Jset X
        · rw [if_pos hcJ]
          have hmem := (Finset.mem_filter.mp hcJ).2
          simpa using hmem
        · rw [if_neg hcJ]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hK
          apply hcJ
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩, ?_⟩
          simpa using hK
    · intro X1 _ X2 _ hEq
      have h2 : splitX X1 = splitX X2 := eq_of_heq (Sigma.mk.inj hEq).2
      exact eSet.injective h2
    · rintro ⟨S, f⟩ hSf
      rw [Finset.mem_sigma] at hSf
      obtain ⟨hS, hf⟩ := hSf
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨hfpi, hfsum⟩ := Finset.mem_filter.mp hf
      rw [Fintype.mem_piFinset] at hfpi
      let X := joinX f
      have h0X : (0 : Fin r → F) ∉ X := by
        rw [hzero_iff, hsplit_join]
        have hf0 := hfpi 0
        simp only [famOf, ↓reduceIte, Finset.mem_powerset] at hf0
        intro h0in
        exact (Finset.mem_erase.mp (hf0 h0in)).1 rfl
      have hJX : Jset X = S := by
        ext c
        simp only [X, Jset, hsplit_join, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          and_true]
        constructor
        · rintro ⟨hc0, hex⟩
          by_contra hcnotS
          have hfc := hfpi c
          simp only [famOf, hc0, ↓reduceIte, hcnotS, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and] at hfc
          exact hfc hex
        · intro hcS
          have hc0 : c ≠ 0 := (Finset.mem_erase.mp (hSsub hcS)).1
          have hfc := hfpi c
          simp only [famOf, hc0, ↓reduceIte, hcS, Finset.mem_insert, Finset.mem_singleton] at hfc
          exact ⟨hc0, hfc⟩
      have hX_mem : X ∈ targetSet := by
        simp only [targetSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h0X, ?_, ?_⟩
        · rw [hcard_split, hsplit_join]; exact hfsum
        · rw [hcount_eq X h0X, hJX, hScard]
      exact ⟨X, hX_mem, Sigma.ext hJX (heq_of_eq (hsplit_join f))⟩
  rw [hbij_sigma, Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun S hS => hfiber_poly S hS)]
  rw [Finset.sum_const, Finset.card_powersetCard, hnonZeroC_card, nsmul_eq_mul]
  ring

private lemma main_proof_60458
    (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (hkodd : Module.finrank F K % 2 = 1) (r : ℕ) (hdim : 2 * (r + 4) ≤ Module.finrank F K)
    (ι : (Fin r → F) →ₗ[F] K) (hι : Function.Injective ι) :
    let k := Module.finrank F K
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        let ask := fun (X : Finset (Fin r → F)) (a : Fin r → F) (d : ℕ) =>
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
          ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ servesDef basis bit ((Z \ D) ∪ T)
        ∀ (H : Submodule F (Fin r → F)) (q : Fin r → F), q ∉ H →
          let h := Module.finrank F H
          let m := 2^h
          let n := 2^(r-h)
          let z := (Polynomial.X : Polynomial ℤ)
          let count := fun (X : Finset (Fin r → F)) => Nat.card {Y : Finset (Fin r → F) //
            (0 : Fin r → F) ∉ Y ∧ ∀ a : Fin r → F, a-q ∉ H → ∀ d : ℕ, (ask X a d ↔ ask Y a d)}
          (∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X → ∃ j : ℕ, j < m ∧ count X = 2^j) ∧
            ∀ s j : ℕ, j < m →
              (Nat.card {X : Finset (Fin r → F) // (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2^j} : ℤ) =
                (Nat.choose (m-1) j : ℤ) * 2^j *
                  (z^((n/2)*j) * (1+z)^(n-1) *
                    ((1+z)^n - 2*z^(n/2))^(m-1-j)).coeff s := by
  obtain ⟨C, pin, hC_card, hC_ok, hpin_inj, hpin_ok, hask_all⟩ :=
    main_proof K hkodd r hdim ι hι
  refine ⟨C, pin, hC_card, hC_ok, hpin_inj, hpin_ok, ?_⟩
  intro basis bit hbit ask H q hq h m n z count
  have hcount_eq : ∀ X : Finset (Fin r → F), (0 : Fin r → F) ∉ X →
      count X = Nat.card {Y : Finset (Fin r → F) //
        (0 : Fin r → F) ∉ Y ∧ ∀ a : Fin r → F, a - q ∉ H →
          (X.filter (fun x => dotV a x = 0)).card = (Y.filter (fun x => dotV a x = 0)).card} := by
    intro X h0X
    dsimp only [count]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro Y
    constructor
    · rintro ⟨h0Y, hall⟩
      refine ⟨h0Y, fun a ha => ?_⟩
      have hiff : ∀ d : ℕ, (X.filter (fun x => dotV a x = 0)).card ≤ d ↔
          (Y.filter (fun x => dotV a x = 0)).card ≤ d := by
        intro d
        have hX := hask_all basis bit hbit X h0X a d
        have hY := hask_all basis bit hbit Y h0Y a d
        exact hX.symm.trans ((hall a ha d).trans hY)
      have h1 : (X.filter (fun x => dotV a x = 0)).card ≤ (Y.filter (fun x => dotV a x = 0)).card :=
        (hiff _).mpr le_rfl
      have h2 : (Y.filter (fun x => dotV a x = 0)).card ≤ (X.filter (fun x => dotV a x = 0)).card :=
        (hiff _).mp le_rfl
      omega
    · rintro ⟨h0Y, hall⟩
      refine ⟨h0Y, fun a ha d => ?_⟩
      have hX := hask_all basis bit hbit X h0X a d
      have hY := hask_all basis bit hbit Y h0Y a d
      have heq : (X.filter (fun x => dotV a x = 0)).card ≤ d ↔
          (Y.filter (fun x => dotV a x = 0)).card ≤ d := by
        rw [hall a ha]
      exact hX.trans (heq.trans hY.symm)
  obtain ⟨hp1, hp2⟩ := walsh_coset_count r H q hq
  refine ⟨fun X h0X => ?_, fun s j hj => ?_⟩
  · rw [hcount_eq X h0X]
    exact hp1 X h0X
  · have heqv : {X : Finset (Fin r → F) // (0 : Fin r → F) ∉ X ∧ X.card = s ∧ count X = 2 ^ j} ≃
        {X : Finset (Fin r → F) // (0 : Fin r → F) ∉ X ∧ X.card = s ∧
          Nat.card {Y : Finset (Fin r → F) // (0 : Fin r → F) ∉ Y ∧ ∀ a : Fin r → F, a - q ∉ H →
            (X.filter (fun x => dotV a x = 0)).card = (Y.filter (fun x => dotV a x = 0)).card} = 2 ^ j} := by
      refine Equiv.subtypeEquivRight fun X => ?_
      constructor
      · rintro ⟨h0X, hXs, hXc⟩; exact ⟨h0X, hXs, (hcount_eq X h0X).symm.trans hXc⟩
      · rintro ⟨h0X, hXs, hXc⟩; exact ⟨h0X, hXs, (hcount_eq X h0X).trans hXc⟩
    rw [Nat.card_congr heqv]
    exact hp2 s j hj

end

end PEqualNP.Outside.L_meta_60458_aux

theorem PEqualNP.Outside.L_meta_60458 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ r : ℕ, 2*(r+4) ≤ k →
    let V := Fin r → F
    ∀ ι : V →ₗ[F] K, Function.Injective ι →
      ∃ (C : Finset K) (pin : Fin r × Bool → K),
        C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
        Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          let ask := fun (X : Finset V) (a : V) (d : ℕ) =>
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
            ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
          ∀ (H : Submodule F V) (q : V), q ∉ H →
            let h := Module.finrank F H
            let m := 2^h
            let n := 2^(r-h)
            let z := (Polynomial.X : Polynomial ℤ)
            let count := fun (X : Finset V) => Nat.card {Y : Finset V //
              (0 : V) ∉ Y ∧ ∀ a : V, a-q ∉ H → ∀ d : ℕ, (ask X a d ↔ ask Y a d)}
            (∀ X : Finset V, (0 : V) ∉ X → ∃ j : ℕ, j < m ∧ count X = 2^j) ∧
              ∀ s j : ℕ, j < m →
                (Nat.card {X : Finset V // (0 : V) ∉ X ∧ X.card = s ∧ count X = 2^j} : ℤ) =
                  (Nat.choose (m-1) j : ℤ) * 2^j *
                    (z^((n/2)*j) * (1+z)^(n-1) *
                      ((1+z)^n - 2*z^(n/2))^(m-1-j)).coeff s) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hkodd r hdim V ι hι
  exact PEqualNP.Outside.L_meta_60458_aux.main_proof_60458 K hkodd r hdim ι hι
