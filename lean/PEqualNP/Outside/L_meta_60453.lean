import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60453_aux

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

end

end PEqualNP.Outside.L_meta_60453_aux

theorem PEqualNP.Outside.L_meta_60453 : (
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
          ∀ X : Finset V, (0 : V) ∉ X → ∀ (a : V) (d : ℕ),
            (ask X a d ↔ (X.filter (fun x => (∑ i, a i * x i) = 0)).card ≤ d)) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hkodd r hdim V ι hι
  exact PEqualNP.Outside.L_meta_60453_aux.main_proof K hkodd r hdim ι hι
