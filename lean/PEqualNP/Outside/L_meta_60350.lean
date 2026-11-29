import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import PEqualNP.Outside.L_meta_29768
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace PEqualNP.Outside.L_meta_60350



namespace ScratchProfile60350

abbrev F := ZMod 2
abbrev E := Fin 4 → F

def Q (x : E) : F := x 0 + x 1 + x 0 * x 1 + x 2 * x 3
def pol (x y : E) : F := Q (x+y) + Q x + Q y

theorem q_zero : Q (0 : E) = 0 := by decide
theorem q_scale (c : F) (x : E) : Q (c • x) = c * Q x := by
  revert c x
  decide +kernel

theorem singular_orth (r v : E) :
    r ≠ 0 → Q r = 0 → pol r v = 0 →
    (Q v = 1 ↔ v ≠ 0 ∧ v ≠ r) := by
  revert r v
  decide +kernel

theorem polar_linear_left (a b c : E) :
    pol (a+b) c = pol a c + pol b c := by
  revert a b c
  decide +kernel

theorem polar_linear_right (a b c : E) :
    pol a (b+c) = pol a b + pol a c := by
  revert a b c
  decide +kernel

theorem polar_self (a : E) : pol a a = 0 := by
  revert a
  decide +kernel

theorem q_add (a b : E) : Q (a+b) = Q a + Q b + pol a b := by
  revert a b
  decide +kernel

theorem polar_smul_left (c : F) (a b : E) :
    pol (c • a) b = c * pol a b := by
  revert c a b
  decide +kernel

theorem polar_smul_right (c : F) (a b : E) :
    pol a (c • b) = c * pol a b := by
  revert c a b
  decide +kernel

def nullSpace {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) : Submodule F U := by
  refine { carrier := {u | Q (L u) = 0 ∧ ∀ v : U, pol (L u) (L v) = 0},
           zero_mem' := ?zero, add_mem' := ?add, smul_mem' := ?smul }
  case zero =>
    constructor
    · simpa [q_zero] using q_zero
    · intro v
      change pol (L (0 : U)) (L v) = 0
      simp only [map_zero, pol, zero_add, q_zero, add_zero]
      exact (by decide : ∀ a : F, a + a = 0) (Q (L v))
  case add =>
    intro a b ha hb
    constructor
    · rw [map_add, q_add, ha.1, hb.1, ha.2 b]
      simp
    · intro v
      rw [map_add, polar_linear_left, ha.2 v, hb.2 v]
      simp
  case smul =>
    intro c a ha
    constructor
    · rw [map_smul, q_scale, ha.1]
      simp
    · intro v
      rw [map_smul, polar_smul_left, ha.2 v]
      simp

theorem null_image_line {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (u v : nullSpace L) :
    L u.val = 0 ∨ L v.val = 0 ∨ L u.val = L v.val := by
  obtain ⟨hu, huorth⟩ := u.property
  obtain ⟨hv, _⟩ := v.property
  by_cases hur : L u.val = 0
  · exact Or.inl hur
  by_cases hvr : L v.val = 0
  · exact Or.inr (Or.inl hvr)
  right
  right
  by_contra hne
  have hval := (singular_orth (L u.val) (L v.val) hur hu (huorth v.val)).mpr
    ⟨hvr, fun heq => hne heq.symm⟩
  have hfalse : (0 : F) ≠ 1 := by decide
  exact hfalse (hv.symm.trans hval)

theorem null_image_card {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E) [Fintype (nullSpace L)] :
    ((Finset.univ : Finset (nullSpace L)).image
      (fun u : nullSpace L => L u.val)).card ≤ 2 := by
  classical
  by_cases hex : ∃ u : nullSpace L, L u.val ≠ 0
  · obtain ⟨u, hu⟩ := hex
    have hsub : ((Finset.univ : Finset (nullSpace L)).image
        (fun v : nullSpace L => L v.val)) ⊆ ({0, L u.val} : Finset E) := by
      intro z hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      rcases null_image_line L u v with h | h | h
      · exact (hu h).elim
      · simp [h]
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
    calc
      ((Finset.univ : Finset (nullSpace L)).image
        (fun v : nullSpace L => L v.val)).card ≤ ({0, L u.val} : Finset E).card :=
          Finset.card_le_card hsub
      _ = 2 := by simp [hu.symm]
  · have hsub : ((Finset.univ : Finset (nullSpace L)).image
        (fun v : nullSpace L => L v.val)) ⊆ ({0} : Finset E) := by
      intro z hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_singleton.mpr (not_not.mp ((not_exists.mp hex) v))
    calc
      ((Finset.univ : Finset (nullSpace L)).image
        (fun v : nullSpace L => L v.val)).card ≤ ({0} : Finset E).card :=
          Finset.card_le_card hsub
      _ = 1 := by simp
      _ ≤ 2 := by decide

def restricted {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) : nullSpace L →ₗ[F] E :=
  L.comp (Submodule.subtype (nullSpace L))

theorem null_range_card {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) : Nat.card (restricted L).range ≤ 2 := by
  classical
  by_cases hex : ∃ u : nullSpace L, L u.val ≠ 0
  · obtain ⟨u, hu⟩ := hex
    have hsub : ((restricted L).range : Set E) ⊆ ({0, L u.val} : Set E) := by
      intro z hz
      obtain ⟨v, rfl⟩ := hz
      rcases null_image_line L u v with h | h | h
      · exact (hu h).elim
      · exact Set.mem_insert_iff.mpr (Or.inl h)
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h.symm))
    change (((restricted L).range : Set E).ncard) ≤ 2
    calc
      (((restricted L).range : Set E).ncard) ≤ ({0, L u.val} : Set E).ncard :=
        Set.ncard_le_ncard hsub
      _ ≤ 2 := by rw [Set.ncard_pair hu.symm]
  · have hsub : ((restricted L).range : Set E) ⊆ ({0} : Set E) := by
      intro z hz
      obtain ⟨v, rfl⟩ := hz
      exact Set.mem_singleton_iff.mpr (not_not.mp ((not_exists.mp hex) v))
    change (((restricted L).range : Set E).ncard) ≤ 2
    calc
      (((restricted L).range : Set E).ncard) ≤ ({0} : Set E).ncard :=
        Set.ncard_le_ncard hsub
      _ ≤ 2 := by simp

theorem null_index_le_two {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) :
    Nat.card (nullSpace L) ≤ 2 * Nat.card (restricted L).toAddMonoidHom.ker := by
  have hprod := AddSubgroup.card_ker_mul_card_range (restricted L).toAddMonoidHom
  calc
    Nat.card (nullSpace L) = Nat.card (restricted L).toAddMonoidHom.ker *
      Nat.card (restricted L).toAddMonoidHom.range := hprod.symm
    _ ≤ Nat.card (restricted L).toAddMonoidHom.ker * 2 :=
      Nat.mul_le_mul_left _ (null_range_card L)
    _ = 2 * Nat.card (restricted L).toAddMonoidHom.ker := by omega

theorem profile_of_nonzero_null {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (u : nullSpace L) (hu : L u.val ≠ 0) (x : U) :
    Q (L x) = 1 ↔ L x ≠ 0 ∧ L x ≠ L u.val :=
  singular_orth (L u.val) (L x) hu u.property.1 (u.property.2 x)

def embed5 (x : E) : Fin 5 → F := fun i =>
  match i with
  | 0 => x 0 + x 1 + x 2 + x 3
  | 1 => x 0 + x 2 + x 3
  | 2 => x 1 + x 2 + x 3
  | 3 => x 3
  | 4 => x 2

theorem five_even (x : E) : (∑ i : Fin 5, embed5 x i) = 0 := by
  revert x
  decide +kernel

theorem five_weight (x : E) :
    let w := ((Finset.univ : Finset (Fin 5)).filter (fun i => embed5 x i = 1)).card
    (w = 0 ∨ w = 2 ∨ w = 4) ∧ (Q x = 1 ↔ w = 2) := by
  revert x
  decide +kernel

theorem five_char (x : E) :
    (∑ i : Fin 5, if embed5 x i = 0 then (1:ℤ) else -1) =
      if x = 0 then 5 else if Q x = 1 then 1 else -3 := by
  revert x
  decide +kernel

def anisLift {U : Type*} [AddCommGroup U] [Module F U]
    (A B C : U →ₗ[F] F) : U →ₗ[F] E :=
  LinearMap.pi ![A, B, C, 0]

theorem anisLift_q {U : Type*} [AddCommGroup U] [Module F U]
    (A B C : U →ₗ[F] F) (x : U) :
    Q (anisLift A B C x) = A x + B x + A x * B x := by
  simp [anisLift, Q]

theorem anisLift_ker_on_rad {U : Type*} [AddCommGroup U] [Module F U]
    (A B C : U →ₗ[F] F) (x : U) (hA : A x = 0) (hB : B x = 0) :
    anisLift A B C x = 0 ↔ C x = 0 := by
  constructor
  · intro h
    have h2 := congrFun h (2 : Fin 4)
    simpa [anisLift] using h2
  · intro hC
    ext i
    fin_cases i <;> simp [anisLift, hA, hB, hC]


theorem polar_symm (a b : E) : pol a b = pol b a := by
  unfold pol
  rw [add_comm a b]
  abel

def betaRight {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (y : U) : U →ₗ[F] F where
  toFun x := pol (L x) (L y)
  map_add' x z := by rw [map_add, polar_linear_left]
  map_smul' c x := by rw [map_smul, polar_smul_left]; rfl

theorem normal_form_general {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (x y : U)
    (hxy : pol (L x) (L y) = 1)
    (hfactor : ∀ u v : U, pol (L u) (L v) =
      pol (L u) (L y) * pol (L x) (L v) +
      pol (L u) (L x) * pol (L y) (L v))
    (hRad : ∀ u : U, (∀ v : U, pol (L u) (L v) = 0) → Q (L u) = 0)
    (u : U) :
    let A := betaRight L y
    let B := betaRight L x
    Q (L u) = A u * Q (L x) + B u * Q (L y) + A u * B u := by
  intro A B
  let a := A u
  let b := B u
  let z : U := a • x + b • y
  have hrad : ∀ v : U, pol (L (u + z)) (L v) = 0 := by
    intro v
    rw [map_add, polar_linear_left, map_add, map_smul, map_smul,
      polar_linear_left, polar_smul_left, polar_smul_left]
    rw [hfactor u v]
    exact (by decide : ∀ p q : F, (p + q) + (p + q) = 0)
      (a * pol (L x) (L v)) (b * pol (L y) (L v))
  have hqrad : Q (L (u + z)) = 0 := hRad (u + z) hrad
  have hbuz : pol (L u) (L z) = 0 := by
    rw [map_add, map_smul, map_smul, polar_linear_right,
      polar_smul_right, polar_smul_right]
    change a * pol (L u) (L x) + b * pol (L u) (L y) = 0
    change a * b + b * a = 0
    exact (by decide : ∀ p q : F, p * q + q * p = 0) a b
  have hqz : Q (L z) = a * Q (L x) + b * Q (L y) + a * b := by
    rw [map_add, map_smul, map_smul, q_add, q_scale, q_scale,
      polar_smul_left, polar_smul_right, hxy]
    simp only [mul_one]
  rw [map_add, q_add, hbuz] at hqrad
  simp only [add_zero] at hqrad
  rw [hqz] at hqrad
  change Q (L u) = a * Q (L x) + b * Q (L y) + a * b
  have hcancel (p q : F) : p + q = 0 → p = q := by
    revert p q
    decide
  exact hcancel _ _ hqrad


theorem normal_form_of_rank2_data {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (x y : U)
    (hxy : pol (L x) (L y) = 1)
    (hx : Q (L x) = 1) (hy : Q (L y) = 1)
    (hfactor : ∀ u v : U, pol (L u) (L v) =
      pol (L u) (L y) * pol (L x) (L v) +
      pol (L u) (L x) * pol (L y) (L v))
    (hRad : ∀ u : U, (∀ v : U, pol (L u) (L v) = 0) → Q (L u) = 0)
    (u : U) :
    let A := betaRight L y
    let B := betaRight L x
    Q (L u) = A u + B u + A u * B u := by
  simpa only [hx, hy, mul_one] using normal_form_general L x y hxy hfactor hRad u

def profileLin {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) : U →ₗ[F] (U →ₗ[F] F) where
  toFun u := betaRight L u
  map_add' u v := by
    ext w
    change pol (L w) (L (u + v)) = pol (L w) (L u) + pol (L w) (L v)
    rw [map_add, polar_linear_right]
  map_smul' c u := by
    ext w
    change pol (L w) (L (c • u)) = c * pol (L w) (L u)
    rw [map_smul, polar_smul_right]

theorem profileLin_apply {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (u v : U) : profileLin L u v = pol (L u) (L v) := by
  change pol (L v) (L u) = pol (L u) (L v)
  exact polar_symm _ _

theorem polar_factor_of_card_four {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E) (x y : U)
    (hxy : pol (L x) (L y) = 1)
    (hcard : ((Finset.univ : Finset U).image (profileLin L)).card = 4) :
    ∀ u v : U, pol (L u) (L v) =
      pol (L u) (L y) * pol (L x) (L v) +
      pol (L u) (L x) * pol (L y) (L v) := by
  classical
  let φ := profileLin L
  let gen : F × F → (U →ₗ[F] F) := fun p => p.1 • φ x + p.2 • φ y
  have hfx_y : (φ x) y = 1 := (profileLin_apply L x y).trans hxy
  have hfy_x : (φ y) x = 1 := by rw [profileLin_apply, polar_symm, hxy]
  have hfx_x : (φ x) x = 0 := (profileLin_apply L x x).trans (polar_self _)
  have hfy_y : (φ y) y = 0 := (profileLin_apply L y y).trans (polar_self _)
  have hinj : Function.Injective gen := by
    rintro ⟨a,b⟩ ⟨c,d⟩ heq
    have hey := congrArg (fun f : U →ₗ[F] F => f y) heq
    have hex := congrArg (fun f : U →ₗ[F] F => f x) heq
    simp only [gen, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hfx_y, hfy_x, hfx_x, hfy_y, mul_one, mul_zero, zero_add, add_zero] at hey hex
    exact Prod.ext hey hex
  have hsub : ((Finset.univ : Finset (F × F)).image gen) ⊆
      (Finset.univ : Finset U).image φ := by
    intro f hf
    obtain ⟨⟨a,b⟩, _, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_image.mpr ⟨a • x + b • y, Finset.mem_univ _, ?_⟩
    simp [gen, φ, map_add, map_smul]
  have hgen_card : ((Finset.univ : Finset (F × F)).image gen).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  have hEq : ((Finset.univ : Finset (F × F)).image gen) =
      (Finset.univ : Finset U).image φ :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hgen_card])
  intro u v
  have hu : φ u ∈ (Finset.univ : Finset U).image φ :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  rw [← hEq] at hu
  obtain ⟨⟨a,b⟩, _, hab⟩ := Finset.mem_image.mp hu
  have hey := congrArg (fun f : U →ₗ[F] F => f y) hab
  have hex := congrArg (fun f : U →ₗ[F] F => f x) hab
  simp only [gen, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hfx_y, hfy_x, hfx_x, hfy_y, mul_one, mul_zero, zero_add, add_zero] at hey hex
  have heyu : (φ u) y = pol (L u) (L y) := profileLin_apply L u y
  have hexu : (φ u) x = pol (L u) (L x) := profileLin_apply L u x
  rw [heyu] at hey
  rw [hexu] at hex
  have hv := congrArg (fun f : U →ₗ[F] F => f v) hab
  simp only [gen, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hv
  have hxu : (φ x) v = pol (L x) (L v) := profileLin_apply L x v
  have hyu : (φ y) v = pol (L y) (L v) := profileLin_apply L y v
  have huu : (φ u) v = pol (L u) (L v) := profileLin_apply L u v
  rw [hxu, hyu, huu, hey, hex] at hv
  exact hv.symm


theorem nonzero_polar_of_card_four {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E)
    (hcard : ((Finset.univ : Finset U).image (profileLin L)).card = 4) :
    ∃ x y : U, pol (L x) (L y) = 1 := by
  classical
  by_contra hnone
  have hzero (x y : U) : pol (L x) (L y) = 0 := by
    by_contra hne
    have hone : pol (L x) (L y) = 1 :=
      (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hne
    exact hnone ⟨x, y, hone⟩
  have hφzero (x : U) : profileLin L x = 0 := by
    ext y
    rw [profileLin_apply]
    exact hzero x y
  have hsub : ((Finset.univ : Finset U).image (profileLin L)) ⊆
      ({0} : Finset (U →ₗ[F] F)) := by
    intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_singleton.mpr (hφzero x)
  have hc := Finset.card_le_card hsub
  rw [hcard] at hc
  simp only [Finset.card_singleton] at hc
  omega


theorem module_add_self {U : Type*} [AddCommGroup U] [Module F U]
    (u : U) : u + u = 0 := by
  have h2 : (1 + 1 : F) = 0 := by decide
  calc
    u + u = (1 + 1 : F) • u := by simp [add_smul]
    _ = 0 := by simp [h2]

theorem radical_vanishes_of_bias {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E)
    (hcount : 4 * ((Finset.univ : Finset U).filter
      (fun u => Q (L u) = 1)).card = 3 * Fintype.card U) :
    ∀ r : U, (∀ v : U, pol (L r) (L v) = 0) → Q (L r) = 0 := by
  classical
  intro r hr
  by_contra hqr
  have hqr1 : Q (L r) = 1 := (by decide : ∀ a : F, a ≠ 0 → a = 1) _ hqr
  have hshift (u : U) : Q (L (u + r)) = Q (L u) + 1 := by
    have horth : pol (L u) (L r) = 0 := by rw [polar_symm]; exact hr u
    rw [map_add, q_add, hqr1, horth, add_zero]
  let e : {u : U // Q (L u) = 0} ≃ {u : U // Q (L u) = 1} :=
    { toFun := fun u => ⟨u.val + r, by rw [hshift, u.property, zero_add]⟩
      invFun := fun u => ⟨u.val + r, by
        rw [hshift, u.property]
        exact (by decide : (1 + 1 : F) = 0)⟩
      left_inv := by
        intro u
        apply Subtype.ext
        simp only [add_assoc, module_add_self, add_zero]
      right_inv := by
        intro u
        apply Subtype.ext
        simp only [add_assoc, module_add_self, add_zero] }
  have heqcount : ((Finset.univ : Finset U).filter (fun u => Q (L u) = 0)).card =
      ((Finset.univ : Finset U).filter (fun u => Q (L u) = 1)).card := by
    simpa only [Fintype.card_subtype, Finset.card_filter] using Fintype.card_congr e
  have hnot : ((Finset.univ : Finset U).filter (fun u => ¬ Q (L u) = 1)).card =
      ((Finset.univ : Finset U).filter (fun u => Q (L u) = 0)).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ a : F, (¬a = 1) ↔ a = 0) (Q (L u))
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset U)) (fun u => Q (L u) = 1)
  rw [hnot, heqcount] at htotal
  simp only [Finset.card_univ] at htotal
  have hpos : 0 < Fintype.card U := Fintype.card_pos
  omega


def linearQ_of_zero_polar {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E)
    (hzero : ∀ u v : U, pol (L u) (L v) = 0) : U →ₗ[F] F where
  toFun u := Q (L u)
  map_add' u v := by
    rw [map_add, q_add, hzero u v, add_zero]
  map_smul' c u := by
    rw [map_smul, q_scale]
    simp only [RingHom.id_apply, smul_eq_mul]

theorem rank_zero_retarget {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E)
    (hzero : ∀ u v : U, pol (L u) (L v) = 0)
    (C : U →ₗ[F] F) (u : U) :
    Q (anisLift (linearQ_of_zero_polar L hzero) 0 C u) = Q (L u) ∧
    (Q (L u) = 0 →
      (anisLift (linearQ_of_zero_polar L hzero) 0 C u = 0 ↔ C u = 0)) := by
  constructor
  · simpa [linearQ_of_zero_polar] using anisLift_q (linearQ_of_zero_polar L hzero) 0 C u
  · intro hu
    exact anisLift_ker_on_rad (linearQ_of_zero_polar L hzero) 0 C u hu rfl


theorem linear_one_half {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (B : U →ₗ[F] F) (y : U) (hBy : B y = 1) :
    2 * ((Finset.univ : Finset U).filter (fun u => B u = 1)).card =
      Fintype.card U := by
  classical
  have hshift (u : U) : B (u + y) = B u + 1 := by
    rw [map_add, hBy]
  let e : {u : U // B u = 0} ≃ {u : U // B u = 1} :=
    { toFun := fun u => ⟨u.val + y, by rw [hshift, u.property, zero_add]⟩
      invFun := fun u => ⟨u.val + y, by
        rw [hshift, u.property]
        exact (by decide : (1 + 1 : F) = 0)⟩
      left_inv := by
        intro u
        apply Subtype.ext
        simp only [add_assoc, module_add_self, add_zero]
      right_inv := by
        intro u
        apply Subtype.ext
        simp only [add_assoc, module_add_self, add_zero] }
  have heqcount : ((Finset.univ : Finset U).filter (fun u => B u = 0)).card =
      ((Finset.univ : Finset U).filter (fun u => B u = 1)).card := by
    simpa only [Fintype.card_subtype, Finset.card_filter] using Fintype.card_congr e
  have hnot : ((Finset.univ : Finset U).filter (fun u => ¬ B u = 1)).card =
      ((Finset.univ : Finset U).filter (fun u => B u = 0)).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ a : F, (¬a = 1) ↔ a = 0) (B u)
  have htotal := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset U)) (fun u => B u = 1)
  rw [hnot, heqcount] at htotal
  simpa only [two_mul, Finset.card_univ] using htotal


theorem anis_values_of_bias {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E) (x y : U)
    (hxy : pol (L x) (L y) = 1)
    (hfactor : ∀ u v : U, pol (L u) (L v) =
      pol (L u) (L y) * pol (L x) (L v) +
      pol (L u) (L x) * pol (L y) (L v))
    (hcount : 4 * ((Finset.univ : Finset U).filter
      (fun u => Q (L u) = 1)).card = 3 * Fintype.card U) :
    Q (L x) = 1 ∧ Q (L y) = 1 := by
  classical
  let A := betaRight L y
  let B := betaRight L x
  have hRad := radical_vanishes_of_bias L hcount
  have hq (u : U) : Q (L u) = A u * Q (L x) + B u * Q (L y) + A u * B u :=
    normal_form_general L x y hxy hfactor hRad u
  have hAx : A x = 1 := hxy
  have hBy : B y = 1 := by
    change pol (L y) (L x) = 1
    rw [polar_symm, hxy]
  have hbound (P : U →ₗ[F] F) (v : U) (hPv : P v = 1)
      (hsub : ∀ u : U, Q (L u) = 1 → P u = 1) : False := by
    have hs : ((Finset.univ : Finset U).filter (fun u => Q (L u) = 1)) ⊆
      ((Finset.univ : Finset U).filter (fun u => P u = 1)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hsub u hu
    have hc := Finset.card_le_card hs
    have hh := linear_one_half P v hPv
    have hp : 0 < Fintype.card U := Fintype.card_pos
    omega
  constructor
  · by_contra hne
    have hx0 : Q (L x) = 0 := (by decide : ∀ a : F, a ≠ 1 → a = 0) _ hne
    apply hbound B y hBy
    intro u hu
    by_contra hBu
    have hBu0 : B u = 0 := (by decide : ∀ a : F, a ≠ 1 → a = 0) _ hBu
    have hq0 : Q (L u) = 0 := by simpa [hx0, hBu0] using hq u
    exact (by decide : (0 : F) ≠ 1) (hq0.symm.trans hu)
  · by_contra hne
    have hy0 : Q (L y) = 0 := (by decide : ∀ a : F, a ≠ 1 → a = 0) _ hne
    apply hbound A x hAx
    intro u hu
    by_contra hAu
    have hAu0 : A u = 0 := (by decide : ∀ a : F, a ≠ 1 → a = 0) _ hAu
    have hq0 : Q (L u) = 0 := by simpa [hy0, hAu0] using hq u
    exact (by decide : (0 : F) ≠ 1) (hq0.symm.trans hu)


theorem rank_two_retarget {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E)
    (hcard : ((Finset.univ : Finset U).image (profileLin L)).card = 4)
    (hcount : 4 * ((Finset.univ : Finset U).filter
      (fun u => Q (L u) = 1)).card = 3 * Fintype.card U)
    (C : U →ₗ[F] F) :
    ∃ A B : U →ₗ[F] F,
      (∀ u : U, Q (anisLift A B C u) = Q (L u)) ∧
      (∀ u ∈ nullSpace L, anisLift A B C u = 0 ↔ C u = 0) := by
  obtain ⟨x, y, hxy⟩ := nonzero_polar_of_card_four L hcard
  let A := betaRight L y
  let B := betaRight L x
  have hfactor := polar_factor_of_card_four L x y hxy hcard
  obtain ⟨hx, hy⟩ := anis_values_of_bias L x y hxy hfactor hcount
  have hRad := radical_vanishes_of_bias L hcount
  refine ⟨A, B, ?_, ?_⟩
  · intro u
    rw [anisLift_q]
    exact (normal_form_of_rank2_data L x y hxy hx hy hfactor hRad u).symm
  · intro u hu
    have hAu : A u = 0 := hu.2 y
    have hBu : B u = 0 := hu.2 x
    exact anisLift_ker_on_rad A B C u hAu hBu


theorem zero_polar_of_card_one {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E)
    (hcard : ((Finset.univ : Finset U).image (profileLin L)).card = 1) :
    ∀ u v : U, pol (L u) (L v) = 0 := by
  classical
  let S : Finset (U →ₗ[F] F) := (Finset.univ : Finset U).image (profileLin L)
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hcard
  have h0mem : (0 : U →ₗ[F] F) ∈ S := by
    have hm : profileLin L (0 : U) ∈ S :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    simpa [S] using hm
  have hf0 : f = 0 := by
    have hh : (0 : U →ₗ[F] F) ∈ ({f} : Finset (U →ₗ[F] F)) := by
      simpa only [S, hf] using h0mem
    exact (Finset.mem_singleton.mp hh).symm
  intro u v
  have hu : profileLin L u ∈ S :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hzero : profileLin L u = 0 := by
    have hh : profileLin L u ∈ ({f} : Finset (U →ₗ[F] F)) := by
      simpa only [S, hf] using hu
    simpa [hf0] using hh
  have heval := congrArg (fun w : U →ₗ[F] F => w v) hzero
  simpa only [profileLin_apply, LinearMap.zero_apply] using heval

theorem rank_zero_retarget_of_card_one {U : Type*} [AddCommGroup U] [Module F U]
    [Fintype U] (L : U →ₗ[F] E)
    (hcard : ((Finset.univ : Finset U).image (profileLin L)).card = 1)
    (C : U →ₗ[F] F) :
    ∃ A B : U →ₗ[F] F,
      (∀ u : U, Q (anisLift A B C u) = Q (L u)) ∧
      (∀ u ∈ nullSpace L, anisLift A B C u = 0 ↔ C u = 0) := by
  let hzero := zero_polar_of_card_one L hcard
  let A := linearQ_of_zero_polar L hzero
  refine ⟨A, 0, ?_, ?_⟩
  · intro u
    exact (rank_zero_retarget L hzero C u).1
  · intro u hu
    exact (rank_zero_retarget L hzero C u).2 hu.1

end ScratchProfile60350

namespace ScratchProfile60350

theorem nonzero_polar_forces_positive {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (a : nullSpace L) (ha : L a.val ≠ 0) (x y : U)
    (h : pol (L x) (L y) = 1) : Q (L x) = 1 := by
  apply (profile_of_nonzero_null L a ha x).mpr
  constructor
  · intro he
    have hn : pol (0 : E) (L y) = 0 := by
      simp only [pol,zero_add,q_zero,add_zero]
      exact (by decide : ∀ t : F, t+t=0) _
    rw [he,hn] at h
    exact zero_ne_one h
  · intro he
    rw [he,a.property.2 y] at h
    exact zero_ne_one h

theorem common_orth_vanishes {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (a : nullSpace L) (ha : L a.val ≠ 0) (x y z : U)
    (hxy : pol (L x) (L y) = 1) (hzx : pol (L z) (L x) = 0) (hzy : pol (L z) (L y) = 0) :
    Q (L z) = 0 := by
  by_contra hne
  have hqz : Q (L z) = 1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ hne
  have hqx := nonzero_polar_forces_positive L a ha x y hxy
  have hz : pol (L x) (L z) = 0 := (polar_symm _ _).trans hzx
  have hq : Q (L (x+z)) = 0 := by
    rw [map_add,q_add,hqx,hqz,hz]
    decide
  have hb : pol (L (x+z)) (L y) = 1 := by
    rw [map_add,polar_linear_left,hxy,hzy,add_zero]
  have he := nonzero_polar_forces_positive L a ha (x+z) y hb
  exact zero_ne_one (hq.symm.trans he)

theorem anis_of_nonzero_null_left {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (a : nullSpace L) (ha : L a.val ≠ 0) (x y : U)
    (hxy : pol (L x) (L y) = 1) (u : U) :
    Q (L u) = (betaRight L y) u + (betaRight L x) u + (betaRight L y) u * (betaRight L x) u := by
  let A := betaRight L y
  let B := betaRight L x
  let p := A u
  let q := B u
  let z := p • x + q • y
  have hyx : pol (L y) (L x) = 1 := (polar_symm _ _).trans hxy
  have hA : A x = 1 := hxy
  have hB : B y = 1 := hyx
  have hzx : pol (L (u+z)) (L x) = 0 := by
    change pol (L (u+(p • x + q • y))) (L x) = 0
    rw [map_add,polar_linear_left,map_add,map_smul,map_smul,polar_linear_left,
      polar_smul_left,polar_smul_left,polar_self,hyx,mul_one,mul_zero,zero_add]
    exact (by decide : ∀ t : F, t+t=0) q
  have hzy : pol (L (u+z)) (L y) = 0 := by
    change pol (L (u+(p • x + q • y))) (L y) = 0
    rw [map_add,polar_linear_left,map_add,map_smul,map_smul,polar_linear_left,
      polar_smul_left,polar_smul_left,polar_self,hxy,mul_one,mul_zero,add_zero]
    exact (by decide : ∀ t : F, t+t=0) p
  have hz := common_orth_vanishes L a ha x y (u+z) hxy hzx hzy
  have hzu : pol (L u) (L z) = 0 := by
    change pol (L u) (L (p • x + q • y)) = 0
    rw [map_add, map_smul,map_smul,polar_linear_right,polar_smul_right,polar_smul_right]
    exact (by decide : ∀ p q : F, p*q+q*p=0) p q
  have hqz : Q (L z) = p+q+p*q := by
    change Q (L (p • x + q • y)) = _
    rw [map_add,map_smul,map_smul,q_add,q_scale,q_scale,polar_smul_left,polar_smul_right,
      nonzero_polar_forces_positive L a ha x y hxy,nonzero_polar_forces_positive L a ha y x hyx,hxy]
    simp only [mul_one]
  rw [map_add,q_add,hzu,add_zero,hqz] at hz
  exact (by decide : ∀ s t : F, s+t=0 → s=t) _ _ hz

end ScratchProfile60350

namespace ScratchProfile60350

private noncomputable def profileCount {U : Type*} [AddCommGroup U] [Module F U] (L : U →ₗ[F] E) : ℕ :=
  Nat.card (Set.range (fun u : U => fun v : U => pol (L u) (L v)))

def IsFlexible {U : Type*} [AddCommGroup U] [Module F U] (L : U →ₗ[F] E) : Prop :=
  profileCount L = 1 ∨
    (profileCount L = 4 ∧ 4 * Nat.card {u : U // Q (L u) = 1} = 3 * Nat.card U)

theorem card_four_of_anis {U : Type*} [AddCommGroup U] [Module F U] [Finite U]
    (L : U →ₗ[F] E) (A B : U →ₗ[F] F) (x y : U)
    (Ax : A x = 1) (Ay : A y = 0) (Bx : B x = 0) (By : B y = 1)
    (hq : ∀ u, Q (L u) = A u + B u + A u * B u) : IsFlexible L := by
  classical
  let C : U →ₗ[F] F × F := A.prod B
  have hsur : Function.Surjective C := by
    rintro ⟨a,b⟩
    refine ⟨a • x + b • y,?_⟩
    apply Prod.ext
    · change A (a • x + b • y) = a
      simp [Ax,Ay,smul_eq_mul]
    · change B (a • x + b • y) = b
      simp [Bx,By,smul_eq_mul]
  let P (p : F × F) (v : U) : F := p.1 * B v + p.2 * A v
  have hP : Function.Injective P := by
    intro a b heq
    apply Prod.ext
    · simpa [P,By,Ay] using congrFun heq y
    · simpa [P,Bx,Ax] using congrFun heq x
  have hpol (u v : U) : pol (L u) (L v) = P (C u) v := by
    rw [pol, ← map_add L, hq,hq,hq,map_add,map_add]
    change (A u + A v) + (B u + B v) + (A u + A v)*(B u+B v) +
      (A u+B u+A u*B u) + (A v+B v+A v*B v) = A u*B v+B u*A v
    exact (by decide : ∀ a b c d : F,
      (a+c)+(b+d)+(a+c)*(b+d)+(a+b+a*b)+(c+d+c*d)=a*d+b*c) _ _ _ _
  have heq : Set.range (fun u : U => fun v : U => pol (L u) (L v)) = Set.range P := by
    ext f
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨C u,funext (fun v => (hpol u v).symm)⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨u,hu⟩ := hsur p
      exact ⟨u,funext (fun v => by change pol (L u) (L v) = _; rw [hpol,hu])⟩
  right
  refine ⟨?_,?_⟩
  · unfold profileCount
    rw [heq,←Nat.card_congr (Equiv.ofInjective P hP)]
    simp [Nat.card_eq_fintype_card, Fintype.card_prod, F, ZMod.card]
  · letI : Fintype U := Fintype.ofFinite U
    have hcard : Nat.card C.range = 4 := by
      rw [LinearMap.range_eq_top.mpr hsur, Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule F (F × F)) ≃ₗ[F] _).toEquiv]
      simp [Nat.card_eq_fintype_card,Fintype.card_prod,F,ZMod.card]
    have hm : Nat.card C.ker * Nat.card C.range = Nat.card U := AddSubgroup.card_ker_mul_card_range C.toAddMonoidHom
    rw [hcard] at hm
    have hz (u : U) : Q (L u) ≠ 1 ↔ u ∈ C.ker := by
      rw [hq,LinearMap.mem_ker]
      change (A u + B u + A u * B u ≠ 1) ↔ (A u,B u) = (0,0)
      exact (by decide : ∀ a b : F, a+b+a*b ≠ 1 ↔ (a,b)=(0,0)) _ _
    have hf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U)) (fun u => Q (L u) = 1)
    have hK : Nat.card C.ker = ((Finset.univ : Finset U).filter (fun u => Q (L u) ≠ 1)).card := by
      rw [show ((Finset.univ : Finset U).filter (fun u => Q (L u) ≠ 1)) = Finset.univ.filter (fun u => u ∈ C.ker) by
        ext u; simp [hz]]
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have hO : Nat.card {u : U // Q (L u) = 1} = ((Finset.univ : Finset U).filter (fun u => Q (L u) = 1)).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [Finset.card_univ] at hf
    have hU : Nat.card U = Fintype.card U := Nat.card_eq_fintype_card
    change 4 * Nat.card {u : U // Q (L u) = 1} = 3 * Nat.card U
    rw [←hO,←hK,←hU] at hf
    omega

theorem flexible_of_nonzero_null {U : Type*} [AddCommGroup U] [Module F U] [Finite U]
    (L : U →ₗ[F] E) (a : nullSpace L) (ha : L a.val ≠ 0) : IsFlexible L := by
  classical
  by_cases nz : ∃ x y, pol (L x) (L y) ≠ 0
  · obtain ⟨x,y,hxy⟩ := nz
    have hp : pol (L x) (L y) = 1 := (by decide : ∀ z : F, z ≠ 0 → z = 1) _ hxy
    have hyx : pol (L y) (L x) = 1 := (polar_symm _ _).trans hp
    exact card_four_of_anis L (betaRight L y) (betaRight L x) x y hp (polar_self _) (polar_self _) hyx
      (anis_of_nonzero_null_left L a ha x y hp)
  · push Not at nz
    left
    unfold profileCount
    have hh : Set.range (fun u : U => fun v : U => pol (L u) (L v)) = {fun _ => 0} := by
      ext f
      constructor
      · rintro ⟨u,rfl⟩
        exact funext (nz u)
      · intro h
        have e : f = fun _ => (0 : F) := h
        subst f
        exact ⟨0,funext (nz _)⟩
    rw [hh]
    exact Nat.card_unique

end ScratchProfile60350

namespace ScratchProfile60350

theorem profile_count_eq {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    (L : U →ₗ[F] E) : profileCount L = ((Finset.univ : Finset U).image (profileLin L)).card := by
  classical
  let s := (Finset.univ : Finset U).image (profileLin L)
  let e : s ≃ Set.range (fun u : U => fun v : U => pol (L u) (L v)) := Equiv.ofBijective
    (fun l : s => ⟨fun v => l.val v, by
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp l.property
      exact ⟨u,funext (fun v => by rw [←hu]; exact (profileLin_apply L u v).symm)⟩⟩) (by
      constructor
      · intro a b hab
        apply Subtype.ext
        ext v
        exact congrFun (congrArg Subtype.val hab) v
      · intro a
        obtain ⟨u,hu⟩ := a.property
        refine ⟨⟨profileLin L u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩⟩,?_⟩
        apply Subtype.ext
        funext v
        exact (profileLin_apply L u v).trans (congrFun hu v))
  change Nat.card _ = s.card
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem retarget_flexible {U : Type*} [AddCommGroup U] [Module F U] [Finite U]
    (L : U →ₗ[F] E) (hf : IsFlexible L) (C : U →ₗ[F] F) :
    ∃ R : U →ₗ[F] E, (∀ u, Q (R u) = Q (L u)) ∧
      ∀ u ∈ nullSpace L, R u = 0 ↔ C u = 0 := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  rcases hf with h | ⟨hp,hq⟩
  · obtain ⟨A,B,hA,hB⟩ := rank_zero_retarget_of_card_one L ((profile_count_eq L).symm.trans h) C
    exact ⟨anisLift A B C,hA,hB⟩
  · have hc : 4 * ((Finset.univ : Finset U).filter (fun u => Q (L u) = 1)).card = 3 * Fintype.card U := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hq
    obtain ⟨A,B,hA,hB⟩ := rank_two_retarget L ((profile_count_eq L).symm.trans hp) hc C
    exact ⟨anisLift A B C,hA,hB⟩

theorem mem_null_of_zero {U : Type*} [AddCommGroup U] [Module F U]
    (L : U →ₗ[F] E) (u : U) (hu : L u = 0) : u ∈ nullSpace L := by
  refine ⟨by rw [hu,q_zero],fun v => ?_⟩
  rw [hu]
  simp only [pol,zero_add,q_zero,add_zero]
  exact (by decide : ∀ t : F, t+t=0) _

theorem null_eq_of_profile {U : Type*} [AddCommGroup U] [Module F U]
    (L M : U →ₗ[F] E) (he : ∀ u, Q (L u) = Q (M u)) : nullSpace L = nullSpace M := by
  classical
  have hp (u v : U) : pol (L u) (L v) = pol (M u) (M v) := by
    simp only [pol,←map_add,he]
  ext u
  change (Q (L u) = 0 ∧ ∀ v, pol (L u) (L v) = 0) ↔
    (Q (M u) = 0 ∧ ∀ v, pol (M u) (M v) = 0)
  simp only [he,hp]

theorem flex_eq_of_profile {U : Type*} [AddCommGroup U] [Module F U]
    (L M : U →ₗ[F] E) (he : ∀ u, Q (L u) = Q (M u)) : IsFlexible L ↔ IsFlexible M := by
  have hp (u v : U) : pol (L u) (L v) = pol (M u) (M v) := by
    simp only [pol,←map_add,he]
  simp only [IsFlexible,profileCount,hp,he]

end ScratchProfile60350

namespace ScratchKernel60350

open Submodule
abbrev F := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F V] [Finite V]

theorem eq_of_le_card (A B : Submodule F V) (h : A ≤ B)
    (hc : Nat.card A = Nat.card B) : A = B := by
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc)
  have hin : Function.Injective (Submodule.inclusion h) := by
    intro x y hz
    exact Subtype.ext (congrArg (fun z : B => z.val) hz)
  have hsurj : Function.Surjective (Submodule.inclusion h) := by
    have hs := Finite.surjective_of_injective (f := (Submodule.inclusion h) ∘ e.symm)
      (hin.comp e.symm.injective)
    intro y
    obtain ⟨z,hz⟩ := hs y
    exact ⟨e.symm z,hz⟩
  refine le_antisymm h (fun x hx => ?_)
  obtain ⟨z,hz⟩ := hsurj ⟨x,hx⟩
  have eq : z.val = x := congrArg Subtype.val hz
  exact eq ▸ z.property

theorem card_finrank (A : Submodule F V) : Nat.card A = 2^Module.finrank F A := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := A)]
  rw [Nat.card_eq_fintype_card,ZMod.card]


theorem exists_form_index_two (A B : Submodule F V) (h : B ≤ A)
    (hc : Nat.card A = 2 * Nat.card B) :
    ∃ l : V →ₗ[F] F, ∀ x ∈ A, l x = 0 ↔ x ∈ B := by
  classical
  have hdim : Module.finrank F A = Module.finrank F B + 1 := by
    rw [card_finrank A,card_finrank B] at hc
    apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    change 2^Module.finrank F A = 2^(Module.finrank F B+1)
    rw [hc,pow_succ,mul_comm]
  have hn : ∃ x ∈ A, x ∉ B := by
    by_contra! hn
    have hz : A = B := le_antisymm hn h
    rw [hz] at hdim
    omega
  obtain ⟨x,hx,hxB⟩ := hn
  obtain ⟨l,hl,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxB inferInstance
  let L : A →ₗ[F] F := l.comp A.subtype
  have hs : Function.Surjective L := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0,by simpa using hy.symm⟩
    · refine ⟨⟨x,hx⟩,?_⟩
      change l x = y
      exact (by decide : ∀ u v : F, u ≠ 0 → v ≠ 0 → u = v) _ _ hl hy
  have hrank : Module.finrank F L.range = 1 := by
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self]
  have hker := L.finrank_range_add_finrank_ker
  rw [hrank,hdim] at hker
  let C : Submodule F V := L.ker.map A.subtype
  have hC : Module.finrank F C = Module.finrank F L.ker :=
    Submodule.finrank_map_subtype_eq A L.ker
  have hBC : B ≤ C := by
    intro y hy
    refine ⟨⟨y,h hy⟩,?_ ,rfl⟩
    have hm' : l y ∈ B.map l := Submodule.mem_map.mpr ⟨y,hy,rfl⟩
    rw [hm, Submodule.mem_bot] at hm'
    exact LinearMap.mem_ker.mpr hm'
  have hc' : Nat.card B = Nat.card C := by
    rw [card_finrank B,card_finrank C,hC]
    congr 1
    omega
  have eq : B = C := eq_of_le_card B C hBC hc'
  refine ⟨l,fun y hy => ?_⟩
  rw [eq]
  constructor
  · intro h0
    exact ⟨⟨y,hy⟩,LinearMap.mem_ker.mpr h0,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact LinearMap.mem_ker.mp hz


theorem card_between_index_two (K C A : Submodule F V) (hKC : K ≤ C) (hCA : C ≤ A)
    (hbound : Nat.card A ≤ 2 * Nat.card K) :
    Nat.card A = Nat.card C ∨ Nat.card A = 2 * Nat.card C := by
  have h1 : Module.finrank F K ≤ Module.finrank F C := Submodule.finrank_mono hKC
  have h2 : Module.finrank F C ≤ Module.finrank F A := Submodule.finrank_mono hCA
  have hd : Module.finrank F A ≤ Module.finrank F K+1 := by
    by_contra! hn
    have hp := Nat.pow_lt_pow_right (a := 2) (by decide) hn
    rw [pow_succ,mul_comm (2^Module.finrank F K) 2,←card_finrank K,←card_finrank A] at hp
    exact (not_lt_of_ge hbound) hp
  have hm : Module.finrank F A = Module.finrank F C ∨
      Module.finrank F A = Module.finrank F C+1 := by omega
  rcases hm with e | e
  · left
    rw [card_finrank A,card_finrank C,e]
  · right
    rw [card_finrank A,card_finrank C,e,pow_succ,mul_comm]

end ScratchKernel60350

namespace ScratchOverlapIndex60350

abbrev F := ZMod 2

variable {V E : Type*} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup E] [Module F E]


theorem restricted_card (W : Submodule F V) (f : V →ₗ[F] E) :
    Nat.card ↥(W ⊓ LinearMap.ker f) * Nat.card (LinearMap.range (f.comp W.subtype)) = Nat.card W := by
  let A := f.comp W.subtype
  let kerEquiv : ↥(W ⊓ LinearMap.ker f) ≃ ↥A.ker := {
    toFun := fun x => ⟨⟨x.val,x.property.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property.2)⟩
    invFun := fun x => ⟨x.val.val, ⟨x.val.property, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  rw [Nat.card_congr kerEquiv]
  exact AddSubgroup.card_ker_mul_card_range A.toAddMonoidHom


theorem restricted_index_le_two (W : Submodule F V) (f : V →ₗ[F] E)
    (hf : ∀ u v : W, f u.val = 0 ∨ f v.val = 0 ∨ f u.val = f v.val) :
    Nat.card W ≤ 2 * Nat.card ↥(W ⊓ LinearMap.ker f) := by
  classical
  let A := f.comp W.subtype
  have hcard : Nat.card A.range ≤ 2 := by
    by_cases hn : ∃ x : W, f x.val ≠ 0
    · obtain ⟨x,hx⟩ := hn
      have sub : ∀ y : A.range, y.val = 0 ∨ y.val = f x.val := by
        rintro ⟨y,z,rfl⟩
        rcases hf x z with h | h | h
        · exact (hx h).elim
        · exact Or.inl h
        · exact Or.inr h.symm
      let e : A.range → Bool := fun y => decide (y.val ≠ 0)
      have hi : Function.Injective e := by
        intro u v he
        apply Subtype.ext
        have he' : (u.val = 0) ↔ v.val = 0 := by simpa [e,decide_eq_decide] using he
        rcases sub u with hu | hu <;> rcases sub v with hv | hv <;> simp_all
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective e hi
    · push Not at hn
      have hs : Subsingleton A.range := ⟨by
        rintro ⟨u,x,rfl⟩ ⟨v,y,rfl⟩
        exact Subtype.ext ((hn x).trans (hn y).symm)⟩
      have h := Nat.card_le_card_of_injective (fun _ : A.range => ())
        (fun _ _ _ => hs.elim _ _)
      have hc : Nat.card Unit = 1 := by simp [Nat.card_eq_fintype_card]
      omega
  rw [← restricted_card W f]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (Nat.card ↥(W ⊓ LinearMap.ker f)) hcard

end ScratchOverlapIndex60350

namespace ScratchProfile60350

theorem side_necessity {U W : Type*} [AddCommGroup U] [Module F U] [Finite U]
    [AddCommGroup W] [Module F W] [Finite W]
    (L : W →ₗ[F] E) (i : U →ₗ[F] W) (C : Submodule F U)
    (h1 : (L.comp i).ker ≤ C) (h2 : C ≤ (nullSpace L).comap i) :
    Nat.card ((nullSpace L).comap i) = Nat.card C ∨
      (IsFlexible L ∧ Nat.card ((nullSpace L).comap i) = 2 * Nat.card C) := by
  let A := (nullSpace L).comap i
  let M := L.comp i
  have he : A ⊓ M.ker = M.ker := inf_eq_right.mpr (h1.trans h2)
  have hr : Nat.card A ≤ 2 * Nat.card M.ker := by
    rw [←he]
    apply ScratchOverlapIndex60350.restricted_index_le_two A M
    intro u v
    exact null_image_line L ⟨i u.val,u.property⟩ ⟨i v.val,v.property⟩
  by_cases h : Nat.card A = Nat.card C
  · exact Or.inl h
  · have hc := (ScratchKernel60350.card_between_index_two M.ker C A h1 h2 hr).resolve_left h
    have hx : ∃ u ∈ A, u ∉ C := by
      by_contra! hn
      exact h (congrArg (fun S : Submodule F U => Nat.card ↥S) (le_antisymm hn h2))
    obtain ⟨u,hu,huC⟩ := hx
    have hL : L (i u) ≠ 0 := fun hz => huC (h1 (LinearMap.mem_ker.mpr hz))
    exact Or.inr ⟨flexible_of_nonzero_null L ⟨i u,hu⟩ hL,hc⟩

theorem side_retarget {U W : Type*} [AddCommGroup U] [Module F U] [Finite U]
    [AddCommGroup W] [Module F W] [Finite W]
    (L : W →ₗ[F] E) (i : U →ₗ[F] W) (hi : Function.Injective i) (C : Submodule F U)
    (hl : C ≤ (nullSpace L).comap i)
    (hc : Nat.card ((nullSpace L).comap i) = Nat.card C ∨
      (IsFlexible L ∧ Nat.card ((nullSpace L).comap i) = 2 * Nat.card C)) :
    ∃ R : W →ₗ[F] E, (∀ w, Q (R w) = Q (L w)) ∧ (R.comp i).ker = C := by
  classical
  let A := (nullSpace L).comap i
  have make (l : W →ₗ[F] F) (hf : IsFlexible L) (hs : ∀ u ∈ A, l (i u) = 0 ↔ u ∈ C) :
      ∃ R : W →ₗ[F] E, (∀ w, Q (R w) = Q (L w)) ∧ (R.comp i).ker = C := by
    obtain ⟨R,hR,hker⟩ := retarget_flexible L hf l
    refine ⟨R,hR,?_⟩
    ext u
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    have eq := null_eq_of_profile R L hR
    constructor
    · intro hu
      have huL : i u ∈ nullSpace L := eq ▸ (mem_null_of_zero R _ hu)
      exact (hs u huL).mp ((hker _ huL).mp hu)
    · intro hu
      have huL : i u ∈ nullSpace L := hl hu
      exact (hker _ huL).mpr ((hs u huL).mpr hu)
  rcases hc with hc | ⟨hf,hc⟩
  · have eq : C = A := ScratchKernel60350.eq_of_le_card C A hl hc.symm
    by_cases hf : IsFlexible L
    · apply make 0 hf
      intro u hu
      simp [eq,hu]
    · refine ⟨L,fun _ => rfl,?_⟩
      rw [eq]
      ext u
      rw [LinearMap.mem_ker,LinearMap.comp_apply]
      constructor
      · exact mem_null_of_zero L _
      · intro hu
        by_contra hne
        exact hf (flexible_of_nonzero_null L ⟨i u,hu⟩ hne)
  · obtain ⟨a,ha⟩ := ScratchKernel60350.exists_form_index_two A C hl hc
    obtain ⟨j,hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    apply make (a.comp j) hf
    intro u hu
    rw [LinearMap.comp_apply, show j (i u) = u from LinearMap.congr_fun hj u]
    exact ha u hu

end ScratchProfile60350


open scoped BigOperators

namespace ScratchAlign60350

def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  revert a b
  decide

def char {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (f : U →ₗ[ZMod 2] ZMod 2) : AddChar U ℤ where
  toFun x := sign (f x)
  map_zero_eq_one' := by simp [sign]
  map_add_eq_mul' x y := by rw [map_add, sign_add]

theorem char_injective {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] :
    Function.Injective (char (U := U)) := by
  intro f g heq
  ext x
  have hx := congrArg (fun c : AddChar U ℤ => c x) heq
  change sign (f x) = sign (g x) at hx
  exact (by decide : ∀ a b : ZMod 2, sign a = sign b → a = b) (f x) (g x) hx

theorem orth {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] (f g : U →ₗ[ZMod 2] ZMod 2) :
    (∑ x : U, sign (f x) * sign (g x)) =
      if f = g then (Fintype.card U : ℤ) else 0 := by
  classical
  have heq : f + g = 0 ↔ f = g := by
    constructor
    · intro h
      ext x
      have hx := LinearMap.congr_fun h x
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at hx
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (f x) (g x) hx
    · intro h
      subst g
      ext x
      simp only [LinearMap.add_apply, LinearMap.zero_apply]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) (f x)
  have hz : char (U := U) (0 : U →ₗ[ZMod 2] ZMod 2) = 0 := by
    ext x
    simp [char, sign]
  calc
    (∑ x : U, sign (f x) * sign (g x)) = ∑ x : U, char (f + g) x := by
      apply Finset.sum_congr rfl
      intro x _
      change sign (f x) * sign (g x) = sign ((f + g) x)
      rw [LinearMap.add_apply, sign_add]
    _ = if char (f + g) = 0 then (Fintype.card U : ℤ) else 0 := AddChar.sum_eq_ite _
    _ = if f = g then (Fintype.card U : ℤ) else 0 := by
      simp only [← hz, char_injective.eq_iff, heq]

theorem weighted_count {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] {n : ℕ} (f : Fin n → U →ₗ[ZMod 2] ZMod 2)
    (m : U →ₗ[ZMod 2] ZMod 2) :
    (∑ x : U, sign (m x) * ∑ i : Fin n, sign ((f i) x)) =
      (Fintype.card U : ℤ) *
        (((Finset.univ : Finset (Fin n)).filter (fun i => f i = m)).card : ℤ) := by
  classical
  calc
    (∑ x : U, sign (m x) * ∑ i : Fin n, sign ((f i) x)) =
        ∑ i : Fin n, ∑ x : U, sign (m x) * sign ((f i) x) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, if f i = m then (Fintype.card U : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [orth]
      simp only [eq_comm]
    _ = (Fintype.card U : ℤ) *
        (((Finset.univ : Finset (Fin n)).filter (fun i => f i = m)).card : ℤ) := by
      simp [Finset.sum_ite, mul_comm]

theorem count_eq {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] {n : ℕ} (f g : Fin n → U →ₗ[ZMod 2] ZMod 2)
    (heq : ∀ x : U, (∑ i : Fin n, sign ((f i) x)) =
                         ∑ i : Fin n, sign ((g i) x))
    (m : U →ₗ[ZMod 2] ZMod 2) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => f i = m)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun i => g i = m)).card := by
  have hw : (Fintype.card U : ℤ) *
      (((Finset.univ : Finset (Fin n)).filter (fun i => f i = m)).card : ℤ) =
      (Fintype.card U : ℤ) *
      (((Finset.univ : Finset (Fin n)).filter (fun i => g i = m)).card : ℤ) := by
    rw [← weighted_count f m, ← weighted_count g m]
    simp only [heq]
  have hc : (Fintype.card U : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt Fintype.card_pos
  have hh := mul_left_cancel₀ hc hw
  exact_mod_cast hh

theorem perm_eq {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Fintype U] {n : ℕ} (f g : Fin n → U →ₗ[ZMod 2] ZMod 2)
    (heq : ∀ x : U, (∑ i : Fin n, sign ((f i) x)) =
                         ∑ i : Fin n, sign ((g i) x)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  classical
  let e (m : U →ₗ[ZMod 2] ZMod 2) :
      {i : Fin n // f i = m} ≃ {i : Fin n // g i = m} :=
    Fintype.equivOfCardEq (by
      simpa [Fintype.card_subtype] using count_eq f g heq m)
  let p : Fin n → Fin n := fun i => (e (f i) ⟨i, rfl⟩).val
  have hp (i : Fin n) : g (p i) = f i := (e (f i) ⟨i, rfl⟩).property
  have hsurj : Function.Surjective p := by
    intro j
    let src := (e (g j)).symm ⟨j, rfl⟩
    refine ⟨src.val, ?_⟩
    have hsrc : f src.val = g j := src.property
    change (e (f src.val) ⟨src.val, rfl⟩).val = j
    have hgoal : (e (g j) ⟨src.val, hsrc⟩).val = j :=
      congrArg Subtype.val (Equiv.apply_symm_apply (e (g j)) ⟨j, rfl⟩)
    have transport (a b : U →ₗ[ZMod 2] ZMod 2) (hab : a = b)
        (i : Fin n) (ha : f i = a) (hb : f i = b) :
        (e a ⟨i, ha⟩).val = (e b ⟨i, hb⟩).val := by
      cases hab
      rfl
    have htransport : (e (f src.val) ⟨src.val, rfl⟩).val =
        (e (g j) ⟨src.val, hsrc⟩).val :=
      transport (f src.val) (g j) hsrc src.val rfl hsrc
    exact htransport.trans hgoal
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective p
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨σ, fun i => (hp i).symm⟩

end ScratchAlign60350


namespace ScratchProfile60350
open scoped BigOperators
def encode : E →ₗ[F] (Fin 5 → F) where
  toFun := embed5
  map_add' := by
    intro x y
    revert x y
    decide +kernel
  map_smul' := by
    intro s x
    revert s x
    decide +kernel

def decodeFun (x : Fin 5 → F) : E := ![x 0 + x 2, x 0 + x 1, x 4, x 3]

def decode : (Fin 5 → F) →ₗ[F] E where
  toFun := decodeFun
  map_add' := by
    intro x y
    revert x y
    decide +kernel
  map_smul' := by
    intro s x
    revert s x
    decide +kernel

theorem decode_encode (x : E) : decode (encode x) = x := by
  revert x
  decide +kernel

theorem encode_decode (x : Fin 5 → F) (h : ∑ i : Fin 5, x i = 0) : encode (decode x) = x := by
  revert x
  decide +kernel

def permute (σ : Equiv.Perm (Fin 5)) : (Fin 5 → F) →ₗ[F] (Fin 5 → F) :=
  LinearMap.pi (fun i => LinearMap.proj (σ i))

theorem signs_invariant (σ : Equiv.Perm (Fin 5)) (x : Fin 5 → F) :
    (∑ i : Fin 5, if permute σ x i = 0 then (1:ℤ) else -1) =
      ∑ i : Fin 5, if x i = 0 then (1:ℤ) else -1 := by
  exact Equiv.sum_comp σ (fun i : Fin 5 => if x i = 0 then (1:ℤ) else -1)

theorem positive_iff_sign (x : E) :
    Q x = 1 ↔ (∑ i : Fin 5, if encode x i = 0 then (1:ℤ) else -1) = 1 := by
  revert x
  decide +kernel

def rotate (σ : Equiv.Perm (Fin 5)) : E →ₗ[F] E :=
  decode.comp ((permute σ).comp encode)

theorem rotate_q (σ : Equiv.Perm (Fin 5)) (x : E) : Q (rotate σ x) = Q x := by
  have he : (∑ i : Fin 5, permute σ (encode x) i) = 0 := by
    change (∑ i : Fin 5, encode x (σ i)) = 0
    rw [Equiv.sum_comp]
    exact five_even x
  have hg : encode (rotate σ x) = permute σ (encode x) := encode_decode _ he
  have hs : Q (rotate σ x) = 1 ↔ Q x = 1 := by
    rw [positive_iff_sign, positive_iff_sign, hg, signs_invariant]
  exact (by decide : ∀ a b : F, (a = 1 ↔ b = 1) → a = b) _ _ hs

theorem align_maps {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    (A B : U →ₗ[F] E) (hQ : ∀ u, Q (A u) = Q (B u)) (hzero : ∀ u, A u = 0 ↔ B u = 0) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ u, A u = rotate σ (B u) := by
  classical
  let coords (L : U →ₗ[F] E) (i : Fin 5) : U →ₗ[F] F := (LinearMap.proj i).comp (encode.comp L)
  have chem (u : U) : (∑ i, ScratchAlign60350.sign ((coords A i) u)) =
      ∑ i, ScratchAlign60350.sign ((coords B i) u) := by
    change (∑ i : Fin 5, if embed5 (A u) i = 0 then (1:ℤ) else -1) =
      ∑ i : Fin 5, if embed5 (B u) i = 0 then (1:ℤ) else -1
    simp only [five_char,hQ,hzero]
  obtain ⟨σ,hσ⟩ := ScratchAlign60350.perm_eq (coords A) (coords B) chem
  refine ⟨σ,fun u => ?_⟩
  have hf : encode (A u) = permute σ (encode (B u)) := by
    funext i
    exact LinearMap.congr_fun (hσ i) u
  rw [← decode_encode (A u), hf]
  rfl

end ScratchProfile60350

namespace ScratchGlue60350

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]


theorem exists_glue (X Y : Submodule R M) (f : X →ₗ[R] N) (g : Y →ₗ[R] N)
    (h : ∀ z : ↥(X ⊓ Y), f ⟨z.val,z.property.1⟩ = g ⟨z.val,z.property.2⟩) :
    ∃ H : ↥(X ⊔ Y) →ₗ[R] N,
      (∀ x : X, H ⟨x.val,(le_sup_left : X ≤ X ⊔ Y) x.property⟩ = f x) ∧
      (∀ y : Y, H ⟨y.val,(le_sup_right : Y ≤ X ⊔ Y) y.property⟩ = g y) := by
  let A : X × Y →ₗ[R] ↥(X ⊔ Y) :=
    (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  let B : X × Y →ₗ[R] N := f.coprod g
  have hA : Function.Surjective A := by
    intro z
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp z.property
    refine ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext ?_⟩
    exact hxy
  have hAB : LinearMap.ker A ≤ LinearMap.ker B := by
    rintro ⟨x,y⟩ hxy
    have hz : (x : M) + y = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hxy)
    have he : (x : M) = -(y : M) := eq_neg_of_add_eq_zero_left hz
    let z : ↥(X ⊓ Y) := ⟨x.val,⟨x.property,he.symm ▸ Y.neg_mem y.property⟩⟩
    have hx : (⟨z.val,z.property.1⟩ : X) = x := rfl
    have hy : (⟨z.val,z.property.2⟩ : Y) = -y := Subtype.ext he
    have hab := h z
    rw [hx,hy,map_neg] at hab
    apply LinearMap.mem_ker.mpr
    change f x + g y = 0
    rw [hab,neg_add_cancel]
  let H := ((LinearMap.ker A).liftQ B hAB).comp (A.quotKerEquivOfSurjective hA).symm.toLinearMap
  have comp (xy : X × Y) : H (A xy) = B xy := by
    change (LinearMap.ker A).liftQ B hAB ((A.quotKerEquivOfSurjective hA).symm (A xy)) = B xy
    have hh : (A.quotKerEquivOfSurjective hA).symm (A xy) = Submodule.Quotient.mk xy := by
      apply (A.quotKerEquivOfSurjective hA).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk A hA xy).symm
    rw [hh]
    rfl
  refine ⟨H, ?_, ?_⟩
  · intro x
    change H ((Submodule.inclusion (le_sup_left : X ≤ X ⊔ Y)) x) = f x
    simpa [A,B] using comp (x,0)
  · intro y
    change H ((Submodule.inclusion (le_sup_right : Y ≤ X ⊔ Y)) y) = g y
    simpa [A,B] using comp (0,y)

end ScratchGlue60350

namespace ScratchProfile60350

theorem glue_profiles {M : Type*} [AddCommGroup M] [Module F M] [Finite M]
    (X Y : Submodule F M) (a : X →ₗ[F] E) (b : Y →ₗ[F] E)
    (hQ : ∀ z : ↥(X ⊓ Y), Q (a ⟨z.val,z.property.1⟩) = Q (b ⟨z.val,z.property.2⟩))
    (hker : ∀ z : ↥(X ⊓ Y), a ⟨z.val,z.property.1⟩ = 0 ↔ b ⟨z.val,z.property.2⟩ = 0) :
    ∃ H : ↥(X ⊔ Y) →ₗ[F] E,
      (∀ x : X, Q (H ⟨x.val,(le_sup_left : X ≤ X ⊔ Y) x.property⟩) = Q (a x)) ∧
      (∀ y : Y, Q (H ⟨y.val,(le_sup_right : Y ≤ X ⊔ Y) y.property⟩) = Q (b y)) := by
  classical
  letI : Fintype ↥(X ⊓ Y) := Fintype.ofFinite _
  let A := a.comp (Submodule.inclusion (inf_le_left : X ⊓ Y ≤ X))
  let B := b.comp (Submodule.inclusion (inf_le_right : X ⊓ Y ≤ Y))
  obtain ⟨σ,hσ⟩ := align_maps A B hQ hker
  obtain ⟨H,hX,hY⟩ := ScratchGlue60350.exists_glue X Y a ((rotate σ).comp b) hσ
  refine ⟨H,fun x => ?_,fun y => ?_⟩
  · rw [hX]
  · rw [hY,LinearMap.comp_apply,rotate_q]

end ScratchProfile60350

namespace ScratchProfile60350

theorem overlap_necessity {K : Type*} [AddCommGroup K] [Module F K] [Finite K]
    (X Y : Submodule F K) (L : X →ₗ[F] E) (M : Y →ₗ[F] E)
    (W : K →ₗ[F] E)
    (hL : ∀ x : X, Q (W x.val) = Q (L x))
    (hM : ∀ y : Y, Q (W y.val) = Q (M y)) :
    let U := X ⊓ Y
    let i := Submodule.inclusion (inf_le_left : U ≤ X)
    let j := Submodule.inclusion (inf_le_right : U ≤ Y)
    let A := (nullSpace L).comap i
    let B := (nullSpace M).comap j
    (∀ u : U, Q (L (i u)) = Q (M (j u))) ∧
    (Nat.card A = Nat.card ↥(A ⊓ B) ∨ (IsFlexible L ∧ Nat.card A = 2 * Nat.card ↥(A ⊓ B))) ∧
    (Nat.card B = Nat.card ↥(A ⊓ B) ∨ (IsFlexible M ∧ Nat.card B = 2 * Nat.card ↥(A ⊓ B))) := by
  intro U i j A B
  let P := W.comp X.subtype
  let R := W.comp Y.subtype
  have eqA : (nullSpace P).comap i = A := by rw [null_eq_of_profile P L hL]
  have eqB : (nullSpace R).comap j = B := by rw [null_eq_of_profile R M hM]
  have heq : (P.comp i).ker = (R.comp j).ker := by
    ext u
    rfl
  have h1 : (P.comp i).ker ≤ A := by
    intro u hu
    rw [←eqA]
    exact mem_null_of_zero P _ (LinearMap.mem_ker.mp hu)
  have h2 : (R.comp j).ker ≤ B := by
    intro u hu
    rw [←eqB]
    exact mem_null_of_zero R _ (LinearMap.mem_ker.mp hu)
  have hPA : (P.comp i).ker ≤ A ⊓ B := le_inf h1 (heq ▸ h2)
  have hRB : (R.comp j).ker ≤ A ⊓ B := heq ▸ hPA
  have n1 := side_necessity P i (A ⊓ B) hPA (by rw [eqA]; exact inf_le_left)
  have n2 := side_necessity R j (A ⊓ B) hRB (by rw [eqB]; exact inf_le_right)
  rw [eqA,flex_eq_of_profile P L hL] at n1
  rw [eqB,flex_eq_of_profile R M hM] at n2
  exact ⟨fun u => (hL (i u)).symm.trans (hM (j u)),n1,n2⟩

theorem overlap_sufficiency {K : Type*} [AddCommGroup K] [Module F K] [Finite K]
    (X Y : Submodule F K) (L : X →ₗ[F] E) (M : Y →ₗ[F] E) :
    let U := X ⊓ Y
    let i := Submodule.inclusion (inf_le_left : U ≤ X)
    let j := Submodule.inclusion (inf_le_right : U ≤ Y)
    let A := (nullSpace L).comap i
    let B := (nullSpace M).comap j
    (∀ u : U, Q (L (i u)) = Q (M (j u))) →
    (Nat.card A = Nat.card ↥(A ⊓ B) ∨ (IsFlexible L ∧ Nat.card A = 2 * Nat.card ↥(A ⊓ B))) →
    (Nat.card B = Nat.card ↥(A ⊓ B) ∨ (IsFlexible M ∧ Nat.card B = 2 * Nat.card ↥(A ⊓ B))) →
    ∃ H : ↥(X ⊔ Y) →ₗ[F] E,
      (∀ x : X, Q (H ⟨x.val,(le_sup_left : X ≤ X ⊔ Y) x.property⟩) = Q (L x)) ∧
      (∀ y : Y, Q (H ⟨y.val,(le_sup_right : Y ≤ X ⊔ Y) y.property⟩) = Q (M y)) := by
  intro U i j A B hfg hA hB
  have hi : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun z : X => z.val) h)
  have hj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun z : Y => z.val) h)
  obtain ⟨P,hP,hkP⟩ := side_retarget L i hi (A ⊓ B) inf_le_left hA
  obtain ⟨R,hR,hkR⟩ := side_retarget M j hj (A ⊓ B) inf_le_right hB
  have hg (u : U) : Q (P (i u)) = Q (R (j u)) := (hP _).trans ((hfg u).trans (hR _).symm)
  have hk (u : U) : P (i u) = 0 ↔ R (j u) = 0 := by
    change (P.comp i) u = 0 ↔ (R.comp j) u = 0
    rw [←LinearMap.mem_ker, ←LinearMap.mem_ker,hkP,hkR]
  obtain ⟨H,hX,hY⟩ := glue_profiles X Y P R hg hk
  exact ⟨H,fun x => (hX x).trans (hP x),fun y => (hY y).trans (hR y)⟩

end ScratchProfile60350


namespace Bridge

private abbrev I := Fin 1 × Fin 2
def e0 : I := (0, 0)
def e1 : I := (0, 1)

theorem univ_pair : (Finset.univ : Finset I) = {e0, e1} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [e0, e1]

def pairEquiv : Fin 2 ≃ ↥({e0, e1} : Finset I) where
  toFun i := ⟨(0, i), by fin_cases i <;> simp [e0, e1]⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (Fin.fin_one_eq_zero x.val.1).symm
    · rfl

def fullEquiv : Fin 2 ≃ I where
  toFun i := (0, i)
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext
    · exact (Fin.fin_one_eq_zero x.1).symm
    · rfl

theorem minor_sum_one (H : Matrix I I (ZMod 2)) :
    (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
      H e0 e0 + H e1 e1 + H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0 := by
  have hp : ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) =
      ({ {e0}, {e1}, {e0, e1} } : Finset (Finset I)) := by decide
  rw [hp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (H.submatrix (fun i : ↥({e0} : Finset I) => i.val)
        (fun j : ↥({e0} : Finset I) => j.val)).det = H e0 e0 := by
    have hdef : (default : ↥({e0} : Finset I)).val = e0 := by
      simpa using (default : ↥({e0} : Finset I)).property
    rw [Matrix.det_unique]
    simp [hdef]
  have h1 : (H.submatrix (fun i : ↥({e1} : Finset I) => i.val)
        (fun j : ↥({e1} : Finset I) => j.val)).det = H e1 e1 := by
    have hdef : (default : ↥({e1} : Finset I)).val = e1 := by
      simpa using (default : ↥({e1} : Finset I)).property
    rw [Matrix.det_unique]
    simp [hdef]
  have h2 : (H.submatrix (fun i : ↥({e0, e1} : Finset I) => i.val)
        (fun j : ↥({e0, e1} : Finset I) => j.val)).det =
      H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0 := by
    rw [← Matrix.det_submatrix_equiv_self pairEquiv]
    simp only [Matrix.det_fin_two, Matrix.submatrix_apply]
    change H e0 e0 * H e1 e1 - H e0 e1 * H e1 e0 = _
    have hz : ∀ a : ZMod 2, -a = a := by intro a; revert a; decide
    rw [sub_eq_add_neg, hz]
  rw [h0, h1, h2]
  ring

def qMat (H : Matrix I I (ZMod 2)) : ZMod 2 :=
  H e0 e0 + H e1 e1 + H e0 e0 * H e1 e1 + H e0 e1 * H e1 e0

theorem det_one_add (H : Matrix I I (ZMod 2)) :
    (1 + H).det = 1 + qMat H := by
  rw [← Matrix.det_submatrix_equiv_self fullEquiv]
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.add_apply]
  simp only [fullEquiv, Equiv.coe_fn_mk, Matrix.one_apply]
  simp only [show (0, (0 : Fin 2)) = e0 from rfl,
    show (0, (1 : Fin 2)) = e1 from rfl]
  simp
  have he : e0 ≠ e1 := by decide
  simp only [he, Ne.symm he, ite_false, zero_add]
  change (1 + H e0 e0) * (1 + H e1 e1) - H e0 e1 * H e1 e0 = 1 + qMat H
  have hz : ∀ a : ZMod 2, -a = a := by intro a; revert a; decide
  rw [sub_eq_add_neg, hz]
  unfold qMat
  ring

def Fits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

def Serves {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) : Prop :=
  let k := Module.finrank (ZMod 2) K
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    Fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      Fits n n 1 (fun _ => residual T S z) (k/2)

theorem donor_s1_bridge (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1) (Y : Finset K) (hY : (0 : K) ∉ Y) :
    Serves basis bit Y ↔ ∃ (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Y, qMat (fun i j => f i (z⁻¹ * u j)) = 1 := by
  have hd := PEqualNP.Outside.L_meta_29768 K (Module.finrank (ZMod 2) K)
    basis bit hbit odd 1 Y hY
  have hbit_ne : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by
    intro a; revert a; decide
  constructor
  · intro hs
    obtain ⟨u, f, huf⟩ := hd.mp hs
    refine ⟨u, f, ?_⟩
    intro z hz
    obtain ⟨U, hUn, hnz⟩ := huf z hz
    have hU : U = ({0} : Finset (Fin 1)) := by
      obtain ⟨i, hi⟩ := hUn
      have h0 : 0 ∈ U := by simpa [Fin.fin_one_eq_zero i] using hi
      ext j
      fin_cases j
      simp [h0]
    subst U
    change (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (Matrix.of fun i j => f i (z⁻¹ * u j))
        (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0 at hnz
    rw [minor_sum_one] at hnz
    exact (hbit_ne _).mp hnz
  · rintro ⟨u, f, huf⟩
    apply hd.mpr
    refine ⟨u, f, ?_⟩
    intro z hz
    refine ⟨{0}, by simp, ?_⟩
    change (∑ J ∈ ((Finset.univ : Finset I).powerset.filter
        (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (Matrix.of fun i j => f i (z⁻¹ * u j))
        (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0
    rw [minor_sum_one]
    exact (hbit_ne _).mpr (huf z hz)

def Maximal {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (S : Finset K) : Prop :=
  (0 : K) ∉ S ∧ Serves basis bit S ∧
    ∀ z : K, z ≠ 0 → z ∉ S → ¬ Serves basis bit (insert z S)

def Labels {K : Type} [Field K] [Algebra (ZMod 2) K]
    (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (S : Finset K) : Prop :=
  ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S

def Seen {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2)
    (W : Submodule (ZMod 2) K) (h : K → ZMod 2) : Prop :=
  ∃ S : Finset K, Maximal basis bit S ∧ Labels W h S

def quad {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)) (w : K) : ZMod 2 :=
  qMat (Matrix.of fun i j => f i (w * u j))

theorem quad_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)) : quad u f 0 = 0 := by
  simp [quad, qMat, e0, e1]

theorem maximal_support {K : Type} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1) (S : Finset K)
    (hmax : Maximal basis bit S)
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2))
    (hwit : ∀ z ∈ S, quad u f z⁻¹ = 1) :
    ∀ z : K, z ∈ S ↔ z ≠ 0 ∧ quad u f z⁻¹ = 1 := by
  intro z
  constructor
  · intro hz
    exact ⟨fun heq => hmax.1 (heq ▸ hz), hwit z hz⟩
  · rintro ⟨hz0, hzq⟩
    by_contra hn
    have hzero : (0 : K) ∉ insert z S := by
      intro h0
      rcases Finset.mem_insert.mp h0 with heq | hs
      · exact hz0 heq.symm
      · exact hmax.1 hs
    have hnew : Serves basis bit (insert z S) :=
      (donor_s1_bridge K basis bit hbit odd (insert z S) hzero).mpr
        ⟨u, f, by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact hzq
          · exact hwit y hyS⟩
    exact (hmax.2.2 z hz0 hn) hnew

theorem seen_quadratic_profile {K : Type} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1)
    (W : Submodule (ZMod 2) K) (h : K → ZMod 2)
    (hseen : Seen basis bit W h) :
    ∃ (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ w ∈ W, h w = quad u f w := by
  obtain ⟨S, hmax, hlabels⟩ := hseen
  obtain ⟨u, f, hwit⟩ :=
    (donor_s1_bridge K basis bit hbit odd S hmax.1).mp hmax.2.1
  have hmem := maximal_support basis bit hbit odd S hmax u f hwit
  refine ⟨u, f, ?_⟩
  intro w hw
  have hz : h w = 1 ↔ w ≠ 0 ∧ quad u f w = 1 := by
    calc h w = 1 ↔ w⁻¹ ∈ S := hlabels w hw
      _ ↔ w⁻¹ ≠ 0 ∧ quad u f (w⁻¹)⁻¹ = 1 := hmem (w⁻¹)
      _ ↔ w ≠ 0 ∧ quad u f w = 1 := by simp
  have hq : h w = 1 ↔ quad u f w = 1 := by
    constructor
    · intro h1
      exact (hz.mp h1).2
    · intro h1
      apply hz.mpr
      refine ⟨?_, h1⟩
      intro h0
      have hz0 : quad u f w = 0 := by simpa [h0] using quad_zero u f
      exact zero_ne_one (hz0.symm.trans h1)
  have heq : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by
    intro a b
    revert a b
    decide
  exact heq _ _ hq

theorem qMat_polar (A B : Matrix I I (ZMod 2)) :
    qMat (A + B) + qMat A + qMat B =
      A e0 e0 * B e1 e1 + A e1 e1 * B e0 e0 +
      A e0 e1 * B e1 e0 + A e1 e0 * B e0 e1 := by
  simp only [qMat, Matrix.add_apply]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 from by decide, mul_zero, add_zero, zero_add]

theorem quad_polar {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)) (x y : K) :
    quad u f (x + y) + quad u f x + quad u f y =
      f e0 (x * u e0) * f e1 (y * u e1) +
      f e1 (x * u e1) * f e0 (y * u e0) +
      f e0 (x * u e1) * f e1 (y * u e0) +
      f e1 (x * u e0) * f e0 (y * u e1) := by
  let A : Matrix I I (ZMod 2) := Matrix.of fun i j => f i (x * u j)
  let B : Matrix I I (ZMod 2) := Matrix.of fun i j => f i (y * u j)
  have hab : (Matrix.of fun i j => f i ((x + y) * u j)) = A + B := by
    ext i j
    simp [A, B, add_mul]
  change qMat (Matrix.of fun i j => f i ((x + y) * u j)) + qMat A + qMat B = _
  rw [hab, qMat_polar]
  rfl

theorem seen_polar_profile {K : Type} [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (odd : Module.finrank (ZMod 2) K % 2 = 1)
    (W : Submodule (ZMod 2) K) (h : K → ZMod 2)
    (hseen : Seen basis bit W h) :
    ∃ (u : I → K) (f : I → (K →ₗ[ZMod 2] ZMod 2)),
      (∀ w ∈ W, h w = quad u f w) ∧
      ∀ x y : W,
        h (x.val + y.val) + h x.val + h y.val =
          f e0 (x.val * u e0) * f e1 (y.val * u e1) +
          f e1 (x.val * u e1) * f e0 (y.val * u e0) +
          f e0 (x.val * u e1) * f e1 (y.val * u e0) +
          f e1 (x.val * u e0) * f e0 (y.val * u e1) := by
  obtain ⟨u, f, hp⟩ := seen_quadratic_profile basis bit hbit odd W h hseen
  refine ⟨u, f, hp, ?_⟩
  intro x y
  rw [hp _ (W.add_mem x.property y.property), hp _ x.property, hp _ y.property]
  exact quad_polar u f x.val y.val

end Bridge


namespace Maximum
abbrev F := ZMod 2
abbrev Bits := Fin 4 → F

def q (x : Bits) : F := x 0 + x 1 + x 0 * x 1 + x 2 * x 3

def poly (c : Fin 10 → F) (x : Bits) : F :=
  c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 +
    c 4 * x 0 * x 1 + c 5 * x 0 * x 2 + c 6 * x 0 * x 3 +
    c 7 * x 1 * x 2 + c 8 * x 1 * x 3 + c 9 * x 2 * x 3

theorem affine_unique : ∀ (c : Bits) (b : F),
    (∀ x : Bits, q x = 1 → c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 + b = 0) →
    ∀ x : Bits, c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 + b = 0 := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
theorem poly_unique : ∀ c : Fin 10 → F,
    (∀ x : Bits, q x = 1 → poly c x = 1) →
    ∀ x : Bits, poly c x = q x := by
  decide +kernel

theorem affine_unique_linear : ∀ (ell : Bits →ₗ[F] F) (b : F),
    (∀ x : Bits, q x = 1 → ell x + b = 0) →
    ∀ x : Bits, ell x + b = 0 := by
  intro ell b hp x
  let bb := Pi.basisFun F (Fin 4)
  have hrep (y : Bits) : ell y =
      ell (Pi.single 0 1) * y 0 + ell (Pi.single 1 1) * y 1 +
      ell (Pi.single 2 1) * y 2 + ell (Pi.single 3 1) * y 3 := by
    have hh := congrArg ell (bb.sum_repr y)
    simpa [bb, Fin.sum_univ_succ, Pi.basisFun_repr, Pi.basisFun_apply,
      map_sum, mul_comm, add_assoc] using hh.symm
  have hp' := affine_unique (fun i => ell (Pi.single i 1)) b
  have : ∀ y : Bits,
      q y = 1 → (fun i => ell (Pi.single i 1)) 0 * y 0 +
        (fun i => ell (Pi.single i 1)) 1 * y 1 +
        (fun i => ell (Pi.single i 1)) 2 * y 2 +
        (fun i => ell (Pi.single i 1)) 3 * y 3 + b = 0 := by
    intro y hy
    rw [← hrep]
    exact hp y hy
  have hout := hp' this x
  exact (congrArg (fun z : F => z + b) (hrep x)).trans hout

theorem affine_unique_lift {K : Type*} [AddCommGroup K] [Module F K]
    (L : K →ₗ[F] Bits) (hL : Function.Surjective L)
    (ell : K →ₗ[F] F) (b : F)
    (hpositive : ∀ y : K, q (L y) = 1 → ell y + b = 0) :
    ∀ y : K, ell y + b = 0 := by
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL)
  have hsection (x : Bits) : L (s x) = x := by
    have hh := LinearMap.congr_fun hs x
    simpa using hh
  have hpos : ∀ x : Bits, q x = 1 → ell (s x) + b = 0 := by
    intro x hx
    exact hpositive (s x) (by rwa [hsection])
  have hsec : ∀ x : Bits, ell (s x) + b = 0 :=
    affine_unique_linear (ell.comp s) b hpos
  let z : Bits := ![1, 0, 0, 0]
  have hz : q z = 1 := by decide
  have hker (v : K) (hv : L v = 0) : ell v = 0 := by
    have hpos' : ell (s z + v) + b = 0 := by
      apply hpositive
      simp [map_add, hsection, hv, hz]
    have hzero : ell (s z) + b = 0 := hsec z
    have hh : ell (s z) + ell v + b = 0 := by simpa [map_add] using hpos'
    calc
      ell v = (ell (s z) + b) + ell v := by rw [hzero]; simp
      _ = ell (s z) + ell v + b := by abel
      _ = 0 := hh
  intro y
  have hk : L (y - s (L y)) = 0 := by simp [hsection]
  have hy : y = s (L y) + (y - s (L y)) := by abel
  rw [hy, map_add, hker _ hk]
  simpa using hsec (L y)

def polar (x y : Bits) : F :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2

theorem q_add (x y : Bits) :
    q (x + y) = q x + q y + polar x y := by
  simp only [q, polar, Pi.add_apply]
  ring

def polarRight (x : Bits) : Bits →ₗ[F] F where
  toFun := polar x
  map_add' := by
    intro a b
    simp only [polar, Pi.add_apply]
    ring
  map_smul' := by
    intro r a
    simp only [polar, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem profile_derivative {K : Type*} [AddCommGroup K] [Module F K]
    (M : K →ₗ[F] Bits) (k y : K) :
    q (M (k + y)) + q (M y) = q (M k) + polar (M k) (M y) := by
  rw [map_add, q_add]
  have h2 : ∀ z : F, z + z = 0 := by intro z; revert z; decide
  calc
    q (M k) + q (M y) + polar (M k) (M y) + q (M y) =
        q (M k) + polar (M k) (M y) + (q (M y) + q (M y)) := by abel
    _ = q (M k) + polar (M k) (M y) := by rw [h2]; simp

theorem derivative_zero_on_kernel {K : Type*} [AddCommGroup K] [Module F K]
    (L M : K →ₗ[F] Bits) (hL : Function.Surjective L)
    (hcontain : ∀ y : K, q (L y) = 1 → q (M y) = 1)
    (k : K) (hk : L k = 0) (y : K) :
    q (M (k + y)) + q (M y) = 0 := by
  let ell : K →ₗ[F] F := (polarRight (M k)).comp M
  have hpos : ∀ v : K, q (L v) = 1 → ell v + q (M k) = 0 := by
    intro v hv
    have hv' : q (L (k + v)) = 1 := by simpa [map_add, hk] using hv
    have hkv := hcontain (k + v) hv'
    have hvq := hcontain v hv
    calc
      ell v + q (M k) = q (M k) + polar (M k) (M v) := by
        simp [ell, polarRight, add_comm]
      _ = q (M (k + v)) + q (M v) := (profile_derivative M k v).symm
      _ = 0 := by rw [hkv, hvq]; decide
  have hzero := affine_unique_lift L hL ell (q (M k)) hpos y
  rw [profile_derivative]
  simpa [ell, polarRight, add_comm] using hzero

theorem q_smul (r : F) (x : Bits) : q (r • x) = r * q x := by
  have hcases : r = 0 ∨ r = 1 := by revert r; decide
  rcases hcases with rfl | rfl <;> simp [q]

theorem polar_add_left (x y z : Bits) :
    polar (x + y) z = polar x z + polar y z := by
  simp only [polar, Pi.add_apply]
  ring

theorem polar_add_right (x y z : Bits) :
    polar x (y + z) = polar x y + polar x z := by
  simp only [polar, Pi.add_apply]
  ring

theorem polar_smul_left (r : F) (x y : Bits) :
    polar (r • x) y = r * polar x y := by
  simp only [polar, Pi.smul_apply, smul_eq_mul]
  ring

theorem polar_smul_right (r : F) (x y : Bits) :
    polar x (r • y) = r * polar x y := by
  simp only [polar, Pi.smul_apply, smul_eq_mul]
  ring

theorem q_four (u v w z : Bits) :
    q (u + v + w + z) = q u + q v + q w + q z +
      polar u v + polar u w + polar u z +
      polar v w + polar v z + polar w z := by
  simp only [q_add, polar_add_left]
  ring

theorem linear_repr (A : Bits →ₗ[F] Bits) (x : Bits) :
    A x = x 0 • A (Pi.single 0 1) + x 1 • A (Pi.single 1 1) +
      x 2 • A (Pi.single 2 1) + x 3 • A (Pi.single 3 1) := by
  let bb := Pi.basisFun F (Fin 4)
  have hh := congrArg A (bb.sum_repr x)
  simpa [bb, Fin.sum_univ_succ, Pi.basisFun_repr, Pi.basisFun_apply,
    map_sum, add_assoc] using hh.symm

theorem polynomial_of_linear_profile (A : Bits →ₗ[F] Bits) :
    ∃ c : Fin 10 → F, ∀ x : Bits, q (A x) = poly c x := by
  let e0 : Bits := Pi.single 0 1
  let e1 : Bits := Pi.single 1 1
  let e2 : Bits := Pi.single 2 1
  let e3 : Bits := Pi.single 3 1
  let c : Fin 10 → F := ![
    q (A e0), q (A e1), q (A e2), q (A e3),
    polar (A e0) (A e1), polar (A e0) (A e2), polar (A e0) (A e3),
    polar (A e1) (A e2), polar (A e1) (A e3), polar (A e2) (A e3)]
  refine ⟨c, ?_⟩
  intro x
  rw [linear_repr A x, q_four]
  simp only [q_smul, polar_smul_left, polar_smul_right]
  simp [poly, c, e0, e1, e2, e3]
  ring

theorem linear_profile_unique (A : Bits →ₗ[F] Bits)
    (hpositive : ∀ x : Bits, q x = 1 → q (A x) = 1) :
    ∀ x : Bits, q (A x) = q x := by
  obtain ⟨c, hc⟩ := polynomial_of_linear_profile A
  have hp : ∀ x : Bits, q x = 1 → poly c x = 1 := by
    intro x hx
    rw [← hc]
    exact hpositive x hx
  intro x
  exact (hc x).trans (poly_unique c hp x)

theorem surjective_profile_support_maximal {K : Type*} [AddCommGroup K] [Module F K]
    (L M : K →ₗ[F] Bits) (hL : Function.Surjective L)
    (hcontain : ∀ y : K, q (L y) = 1 → q (M y) = 1) :
    ∀ y : K, q (M y) = q (L y) := by
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hL)
  have hsection (x : Bits) : L (s x) = x := by
    have hh := LinearMap.congr_fun hs x
    simpa using hh
  have hpositive : ∀ x : Bits, q x = 1 → q ((M.comp s) x) = 1 := by
    intro x hx
    exact hcontain (s x) (by rwa [hsection])
  have heq := linear_profile_unique (M.comp s) hpositive
  intro y
  let k : K := y - s (L y)
  have hk : L k = 0 := by simp [k, hsection]
  have hky : k + s (L y) = y := by simp [k]
  have hd := derivative_zero_on_kernel L M hL hcontain k hk (s (L y))
  rw [hky] at hd
  have hneg : ∀ z : F, -z = z := by intro z; revert z; decide
  calc
    q (M y) = q (M (s (L y))) :=
      (eq_neg_of_add_eq_zero_left hd).trans (hneg _)
    _ = q (L y) := heq (L y)

end Maximum


namespace Physical

theorem card_bound (d k : ℕ) (hd : 2 * d + 4 ≤ k) :
    2 ^ (2 * d) + 2 < 2 ^ k := by
  have hp : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by omega)
  have hstep : 2 ^ (2 * d + 4) = (2 ^ (2 * d)) * 16 := by
    rw [pow_add]
    norm_num
  have hmono : 2 ^ (2 * d + 4) ≤ 2 ^ k :=
    pow_le_pow_right₀ (by norm_num) hd
  rw [hstep] at hmono
  omega

theorem ratio_avoidance (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (hdim : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧
      ∀ (x y : V), x.val = t * y.val → x = 0 ∧ y = 0 := by
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype V := Fintype.ofFinite V
  let T : Finset K := (Finset.univ : Finset (V × V)).image
    (fun xy => xy.1.val / xy.2.val)
  let bad : Finset K := T ∪ {0, 1}
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := V))
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := K))
  have hT : T.card ≤ (Fintype.card V) ^ 2 := by
    calc T.card ≤ (Finset.univ : Finset (V × V)).card := Finset.card_image_le
      _ = (Fintype.card V) ^ 2 := by simp [Fintype.card_prod, pow_two]
  have hbad : bad.card ≤ (Fintype.card V) ^ 2 + 2 := by
    calc bad.card ≤ T.card + ({0, 1} : Finset K).card := Finset.card_union_le _ _
      _ ≤ (Fintype.card V) ^ 2 + 2 := Nat.add_le_add hT (by simp)
  have hstrict : bad.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hcardK]
    calc bad.card ≤ (Fintype.card V) ^ 2 + 2 := hbad
      _ = 2 ^ (2 * Module.finrank (ZMod 2) V) + 2 := by
        rw [hcardV, ← pow_mul]
        rw [Nat.mul_comm (Module.finrank (ZMod 2) V) 2]
      _ < 2 ^ Module.finrank (ZMod 2) K := card_bound _ _ hdim
  obtain ⟨t, _, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  have htT : t ∉ T := fun h => htnot (Finset.mem_union.mpr (Or.inl h))
  have htzero : t ≠ 0 := by
    intro heq
    exact htnot (Finset.mem_union.mpr (Or.inr (by simp [heq])))
  have htone : t ≠ 1 := by
    intro heq
    exact htnot (Finset.mem_union.mpr (Or.inr (by simp [heq])))
  refine ⟨t, htzero, htone, ?_⟩
  intro x y hxy
  by_cases hy : y = 0
  · refine ⟨?_, hy⟩
    apply Subtype.ext
    simpa [hy] using hxy
  · have hyval : y.val ≠ 0 := fun h => hy (Subtype.ext h)
    have heq : x.val / y.val = t := by
      rw [hxy]
      simp [div_eq_mul_inv, mul_assoc, hyval]
    have hmem : t ∈ T := Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, heq⟩
    exact False.elim (htT hmem)

theorem extend_pair (K : Type) [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (t : K)
    (ht : ∀ (x y : V), x.val = t * y.val → x = 0 ∧ y = 0)
    (A B : V →ₗ[ZMod 2] ZMod 2) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2,
      ∀ x y : V, f (x.val + t * y.val) = A x + B y := by
  let emb : V × V →ₗ[ZMod 2] K :=
    LinearMap.coprod V.subtype ((LinearMap.mulLeft (ZMod 2) t).comp V.subtype)
  have hemb (x y : V) : emb (x, y) = x.val + t * y.val := by
    simp [emb, LinearMap.coprod_apply]
  have hinj : Function.Injective emb := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro xy hxy
    have hzero : emb xy = 0 := LinearMap.mem_ker.mp hxy
    rcases xy with ⟨x, y⟩
    rw [hemb] at hzero
    have hneg : x.val = -(t * y.val) := eq_neg_of_add_eq_zero_left hzero
    have hrel : x.val = t * (-y).val := by simpa [mul_neg] using hneg
    obtain ⟨hx, hny⟩ := ht x (-y) hrel
    have hy : y = 0 := by simpa using hny
    simp [hx, hy]
  obtain ⟨g, hg⟩ := emb.exists_leftInverse_of_injective ((LinearMap.ker_eq_bot).mpr hinj)
  refine ⟨(LinearMap.coprod A B).comp g, ?_⟩
  intro x y
  have hcomp : g (emb (x, y)) = (x, y) := by
    have hh := LinearMap.congr_fun hg (x, y)
    simpa using hh
  calc
    ((LinearMap.coprod A B).comp g) (x.val + t * y.val) =
        (LinearMap.coprod A B) (g (emb (x, y))) := by rw [hemb]; rfl
    _ = A x + B y := by rw [hcomp]; rfl

theorem separation_injective (K : Type) [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (t : K)
    (ht : ∀ (x y : V), x.val = t * y.val → x = 0 ∧ y = 0) :
    Function.Injective
      (LinearMap.coprod V.subtype ((LinearMap.mulLeft (ZMod 2) t).comp V.subtype)) := by
  let emb : V × V →ₗ[ZMod 2] K :=
    LinearMap.coprod V.subtype ((LinearMap.mulLeft (ZMod 2) t).comp V.subtype)
  have hemb (x y : V) : emb (x, y) = x.val + t * y.val := by
    simp [emb, LinearMap.coprod_apply]
  have hinj : Function.Injective emb := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro xy hxy
    have hzero : emb xy = 0 := LinearMap.mem_ker.mp hxy
    rcases xy with ⟨x, y⟩
    rw [hemb] at hzero
    have hneg : x.val = -(t * y.val) := eq_neg_of_add_eq_zero_left hzero
    have hrel : x.val = t * (-y).val := by simpa [mul_neg] using hneg
    obtain ⟨hx, hny⟩ := ht x (-y) hrel
    have hy : y = 0 := by simpa using hny
    simp [hx, hy]
  exact hinj

theorem four_annihilator (K : Type) [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (emb : V × V →ₗ[ZMod 2] K)
    (hinj : Function.Injective emb)
    (hdim : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    4 ≤ Module.finrank (ZMod 2) emb.range.dualAnnihilator := by
  have hf := Subspace.finrank_add_finrank_dualAnnihilator_eq emb.range
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hf
  omega

theorem sixteen_extensions (K : Type) [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (W : Submodule (ZMod 2) K)
    (hcodim : 4 ≤ Module.finrank (ZMod 2) W.dualAnnihilator)
    (base : K →ₗ[ZMod 2] ZMod 2) :
    ∃ E : Finset (K →ₗ[ZMod 2] ZMod 2), E.card = 16 ∧
      ∀ f ∈ E, ∀ w ∈ W, f w = base w := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_linearIndependent_of_le_finrank hcodim
  let lin := Fintype.linearCombination (ZMod 2) ψ
  let cand : (Fin 4 → ZMod 2) → (K →ₗ[ZMod 2] ZMod 2) :=
    fun c => base + (lin c).val
  have hcand : Function.Injective cand := by
    intro c d hcd
    apply hψ.fintypeLinearCombination_injective
    apply Subtype.ext
    exact add_left_cancel hcd
  let E : Finset (K →ₗ[ZMod 2] ZMod 2) :=
    (Finset.univ : Finset (Fin 4 → ZMod 2)).image cand
  have hsize : E.card = 16 := by
    rw [Finset.card_image_of_injective _ hcand]
    simp [Fintype.card_fun, ZMod.card]
  refine ⟨E, hsize, ?_⟩
  intro f hf w hw
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hf
  have hvanish : (lin c).val w = 0 :=
    ((Submodule.mem_dualAnnihilator (lin c).val).mp (lin c).property) w hw
  simpa [cand, hvanish]

theorem avoid_three {D : Type*} [DecidableEq D]
    (E B : Finset D) (hE : 16 ≤ E.card) (hB : B.card ≤ 4)
    (T U Tinv Uinv : D → D)
    (hT : ∀ f, Tinv (T f) = f) (hU : ∀ f, Uinv (U f) = f) :
    ∃ f ∈ E, f ∉ B ∧ T f ∉ B ∧ U f ∉ B := by
  let Bad := (B ∪ B.image Tinv) ∪ B.image Uinv
  have hbad : Bad.card ≤ 12 := by
    calc
      Bad.card ≤ (B ∪ B.image Tinv).card + (B.image Uinv).card := Finset.card_union_le _ _
      _ ≤ (B.card + (B.image Tinv).card) + (B.image Uinv).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B.card + B.card + B.card := by
        have h1 : (B.image Tinv).card ≤ B.card := Finset.card_image_le
        have h2 : (B.image Uinv).card ≤ B.card := Finset.card_image_le
        omega
      _ ≤ 12 := by omega
  obtain ⟨f, hf, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : Bad.card < E.card)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro hb
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hb))))
  · intro hb
    have hmem : f ∈ B.image Tinv := Finset.mem_image.mpr ⟨T f, hb, hT f⟩
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hmem))))
  · intro hb
    have hmem : f ∈ B.image Uinv := Finset.mem_image.mpr ⟨U f, hb, hU f⟩
    exact hnot (Finset.mem_union.mpr (Or.inr hmem))

def twist {K : Type} [Field K] [Algebra (ZMod 2) K]
    (t : K) (f : K →ₗ[ZMod 2] ZMod 2) : K →ₗ[ZMod 2] ZMod 2 :=
  f.comp (LinearMap.mulLeft (ZMod 2) t)

theorem twist_inv {K : Type} [Field K] [Algebra (ZMod 2) K]
    (t : K) (ht : t ≠ 0) (f : K →ₗ[ZMod 2] ZMod 2) :
    twist t⁻¹ (twist t f) = f := by
  ext x
  simp [twist, mul_assoc, ht]

theorem twist_one_add {K : Type} [Field K] [Algebra (ZMod 2) K]
    (t : K) (f : K →ₗ[ZMod 2] ZMod 2) :
    twist (1 + t) f = f + twist t f := by
  ext x
  simp [twist, add_mul]

theorem field_char_two {K : Type} [Field K] [Algebra (ZMod 2) K] :
    (1 + 1 : K) = 0 := by
  have hz : (1 + 1 : ZMod 2) = 0 := by decide
  have hc : (1 + 1 : ZMod 2) • (1 : K) = 0 := by rw [hz]; simp
  simpa [add_smul] using hc

theorem one_add_ne_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    (t : K) (ht : t ≠ 1) : 1 + t ≠ 0 := by
  intro h
  have htneg : t = -(1 : K) := eq_neg_of_add_eq_zero_right h
  have hneg : -(1 : K) = 1 := by
    have h2 := field_char_two (K := K)
    have h1 : (1 : K) = -(1 : K) := eq_neg_of_add_eq_zero_left h2
    exact h1.symm
  exact ht (htneg.trans hneg)

theorem choose_second_form (K : Type) [Field K] [Algebra (ZMod 2) K]
    [DecidableEq (K →ₗ[ZMod 2] ZMod 2)] (t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (f0 : K →ₗ[ZMod 2] ZMod 2)
    (E : Finset (K →ₗ[ZMod 2] ZMod 2)) (hE : 16 ≤ E.card) :
    ∃ f1 ∈ E,
      let T0 := twist t f0
      let T1 := twist t f1
      let B : Finset (K →ₗ[ZMod 2] ZMod 2) := {0, f0, T0, f0 + T0}
      f1 ∉ B ∧ T1 ∉ B ∧ f1 + T1 ∉ B := by
  classical
  let T0 := twist t f0
  let B : Finset (K →ₗ[ZMod 2] ZMod 2) := {0, f0, T0, f0 + T0}
  have hB : B.card ≤ 4 := by
    have h1 := Finset.card_insert_le (0 : K →ₗ[ZMod 2] ZMod 2) ({f0, T0, f0 + T0} : Finset _)
    have h2 := Finset.card_insert_le f0 ({T0, f0 + T0} : Finset _)
    have h3 := Finset.card_insert_le T0 ({f0 + T0} : Finset _)
    have h4 : ({f0 + T0} : Finset (K →ₗ[ZMod 2] ZMod 2)).card ≤ 1 := by simp
    simp only [B] at *
    omega
  obtain ⟨f1, hf1, hn1, hn2, hn3⟩ := avoid_three E B hE hB
    (twist t) (twist (1 + t)) (twist t⁻¹) (twist (1 + t)⁻¹)
    (twist_inv t ht0) (twist_inv (1 + t) (one_add_ne_zero t ht1))
  refine ⟨f1, hf1, ?_⟩
  dsimp only
  refine ⟨hn1, hn2, ?_⟩
  intro hb
  have heq : f1 + twist t f1 = twist (1 + t) f1 := (twist_one_add t f1).symm
  exact hn3 (heq ▸ hb)

theorem choose_nonzero {D : Type*} [DecidableEq D] [Zero D]
    (E : Finset D) (hE : 16 ≤ E.card) : ∃ f ∈ E, f ≠ 0 := by
  obtain ⟨f, hf, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0} : Finset D)) (t := E) (by simpa using (show 1 < E.card by omega))
  exact ⟨f, hf, by simpa using hnot⟩

theorem twist_pair_independent (K : Type) [Field K] [Algebra (ZMod 2) K]
    (t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (f0 : K →ₗ[ZMod 2] ZMod 2) (hf0 : f0 ≠ 0) :
    ∀ p q : ZMod 2, p • f0 + q • twist t f0 = 0 → p = 0 ∧ q = 0 := by
  have htT : twist t f0 ≠ 0 := by
    intro hz
    have h := twist_inv t ht0 f0
    rw [hz] at h
    have hzero : twist t⁻¹ (0 : K →ₗ[ZMod 2] ZMod 2) = 0 := by ext x; simp [twist]
    rw [hzero] at h
    exact hf0 h.symm
  have hneg : -(f0 : K →ₗ[ZMod 2] ZMod 2) = f0 := by
    ext x
    exact (by decide : ∀ a : ZMod 2, -a = a) (f0 x)
  have htneq : twist t f0 ≠ f0 := by
    intro heq
    have hc : twist (1 + t) f0 = 0 := by
      rw [twist_one_add, heq]
      ext x
      exact (by decide : ∀ a : ZMod 2, a + a = 0) (f0 x)
    have h := twist_inv (1 + t) (one_add_ne_zero t ht1) f0
    rw [hc] at h
    have hzero : twist (1 + t)⁻¹ (0 : K →ₗ[ZMod 2] ZMod 2) = 0 := by ext x; simp [twist]
    rw [hzero] at h
    exact hf0 h.symm
  intro p q h
  have casesF : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by intro a; revert a; decide
  rcases casesF p with hp | hp <;> rcases casesF q with hq | hq
  · simp [hp, hq]
  · rw [hp, hq] at h
    simp only [zero_smul, one_smul, zero_add] at h
    exact False.elim (htT h)
  · rw [hp, hq] at h
    simp only [zero_smul, one_smul, add_zero] at h
    exact False.elim (hf0 h)
  · rw [hp, hq] at h
    simp only [one_smul] at h
    have heq : twist t f0 = -f0 := eq_neg_of_add_eq_zero_right h
    exact False.elim (htneq (heq.trans hneg))

theorem four_independent (D : Type*) [AddCommGroup D]
    [Module (ZMod 2) D] [DecidableEq D] (a b c d : D)
    (hab : ∀ p q : ZMod 2, p • a + q • b = 0 → p = 0 ∧ q = 0)
    (hc : c ∉ ({0, a, b, a + b} : Finset D))
    (hd : d ∉ ({0, a, b, a + b} : Finset D))
    (hcd : c + d ∉ ({0, a, b, a + b} : Finset D)) :
    LinearIndependent (ZMod 2) ![a, b, c, d] := by
  classical
  apply (Fintype.linearIndependent_iff).2
  intro coeff hsum i
  have hsum4 : coeff 0 • a + coeff 1 • b + coeff 2 • c + coeff 3 • d = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have casesF : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by intro x; revert x; decide
  have hspan (p q : ZMod 2) : p • a + q • b ∈ ({0, a, b, a + b} : Finset D) := by
    rcases casesF p with hp | hp <;> rcases casesF q with hq | hq <;>
      simp [hp, hq]
  have hneg : ∀ x : D, -x = x := by
    intro x
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    have hz : (1 + 1 : ZMod 2) • x = 0 := by rw [h2]; simp
    have hxx : x + x = 0 := by simpa [add_smul] using hz
    exact (eq_neg_of_add_eq_zero_left hxx).symm
  have hpairs (p q r s : ZMod 2) (hsum' : p • a + q • b + r • c + s • d = 0) :
      r = 0 ∧ s = 0 := by
    rcases casesF r with hr | hr <;> rcases casesF s with hs | hs
    · exact ⟨hr, hs⟩
    · have hh : (p • a + q • b) + d = 0 := by simpa [hr, hs] using hsum'
      have heq : d = p • a + q • b := (eq_neg_of_add_eq_zero_right hh).trans (hneg _)
      have hm : d ∈ ({0, a, b, a + b} : Finset D) := by rw [heq]; exact hspan p q
      exact False.elim (hd hm)
    · have hh : (p • a + q • b) + c = 0 := by simpa [hr, hs] using hsum'
      have heq : c = p • a + q • b := (eq_neg_of_add_eq_zero_right hh).trans (hneg _)
      have hm : c ∈ ({0, a, b, a + b} : Finset D) := by rw [heq]; exact hspan p q
      exact False.elim (hc hm)
    · have hh : (p • a + q • b) + (c + d) = 0 := by
        simpa [hr, hs, add_assoc] using hsum'
      have heq : c + d = p • a + q • b := (eq_neg_of_add_eq_zero_right hh).trans (hneg _)
      have hm : c + d ∈ ({0, a, b, a + b} : Finset D) := by rw [heq]; exact hspan p q
      exact False.elim (hcd hm)
  obtain ⟨hc0, hd0⟩ := hpairs (coeff 0) (coeff 1) (coeff 2) (coeff 3) hsum4
  have hsum2 : coeff 0 • a + coeff 1 • b = 0 := by simpa [hc0, hd0] using hsum4
  obtain ⟨ha0, hb0⟩ := hab (coeff 0) (coeff 1) hsum2
  fin_cases i <;> assumption

theorem choose_four_independent (K : Type) [Field K] [Algebra (ZMod 2) K]
    [DecidableEq (K →ₗ[ZMod 2] ZMod 2)]
    (t : K) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (E0 E1 : Finset (K →ₗ[ZMod 2] ZMod 2))
    (hE0 : 16 ≤ E0.card) (hE1 : 16 ≤ E1.card) :
    ∃ f0 ∈ E0, ∃ f1 ∈ E1,
      LinearIndependent (ZMod 2) ![f0, twist t f0, f1, twist t f1] := by
  obtain ⟨f0, hf0, hne⟩ := choose_nonzero E0 hE0
  obtain ⟨f1, hf1, hnoc, hnod, hncd⟩ :=
    choose_second_form K t ht0 ht1 f0 E1 hE1
  refine ⟨f0, hf0, f1, hf1, ?_⟩
  exact four_independent _ f0 (twist t f0) f1 (twist t f1)
    (twist_pair_independent K t ht0 ht1 f0 hne) hnoc hnod hncd

theorem physical_four_forms (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (hdim : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (a b c d : V →ₗ[ZMod 2] ZMod 2) :
    ∃ (t : K) (f0 f1 : K →ₗ[ZMod 2] ZMod 2),
      t ≠ 0 ∧ t ≠ 1 ∧
      LinearIndependent (ZMod 2) ![f0, twist t f0, f1, twist t f1] ∧
      ∀ x : V, f0 x.val = a x ∧ twist t f0 x.val = b x ∧
        f1 x.val = c x ∧ twist t f1 x.val = d x := by
  classical
  obtain ⟨t, ht0, ht1, ht⟩ := ratio_avoidance K V hdim
  let emb : V × V →ₗ[ZMod 2] K :=
    LinearMap.coprod V.subtype ((LinearMap.mulLeft (ZMod 2) t).comp V.subtype)
  have hinj : Function.Injective emb := separation_injective K V t ht
  have hcodim : 4 ≤ Module.finrank (ZMod 2) emb.range.dualAnnihilator :=
    four_annihilator K V emb hinj hdim
  obtain ⟨g0, hg0⟩ := extend_pair K V t ht a b
  obtain ⟨g1, hg1⟩ := extend_pair K V t ht c d
  obtain ⟨E0, hE0, hprop0⟩ := sixteen_extensions K emb.range hcodim g0
  obtain ⟨E1, hE1, hprop1⟩ := sixteen_extensions K emb.range hcodim g1
  obtain ⟨f0, hf0, f1, hf1, hind⟩ :=
    choose_four_independent K t ht0 ht1 E0 E1 (by omega) (by omega)
  refine ⟨t, f0, f1, ht0, ht1, hind, ?_⟩
  intro x
  have hl : x.val ∈ emb.range := by
    refine ⟨(x, 0), ?_⟩
    simp [emb]
  have hr : t * x.val ∈ emb.range := by
    refine ⟨(0, x), ?_⟩
    simp [emb]
  have ha : g0 x.val = a x := by simpa using hg0 x 0
  have hb : g0 (t * x.val) = b x := by simpa using hg0 0 x
  have hc : g1 x.val = c x := by simpa using hg1 x 0
  have hd : g1 (t * x.val) = d x := by simpa using hg1 0 x
  refine ⟨(hprop0 f0 hf0 x.val hl).trans ha, ?_,
    (hprop1 f1 hf1 x.val hl).trans hc, ?_⟩
  · change f0 (t * x.val) = b x
    exact (hprop0 f0 hf0 (t * x.val) hr).trans hb
  · change f1 (t * x.val) = d x
    exact (hprop1 f1 hf1 (t * x.val) hr).trans hd

theorem independent_coordinates_surjective (K : Type) [Field K]
    [Algebra (ZMod 2) K]
    (f : Fin 4 → (K →ₗ[ZMod 2] ZMod 2))
    (hf : LinearIndependent (ZMod 2) f) :
    Function.Surjective (fun x : K => fun i : Fin 4 => f i x) := by
  let b := Pi.basisFun (ZMod 2) (Fin 4)
  let L : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) := LinearMap.pi f
  let G : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) := b.constr (ZMod 2) f
  have hGinj : Function.Injective G := b.injective_constr_of_linearIndependent hf
  have hmap : G = L.dualMap.comp b.toDualEquiv.toLinearMap := by
    apply b.ext
    intro i
    ext x
    simp [G, L, b]
    rw [← Pi.basisFun_apply]
    change f i x = b.toDual (b i) (L x)
    rw [b.toDual_apply_right]
    simp [b, L]
  change Function.Surjective L
  apply (LinearMap.dualMap_injective_iff).mp
  intro p q hpq
  obtain ⟨a, rfl⟩ := b.toDualEquiv.surjective p
  obtain ⟨c, rfl⟩ := b.toDualEquiv.surjective q
  apply congrArg b.toDualEquiv
  apply hGinj
  have happ := LinearMap.congr_fun hmap a
  have hbpp := LinearMap.congr_fun hmap c
  rw [happ, hbpp]
  exact hpq

theorem physical_surjective_profile (K : Type) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (hdim : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (a b c d : V →ₗ[ZMod 2] ZMod 2) :
    ∃ (t : K) (f0 f1 : K →ₗ[ZMod 2] ZMod 2),
      t ≠ 0 ∧ t ≠ 1 ∧
      Function.Surjective (fun w : K => fun i : Fin 4 =>
        (![f0, twist t f0, f1, twist t f1] :
          Fin 4 → (K →ₗ[ZMod 2] ZMod 2)) i w) ∧
      ∀ x : V, f0 x.val = a x ∧ twist t f0 x.val = b x ∧
        f1 x.val = c x ∧ twist t f1 x.val = d x := by
  obtain ⟨t, f0, f1, ht0, ht1, hind, hpres⟩ :=
    physical_four_forms K V hdim a b c d
  exact ⟨t, f0, f1, ht0, ht1,
    independent_coordinates_surjective K _ hind, hpres⟩

end Physical

namespace Bridge
open Physical Maximum

private abbrev F := ZMod 2
private abbrev E := Fin 4 → F

def multForm {K : Type} [Field K] [Algebra F K] (t : K) (f : K →ₗ[F] F) : K →ₗ[F] F :=
  f.comp (LinearMap.mulLeft F t)

def quadLinear {K : Type} [Field K] [Algebra F K] (u : I → K) (f : I → (K →ₗ[F] F)) : K →ₗ[F] E :=
  LinearMap.pi ![multForm (u e0) (f e0), multForm (u e1) (f e1),
    multForm (u e1) (f e0), multForm (u e0) (f e1)]

theorem quadLinear_eq {K : Type} [Field K] [Algebra F K]
    (u : I → K) (f : I → (K →ₗ[F] F)) (w : K) : q (quadLinear u f w) = quad u f w := by
  simp [quadLinear,multForm,quad,q,qMat,mul_comm]

theorem maximal_from_surjective {K : Type} [Field K] [DecidableEq K]
    [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (u : I → K) (f : I → (K →ₗ[F] F)) (hs : Function.Surjective (quadLinear u f)) :
    ∃ S : Finset K, Maximal basis bit S ∧ ∀ w : K, q (quadLinear u f w) = 1 ↔ w⁻¹ ∈ S := by
  classical
  let S : Finset K := Finset.univ.filter (fun z => quad u f z⁻¹ = 1)
  have smem (z : K) : z ∈ S ↔ quad u f z⁻¹ = 1 := by simp [S]
  have nz : (0 : K) ∉ S := by simpa [smem,quad_zero u f]
  have hserve := (donor_s1_bridge K basis bit hbit odd S nz).mpr
    ⟨u,f,fun z hz => (smem z).mp hz⟩
  refine ⟨S,⟨nz,hserve,?_⟩,fun w => ?_⟩
  · intro z hz hzs hn
    have h0 : (0 : K) ∉ insert z S := by simp [Ne.symm hz,nz]
    obtain ⟨v,g,hvg⟩ := (donor_s1_bridge K basis bit hbit odd _ h0).mp hn
    have hin (w : K) (hw : q (quadLinear u f w) = 1) : q (quadLinear v g w) = 1 := by
      rw [quadLinear_eq] at hw ⊢
      have hws : w⁻¹ ∈ S := (smem _).mpr (by simpa using hw)
      have hh := hvg w⁻¹ (Finset.mem_insert_of_mem hws)
      change quad v g (w⁻¹)⁻¹ = 1 at hh
      rwa [inv_inv] at hh
    have he := surjective_profile_support_maximal _ _ hs hin z⁻¹
    rw [quadLinear_eq,quadLinear_eq] at he
    exact hzs ((smem z).mpr (he ▸ hvg z (Finset.mem_insert_self _ _)))
  · simp [quadLinear_eq,smem]

theorem seen_linear {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] (basis : Module.Basis (Fin (Module.finrank F K)) F K)
    (bit : K →ₗ[F] F) (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (W : Submodule F K) (h : K → F) (hst : Seen basis bit W h) :
    ∃ L : W →ₗ[F] E, ∀ w : W, h w.val = q (L w) := by
  obtain ⟨u,f,huf⟩ := seen_quadratic_profile basis bit hbit odd W h hst
  refine ⟨(quadLinear u f).comp W.subtype,fun w => ?_⟩
  rw [LinearMap.comp_apply,quadLinear_eq]
  exact huf _ w.property

theorem maximal_on_profile {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] [Fintype K] (basis : Module.Basis (Fin (Module.finrank F K)) F K)
    (bit : K →ₗ[F] F) (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (V : Submodule F K) (hdim : 2 * Module.finrank F V + 4 ≤ Module.finrank F K)
    (H : V →ₗ[F] E) :
    ∃ S : Finset K, Maximal basis bit S ∧ ∀ w : V, q (H w) = 1 ↔ w.val⁻¹ ∈ S := by
  classical
  let a (i : Fin 4) : V →ₗ[F] F := (LinearMap.proj i).comp H
  obtain ⟨t,f₀,f₁,ht0,ht1,hs,hpres⟩ := physical_surjective_profile K V hdim (a 0) (a 2) (a 3) (a 1)
  let u (i : I) : K := if i = e0 then 1 else t
  let f (i : I) : K →ₗ[F] F := if i = e0 then f₀ else f₁
  have hu0 : u e0 = 1 := by simp [u]
  have hu1 : u e1 = t := by simp [u,e0,e1]
  have hf0 : f e0 = f₀ := by simp [f]
  have hf1 : f e1 = f₁ := by simp [f,e0,e1]
  have hq (w : K) : quadLinear u f w = ![f₀ w, twist t f₁ w, twist t f₀ w, f₁ w] := by
    funext i
    fin_cases i <;> simp [quadLinear, hu0,hu1,hf0,hf1,multForm,twist]
  have hs' : Function.Surjective (quadLinear u f) := by
    intro x
    obtain ⟨w,hw⟩ := hs ![x 0,x 2,x 3,x 1]
    refine ⟨w,?_⟩
    rw [hq]
    funext i
    fin_cases i
    · simpa using congrFun hw (0 : Fin 4)
    · simpa using congrFun hw (3 : Fin 4)
    · simpa using congrFun hw (1 : Fin 4)
    · simpa using congrFun hw (2 : Fin 4)
  obtain ⟨S,hmax,hS⟩ := maximal_from_surjective basis bit hbit odd u f hs'
  refine ⟨S,hmax,fun w => ?_⟩
  have ht : quadLinear u f w.val = H w := by
    rw [hq]
    obtain ⟨h0,h2,h3,h1⟩ := hpres w
    funext i
    fin_cases i <;> simp [a] at h0 h1 h2 h3 ⊢ <;> assumption
  rw [←ht]
  exact hS w.val


theorem maximal_linear {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] (basis : Module.Basis (Fin (Module.finrank F K)) F K)
    (bit : K →ₗ[F] F) (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    (S : Finset K) (hs : Maximal basis bit S) :
    ∃ W : K →ₗ[F] E, ∀ w : K, ScratchProfile60350.Q (W w) = 1 ↔ w⁻¹ ∈ S := by
  obtain ⟨u, f, huf⟩ := (donor_s1_bridge K basis bit hbit odd S hs.1).mp hs.2.1
  have hm := maximal_support basis bit hbit odd S hs u f huf
  refine ⟨quadLinear u f, fun w => ?_⟩
  change Maximum.q (quadLinear u f w) = 1 ↔ _
  rw [quadLinear_eq, hm, inv_inv]
  simp only [ne_eq, inv_eq_zero]
  constructor
  · intro h
    refine ⟨fun he => ?_, h⟩
    rw [he, quad_zero] at h
    exact zero_ne_one h
  · exact And.right

end Bridge

namespace Bridge
open ScratchProfile60350


private theorem flexible_null_iff_zero {W : Type*} [AddCommGroup W] [Module F W] [Finite W]
    (L : W →ₗ[F] E) (hf : IsFlexible L) (w : W) :
    w ∈ nullSpace L ↔ Q (L w) = 0 := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  constructor
  · intro hw
    exact hw.1
  · intro hq0
    rcases hf with h1 | ⟨hp, hq⟩
    · have hpol := zero_polar_of_card_one L ((profile_count_eq L).symm.trans h1)
      exact ⟨hq0, fun v => hpol w v⟩
    · have hcard : ((Finset.univ : Finset W).image (profileLin L)).card = 4 :=
        (profile_count_eq L).symm.trans hp
      have hcount : 4 * ((Finset.univ : Finset W).filter (fun u => Q (L u) = 1)).card =
          3 * Fintype.card W := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hq
      obtain ⟨x, y, hxy⟩ := nonzero_polar_of_card_four L hcard
      have hfactor := polar_factor_of_card_four L x y hxy hcard
      obtain ⟨hx, hy⟩ := anis_values_of_bias L x y hxy hfactor hcount
      have hRad := radical_vanishes_of_bias L hcount
      have hnf := normal_form_of_rank2_data L x y hxy hx hy hfactor hRad w
      rw [hq0] at hnf
      have hab : pol (L w) (L y) = 0 ∧ pol (L w) (L x) = 0 := by
        have hdec : ∀ a b : F, 0 = a + b + a * b → a = 0 ∧ b = 0 := by decide
        exact hdec (pol (L w) (L y)) (pol (L w) (L x)) hnf
      refine ⟨hq0, fun v => ?_⟩
      rw [hfactor w v, hab.1, hab.2]
      simp

private theorem pair_compat {K : Type*} [AddCommGroup K] [Module F K] [Finite K]
    (U X Y : Submodule F K) (hUX : U ≤ X) (hUY : U ≤ Y)
    (L : X →ₗ[F] E) (M : Y →ₗ[F] E) (W : K →ₗ[F] E)
    (hL : ∀ x : X, Q (W x.val) = Q (L x))
    (hM : ∀ y : Y, Q (W y.val) = Q (M y)) :
    let i := Submodule.inclusion hUX
    let j := Submodule.inclusion hUY
    let A := (nullSpace L).comap i
    let B := (nullSpace M).comap j
    (∀ u : U, Q (L (i u)) = Q (M (j u))) ∧
    (Nat.card A = Nat.card ↥(A ⊓ B) ∨ (IsFlexible L ∧ Nat.card A = 2 * Nat.card ↥(A ⊓ B))) ∧
    (Nat.card B = Nat.card ↥(A ⊓ B) ∨ (IsFlexible M ∧ Nat.card B = 2 * Nat.card ↥(A ⊓ B))) := by
  intro i j A B
  let P := W.comp X.subtype
  let R := W.comp Y.subtype
  have eqA : (nullSpace P).comap i = A := by rw [null_eq_of_profile P L hL]
  have eqB : (nullSpace R).comap j = B := by rw [null_eq_of_profile R M hM]
  have heq : (P.comp i).ker = (R.comp j).ker := by
    ext u
    rfl
  have h1 : (P.comp i).ker ≤ A := by
    intro u hu
    rw [← eqA]
    exact mem_null_of_zero P _ (LinearMap.mem_ker.mp hu)
  have h2 : (R.comp j).ker ≤ B := by
    intro u hu
    rw [← eqB]
    exact mem_null_of_zero R _ (LinearMap.mem_ker.mp hu)
  have hPA : (P.comp i).ker ≤ A ⊓ B := le_inf h1 (heq ▸ h2)
  have hRB : (R.comp j).ker ≤ A ⊓ B := heq ▸ hPA
  have n1 := side_necessity P i (A ⊓ B) hPA (by rw [eqA]; exact inf_le_left)
  have n2 := side_necessity R j (A ⊓ B) hRB (by rw [eqB]; exact inf_le_right)
  rw [eqA, flex_eq_of_profile P L hL] at n1
  rw [eqB, flex_eq_of_profile R M hM] at n2
  exact ⟨fun u => (hL (i u)).symm.trans (hM (j u)), n1, n2⟩

private theorem glue_family {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {m : ℕ} (hm : 2 ≤ m)
    (U : Submodule F K) (X : Fin m → Submodule F K) (hU : ∀ i, U ≤ X i)
    (hsum : Module.finrank F (⨆ i, X i : Submodule F K) + (m - 1) * Module.finrank F U =
      ∑ i, Module.finrank F (X i))
    (M : ∀ i : Fin m, X i →ₗ[F] E)
    (hagree : ∀ (i j : Fin m) (u : U),
      M i ⟨u.val, hU i u.property⟩ = M j ⟨u.val, hU j u.property⟩) :
    ∃ H : ↥(⨆ i, X i : Submodule F K) →ₗ[F] E,
      ∀ (i : Fin m) (x : X i), H ⟨x.val, le_iSup X i x.property⟩ = M i x := by
  classical
  let V : Submodule F K := ⨆ i, X i
  let Φ : (∀ i : Fin m, X i) →ₗ[F] V :=
    { toFun := fun f => ⟨∑ i : Fin m, (f i).val,
        Submodule.sum_mem V fun i _ => (le_iSup X i) (f i).property⟩
      map_add' := fun f g => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun c f => Subtype.ext (by simp [Finset.smul_sum]) }
  let Ψ : (∀ i : Fin m, X i) →ₗ[F] E :=
    { toFun := fun f => ∑ i : Fin m, M i (f i)
      map_add' := fun f g => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [map_smul, Finset.smul_sum] }
  have hΦ : Function.Surjective Φ := by
    rintro ⟨v, hv⟩
    have hle : V ≤ (LinearMap.range Φ).map V.subtype := by
      refine iSup_le fun i x hx => ?_
      let f : ∀ j : Fin m, X j := fun j => if hji : j = i then ⟨x, hji ▸ hx⟩ else 0
      refine ⟨Φ f, ⟨f, rfl⟩, ?_⟩
      change (∑ j : Fin m, (f j).val) = x
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro j _ hji
        simp [f, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    obtain ⟨w, ⟨f, rfl⟩, hw⟩ := hle hv
    exact ⟨f, Subtype.ext hw⟩
  let embU : (Fin m → U) →ₗ[F] (∀ i : Fin m, X i) :=
    { toFun := fun g i => ⟨(g i).val, hU i (g i).property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective embU := by
    intro g1 g2 h
    funext i
    exact Subtype.ext (congrArg (fun z : X i => z.val) (congrFun h i))
  let sumU : (Fin m → U) →ₗ[F] U :=
    { toFun := fun g => ∑ i : Fin m, g i
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum] }
  have hsumU : Function.Surjective sumU := by
    intro u
    let i0 : Fin m := ⟨0, by omega⟩
    refine ⟨fun i => if i = i0 then u else 0, ?_⟩
    change (∑ i : Fin m, if i = i0 then u else 0) = u
    simp
  let K0 : Submodule F (∀ i : Fin m, X i) := (LinearMap.ker sumU).map embU
  have hK0_le_Φ : K0 ≤ LinearMap.ker Φ := by
    rintro f ⟨g, hg, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (∑ i : Fin m, (g i).val) = 0
    have hval : (∑ i : Fin m, (g i).val) = (∑ i : Fin m, g i).val := by
      simpa using (AddSubmonoidClass.coe_finset_sum (Finset.univ : Finset (Fin m)) g).symm
    rw [hval]
    have hg0 : ∑ i : Fin m, g i = 0 := LinearMap.mem_ker.mp hg
    rw [hg0]
    rfl
  have hK0_le_Ψ : K0 ≤ LinearMap.ker Ψ := by
    rintro f ⟨g, hg, rfl⟩
    rw [LinearMap.mem_ker]
    let i0 : Fin m := ⟨0, by omega⟩
    let M0 : U →ₗ[F] E := (M i0).comp (Submodule.inclusion (hU i0))
    change (∑ i : Fin m, M i ⟨(g i).val, hU i (g i).property⟩) = 0
    have hrew : (∑ i : Fin m, M i ⟨(g i).val, hU i (g i).property⟩) = ∑ i : Fin m, M0 (g i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hagree i i0 (g i)
    rw [hrew, ← map_sum]
    have hg0 : ∑ i : Fin m, g i = 0 := LinearMap.mem_ker.mp hg
    rw [hg0, map_zero]
  have hfin_K0 : Module.finrank F K0 = (m - 1) * Module.finrank F U := by
    have h1 : Module.finrank F K0 = Module.finrank F (LinearMap.ker sumU) :=
      (Submodule.equivMapOfInjective embU hemb_inj (LinearMap.ker sumU)).symm.finrank_eq
    have h2 := LinearMap.finrank_range_add_finrank_ker sumU
    rw [LinearMap.range_eq_top.mpr hsumU, finrank_top] at h2
    have h3 : Module.finrank F (Fin m → U) = m * Module.finrank F U := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h3] at h2
    have h4 : m * Module.finrank F U = Module.finrank F U + (m - 1) * Module.finrank F U := by
      have hm1 : m = 1 + (m - 1) := by omega
      conv_lhs => rw [hm1]
      rw [add_mul, one_mul]
    omega
  have hfin_Φ : Module.finrank F (LinearMap.ker Φ) = (m - 1) * Module.finrank F U := by
    have h2 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ, finrank_top] at h2
    have h3 : Module.finrank F (∀ i : Fin m, X i) = ∑ i : Fin m, Module.finrank F (X i) :=
      Module.finrank_pi_fintype F
    rw [h3] at h2
    change Module.finrank F V + Module.finrank F (LinearMap.ker Φ) = ∑ i, Module.finrank F (X i) at h2
    change Module.finrank F V + (m - 1) * Module.finrank F U = ∑ i, Module.finrank F (X i) at hsum
    omega
  have hK0_eq : K0 = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hK0_le_Φ (hfin_K0.trans hfin_Φ.symm)
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := hK0_eq ▸ hK0_le_Ψ
  let H : V →ₗ[F] E :=
    ((LinearMap.ker Φ).liftQ Ψ hker).comp (Φ.quotKerEquivOfSurjective hΦ).symm.toLinearMap
  have hcomp (f : ∀ i : Fin m, X i) : H (Φ f) = Ψ f := by
    change (LinearMap.ker Φ).liftQ Ψ hker ((Φ.quotKerEquivOfSurjective hΦ).symm (Φ f)) = Ψ f
    have hh : (Φ.quotKerEquivOfSurjective hΦ).symm (Φ f) = Submodule.Quotient.mk f := by
      apply (Φ.quotKerEquivOfSurjective hΦ).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (LinearMap.quotKerEquivOfSurjective_apply_mk Φ hΦ f).symm
    rw [hh]
    rfl
  refine ⟨H, fun i x => ?_⟩
  let f : ∀ j : Fin m, X j := fun j => if hji : j = i then hji ▸ x else 0
  have hfΦ : Φ f = ⟨x.val, le_iSup X i x.property⟩ := by
    apply Subtype.ext
    change (∑ j : Fin m, (f j).val) = x.val
    rw [Finset.sum_eq_single i]
    · simp [f]
    · intro j _ hji
      simp [f, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hfΨ : Ψ f = M i x := by
    change (∑ j : Fin m, M j (f j)) = M i x
    rw [Finset.sum_eq_single i]
    · simp [f]
    · intro j _ hji
      simp [f, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← hfΦ, hcomp f, hfΨ]

theorem family_iff {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (basis : Module.Basis (Fin (Module.finrank F K)) F K)
    (bit : K →ₗ[F] F) (hbit : bit ≠ 0) (odd : Module.finrank F K % 2 = 1)
    {m : ℕ} (hm : 2 ≤ m)
    (U : Submodule F K) (X : Fin m → Submodule F K) (h : Fin m → K → F)
    (hU : ∀ i, U ≤ X i)
    (hsum : Module.finrank F (⨆ i, X i : Submodule F K) + (m - 1) * Module.finrank F U =
      ∑ i, Module.finrank F (X i))
    (hdim : 2 * Module.finrank F (⨆ i, X i : Submodule F K) + 4 ≤ Module.finrank F K) :
    (∃ S : Finset K, Maximal basis bit S ∧ ∀ i, Labels (X i) (h i) S) ↔
      ∀ i j : Fin m, i ≠ j →
        ∃ S : Finset K, Maximal basis bit S ∧ Labels (X i) (h i) S ∧ Labels (X j) (h j) S := by
  classical
  letI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype U := Fintype.ofFinite U
  constructor
  · rintro ⟨S, hmax, hS⟩ i j _
    exact ⟨S, hmax, hS i, hS j⟩
  · intro hpair
    have hseen : ∀ i : Fin m, Seen basis bit (X i) (h i) := by
      intro i
      have hex : ∃ j : Fin m, i ≠ j := by
        by_cases hi0 : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by intro h01; rw [hi0] at h01; exact Nat.zero_ne_one (congrArg Fin.val h01)⟩
        · exact ⟨⟨0, by omega⟩, hi0⟩
      obtain ⟨j, hij⟩ := hex
      obtain ⟨S, hmax, hSi, _⟩ := hpair i j hij
      exact ⟨S, hmax, hSi⟩
    choose L hL using fun i => seen_linear basis bit hbit odd (X i) (h i) (hseen i)
    have hLQ : ∀ i (w : X i), h i w.val = Q (L i w) := fun i w => hL i w
    let ι (i : Fin m) : U →ₗ[F] X i := Submodule.inclusion (hU i)
    have hι_inj (i : Fin m) : Function.Injective (ι i) :=
      fun x y hxy => Subtype.ext (congrArg (fun z : X i => z.val) hxy)
    let A (i : Fin m) : Submodule F U := (nullSpace (L i)).comap (ι i)
    have eq_one : ∀ a b : F, (a = 1 ↔ b = 1) → a = b := by decide
    have hcompat : ∀ i j : Fin m, i ≠ j →
        (∀ u : U, Q (L i (ι i u)) = Q (L j (ι j u))) ∧
        (Nat.card (A i) = Nat.card ↥(A i ⊓ A j) ∨
          (IsFlexible (L i) ∧ Nat.card (A i) = 2 * Nat.card ↥(A i ⊓ A j))) ∧
        (Nat.card (A j) = Nat.card ↥(A i ⊓ A j) ∨
          (IsFlexible (L j) ∧ Nat.card (A j) = 2 * Nat.card ↥(A i ⊓ A j))) := by
      intro i j hij
      obtain ⟨S, hmax, hSi, hSj⟩ := hpair i j hij
      obtain ⟨W, hW⟩ := maximal_linear basis bit hbit odd S hmax
      have wx (x : X i) : Q (W x.val) = Q (L i x) := eq_one _ _ <|
        (hW _).trans ((hSi _ x.property).symm.trans (by rw [hLQ i x]))
      have wy (y : X j) : Q (W y.val) = Q (L j y) := eq_one _ _ <|
        (hW _).trans ((hSj _ y.property).symm.trans (by rw [hLQ j y]))
      exact pair_compat U (X i) (X j) (hU i) (hU j) (L i) (L j) W wx wy
    have hQ_all : ∀ i j : Fin m, ∀ u : U, Q (L i (ι i u)) = Q (L j (ι j u)) := by
      intro i j u
      by_cases hij : i = j
      · subst hij; rfl
      · exact (hcompat i j hij).1 u
    have hcommon : ∃ C : Submodule F U, ∀ i : Fin m,
        C ≤ A i ∧ (Nat.card (A i) = Nat.card C ∨
          (IsFlexible (L i) ∧ Nat.card (A i) = 2 * Nat.card C)) := by
      by_cases hrig : ∃ i0 : Fin m, ¬ IsFlexible (L i0)
      · obtain ⟨i0, hnf⟩ := hrig
        refine ⟨A i0, fun j => ?_⟩
        by_cases hij : i0 = j
        · subst hij
          exact ⟨le_rfl, Or.inl rfl⟩
        · obtain ⟨_, h1, h2⟩ := hcompat i0 j hij
          have hcard0 : Nat.card (A i0) = Nat.card ↥(A i0 ⊓ A j) :=
            h1.resolve_right (fun hc => hnf hc.1)
          have hinf : A i0 ⊓ A j = A i0 :=
            ScratchKernel60350.eq_of_le_card (A i0 ⊓ A j) (A i0) inf_le_left hcard0.symm
          have hle : A i0 ≤ A j := inf_eq_left.mp hinf
          rw [hinf] at h2
          exact ⟨hle, h2⟩
      · push Not at hrig
        let i0 : Fin m := ⟨0, by omega⟩
        refine ⟨A i0, fun j => ?_⟩
        have hAeq : A j = A i0 := by
          ext u
          change ι j u ∈ nullSpace (L j) ↔ ι i0 u ∈ nullSpace (L i0)
          rw [flexible_null_iff_zero (L j) (hrig j), flexible_null_iff_zero (L i0) (hrig i0),
            hQ_all j i0 u]
        rw [hAeq]
        exact ⟨le_rfl, Or.inl rfl⟩
    obtain ⟨C, hC⟩ := hcommon
    choose R hRQ hRker using fun i =>
      side_retarget (L i) (ι i) (hι_inj i) C (hC i).1 (hC i).2
    let i0 : Fin m := ⟨0, by omega⟩
    have halign : ∀ i : Fin m, ∃ σ : Equiv.Perm (Fin 5),
        ∀ u : U, R i0 (ι i0 u) = rotate σ (R i (ι i u)) := by
      intro i
      apply align_maps ((R i0).comp (ι i0)) ((R i).comp (ι i))
      · intro u
        change Q (R i0 (ι i0 u)) = Q (R i (ι i u))
        rw [hRQ i0, hRQ i, hQ_all i0 i u]
      · intro u
        change (R i0).comp (ι i0) u = 0 ↔ (R i).comp (ι i) u = 0
        rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, hRker i0, hRker i]
    choose σ hσ using halign
    let M (i : Fin m) : X i →ₗ[F] E := (rotate (σ i)).comp (R i)
    have hMQ (i : Fin m) (x : X i) : Q (M i x) = Q (L i x) := by
      change Q (rotate (σ i) (R i x)) = Q (L i x)
      rw [rotate_q, hRQ i x]
    have hMagree (i j : Fin m) (u : U) : M i (ι i u) = M j (ι j u) := by
      have hi : M i (ι i u) = R i0 (ι i0 u) := (hσ i u).symm
      have hj : M j (ι j u) = R i0 (ι i0 u) := (hσ j u).symm
      exact hi.trans hj.symm
    obtain ⟨H, hHM⟩ := glue_family hm U X hU hsum M hMagree
    obtain ⟨S, hmax, hS⟩ := maximal_on_profile basis bit hbit odd (⨆ i, X i) hdim H
    refine ⟨S, hmax, fun i w hw => ?_⟩
    rw [hLQ i ⟨w, hw⟩, ← hMQ i ⟨w, hw⟩, ← hHM i ⟨w, hw⟩]
    exact hS ⟨w, le_iSup X i hw⟩

end Bridge
end PEqualNP.Outside.L_meta_60350

open PEqualNP.Outside.L_meta_60350 in
theorem PEqualNP.Outside.L_meta_60350 :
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
    let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
      (0 : K) ∉ Z ∧ serves basis bit Z ∧
        ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
    k % 2 = 1 →
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      let labels := fun (W : Submodule F K) (h : K → F) (S : Finset K) =>
        ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
      ∀ (m : ℕ), 2 ≤ m →
      ∀ (U : Submodule F K) (X : Fin m → Submodule F K) (h : Fin m → K → F),
        (∀ i, U ≤ X i) →
        let V := ⨆ i, X i
        Module.finrank F V + (m-1)*Module.finrank F U =
          ∑ i, Module.finrank F (X i) →
        2*Module.finrank F V + 4 ≤ k →
        ((∃ S : Finset K, maximal basis bit S ∧ ∀ i, labels (X i) (h i) S) ↔
          ∀ i j : Fin m, i ≠ j →
            ∃ S : Finset K, maximal basis bit S ∧ labels (X i) (h i) S ∧ labels (X j) (h j) S) := by
  classical
  dsimp only
  intro K _ _ _ _ odd basis bit hbit m hm U X h hU hsum hdim
  exact Bridge.family_iff basis bit hbit odd hm U X h hU hsum hdim
