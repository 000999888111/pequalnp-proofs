import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60449

open Module

abbrev F := ZMod 2
abbrev V := F × F × F × F

def q (v : V) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

def G1 : V := (1,1,0,1)
def G2 : V := (1,1,1,0)
def G3 : V := (0,1,0,0)
def G4 : V := (1,0,0,0)
def GA : V := (1,1,1,1)
def GB : V := (0,1,1,1)

def z10 : Fin 10 → V := ![G1, G2, G3, G4, G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
def pa : Fin 6 → V := ![G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
def pb : Fin 6 → V := ![G1+G2, G1+G3, G2+G3, G1, G2, G3]

theorem z10_inj : Function.Injective z10 := by decide +kernel
theorem pa_inj : Function.Injective pa := by decide +kernel
theorem pb_inj : Function.Injective pb := by decide +kernel
theorem z10_ne : ∀ m, z10 m ≠ 0 := by decide +kernel
theorem pa_ne : ∀ m, pa m ≠ 0 := by decide +kernel
theorem pb_ne : ∀ m, pb m ≠ 0 := by decide +kernel
theorem e_ne : G1 + G2 ≠ 0 := by decide +kernel
theorem q_zero : q 0 ≠ 0 := by decide +kernel
theorem vv (v : V) : v + v = 0 := by revert v; decide +kernel
theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel

theorem fz1 : ∀ m, q (z10 m + ((0:F) • GA + (0:F) • GB)) = 0 := by decide +kernel
theorem fz2 : ∀ m (ρ : F), q (pa m + (ρ • GA + (0:F) • GB)) = 0 := by decide +kernel
theorem fz3 : ∀ m (l : F), q (pb m + ((0:F) • GA + l • GB)) = 0 := by decide +kernel
theorem fz4 : ∀ ρ l : F, (ρ = 1 → l = 0) → q (G1 + G2 + (ρ • GA + l • GB)) = 0 := by decide +kernel
theorem fz5 : q (0 + ((1:F) • GA + (1:F) • GB)) = 0 := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem pin : ∀ g1 : V, q g1 = 0 → ∀ g2 : V, q g2 = 0 → q (g1 + g2) = 0 →
    ∀ g3 : V, q g3 = 0 → q (g1 + g3) = 0 → q (g2 + g3) = 0 →
    ∀ g4 : V, q g4 = 0 → q (g1 + g4) = 0 → q (g2 + g4) = 0 → q (g3 + g4) = 0 →
    (q (g1 + g2 + g3 + g4) ≠ 0 ∧ q (g1 + g2 + g3) ≠ 0 ∧
      q ((g1 + g2) + (g1 + g2 + g3 + g4) + (g1 + g2 + g3)) ≠ 0 ∧
      (∀ t : V, q (t + (g1 + g2)) = 0 → q (t + (g1 + g3)) = 0 → q (t + (g1 + g4)) = 0 →
        q (t + (g2 + g3)) = 0 → q (t + (g2 + g4)) = 0 → q (t + (g3 + g4)) = 0 →
        t = 0 ∨ t = g1 + g2 + g3 + g4) ∧
      (∀ D : V, q (D + (g1 + g2)) = 0 → q (D + (g1 + g3)) = 0 → q (D + (g2 + g3)) = 0 →
        q (D + g1) = 0 → q (D + g2) = 0 → q (D + g3) = 0 → D = 0 ∨ D = g1 + g2 + g3)) := by
  decide +kernel

theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det = ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Finset.piecewise, hi, hne]

def restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2)) (R : Finset ι) :
    Matrix ι ι (ZMod 2) :=
  fun i j => if j ∈ R then H i j else 0

theorem det_sub_restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2))
    (R J : Finset ι) :
    ((restr H R).submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det =
      if J ⊆ R then (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det else 0 := by
  split_ifs with h
  · congr 1
    ext i j
    simp [restr, h j.2]
  · obtain ⟨j, hjJ, hjR⟩ := Finset.not_subset.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hjJ⟩ (fun i => by simp [restr, hjR])

def minorSum {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) : ZMod 2 :=
  ∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
    (fun J => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem minorSum_empty {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2)) :
    minorSum H ∅ = 1 := by
  have hf : ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ∅)) = {∅} := by
    ext J
    simp [Finset.image_eq_empty]
  rw [minorSum, hf, Finset.sum_singleton]
  exact Matrix.det_isEmpty

theorem compress {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det =
      ∑ U' ∈ U.powerset, minorSum H U' := by
  rw [det_one_add]
  simp only [det_sub_restr]
  rw [← Finset.sum_filter]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Fin s × Fin 2))).filter
      (fun J => J ⊆ U ×ˢ (Finset.univ : Finset (Fin 2))),
      J.image Prod.fst ∈ U.powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp ((Finset.mem_filter.mp hJ).2 hx)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U' hU' => ?_
  rw [minorSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_powerset.mp hU' ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ hx

def e2 : Fin 2 ≃ Fin 1 × Fin 2 where
  toFun := fun p => (0, p)
  invFun := fun i => i.2
  left_inv := fun _ => rfl
  right_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl

theorem crit (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum H U ≠ 0) ↔
      q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) = 0 := by
  have hc := compress H (Finset.univ : Finset (Fin 1))
  have hr : restr H ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 2))) = H := by
    ext i j
    exact if_pos (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
  rw [hr, hp, Finset.sum_pair (by decide), minorSum_empty] at hc
  have hdet : (1 + H).det = q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) := by
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
    have h2 : ∀ x y : F, x - y = x + y := by decide
    rw [h2]
    simp [e2, q]
  rw [← hdet, hc]
  constructor
  · rintro ⟨U, hU, hne⟩
    have hUu : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      ext b
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        rw [Subsingleton.elim b a]
        exact ha
    rw [hUu] at hne
    rcases zmod2_cases (minorSum H Finset.univ) with h | h
    · exact absurd h hne
    · rw [h]; decide
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    intro h0
    rw [h0] at h
    exact absurd h (by decide)

theorem realize {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] V) :
    ∃ (t : K) (f0 f1 : K →ₗ[F] F), ∀ n,
      (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = Ψ n := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p
  refine ⟨t, ((LinearMap.fst F F (F × F × F) ∘ₗ Ψ).coprod (LinearMap.fst F F F ∘ₗ
      LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g,
    ((LinearMap.snd F F F ∘ₗ LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ
      Ψ).coprod (LinearMap.fst F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g, ?_⟩
  intro n
  have e1 : ι n * 1 = T (n, 0) := by rw [hT, map_zero, zero_mul, add_zero, mul_one]
  have e2 : ι n * t = T (0, n) := by rw [hT, map_zero, zero_add]
  rw [e1, e2]
  simp [hg', LinearMap.coprod_apply]

theorem decomp : ∀ x : V, x = x.2.2.2 • G1 + (x.2.2.1 • G2 +
    ((x.2.1 + x.2.2.1 + x.2.2.2) • G3 + (x.1 + x.2.2.1 + x.2.2.2) • G4)) := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem transfer : ∀ g1 : V, q g1 = 0 → ∀ g2 : V, q g2 = 0 → q (g1 + g2) = 0 →
    ∀ g3 : V, q g3 = 0 → q (g1 + g3) = 0 → q (g2 + g3) = 0 →
    ∀ g4 : V, q g4 = 0 → q (g1 + g4) = 0 → q (g2 + g4) = 0 → q (g3 + g4) = 0 →
    ∀ x1 x2 x3 x4 a b : F,
      q (x1 • g1 + (x2 • g2 + (x3 • g3 + x4 • g4)) +
        (a • (g1 + g2 + g3 + g4) + b • (g1 + g2 + g3))) =
      q (x1 • G1 + (x2 • G2 + (x3 • G3 + x4 • G4)) + (a • GA + b • GB)) := by
  decide +kernel

theorem rel0 : ∀ a b : F, (q (0 + (a • GA + b • GB)) = 0 ↔ (a = 1 ∧ b = 1)) := by decide +kernel
theorem relN : ∀ a b : F, (q (G1 + G2 + (a • GA + b • GB)) = 0 ↔ ¬(a = 1 ∧ b = 1)) := by
  decide +kernel
theorem relI : ∀ a b : F, (q (G1 + (a • GA + b • GB)) = 0 ↔ (a = 1 → b = 1)) := by decide +kernel
theorem relR : ∀ a b : F, (q (G1 + G4 + (a • GA + b • GB)) = 0 ↔ (b = 1 → a = 1)) := by
  decide +kernel
theorem g1_ne : G1 ≠ 0 := by decide +kernel
theorem g12_ne : G1 + G2 ≠ 0 := by decide +kernel
theorem g14_ne : G1 + G4 ≠ 0 := by decide +kernel

theorem srv_iff {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι) (hdim : 2 * finrank F N < finrank F K)
    (Srv : Finset K → Prop)
    (hS : ∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
      ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
        ∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0))
    (Y : Finset K) (P : N → Prop) (hY : ∀ z, z ∈ Y ↔ ∃ n, P n ∧ z = (ι n)⁻¹) (hP0 : ¬ P 0) :
    Srv Y ↔ ∃ Ψ : N →ₗ[F] V, ∀ n, P n → q (Ψ n) = 0 := by
  have hY0 : (0 : K) ∉ Y := by
    intro h
    obtain ⟨n, hn, h0⟩ := (hY 0).mp h
    have h1 : ι n = 0 := inv_eq_zero.mp h0.symm
    have h2 : n = 0 := hι (h1.trans (map_zero ι).symm)
    exact hP0 (h2 ▸ hn)
  rw [hS Y hY0]
  constructor
  · rintro ⟨u, f, hcr⟩
    let φ : K →ₗ[F] V := ((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,0))).prod
        (((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
          (((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
            ((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,0)))))
    refine ⟨φ ∘ₗ ι, fun n hn => ?_⟩
    have hz : (ι n)⁻¹ ∈ Y := (hY _).mpr ⟨n, hn, rfl⟩
    have hz2 := (crit (fun i j => f i (((ι n)⁻¹)⁻¹ * u j))).mp (hcr _ hz)
    rw [inv_inv] at hz2
    exact hz2
  · rintro ⟨Ψ, hΨ⟩
    obtain ⟨t, f0, f1, hreal⟩ := realize ι hι hdim Ψ
    have key : ∀ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
        (∀ n, P n → q (f (0,0) (ι n * u (0,0)), f (0,1) (ι n * u (0,1)),
          f (0,0) (ι n * u (0,1)), f (0,1) (ι n * u (0,0))) = 0) →
        ∀ z ∈ Y, ∃ U : Finset (Fin 1), U.Nonempty ∧
          minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0 := by
      intro u f h z hz
      obtain ⟨n, hn, rfl⟩ := (hY z).mp hz
      refine (crit _).mpr ?_
      have := h n hn
      simpa only [inv_inv] using this
    refine ⟨fun p => if p.2 = 0 then 1 else t, fun p => if p.2 = 0 then f0 else f1, key _ _ ?_⟩
    intro n hn
    show q (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = 0
    rw [hreal n]
    exact hΨ n hn

def lf {σ : Type} [Fintype σ] (val : σ → F) : (σ → F) →ₗ[F] F := ∑ s, val s • LinearMap.proj s

theorem lf_apply {σ : Type} [Fintype σ] (val : σ → F) (c : σ → F) :
    lf val c = ∑ s, val s * c s := by
  simp [lf, LinearMap.sum_apply]

theorem lf_single {σ : Type} [Fintype σ] [DecidableEq σ] (val : σ → F) (s : σ) :
    lf val (Pi.single s 1) = val s := by
  simp [lf_apply, Pi.single_apply]

theorem lin_ext {σ : Type} [Fintype σ] [DecidableEq σ] (Θ : (σ → F) →ₗ[F] V) (val : σ → F)
    (A : V) (h : ∀ s, Θ (Pi.single s 1) = val s • A) (c : σ → F) : Θ c = lf val c • A := by
  have : Θ = (LinearMap.toSpanSingleton F V A) ∘ₗ lf val := by
    apply (Pi.basisFun F σ).ext
    intro s
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      lf_single, h]
  rw [this]
  simp

section gen
variable {τ ω : Type} [Fintype τ] [DecidableEq τ] [Fintype ω] [DecidableEq ω]

theorem rigid (Ψ : V × (τ → F) × (ω → F) →ₗ[F] V)
    (h1 : ∀ m, q (Ψ (z10 m, 0, 0)) = 0)
    (h2 : ∀ m s, q (Ψ (pa m, Pi.single s 1, 0)) = 0)
    (h3 : ∀ m s, q (Ψ (pb m, 0, Pi.single s 1)) = 0) :
    ∃ (ρ : (τ → F) →ₗ[F] F) (lam : (ω → F) →ₗ[F] F), ∀ x c u,
      q (Ψ (x, c, u)) = q (x + (ρ c • GA + lam u • GB)) := by
  have hadd : ∀ x y : V, Ψ (x + y, 0, 0) = Ψ (x, 0, 0) + Ψ (y, 0, 0) := by
    intro x y; rw [← map_add]; simp
  have htag : ∀ (x y : V) (c : τ → F), Ψ (x + y, c, 0) =
      Ψ (0, c, 0) + (Ψ (x, 0, 0) + Ψ (y, 0, 0)) := by
    intro x y c; rw [← map_add, ← map_add]; simp
  have hdat : ∀ (x : V) (u : ω → F), Ψ (x, 0, u) = Ψ (0, 0, u) + Ψ (x, 0, 0) := by
    intro x u; rw [← map_add]; simp
  have hdat2 : ∀ (x y : V) (u : ω → F), Ψ (x + y, 0, u) =
      Ψ (0, 0, u) + (Ψ (x, 0, 0) + Ψ (y, 0, 0)) := by
    intro x y u; rw [← map_add, ← map_add]; simp
  have p1 : q (Ψ (G1, 0, 0)) = 0 := h1 0
  have p2 : q (Ψ (G2, 0, 0)) = 0 := h1 1
  have p3 : q (Ψ (G3, 0, 0)) = 0 := h1 2
  have p4 : q (Ψ (G4, 0, 0)) = 0 := h1 3
  have p12 : q (Ψ (G1, 0, 0) + Ψ (G2, 0, 0)) = 0 := by rw [← hadd]; exact h1 4
  have p13 : q (Ψ (G1, 0, 0) + Ψ (G3, 0, 0)) = 0 := by rw [← hadd]; exact h1 5
  have p14 : q (Ψ (G1, 0, 0) + Ψ (G4, 0, 0)) = 0 := by rw [← hadd]; exact h1 6
  have p23 : q (Ψ (G2, 0, 0) + Ψ (G3, 0, 0)) = 0 := by rw [← hadd]; exact h1 7
  have p24 : q (Ψ (G2, 0, 0) + Ψ (G4, 0, 0)) = 0 := by rw [← hadd]; exact h1 8
  have p34 : q (Ψ (G3, 0, 0) + Ψ (G4, 0, 0)) = 0 := by rw [← hadd]; exact h1 9
  obtain ⟨-, -, -, hT, hD⟩ := pin _ p1 _ p2 p12 _ p3 p13 p23 _ p4 p14 p24 p34
  have htr := transfer _ p1 _ p2 p12 _ p3 p13 p23 _ p4 p14 p24 p34
  have hTs : ∀ s : τ, Ψ (0, Pi.single s 1, 0) = 0 ∨ Ψ (0, Pi.single s 1, 0) =
      Ψ (G1, 0, 0) + Ψ (G2, 0, 0) + Ψ (G3, 0, 0) + Ψ (G4, 0, 0) := by
    intro s
    refine hT _ ?_ ?_ ?_ ?_ ?_ ?_
    · have := h2 0 s; rwa [show pa 0 = G1 + G2 from rfl, htag] at this
    · have := h2 1 s; rwa [show pa 1 = G1 + G3 from rfl, htag] at this
    · have := h2 2 s; rwa [show pa 2 = G1 + G4 from rfl, htag] at this
    · have := h2 3 s; rwa [show pa 3 = G2 + G3 from rfl, htag] at this
    · have := h2 4 s; rwa [show pa 4 = G2 + G4 from rfl, htag] at this
    · have := h2 5 s; rwa [show pa 5 = G3 + G4 from rfl, htag] at this
  have hDs : ∀ s : ω, Ψ (0, 0, Pi.single s 1) = 0 ∨ Ψ (0, 0, Pi.single s 1) =
      Ψ (G1, 0, 0) + Ψ (G2, 0, 0) + Ψ (G3, 0, 0) := by
    intro s
    refine hD _ ?_ ?_ ?_ ?_ ?_ ?_
    · have := h3 0 s; rwa [show pb 0 = G1 + G2 from rfl, hdat2] at this
    · have := h3 1 s; rwa [show pb 1 = G1 + G3 from rfl, hdat2] at this
    · have := h3 2 s; rwa [show pb 2 = G2 + G3 from rfl, hdat2] at this
    · have := h3 3 s; rwa [show pb 3 = G1 from rfl, hdat] at this
    · have := h3 4 s; rwa [show pb 4 = G2 from rfl, hdat] at this
    · have := h3 5 s; rwa [show pb 5 = G3 from rfl, hdat] at this
  let ρv : τ → F := fun s => if Ψ (0, Pi.single s 1, 0) = 0 then 0 else 1
  let lv : ω → F := fun s => if Ψ (0, 0, Pi.single s 1) = 0 then 0 else 1
  have hρ : ∀ c : τ → F, Ψ (0, c, 0) = lf ρv c •
      (Ψ (G1, 0, 0) + Ψ (G2, 0, 0) + Ψ (G3, 0, 0) + Ψ (G4, 0, 0)) := by
    intro c
    refine lin_ext (Ψ ∘ₗ (LinearMap.inr F V _ ∘ₗ LinearMap.inl F (τ → F) (ω → F))) ρv _ ?_ c
    intro s
    show Ψ (0, Pi.single s 1, 0) = ρv s • _
    by_cases h : Ψ (0, Pi.single s 1, 0) = 0
    · simp [ρv, h]
    · simp only [ρv, if_neg h, one_smul]
      exact (hTs s).resolve_left h
  have hl : ∀ u : ω → F, Ψ (0, 0, u) = lf lv u •
      (Ψ (G1, 0, 0) + Ψ (G2, 0, 0) + Ψ (G3, 0, 0)) := by
    intro u
    refine lin_ext (Ψ ∘ₗ (LinearMap.inr F V _ ∘ₗ LinearMap.inr F (τ → F) (ω → F))) lv _ ?_ u
    intro s
    show Ψ (0, 0, Pi.single s 1) = lv s • _
    by_cases h : Ψ (0, 0, Pi.single s 1) = 0
    · simp [lv, h]
    · simp only [lv, if_neg h, one_smul]
      exact (hDs s).resolve_left h
  refine ⟨lf ρv, lf lv, fun x c u => ?_⟩
  have hx : Ψ (x, 0, 0) = x.2.2.2 • Ψ (G1, 0, 0) + (x.2.2.1 • Ψ (G2, 0, 0) +
      ((x.2.1 + x.2.2.1 + x.2.2.2) • Ψ (G3, 0, 0) +
        (x.1 + x.2.2.1 + x.2.2.2) • Ψ (G4, 0, 0))) := by
    have := congrArg (Ψ ∘ₗ LinearMap.inl F V ((τ → F) × (ω → F))) (decomp x)
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at this
    exact this
  have hsplit : Ψ (x, c, u) = Ψ (x, 0, 0) + (Ψ (0, c, 0) + Ψ (0, 0, u)) := by
    rw [← map_add, ← map_add]; simp
  rw [hsplit, hρ, hl, hx, htr]
  rw [← decomp x]

def mk (ρ : (τ → F) →ₗ[F] F) (lam : (ω → F) →ₗ[F] F) : V × (τ → F) × (ω → F) →ₗ[F] V :=
  LinearMap.id.coprod (((LinearMap.toSpanSingleton F V GA) ∘ₗ ρ).coprod
    ((LinearMap.toSpanSingleton F V GB) ∘ₗ lam))

theorem mk_apply (ρ : (τ → F) →ₗ[F] F) (lam : (ω → F) →ₗ[F] F) (x : V) (c : τ → F)
    (u : ω → F) : mk ρ lam (x, c, u) = x + (ρ c • GA + lam u • GB) := by
  simp [mk, LinearMap.coprod_apply]

theorem mk_pins (ρ : (τ → F) →ₗ[F] F) (lam : (ω → F) →ₗ[F] F) :
    (∀ m, q (mk ρ lam (z10 m, 0, 0)) = 0) ∧
    (∀ m (s : τ), q (mk ρ lam (pa m, Pi.single s 1, 0)) = 0) ∧
    (∀ m (s : ω), q (mk ρ lam (pb m, 0, Pi.single s 1)) = 0) := by
  refine ⟨fun m => ?_, fun m s => ?_, fun m s => ?_⟩
  · rw [mk_apply, map_zero, map_zero]; exact fz1 m
  · rw [mk_apply, map_zero]; exact fz2 m _
  · rw [mk_apply, map_zero]; exact fz3 m _

def cp {l : ℕ} (n : V × (τ → F) × (ω → F)) (s : Fin l → F) :
    V × (τ → F) × (ω → F) × (Fin l → V) :=
  (n.1, n.2.1, n.2.2, fun j => s j • n.1)

def shear {l : ℕ} (s : Fin l → F) :
    V × (τ → F) × (ω → F) →ₗ[F] V × (τ → F) × (ω → F) × (Fin l → V) :=
  (LinearMap.fst F V ((τ → F) × (ω → F))).prod
    (((LinearMap.fst F (τ → F) (ω → F)) ∘ₗ (LinearMap.snd F V ((τ → F) × (ω → F)))).prod
      (((LinearMap.snd F (τ → F) (ω → F)) ∘ₗ (LinearMap.snd F V ((τ → F) × (ω → F)))).prod
        (LinearMap.pi (fun j => s j • LinearMap.fst F V ((τ → F) × (ω → F))))))

theorem shear_apply {l : ℕ} (s : Fin l → F) (n : V × (τ → F) × (ω → F)) :
    shear s n = cp n s := rfl

theorem fiber {l : ℕ} (Ψ : V × (τ → F) × (ω → F) × (Fin l → V) →ₗ[F] V)
    (cen : V × (τ → F) × (ω → F) → Prop) (hcen : ∀ n, cen n → n.1 ≠ 0)
    (B : Finset (V × (τ → F) × (ω → F) × (Fin l → V))) (hB : B.card < 2 ^ l)
    (h : ∀ n, cen n → ∀ s : Fin l → F, cp n s ∉ B → q (Ψ (cp n s)) = 0) :
    ∃ Ψ' : V × (τ → F) × (ω → F) →ₗ[F] V, (∀ n, cen n → q (Ψ' n) = 0) ∧
      ∀ c u, Ψ' (0, c, u) = Ψ (0, c, u, 0) := by
  classical
  let σ : V × (τ → F) × (ω → F) × (Fin l → V) → (Fin l → F) :=
    fun b j => if b.2.2.2 j = 0 then 0 else 1
  have hσ : ∀ n : V × (τ → F) × (ω → F), n.1 ≠ 0 → ∀ s : Fin l → F, σ (cp n s) = s := by
    intro n hn s
    funext j
    show (if s j • n.1 = 0 then (0:F) else 1) = s j
    rcases zmod2_cases (s j) with h | h
    · simp [h]
    · simp [h, hn]
  have hcard : (B.image σ).card < Fintype.card (Fin l → F) := by
    have h2 : Fintype.card (Fin l → F) = 2 ^ l := by simp [ZMod.card]
    rw [h2]
    exact lt_of_le_of_lt Finset.card_image_le hB
  obtain ⟨s, hs⟩ : ∃ s, s ∉ B.image σ := by
    by_contra hcon
    push_neg at hcon
    have h2 : B.image σ = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [h2, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  refine ⟨Ψ ∘ₗ shear s, fun n hn => ?_, fun c u => ?_⟩
  · show q (Ψ (cp n s)) = 0
    apply h n hn s
    intro hb
    exact hs (Finset.mem_image.mpr ⟨_, hb, hσ n (hcen n hn) s⟩)
  · show Ψ (cp (0, c, u) s) = Ψ (0, c, u, 0)
    congr 1

end gen

theorem fI : ∀ a b : F, a + b = 1 → b = 1 → a = 0 := by decide
theorem nand_eq : ∀ a b c : F, ¬(a + b = 1 ∧ c = 1) → c = 1 → (a = 1 ↔ b = 1) := by decide
theorem gateF : ∀ c p i : F, (c = 1 → i = 1) → ¬(c + p = 1 ∧ i = 1) →
    (c = 1 ↔ (p = 1 ∧ i = 1)) := by decide
theorem add_one_iff : ∀ a b : F, a + b = 1 ↔ ¬(a = 1 ↔ b = 1) := by decide
theorem f01 : ∀ a : F, a ≠ 1 → a = 0 := by decide
theorem nand1 : ∀ a b : F, ¬(a = 1 ∧ b = 1) → a = 1 → b = 0 := by decide

theorem child_eq (P Q : ℕ) (a b : Bool) :
    2 * P + a.toNat = 2 * Q + b.toNat ↔ (P = Q ∧ a = b) := by
  cases a <;> cases b <;> simp <;> omega

abbrev TI (n m : ℕ) := Fin n ⊕ Fin (n+1) ⊕ (Fin 3 × Fin (2 * 2^m))
abbrev WI (n l m : ℕ) :=
  Fin n ⊕ Fin n ⊕ Unit ⊕ Fin l ⊕ Fin (2^m) ⊕ (Fin l × Fin (2^m)) ⊕ Fin l

def tAct {n m : ℕ} (i : Fin n) : TI n m → F := Pi.single (Sum.inl i) 1
def tCh {n m : ℕ} (i : Fin (n+1)) : TI n m → F := Pi.single (Sum.inr (Sum.inl i)) 1
def tNd {n m : ℕ} (k : Fin 3) (q : ℕ) : TI n m → F :=
  if h : q < 2 * 2^m then Pi.single (Sum.inr (Sum.inr (k, ⟨q, h⟩))) 1 else 0
def wA {n l m : ℕ} (i : Fin n) : WI n l m → F := Pi.single (Sum.inl i) 1
def wA' {n l m : ℕ} (i : Fin n) : WI n l m → F := Pi.single (Sum.inr (Sum.inl i)) 1
def wU {n l m : ℕ} : WI n l m → F := Pi.single (Sum.inr (Sum.inr (Sum.inl ()))) 1
def wDum {n l m : ℕ} (t : Fin l) : WI n l m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) 1
def wY {n l m : ℕ} (γ : Fin (2^m)) : WI n l m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl γ))))) 1
def wS {n l m : ℕ} (j : Fin l) (β : Fin (2^m)) : WI n l m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, β))))))) 1
def wO {n l m : ℕ} (j : Fin l) : WI n l m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) 1

def bit {n : ℕ} (x : Fin n → Bool) (k d : ℕ) : Bool :=
  if h : 3 * d + k < n then x ⟨3 * d + k, h⟩ else false

def path {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * path x k d + (bit x k d).toNat

def ind {n l m : ℕ} (k d : ℕ) (β : Bool) : WI n l m → F :=
  if h : 3 * d + k < n then (if β then wA ⟨3 * d + k, h⟩ else wA' ⟨3 * d + k, h⟩)
  else (if β then 0 else wU)

def slice {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (j : Fin l) (A B : ℕ) : WI n l m → F :=
  ∑ γ : Fin (2^m), (if Tb j A B (2^m + γ) then (1:F) else 0) • wY γ

def dumv {n l m : ℕ} (z : Fin l → F) : WI n l m → F := ∑ t, z t • wDum t

abbrev DN (m : ℕ) := Σ d : Fin m, Fin (2^(d:ℕ))

abbrev RC (n l m : ℕ) :=
  Fin n ⊕ Fin n ⊕ (Fin 3 × DN m × Bool) ⊕ (Fin 3 × DN m × Bool) ⊕ Fin (2^m) ⊕ Fin (2^m) ⊕
    (Fin l × Fin (2^m) × Fin (2^m)) ⊕ (Fin l × Fin (2^m)) ⊕ Unit ⊕ Fin l ⊕ Fin 3

def rc {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) :
    RC n l m → V × (TI n m → F) × (WI n l m → F)
  | .inl i => (G1, tAct i, wA i + wA' i)
  | .inr (.inl i) => (G1 + G2, tCh i.succ + tCh i.castSucc, wA i + wA' i)
  | .inr (.inr (.inl (k, ⟨d, r⟩, β))) =>
      (G1, tNd k (2 * (2^(d:ℕ) + r) + β.toNat), ind k d β)
  | .inr (.inr (.inr (.inl (k, ⟨d, r⟩, β)))) =>
      (G1 + G2, tNd k (2 * (2^(d:ℕ) + r) + β.toNat) + tNd k (2^(d:ℕ) + r), ind k d β)
  | .inr (.inr (.inr (.inr (.inl γ)))) => (G1, tNd 2 (2^m + γ), wY γ)
  | .inr (.inr (.inr (.inr (.inr (.inl γ))))) => (G1 + G4, tNd 2 (2^m + γ), wY γ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β, α))))))) =>
      (G1 + G2, tNd 0 (2^m + α), wS j β + slice Tb j (2^m + α) (2^m + β))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β)))))))) =>
      (G1 + G2, tNd 1 (2^m + β), wO j + wS j β)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => (G1, tCh 0, wU)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t))))))))) =>
      (G1 + G2, tCh 0, wDum t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))))) =>
      (G1 + G2, tNd k 1 + tCh (Fin.last n), wU)

theorem rc_ne {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (r : RC n l m) : (rc Tb r).1 ≠ 0 := by
  rcases r with i | i | ⟨k, ⟨d, r⟩, β⟩ | ⟨k, ⟨d, r⟩, β⟩ | γ | γ | ⟨j, β, α⟩ | ⟨j, β⟩ | _ | t | k
  · exact g1_ne
  · exact g12_ne
  · exact g1_ne
  · exact g12_ne
  · exact g1_ne
  · exact g14_ne
  · exact g12_ne
  · exact g12_ne
  · exact g1_ne
  · exact g12_ne
  · exact g12_ne

def Sat {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (ρ : (TI n m → F) →ₗ[F] F)
    (lam : (WI n l m → F) →ₗ[F] F) : Prop :=
  ∀ r : RC n l m, q ((rc Tb r).1 + (ρ (rc Tb r).2.1 • GA + lam (rc Tb r).2.2 • GB)) = 0

section acc
variable {n l m : ℕ} {Tb : Fin l → ℕ → ℕ → ℕ → Bool} {ρ : (TI n m → F) →ₗ[F] F}
  {lam : (WI n l m → F) →ₗ[F] F}

theorem s1 (hS : Sat Tb ρ lam) (i : Fin n) : ρ (tAct i) = 1 → lam (wA i + wA' i) = 1 :=
  (relI _ _).mp (hS (.inl i))
theorem s2 (hS : Sat Tb ρ lam) (i : Fin n) :
    ¬(ρ (tCh i.succ + tCh i.castSucc) = 1 ∧ lam (wA i + wA' i) = 1) :=
  (relN _ _).mp (hS (.inr (.inl i)))
theorem s3a (hS : Sat Tb ρ lam) (k : Fin 3) (d r : ℕ) (hd : d < m) (hr : r < 2^d) (β : Bool) :
    ρ (tNd k (2 * (2^d + r) + β.toNat)) = 1 → lam (ind k d β) = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inl (k, ⟨⟨d, hd⟩, ⟨r, hr⟩⟩, β)))))
theorem s3b (hS : Sat Tb ρ lam) (k : Fin 3) (d r : ℕ) (hd : d < m) (hr : r < 2^d) (β : Bool) :
    ¬(ρ (tNd k (2 * (2^d + r) + β.toNat) + tNd k (2^d + r)) = 1 ∧ lam (ind k d β) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inl (k, ⟨⟨d, hd⟩, ⟨r, hr⟩⟩, β))))))
theorem s4a (hS : Sat Tb ρ lam) (γ : Fin (2^m)) :
    ρ (tNd 2 (2^m + γ)) = 1 → lam (wY γ) = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inr (.inr (.inl γ))))))
theorem s4b (hS : Sat Tb ρ lam) (γ : Fin (2^m)) :
    lam (wY γ) = 1 → ρ (tNd 2 (2^m + γ)) = 1 :=
  (relR _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inl γ)))))))
theorem s5 (hS : Sat Tb ρ lam) (j : Fin l) (β α : ℕ) (hβ : β < 2^m) (hα : α < 2^m) :
    ¬(ρ (tNd 0 (2^m + α)) = 1 ∧
      lam (wS j ⟨β, hβ⟩ + slice Tb j (2^m + α) (2^m + β)) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, ⟨β, hβ⟩, ⟨α, hα⟩)))))))))
theorem s6 (hS : Sat Tb ρ lam) (j : Fin l) (β : ℕ) (hβ : β < 2^m) :
    ¬(ρ (tNd 1 (2^m + β)) = 1 ∧ lam (wO j + wS j ⟨β, hβ⟩) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, ⟨β, hβ⟩))))))))))
theorem s7a (hS : Sat Tb ρ lam) : ρ (tCh 0) = 1 → lam wU = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))
theorem s7b (hS : Sat Tb ρ lam) (t : Fin l) : ¬(ρ (tCh 0) = 1 ∧ lam (wDum t) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t)))))))))))
theorem s8 (hS : Sat Tb ρ lam) (k : Fin 3) :
    ¬(ρ (tNd k 1 + tCh (Fin.last n)) = 1 ∧ lam wU = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))))))

end acc

theorem path_range {n : ℕ} (x : Fin n → Bool) (k d : ℕ) :
    2^d ≤ path x k d ∧ path x k d < 2 * 2^d := by
  induction d with
  | zero => simp [path]
  | succ d ih =>
    have hb : (bit x k d).toNat ≤ 1 := Bool.toNat_le _
    rw [pow_succ]
    simp only [path]
    omega

theorem path_depth {n : ℕ} (x : Fin n → Bool) (k d d' : ℕ) (h1 : 2^d ≤ path x k d')
    (h2 : path x k d' < 2 * 2^d) : d' = d := by
  by_contra hne
  have hr := path_range x k d'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d' + 1 ≤ d by omega)
    rw [pow_succ] at this
    omega
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d + 1 ≤ d' by omega)
    rw [pow_succ] at this
    omega

theorem forced {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool)
    (ρ : (TI n m → F) →ₗ[F] F) (lam : (WI n l m → F) →ₗ[F] F) (hS : Sat Tb ρ lam)
    (x : Fin n → Bool)
    (hterm : ∀ i, ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1)
    (j : Fin l) (z : Fin l → F) (hsoft : ρ (tCh 0) = 1 ∧ lam (wO j + wU + dumv z) = 1) :
    Tb j (path x 0 m) (path x 1 m) (path x 2 m) = false := by
  have hU : lam wU = 1 := s7a hS hsoft.1
  have hdum : lam (dumv z) = 0 := by
    unfold dumv
    rw [map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_smul, nand1 _ _ (s7b hS t) hsoft.1, smul_zero]
  have hO : lam (wO j) = 0 := by
    have h := hsoft.2
    rw [map_add, map_add, hU, hdum] at h
    revert h
    generalize lam (wO j) = a
    revert a
    decide
  have hAA : ∀ i, lam (wA i) + lam (wA' i) = 1 := by
    intro i
    have := s1 hS i (hterm i).1
    rwa [map_add] at this
  have hA : ∀ i, lam (wA i) = 1 ↔ x i = true := by
    intro i
    have h1 := hAA i
    have h2 := (hterm i).2
    cases hx : x i
    · rw [hx] at h2
      simp only [Bool.false_eq_true, if_false] at h2
      have := fI _ _ h1 h2
      simp [this]
    · rw [hx] at h2
      simp only [if_true] at h2
      simp [h2]
  have hA' : ∀ i, lam (wA' i) = 1 ↔ x i = false := by
    intro i
    have h1 := hAA i
    rw [add_comm] at h1
    have h2 := (hterm i).2
    cases hx : x i
    · rw [hx] at h2
      simp only [Bool.false_eq_true, if_false] at h2
      simp [h2]
    · rw [hx] at h2
      simp only [if_true] at h2
      have := fI _ _ h1 h2
      simp [this]
  have hind : ∀ (k d : ℕ) (β : Bool), lam (ind k d β) = 1 ↔ bit x k d = β := by
    intro k d β
    unfold ind bit
    by_cases h : 3 * d + k < n
    · rw [dif_pos h, dif_pos h]
      cases β
      · simpa using hA' ⟨_, h⟩
      · simpa using hA ⟨_, h⟩
    · rw [dif_neg h, dif_neg h]
      cases β
      · simpa using hU
      · simp
  have hch : ∀ i : Fin (n+1), ρ (tCh i) = 1 := by
    intro i
    induction i using Fin.induction with
    | zero => exact hsoft.1
    | succ i ih =>
      have h2 := s2 hS i
      have h1 : lam (wA i + wA' i) = 1 := s1 hS i (hterm i).1
      rw [map_add] at h2
      exact (nand_eq _ _ _ h2 h1).mpr ih
  have hdec : ∀ (k : Fin 3) (d : ℕ), d ≤ m → ∀ r, r < 2^d →
      (ρ (tNd k (2^d + r)) = 1 ↔ 2^d + r = path x k d) := by
    intro k d
    induction d with
    | zero =>
      intro _ r hr
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      have h8 := s8 hS k
      rw [map_add] at h8
      have := (nand_eq _ _ _ h8 hU).mpr (hch _)
      simpa [path] using this
    | succ d ih =>
      intro hd r hr
      have hr' : r / 2 < 2^d := by rw [pow_succ] at hr; omega
      have e : 2^(d+1) + r = 2 * (2^d + r/2) + (decide (r % 2 = 1)).toNat := by
        rw [pow_succ]
        rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h] <;> omega
      rw [e]
      have ha := s3a hS k d (r/2) (by omega) hr' (decide (r % 2 = 1))
      have hb := s3b hS k d (r/2) (by omega) hr' (decide (r % 2 = 1))
      rw [map_add] at hb
      refine (gateF _ _ _ ha hb).trans ?_
      rw [ih (by omega) (r/2) hr', hind]
      simp only [path]
      rw [child_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
  obtain ⟨hp0a, hp0b⟩ := path_range x 0 m
  obtain ⟨hp1a, hp1b⟩ := path_range x 1 m
  obtain ⟨hp2a, hp2b⟩ := path_range x 2 m
  have hY : ∀ γ : Fin (2^m), lam (wY γ) = 1 ↔ 2^m + (γ : ℕ) = path x 2 m := by
    intro γ
    have h : ρ (tNd 2 (2^m + γ)) = 1 ↔ 2^m + (γ : ℕ) = path x 2 m := hdec 2 m le_rfl γ γ.2
    exact ⟨fun h1 => h.mp (s4b hS γ h1), fun h1 => s4a hS γ (h.mpr h1)⟩
  have hsl : ∀ A B, lam (slice Tb j A B) = 1 ↔ Tb j A B (path x 2 m) = true := by
    intro A B
    have hlt : path x 2 m - 2^m < 2^m := by omega
    have e : 2^m + (path x 2 m - 2^m) = path x 2 m := by omega
    unfold slice
    rw [map_sum, Finset.sum_eq_single (⟨path x 2 m - 2^m, hlt⟩ : Fin (2^m))]
    · rw [map_smul, (hY ⟨path x 2 m - 2^m, hlt⟩).mpr e]
      simp only [e]
      cases Tb j A B (path x 2 m) <;> simp
    · intro γ _ hne
      rw [map_smul]
      have : lam (wY γ) = 0 := f01 _ (fun h => hne (Fin.ext (by
        have := (hY γ).mp h
        show (γ : ℕ) = path x 2 m - 2^m
        omega)))
      rw [this, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e0 : 2^m + (path x 0 m - 2^m) = path x 0 m := by omega
  have e1 : 2^m + (path x 1 m - 2^m) = path x 1 m := by omega
  have hα : ρ (tNd 0 (path x 0 m)) = 1 := by
    have h : ρ (tNd 0 (2^m + (path x 0 m - 2^m))) = 1 ↔ 2^m + (path x 0 m - 2^m) = path x 0 m :=
      hdec 0 m le_rfl _ (by omega)
    rw [e0] at h
    exact h.mpr rfl
  have hβ : ρ (tNd 1 (path x 1 m)) = 1 := by
    have h : ρ (tNd 1 (2^m + (path x 1 m - 2^m))) = 1 ↔ 2^m + (path x 1 m - 2^m) = path x 1 m :=
      hdec 1 m le_rfl _ (by omega)
    rw [e1] at h
    exact h.mpr rfl
  have hsel : ∀ β (hβ' : β < 2^m), lam (wS j ⟨β, hβ'⟩) = 1 ↔
      Tb j (path x 0 m) (2^m + β) (path x 2 m) = true := by
    intro β hβ'
    have h5 := s5 hS j β (path x 0 m - 2^m) hβ' (by omega)
    rw [map_add, e0] at h5
    have h5' : ¬(lam (wS j ⟨β, hβ'⟩) + lam (slice Tb j (path x 0 m) (2^m + β)) = 1) :=
      fun h => h5 ⟨hα, h⟩
    rw [add_one_iff, not_not] at h5'
    rw [h5', hsl]
  have h6 := s6 hS j (path x 1 m - 2^m) (by omega)
  rw [map_add, e1] at h6
  have h6' : ¬(lam (wO j) + lam (wS j ⟨path x 1 m - 2^m, by omega⟩) = 1) := fun h => h6 ⟨hβ, h⟩
  rw [add_one_iff, not_not, hsel, e1] at h6'
  cases hT : Tb j (path x 0 m) (path x 1 m) (path x 2 m)
  · rfl
  · rw [hT] at h6'
    have := h6'.mpr rfl
    rw [hO] at this
    exact absurd this (by decide)

noncomputable def ind01 (P : Prop) : F := @ite F P (Classical.propDecidable P) 1 0

theorem ind01_iff (P : Prop) : ind01 P = 1 ↔ P := by
  unfold ind01
  by_cases h : P
  · simp [h]
  · simp [h]

noncomputable def valT {n m : ℕ} (x : Fin n → Bool) (I : Finset (Fin n)) : TI n m → F
  | .inl i => ind01 (i ∈ I)
  | .inr (.inl i) => ind01 (∀ i' : Fin n, (i' : ℕ) < (i : ℕ) → i' ∈ I)
  | .inr (.inr (k, q)) => ind01 (I = Finset.univ ∧ ∃ d, d ≤ m ∧ (q : ℕ) = path x k d)

noncomputable def valW {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool)
    (I : Finset (Fin n)) : WI n l m → F
  | .inl i => ind01 (i ∈ I ∧ x i = true)
  | .inr (.inl i) => ind01 (i ∈ I ∧ x i = false)
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl γ)))) => ind01 (I = Finset.univ ∧ 2^m + (γ : ℕ) = path x 2 m)
  | .inr (.inr (.inr (.inr (.inr (.inl (j, β)))))) =>
      ind01 (I = Finset.univ ∧ Tb j (path x 0 m) (2^m + (β : ℕ)) (path x 2 m) = true)
  | .inr (.inr (.inr (.inr (.inr (.inr j))))) =>
      ind01 (I = Finset.univ ∧ Tb j (path x 0 m) (path x 1 m) (path x 2 m) = true)

section ev
variable {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool) (I : Finset (Fin n))

theorem eAct (i : Fin n) : lf (valT (m := m) x I) (tAct i) = 1 ↔ i ∈ I := by
  unfold tAct; rw [lf_single]; exact ind01_iff _

theorem eCh (i : Fin (n+1)) :
    lf (valT (m := m) x I) (tCh i) = 1 ↔ ∀ i' : Fin n, (i' : ℕ) < (i : ℕ) → i' ∈ I := by
  unfold tCh; rw [lf_single]; exact ind01_iff _

theorem eNd (k : Fin 3) (q : ℕ) : lf (valT (m := m) x I) (tNd k q) = 1 ↔
    (q < 2 * 2^m ∧ I = Finset.univ ∧ ∃ d, d ≤ m ∧ q = path x k d) := by
  unfold tNd
  by_cases h : q < 2 * 2^m
  · rw [dif_pos h, lf_single]
    refine (ind01_iff _).trans ?_
    simp [h]
  · rw [dif_neg h, map_zero]
    simp [h]

theorem eA (i : Fin n) : lf (valW (l := l) (m := m) Tb x I) (wA i) = 1 ↔ (i ∈ I ∧ x i = true) := by
  unfold wA; rw [lf_single]; exact ind01_iff _

theorem eA' (i : Fin n) :
    lf (valW (l := l) (m := m) Tb x I) (wA' i) = 1 ↔ (i ∈ I ∧ x i = false) := by
  unfold wA'; rw [lf_single]; exact ind01_iff _

theorem eU : lf (valW (l := l) (m := m) Tb x I) wU = 1 := by
  unfold wU; rw [lf_single]; rfl

theorem eDum (t : Fin l) : lf (valW (l := l) (m := m) Tb x I) (wDum t) = 0 := by
  unfold wDum; rw [lf_single]; rfl

theorem eY (γ : Fin (2^m)) : lf (valW (l := l) (m := m) Tb x I) (wY γ) = 1 ↔
    (I = Finset.univ ∧ 2^m + (γ : ℕ) = path x 2 m) := by
  unfold wY; rw [lf_single]; exact ind01_iff _

theorem eS (j : Fin l) (β : Fin (2^m)) : lf (valW (l := l) (m := m) Tb x I) (wS j β) = 1 ↔
    (I = Finset.univ ∧ Tb j (path x 0 m) (2^m + (β : ℕ)) (path x 2 m) = true) := by
  unfold wS; rw [lf_single]; exact ind01_iff _

theorem eO (j : Fin l) : lf (valW (l := l) (m := m) Tb x I) (wO j) = 1 ↔
    (I = Finset.univ ∧ Tb j (path x 0 m) (path x 1 m) (path x 2 m) = true) := by
  unfold wO; rw [lf_single]; exact ind01_iff _

theorem eDumv (z : Fin l → F) : lf (valW (l := l) (m := m) Tb x I) (dumv z) = 0 := by
  unfold dumv
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_smul, eDum, smul_zero]

theorem eInd (k d : ℕ) (β : Bool) : lf (valW (l := l) (m := m) Tb x I) (ind k d β) = 1 ↔
    (bit x k d = β ∧ ∀ h : 3 * d + k < n, (⟨3 * d + k, h⟩ : Fin n) ∈ I) := by
  unfold ind bit
  by_cases h : 3 * d + k < n
  · rw [dif_pos h, dif_pos h]
    cases β
    · simp only [Bool.false_eq_true, if_false]
      rw [eA']
      simp [h, and_comm]
    · simp only [if_true]
      rw [eA]
      simp [h, and_comm]
  · rw [dif_neg h, dif_neg h]
    cases β
    · simp only [Bool.false_eq_true, if_false]
      simp [h, eU]
    · simp [h]

theorem eSlice (j : Fin l) (A B : ℕ) :
    lf (valW (l := l) (m := m) Tb x I) (slice Tb j A B) = 1 ↔
      (I = Finset.univ ∧ Tb j A B (path x 2 m) = true) := by
  obtain ⟨hp2a, hp2b⟩ := path_range x 2 m
  have hlt : path x 2 m - 2^m < 2^m := by omega
  have e : 2^m + (path x 2 m - 2^m) = path x 2 m := by omega
  unfold slice
  rw [map_sum]
  by_cases hI : I = Finset.univ
  · rw [Finset.sum_eq_single (⟨path x 2 m - 2^m, hlt⟩ : Fin (2^m))]
    · rw [map_smul, (eY Tb x I ⟨path x 2 m - 2^m, hlt⟩).mpr ⟨hI, e⟩]
      simp only [e]
      cases Tb j A B (path x 2 m) <;> simp [hI]
    · intro γ _ hne
      rw [map_smul]
      have : lf (valW (l := l) (m := m) Tb x I) (wY γ) = 0 := f01 _ (fun h => hne (Fin.ext (by
        have := ((eY Tb x I γ).mp h).2
        show (γ : ℕ) = path x 2 m - 2^m
        omega)))
      rw [this, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hI]
    · intro γ _
      rw [map_smul]
      have : lf (valW (l := l) (m := m) Tb x I) (wY γ) = 0 :=
        f01 _ (fun h => hI ((eY Tb x I γ).mp h).1)
      rw [this, smul_zero]

end ev

theorem sat {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool)
    (I : Finset (Fin n)) :
    ∃ (ρ : (TI n m → F) →ₗ[F] F) (lam : (WI n l m → F) →ₗ[F] F), Sat Tb ρ lam ∧
      (∀ i ∈ I, ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1) ∧
      ∀ (j : Fin l) (z : Fin l → F),
        ¬(I = Finset.univ ∧ Tb j (path x 0 m) (path x 1 m) (path x 2 m) = true) →
        (ρ (tCh 0) = 1 ∧ lam (wO j + wU + dumv z) = 1) := by
  refine ⟨lf (valT x I), lf (valW Tb x I), ?_, ?_, ?_⟩
  · intro r
    rcases r with i | i | ⟨k, ⟨d, r⟩, β⟩ | ⟨k, ⟨d, r⟩, β⟩ | γ | γ | ⟨j, β, α⟩ | ⟨j, β⟩ | _ | t | k
    ·
      refine (relI _ _).mpr ?_
      show lf (valT x I) (tAct i) = 1 → lf (valW Tb x I) (wA i + wA' i) = 1
      rw [eAct, map_add, add_one_iff, eA, eA']
      intro hi
      cases x i <;> simp [hi]
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT x I) (tCh i.succ + tCh i.castSucc) = 1 ∧
        lf (valW Tb x I) (wA i + wA' i) = 1)
      rw [map_add, map_add, add_one_iff, add_one_iff, eA, eA', eCh, eCh]
      rintro ⟨h1, h2⟩
      have hi : i ∈ I := by
        by_contra hi
        exact h2 (by simp [hi])
      apply h1
      constructor
      · intro h i' hi'
        exact h i' (by simp only [Fin.val_succ, Fin.coe_castSucc] at *; omega)
      · intro h i' hi'
        simp only [Fin.val_succ, Fin.coe_castSucc] at *
        by_cases he : (i' : ℕ) = i
        · rw [Fin.ext he]; exact hi
        · exact h i' (by omega)
    ·
      have hd2 : 2 * 2^(d:ℕ) ≤ 2^m := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (d:ℕ) + 1 ≤ m by omega)
        rw [pow_succ] at this
        omega
      have hr := r.2
      refine (relI _ _).mpr ?_
      show lf (valT x I) (tNd k (2 * (2^(d:ℕ) + r) + β.toNat)) = 1 →
        lf (valW Tb x I) (ind k d β) = 1
      rw [eNd, eInd]
      rintro ⟨-, hI, d', hd', he⟩
      have hb : β.toNat ≤ 1 := Bool.toNat_le _
      have hdd : d' = (d:ℕ) + 1 := path_depth x k _ d' (by rw [← he, pow_succ]; omega)
        (by rw [← he, pow_succ]; omega)
      subst hdd
      simp only [path] at he
      rw [child_eq] at he
      exact ⟨he.2.symm, fun h => by rw [hI]; exact Finset.mem_univ _⟩
    ·
      have hd2 : 2 * 2^(d:ℕ) ≤ 2^m := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (d:ℕ) + 1 ≤ m by omega)
        rw [pow_succ] at this
        omega
      have hr := r.2
      have hb : β.toNat ≤ 1 := Bool.toNat_le _
      refine (relN _ _).mpr ?_
      show ¬(lf (valT x I) (tNd k (2 * (2^(d:ℕ) + r) + β.toNat) + tNd k (2^(d:ℕ) + r)) = 1 ∧
        lf (valW Tb x I) (ind k d β) = 1)
      rw [map_add, add_one_iff, eNd, eNd, eInd]
      rintro ⟨h1, hbit, -⟩
      apply h1
      constructor
      · rintro ⟨-, hI, d', hd', he⟩
        have hdd : d' = (d:ℕ) + 1 := path_depth x k _ d' (by rw [← he, pow_succ]; omega)
          (by rw [← he, pow_succ]; omega)
        subst hdd
        simp only [path] at he
        rw [child_eq] at he
        exact ⟨by omega, hI, d, by omega, he.1⟩
      · rintro ⟨-, hI, d', hd', he⟩
        have hdd : d' = (d:ℕ) := path_depth x k _ d' (by rw [← he]; omega) (by rw [← he]; omega)
        subst hdd
        refine ⟨by omega, hI, (d:ℕ) + 1, by omega, ?_⟩
        simp only [path]
        rw [child_eq]
        exact ⟨he, hbit.symm⟩
    ·
      refine (relI _ _).mpr ?_
      show lf (valT x I) (tNd 2 (2^m + γ)) = 1 → lf (valW Tb x I) (wY γ) = 1
      rw [eNd, eY]
      rintro ⟨-, hI, d', hd', he⟩
      have hg := γ.2
      have hdd : d' = m := path_depth x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst hdd
      exact ⟨hI, he⟩
    ·
      refine (relR _ _).mpr ?_
      show lf (valW Tb x I) (wY γ) = 1 → lf (valT x I) (tNd 2 (2^m + γ)) = 1
      rw [eNd, eY]
      rintro ⟨hI, he⟩
      have hg := γ.2
      exact ⟨by omega, hI, m, le_rfl, he⟩
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT x I) (tNd 0 (2^m + α)) = 1 ∧
        lf (valW Tb x I) (wS j β + slice Tb j (2^m + α) (2^m + β)) = 1)
      rw [map_add, add_one_iff, eNd, eS, eSlice]
      rintro ⟨⟨-, hI, d', hd', he⟩, h2⟩
      have hg := α.2
      have hdd : d' = m := path_depth x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst hdd
      apply h2
      have he' : 2^d' + (α : ℕ) = path x 0 d' := he
      rw [he']
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT x I) (tNd 1 (2^m + β)) = 1 ∧ lf (valW Tb x I) (wO j + wS j β) = 1)
      rw [map_add, add_one_iff, eNd, eO, eS]
      rintro ⟨⟨-, hI, d', hd', he⟩, h2⟩
      have hg := β.2
      have hdd : d' = m := path_depth x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst hdd
      apply h2
      have he' : 2^d' + (β : ℕ) = path x 1 d' := he
      rw [he']
    ·
      refine (relI _ _).mpr ?_
      intro _
      exact eU Tb x I
    ·
      refine (relN _ _).mpr ?_
      rintro ⟨-, h2⟩
      have h3 : lf (valW Tb x I) (wDum t) = 1 := h2
      rw [eDum] at h3
      exact absurd h3 (by decide)
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT x I) (tNd k 1 + tCh (Fin.last n)) = 1 ∧ lf (valW Tb x I) wU = 1)
      rw [map_add, add_one_iff, eNd, eCh]
      rintro ⟨h1, -⟩
      apply h1
      constructor
      · rintro ⟨-, hI, -⟩ i' _
        rw [hI]; exact Finset.mem_univ _
      · intro h
        have h1m : 1 ≤ 2^m := Nat.one_le_two_pow
        refine ⟨by omega, Finset.eq_univ_of_forall fun i' => h i' (by simp), 0, Nat.zero_le _, rfl⟩
  · intro i hi
    refine ⟨(eAct x I i).mpr hi, ?_⟩
    cases hx : x i
    · simp only [Bool.false_eq_true, if_false]
      exact (eA' Tb x I i).mpr ⟨hi, hx⟩
    · simp only [if_true]
      exact (eA Tb x I i).mpr ⟨hi, hx⟩
  · intro j z hz
    refine ⟨(eCh x I 0).mpr (fun i' hi' => absurd hi' (by simp)), ?_⟩
    have hO : lf (valW (m := m) Tb x I) (wO j) = 0 := f01 _ (fun h => hz ((eO Tb x I j).mp h))
    rw [map_add, map_add, hO, eU, eDumv]
    decide

theorem geom (l : ℕ) : ∑ j ∈ Finset.range l, 2^j + 1 = 2^l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem card_DN (m : ℕ) : Fintype.card (DN m) = 2^m - 1 := by
  have h := geom m
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2^d) m]
  omega

theorem bits_sum : ∀ (l c : ℕ), c < 2^l →
    ∑ j ∈ Finset.range l, 2^j * (if c.testBit j then 1 else 0) = c := by
  intro l
  induction l with
  | zero =>
    intro c hc
    have : c = 0 := by simpa using hc
    simp [this]
  | succ l ih =>
    intro c hc
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range l, 2^j * (if c.testBit j then 1 else 0) = c % 2^l := by
      rw [← ih (c % 2^l) (Nat.mod_lt _ (by positivity))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hj]
    rw [h1, Nat.testBit_eq_decide_div_mod_eq]
    have hdm := Nat.div_add_mod c (2^l)
    have hq : c / 2^l < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hc
      omega
    have h01 : c / 2^l = 0 ∨ c / 2^l = 1 := by
      generalize c / 2^l = e at hq
      omega
    rcases h01 with h | h
    · rw [h, Nat.mul_zero, Nat.zero_add] at hdm
      rw [h]
      show c % 2^l + 2^l * 0 = c
      rw [Nat.mul_zero, Nat.add_zero]
      exact hdm
    · rw [h, Nat.mul_one] at hdm
      rw [h]
      show c % 2^l + 2^l * 1 = c
      rw [Nat.mul_one, Nat.add_comm]
      exact hdm

theorem card_soft (l c : ℕ) (hc : c < 2^l) :
    (Finset.univ.filter (fun s : DN l => c.testBit s.1 = true)).card = c := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((Fin.sum_univ_eq_sum_range (fun j => 2^j * (if c.testBit j = true then 1 else 0)) l).trans
      (bits_sum l c hc))
  simp
  split_ifs <;> simp

theorem path_inj {n : ℕ} (x x' : Fin n → Bool) (k : ℕ) :
    ∀ D, path x k D = path x' k D → ∀ d, d < D → bit x k d = bit x' k d := by
  intro D
  induction D with
  | zero => intro _ d hd; omega
  | succ D ih =>
    intro h d hd
    simp only [path] at h
    rw [child_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h1 | h1
    · exact ih h.1 d h1
    · rw [h1]; exact h.2

noncomputable def tab {n l : ℕ} (m : ℕ) (cost : (Fin n → Bool) → Fin (2^l)) (j : Fin l)
    (A B C : ℕ) : Bool :=
  @decide (∃ x' : Fin n → Bool, path x' 0 m = A ∧ path x' 1 m = B ∧ path x' 2 m = C ∧
    (cost x').val.testBit j = true) (Classical.propDecidable _)

theorem tab_spec {n l : ℕ} (m : ℕ) (hm : n ≤ 3 * m) (cost : (Fin n → Bool) → Fin (2^l))
    (x : Fin n → Bool) (j : Fin l) :
    tab m cost j (path x 0 m) (path x 1 m) (path x 2 m) = (cost x).val.testBit j := by
  have hinj : ∀ x' : Fin n → Bool, path x' 0 m = path x 0 m → path x' 1 m = path x 1 m →
      path x' 2 m = path x 2 m → x' = x := by
    intro x' h0 h1 h2
    funext i
    have hi := i.2
    have key : ∀ k, k < 3 → ∀ d, d < m → bit x' k d = bit x k d := by
      intro k hk d hd
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact path_inj x' x 0 m h0 d hd
      · exact path_inj x' x 1 m h1 d hd
      · exact path_inj x' x 2 m h2 d hd
    have := key (i % 3) (Nat.mod_lt _ (by norm_num)) (i / 3) (by omega)
    unfold bit at this
    have hlt : 3 * ((i:ℕ) / 3) + (i:ℕ) % 3 < n := by omega
    rw [dif_pos hlt, dif_pos hlt] at this
    have e : (⟨3 * ((i:ℕ) / 3) + (i:ℕ) % 3, hlt⟩ : Fin n) = i :=
      Fin.ext (by show 3 * ((i:ℕ) / 3) + (i:ℕ) % 3 = i; omega)
    rw [e] at this
    exact this
  unfold tab
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    obtain ⟨x', h0, h1, h2, hc⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
    rw [hinj x' h0 h1 h2] at hc
    exact hc
  · intro h
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨x, rfl, rfl, rfl, h⟩

abbrev CI (n l m : ℕ) := Fin 10 ⊕ (Fin 6 × TI n m) ⊕ (Fin 6 × WI n l m) ⊕ RC n l m

def lab {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) :
    CI n l m → V × (TI n m → F) × (WI n l m → F)
  | .inl mm => (z10 mm, 0, 0)
  | .inr (.inl (mm, s)) => (pa mm, Pi.single s 1, 0)
  | .inr (.inr (.inl (mm, s))) => (pb mm, 0, Pi.single s 1)
  | .inr (.inr (.inr r)) => rc Tb r

theorem lab_ne {n l m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (idx : CI n l m) :
    (lab Tb idx).1 ≠ 0 := by
  rcases idx with mm | ⟨mm, s⟩ | ⟨mm, s⟩ | r
  · exact z10_ne mm
  · exact pa_ne mm
  · exact pb_ne mm
  · exact rc_ne Tb r

noncomputable def emb (l : ℕ) (j : Fin l) : Fin (2^(j:ℕ)) ↪ (Fin l → F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (le_of_lt j.2)))

noncomputable def softL {n l m : ℕ} (s : DN l) :
    V × (TI n m → F) × (WI n l m → F) × (Fin l → V) :=
  (0, tCh 0, wO s.1 + wU + dumv (emb l s.1 s.2), 0)

def pinL {n l m : ℕ} (p : Fin n × Bool) : V × (TI n m → F) × (WI n l m → F) × (Fin l → V) :=
  (0, tAct p.1, if p.2 then wA p.1 else wA' p.1, 0)

def dropL {τ ω : Type} {l : ℕ} :
    V × (τ → F) × (ω → F) × (Fin l → V) →ₗ[F] V × (τ → F) × (ω → F) :=
  (LinearMap.fst F V _).prod (((LinearMap.fst F (τ → F) _) ∘ₗ LinearMap.snd F V _).prod
    ((LinearMap.fst F (ω → F) _) ∘ₗ (LinearMap.snd F (τ → F) _) ∘ₗ LinearMap.snd F V _))

theorem dropL_apply {τ ω : Type} {l : ℕ} (x : V) (c : τ → F) (u : ω → F) (δ : Fin l → V) :
    dropL (x, c, u, δ) = (x, c, u) := rfl

theorem w_at_O {n l m : ℕ} (j j' : Fin l) (z : Fin l → F) :
    (wO j + wU + dumv z : WI n l m → F)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j')))))) =
      if j' = j then 1 else 0 := by
  simp [wO, wU, dumv, wDum, Pi.single_apply]

theorem w_at_D {n l m : ℕ} (j : Fin l) (z : Fin l → F) (t : Fin l) :
    (wO j + wU + dumv z : WI n l m → F) (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) = z t := by
  simp [wO, wU, dumv, wDum, Pi.single_apply]

theorem softL_inj {n l m : ℕ} : Function.Injective (softL (n := n) (l := l) (m := m)) := by
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  have h3 : (wO j + wU + dumv (emb l j t) : WI n l m → F) = wO j' + wU + dumv (emb l j' t') :=
    congrArg (fun nn => nn.2.2.1) h
  have hj : j = j' := by
    have := congrFun h3 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
    rw [w_at_O, w_at_O] at this
    by_contra hne
    simp [hne] at this
  subst hj
  have ht : emb l j t = emb l j t' := by
    funext t0
    have := congrFun h3 (Sum.inr (Sum.inr (Sum.inr (Sum.inl t0))))
    rw [w_at_D, w_at_D] at this
    exact this
  rw [(emb l j).injective ht]

theorem softL_ne {n l m : ℕ} (s : DN l) : softL (n := n) (l := l) (m := m) s ≠ 0 := by
  intro h
  have h2 : (tCh 0 : TI n m → F) = 0 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inr (Sum.inl 0))
  simp [tCh] at this

theorem pinL_ne {n l m : ℕ} (p : Fin n × Bool) : pinL (n := n) (l := l) (m := m) p ≠ 0 := by
  intro h
  have h2 : (tAct p.1 : TI n m → F) = 0 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inl p.1)
  simp [tAct] at this

theorem soft_ne_pin {n l m : ℕ} (s : DN l) (p : Fin n × Bool) :
    softL (n := n) (l := l) (m := m) s ≠ pinL p := by
  intro h
  have h2 : (tCh 0 : TI n m → F) = tAct p.1 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inl p.1)
  simp [tCh, tAct] at this

theorem pinL_inj {n l m : ℕ} : Function.Injective (pinL (n := n) (l := l) (m := m)) := by
  rintro ⟨i, β⟩ ⟨i', β'⟩ h
  have h2 : (tAct i : TI n m → F) = tAct i' := congrArg (fun nn => nn.2.1) h
  have hi : i = i' := by
    have := congrFun h2 (Sum.inl i)
    by_contra hne
    simp [tAct, Pi.single_apply, hne] at this
  subst hi
  have h3 : ((if β then wA i else wA' i) : WI n l m → F) = if β' then wA i else wA' i :=
    congrArg (fun nn => nn.2.2.1) h
  have hβ : β = β' := by
    have := congrFun h3 (Sum.inl i)
    cases β <;> cases β' <;> simp [wA, wA', Pi.single_apply] at this <;> rfl
  rw [hβ]

theorem core {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (n l m : ℕ) (hm : n ≤ 3 * m)
    (hk : 2 * (4 + 3 * (1 + 3*n + 6 * 2^m + l * (2^m + 1)) + 2*l) ≤ finrank F K) :
    ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
      ∀ cost : (Fin n → Bool) → Fin (2^l), ∃ Z : Finset K,
        (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧
        Z.card ≤ 2^l * (11 + 14 * (1 + 3*n + 6 * 2^m + l * (2^m + 1)) + n + 6 * 2^m +
          l * (2^m * 2^m + 2^m) + 4*l) + (2^l - 1) ∧
        ∀ Srv : Finset K → Prop,
          (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
            ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
              ∃ U : Finset (Fin 1), U.Nonempty ∧
                minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0)) →
          ∀ (x : Fin n → Bool) (I : Finset (Fin n)) (d : ℕ),
            ((∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧
                Srv ((Z \ D) ∪ I.image (fun i => pin (i, x i)))) ↔
              I ≠ Finset.univ ∨ (cost x).val ≤ d) := by
  classical
  have hV4 : finrank F V = 4 := by simp [Module.finrank_prod]
  have hdim : 2 * finrank F (V × (TI n m → F) × (WI n l m → F) × (Fin l → V)) <
      finrank F K := by
    have hfr : finrank F (V × (TI n m → F) × (WI n l m → F) × (Fin l → V)) =
        4 + ((n + (n + 1 + 3 * (2 * 2^m))) +
          ((n + (n + (1 + (l + (2^m + (l * 2^m + l)))))) + l * 4)) := by
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_pi_fintype, Module.finrank_self, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_unit, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h1 : l * (2^m + 1) = l * 2^m + l := by ring
    have h2 : l ≤ l * 2^m := Nat.le_mul_of_pos_right l (by positivity)
    rw [h1] at hk
    rw [hfr]
    omega
  obtain ⟨ι, hι⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (V × (TI n m → F) × (WI n l m → F) × (Fin l → V)) ≤ finrank F K by omega)
  have hι0 : ∀ nn, ι nn = 0 → nn = 0 := fun nn h => hι (h.trans (map_zero ι).symm)
  let κ : V × (TI n m → F) × (WI n l m → F) × (Fin l → V) → K := fun nn => (ι nn)⁻¹
  have hκ : Function.Injective κ := fun a b h => hι (inv_injective h)
  refine ⟨fun p => κ (pinL p), fun p p' h => pinL_inj (hκ h),
    fun p h => pinL_ne p (hι0 _ (inv_eq_zero.mp h)), ?_⟩
  intro cost
  let Tb := tab m cost
  let Zc : Finset K := (Finset.univ : Finset (CI n l m × (Fin l → F))).image
    (fun p => κ (cp (lab Tb p.1) p.2))
  let Zs : Finset K := (Finset.univ : Finset (DN l)).image (fun s => κ (softL s))
  refine ⟨Zc ∪ Zs, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h
      have := hι0 _ (inv_eq_zero.mp hp)
      exact lab_ne Tb p.1 (congrArg Prod.fst this)
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp h
      exact softL_ne s (hι0 _ (inv_eq_zero.mp hs))
  · intro p h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p', -, hp⟩ := Finset.mem_image.mp h
      have := hκ hp
      exact lab_ne Tb p'.1 (congrArg Prod.fst this)
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.mp h
      exact soft_ne_pin s p (hκ hs)
  · have hcCI : Fintype.card (CI n l m) ≤ 11 + 14 * (1 + 3*n + 6 * 2^m + l * (2^m + 1)) + n +
        6 * 2^m + l * (2^m * 2^m + 2^m) + 4*l := by
      have h1 : l * (2^m + 1) = l * 2^m + l := by ring
      have h2 : l * (2^m * 2^m + 2^m) = l * (2^m * 2^m) + l * 2^m := by ring
      rw [h1, h2]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
        Fintype.card_bool, card_DN]
      have hb : 1 ≤ 2^m := Nat.one_le_two_pow
      generalize l * (2^m * 2^m) = Y
      generalize l * 2^m = X
      generalize 2^m = b at hb ⊢
      omega
    have hZc : Zc.card ≤ Fintype.card (CI n l m) * 2^l := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_prod]
      refine le_of_eq ?_
      congr 1
      simp [ZMod.card]
    have hZs : Zs.card ≤ 2^l - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, card_DN]
    calc (Zc ∪ Zs).card ≤ Zc.card + Zs.card := Finset.card_union_le _ _
      _ ≤ Fintype.card (CI n l m) * 2^l + (2^l - 1) := add_le_add hZc hZs
      _ ≤ _ := by
        rw [mul_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcCI) _
  · intro Srv hS x I d
    have hZmem : ∀ z, z ∈ Zc ∪ Zs ↔ ∃ nn, ((∃ idx s, nn = cp (lab Tb idx) s) ∨
        ∃ s, nn = softL s) ∧ z = κ nn := by
      intro z
      simp only [Zc, Zs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨p, rfl⟩ | ⟨s, rfl⟩)
        · exact ⟨_, Or.inl ⟨p.1, p.2, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨s, rfl⟩, rfl⟩
      · rintro ⟨nn, (⟨idx, s, rfl⟩ | ⟨s, rfl⟩), rfl⟩
        · exact Or.inl ⟨(idx, s), rfl⟩
        · exact Or.inr ⟨s, rfl⟩
    have hcrit : ∀ D : Finset K,
        Srv (((Zc ∪ Zs) \ D) ∪ I.image (fun i => κ (pinL (i, x i)))) ↔
        ∃ Ψ : V × (TI n m → F) × (WI n l m → F) × (Fin l → V) →ₗ[F] V, ∀ nn,
          ((((∃ idx s, nn = cp (lab Tb idx) s) ∨ ∃ s, nn = softL s) ∧ κ nn ∉ D) ∨
            ∃ i ∈ I, nn = pinL (i, x i)) → q (Ψ nn) = 0 := by
      intro D
      refine srv_iff ι hι hdim Srv hS _ _ ?_ ?_
      · intro z
        rw [Finset.mem_union, Finset.mem_sdiff, hZmem, Finset.mem_image]
        constructor
        · rintro (⟨⟨nn, hn, rfl⟩, hD⟩ | ⟨i, hi, rfl⟩)
          · exact ⟨nn, Or.inl ⟨hn, hD⟩, rfl⟩
          · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, rfl⟩
        · rintro ⟨nn, (⟨hn, hD⟩ | ⟨i, hi, rfl⟩), rfl⟩
          · exact Or.inl ⟨⟨nn, hn, rfl⟩, hD⟩
          · exact Or.inr ⟨i, hi, rfl⟩
      · rintro (⟨(⟨idx, s, h⟩ | ⟨s, h⟩), -⟩ | ⟨i, -, h⟩)
        · exact lab_ne Tb idx (congrArg Prod.fst h).symm
        · exact softL_ne s h.symm
        · exact pinL_ne _ h.symm
    have htab : ∀ j : Fin l, Tb j (path x 0 m) (path x 1 m) (path x 2 m) =
        (cost x).val.testBit j := fun j => tab_spec m hm cost x j
    constructor
    · rintro ⟨D, hDZ, hDc, hsrv⟩
      by_contra hcon
      push_neg at hcon
      obtain ⟨hI, hd⟩ := hcon
      obtain ⟨Ψ, hΨ⟩ := (hcrit D).mp hsrv
      have hlt : (cost x).val < 2^l := (cost x).2
      obtain ⟨Ψ', hcen, hlin⟩ := fiber Ψ (fun n0 => ∃ idx, n0 = lab Tb idx)
        (by rintro _ ⟨idx, rfl⟩; exact lab_ne Tb idx)
        (D.image (Function.invFun κ)) (lt_of_le_of_lt Finset.card_image_le (by omega))
        (by
          rintro _ ⟨idx, rfl⟩ s hs
          apply hΨ
          refine Or.inl ⟨Or.inl ⟨idx, s, rfl⟩, fun hD => hs ?_⟩
          exact Finset.mem_image.mpr ⟨_, hD, Function.leftInverse_invFun hκ _⟩)
      obtain ⟨ρ, lam, hrig⟩ := rigid Ψ' (fun mm => hcen _ ⟨.inl mm, rfl⟩)
        (fun mm s => hcen _ ⟨.inr (.inl (mm, s)), rfl⟩)
        (fun mm s => hcen _ ⟨.inr (.inr (.inl (mm, s))), rfl⟩)
      have hSat : Sat Tb ρ lam := by
        intro r
        rw [← hrig]
        exact hcen _ ⟨.inr (.inr (.inr r)), rfl⟩
      have hterm : ∀ i, ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1 := by
        intro i
        have h1 := hΨ (pinL (i, x i)) (Or.inr ⟨i, by rw [hI]; exact Finset.mem_univ _, rfl⟩)
        have h2 : q (Ψ' (0, tAct i, if x i then wA i else wA' i)) = 0 := by
          rw [hlin]; exact h1
        rw [hrig] at h2
        exact (rel0 _ _).mp h2
      have hsub : (Finset.univ.filter (fun s : DN l => (cost x).val.testBit s.1 = true)).image
          (fun s => κ (softL s)) ⊆ D := by
        intro z hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
        by_contra hD
        have h1 := hΨ (softL s) (Or.inl ⟨Or.inr ⟨s, rfl⟩, hD⟩)
        have h2 : q (Ψ' (0, tCh 0, wO s.1 + wU + dumv (emb l s.1 s.2))) = 0 := by
          rw [hlin]; exact h1
        rw [hrig] at h2
        have h3 := forced Tb ρ lam hSat x hterm s.1 _ ((rel0 _ _).mp h2)
        rw [htab, (Finset.mem_filter.mp hs).2] at h3
        exact Bool.noConfusion h3
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h => softL_inj (hκ h)),
        card_soft l _ hlt] at hcard
      omega
    · intro hrhs
      obtain ⟨ρ, lam, hSat, hterm, hsoft⟩ := sat (l := l) (m := m) Tb x I
      let D : Finset K := if I = Finset.univ then
        (Finset.univ.filter (fun s : DN l => (cost x).val.testBit s.1 = true)).image
          (fun s => κ (softL s)) else ∅
      refine ⟨D, ?_, ?_, ?_⟩
      · intro z hz
        by_cases hI : I = Finset.univ
        · simp only [D, if_pos hI] at hz
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · simp only [D, if_neg hI] at hz
          exact absurd hz (Finset.notMem_empty _)
      · by_cases hI : I = Finset.univ
        · simp only [D, if_pos hI]
          refine Finset.card_image_le.trans ?_
          rw [card_soft l _ (cost x).2]
          rcases hrhs with h | h
          · exact absurd hI h
          · exact h
        · simp only [D, if_neg hI]
          simp
      · have hΨd : ∀ (x0 : V) (c0 : TI n m → F) (u0 : WI n l m → F) (δ0 : Fin l → V),
            (mk ρ lam ∘ₗ dropL) (x0, c0, u0, δ0) = x0 + (ρ c0 • GA + lam u0 • GB) :=
          fun x0 c0 u0 δ0 => by rw [LinearMap.comp_apply, dropL_apply, mk_apply]
        refine (hcrit D).mpr ⟨mk ρ lam ∘ₗ dropL, ?_⟩
        rintro nn ((⟨(⟨idx, s, rfl⟩ | ⟨s, rfl⟩), hD⟩) | ⟨i, hi, rfl⟩)
        · show q ((mk ρ lam ∘ₗ dropL) ((lab Tb idx).1, (lab Tb idx).2.1, (lab Tb idx).2.2,
            fun j => s j • (lab Tb idx).1)) = 0
          rw [hΨd]
          rcases idx with mm | ⟨mm, s'⟩ | ⟨mm, s'⟩ | r
          · have := (mk_pins ρ lam).1 mm
            rw [mk_apply] at this
            exact this
          · have := (mk_pins ρ lam).2.1 mm s'
            rw [mk_apply] at this
            exact this
          · have := (mk_pins ρ lam).2.2 mm s'
            rw [mk_apply] at this
            exact this
          · exact hSat r
        · show q ((mk ρ lam ∘ₗ dropL) (0, tCh 0, wO s.1 + wU + dumv (emb l s.1 s.2), 0)) = 0
          rw [hΨd]
          refine (rel0 _ _).mpr (hsoft s.1 _ ?_)
          rintro ⟨hI, hT⟩
          apply hD
          simp only [D, if_pos hI]
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [← htab]
          exact hT
        · show q ((mk ρ lam ∘ₗ dropL) (0, tAct i, if x i then wA i else wA' i, 0)) = 0
          rw [hΨd]
          exact (rel0 _ _).mpr (hterm i hi)

end PEqualNP.Outside.L_meta_60449

theorem PEqualNP.Outside.L_meta_60449 : (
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
  k % 2 = 1 → ∀ n l : ℕ, 1 ≤ n → 1 ≤ l →
    let b := 2 ^ ((n + 2) / 3)
    let v := 1 + 3*n + 6*b + l*(b+1)
    let L := 2 ^ l
    let c := 11 + 14*v + n + 6*b + l*(b*b+b) + 4*l
    2*(4+3*v+2*l) ≤ k →
    ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
      ∀ cost : (Fin n → Bool) → Fin L, ∃ Z : Finset K,
        (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧ Z.card ≤ L*c + (L-1) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (x : Fin n → Bool) (I : Finset (Fin n)) (d : ℕ),
            ((∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧
                serves basis bit ((Z \ D) ∪ I.image (fun i => pin (i, x i)))) ↔
              I ≠ Finset.univ ∨ (cost x).val ≤ d)
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd n l hn hl b v L c hk
  obtain ⟨pin, hinj, hne, h⟩ := PEqualNP.Outside.L_meta_60449.core (K := K) n l ((n + 2) / 3)
    (by omega) hk
  refine ⟨pin, hinj, hne, fun cost => ?_⟩
  obtain ⟨Z, h0, hp, hcard, hmain⟩ := h cost
  refine ⟨Z, h0, hp, hcard, fun basis bit hbit x I d => ?_⟩
  exact hmain (serves basis bit)
    (fun Y hY => PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY) x I d
