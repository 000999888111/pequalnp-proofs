import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

-- Credit: L_meta_60449 for the determinant and decoder construction, and
-- L_meta_60360 for the terminal-preserving transport argument.

namespace PEqualNP.Outside.L_meta_60361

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

end gen

section Count

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
  (P : Submodule (ZMod 2) K) (s : ℕ)

def rec' (a : Fin s → K) : Set ((Fin s → ZMod 2) × P) :=
  {z | (∑ i, z.1 i • a i) = z.2.val}


theorem same_iff (a b : Fin s → K) : rec' P s a = rec' P s b ↔
    ∃ f : K ≃ₗ[ZMod 2] K, (∀ u ∈ P, f u = u) ∧ ∀ i, f (a i) = b i := by
  constructor
  · intro e
    let α : (Fin s → ZMod 2) × P →ₗ[ZMod 2] K :=
      (Fintype.linearCombination (ZMod 2) a).coprod (-P.subtype)
    let β : (Fin s → ZMod 2) × P →ₗ[ZMod 2] K :=
      (Fintype.linearCombination (ZMod 2) b).coprod (-P.subtype)
    have hα : ∀ z, α z = (∑ i, z.1 i • a i) - z.2.val := by
      intro z
      simp [α, Fintype.linearCombination_apply, sub_eq_add_neg]
    have hβ : ∀ z, β z = (∑ i, z.1 i • b i) - z.2.val := by
      intro z
      simp [β, Fintype.linearCombination_apply, sub_eq_add_neg]
    have ker : LinearMap.ker α = LinearMap.ker β := by
      ext z
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hα, hβ, sub_eq_zero, sub_eq_zero]
      exact Set.ext_iff.mp e z
    let e1 : LinearMap.range α ≃ₗ[ZMod 2] LinearMap.range β :=
      α.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ ker ≪≫ₗ β.quotKerEquivRange
    have he1 : ∀ z, (e1 ⟨α z, LinearMap.mem_range_self α z⟩).val = β z := by
      intro z
      have : α.quotKerEquivRange.symm ⟨α z, LinearMap.mem_range_self α z⟩ =
          Submodule.Quotient.mk z := by
        rw [LinearEquiv.symm_apply_eq]
        exact Subtype.ext (α.quotKerEquivRange_apply_mk z).symm
      simp only [e1, LinearEquiv.trans_apply, this, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivRange_apply_mk]
    obtain ⟨Ca, hCa⟩ := Submodule.exists_isCompl (LinearMap.range α)
    obtain ⟨Cb, hCb⟩ := Submodule.exists_isCompl (LinearMap.range β)
    have d1 := Submodule.finrank_add_eq_of_isCompl hCa
    have d2 := Submodule.finrank_add_eq_of_isCompl hCb
    have d3 := e1.finrank_eq
    let e2 : Ca ≃ₗ[ZMod 2] Cb := LinearEquiv.ofFinrankEq _ _ (by omega)
    let Ea := Submodule.prodEquivOfIsCompl _ _ hCa
    let Eb := Submodule.prodEquivOfIsCompl _ _ hCb
    let f : K ≃ₗ[ZMod 2] K := Ea.symm ≪≫ₗ e1.prodCongr e2 ≪≫ₗ Eb
    have hf : ∀ z, f (α z) = β z := by
      intro z
      have : Ea.symm (α z) = (⟨α z, LinearMap.mem_range_self α z⟩, 0) := by
        rw [LinearEquiv.symm_apply_eq]
        simp [Ea]
      simp only [f, LinearEquiv.trans_apply, this, LinearEquiv.prodCongr_apply, map_zero]
      simp [Eb, he1]
    refine ⟨f, ?_, ?_⟩
    · intro u hu
      have := hf (0, ⟨u, hu⟩)
      rw [hα, hβ] at this
      simpa using this
    · intro i
      have := hf (Pi.single i 1, 0)
      rw [hα, hβ] at this
      simpa [Pi.single_apply, ite_smul] using this
  · rintro ⟨f, fP, fa⟩
    ext ⟨c, p⟩
    change (∑ i, c i • a i) = p.val ↔ (∑ i, c i • b i) = p.val
    have : (∑ i, c i • b i) = f (∑ i, c i • a i) := by
      rw [map_sum]
      simp only [map_smul, fa]
    rw [this]
    constructor
    · intro h
      rw [h, fP _ p.2]
    · intro h
      apply f.injective
      rw [h, fP _ p.2]

end Count

section Pencil


variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K]

theorem shift (X : Submodule (ZMod 2) K) (hk : 0 < Module.finrank (ZMod 2) K)
    (h : 2 * Module.finrank (ZMod 2) X ≤ Module.finrank (ZMod 2) K) :
    ∃ t : K, ∀ y1 ∈ X, ∀ y2 ∈ X, y1 + t * y2 = 0 → y1 = 0 ∧ y2 = 0 := by
  classical
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have : Fintype K := Fintype.ofFinite _
  let N : Finset K := Finset.univ.filter (fun x => x ∈ X ∧ x ≠ 0)
  let B : Finset K := insert 0 ((N ×ˢ N).image (fun p => -p.1 / p.2))
  have cK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have cX : Fintype.card X = 2 ^ Module.finrank (ZMod 2) X := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have cN : N.card + 1 = 2 ^ Module.finrank (ZMod 2) X := by
    have : N = (Finset.univ.filter (fun x => x ∈ X)).erase 0 := by
      ext x
      simp [N, and_comm]
    rw [this, Finset.card_erase_add_one (by simp), ← cX, Fintype.card_subtype]
  have cB : B.card < Fintype.card K := by
    have h1 : B.card ≤ N.card * N.card + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1
      rw [Finset.card_product]
    have h2 : (N.card + 1) * (N.card + 1) ≤ Fintype.card K := by
      rw [cN, cK, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    rcases Nat.eq_zero_or_pos N.card with h0 | h0
    · rw [h0] at h1
      omega
    · nlinarith
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := B) (t := Finset.univ) (by simpa using cB)
  refine ⟨t, fun y1 h1 y2 h2 e => ?_⟩
  have t0 : t ≠ 0 := fun h => ht (by simp [B, h])
  by_cases z : y2 = 0
  · refine ⟨?_, z⟩
    simpa [z] using e
  · exfalso
    have z1 : y1 ≠ 0 := by
      intro h
      rw [h, zero_add] at e
      exact (mul_ne_zero t0 z) e
    apply ht
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(y1, y2), ?_, ?_⟩)
    · exact Finset.mem_product.mpr ⟨by simp [N, h1, z1], by simp [N, h2, z]⟩
    · change -y1 / y2 = t
      rw [div_eq_iff z]
      linear_combination -e

theorem transport (X : Submodule (ZMod 2) K) (hk : 0 < Module.finrank (ZMod 2) K)
    (h : 2 * Module.finrank (ZMod 2) X ≤ Module.finrank (ZMod 2) K)
    (g : K →ₗ[ZMod 2] K) (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    ∃ (u' : Fin 1 × Fin 2 → K) (f' : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ y ∈ X, (fun i j => f' i (y * u' j)) = (fun i j => f i (g y * u j)) := by
  obtain ⟨t, ht⟩ := shift X hk h
  let J : X × X →ₗ[ZMod 2] K :=
    X.subtype.coprod ((LinearMap.mulLeft (ZMod 2) t).comp X.subtype)
  have Jinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ e
    rw [LinearMap.mem_ker] at e
    obtain ⟨a, b⟩ := ht x.val x.2 y.val y.2 e
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective J (LinearMap.ker_eq_bot.mpr Jinj)
  have left : ∀ x, π (J x) = x := fun x => LinearMap.congr_fun hπ x
  let M : Fin 1 × Fin 2 → Fin 1 × Fin 2 → (X →ₗ[ZMod 2] ZMod 2) := fun i j =>
    (f i).comp ((LinearMap.mulRight (ZMod 2) (u j)).comp (g.comp X.subtype))
  refine ⟨fun j => if j.2 = 0 then 1 else t,
    fun i => ((M i (0, 0)).coprod (M i (0, 1))).comp π, fun y hy => ?_⟩
  funext i j
  have e1 : π y = (⟨y, hy⟩, 0) := by
    have := left (⟨y, hy⟩, 0)
    simpa [J] using this
  have e2 : π (y * t) = (0, ⟨y, hy⟩) := by
    have := left (0, ⟨y, hy⟩)
    simpa [J, mul_comm] using this
  obtain ⟨j1, j2⟩ := j
  have j10 : j1 = 0 := Subsingleton.elim _ _
  subst j10
  fin_cases j2
  · simp [e1, M]
  · simp [e2, M]

end Pencil

section Lower

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]

def sample (a : Fin s → K) : Finset K :=
  (Finset.univ.image (fun i => (a i)⁻¹)).erase 0

theorem sample_surj (Z : Finset K) (hZ : (0 : K) ∉ Z) (hcard : Z.card ≤ s) :
    ∃ a : Fin s → K, sample a = Z := by
  classical
  let e := Fintype.equivFin (↥Z)
  have he : Fintype.card (↥Z) ≤ s := by simpa using hcard
  let a : Fin s → K := fun i =>
    if hi : i.val < Fintype.card (↥Z) then ((e.symm ⟨i.val, hi⟩).val)⁻¹ else 0
  refine ⟨a, Finset.ext fun z => ?_⟩
  simp only [sample, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, i, hi⟩
    by_cases h : i.val < Fintype.card (↥Z)
    · simp only [a, dif_pos h, inv_inv] at hi
      exact hi ▸ (e.symm ⟨i.val, h⟩).property
    · simp only [a, dif_neg h, inv_zero] at hi
      exact (hz hi.symm).elim
  · intro hz
    let j := e ⟨z,hz⟩
    refine ⟨fun h => hZ (h ▸ hz), ⟨j.val, lt_of_lt_of_le j.isLt he⟩, ?_⟩
    change (a ⟨j.val, _⟩)⁻¹ = z
    rw [show a ⟨j.val, lt_of_lt_of_le j.isLt he⟩ = ((e.symm j).val)⁻¹ from by
      change (if hi : j.val < Fintype.card (↥Z) then ((e.symm ⟨j.val, hi⟩).val)⁻¹ else 0) = _
      rw [dif_pos j.isLt]]
    simp [j]

noncomputable def recordCode (P : Submodule F K) {s : ℕ} (a : Fin s → K) :
    Fin s → (Fin s → F) × P := by
  classical
  let L : (Fin s → F) × P →ₗ[F] K :=
    (Fintype.linearCombination F a).coprod (-P.subtype)
  let H := LinearMap.ker L
  letI : Field F := inferInstanceAs (Field (ZMod 2))
  letI : Module.Free F H := Module.Free.of_divisionRing F H
  exact fun i => if hi : i.val < Module.finrank F H then
    (Module.finBasis F H ⟨i.val, hi⟩).val else 0

theorem recordCode_span (P : Submodule F K) {s : ℕ} (a : Fin s → K) :
    (↑(Submodule.span F (Set.range (recordCode P a))) : Set ((Fin s → F) × P)) =
      rec' P s a := by
  classical
  let L : (Fin s → F) × P →ₗ[F] K :=
    (Fintype.linearCombination F a).coprod (-P.subtype)
  let H := LinearMap.ker L
  letI : Field F := inferInstanceAs (Field (ZMod 2))
  letI : Module.Free F H := Module.Free.of_divisionRing F H
  let b := Module.finBasis F H
  have hr : Module.finrank F H ≤ s := by
    let pr : H →ₗ[F] (Fin s → F) := (LinearMap.fst F (Fin s → F) P).comp H.subtype
    have hz' : ∀ q : H, pr q = 0 → q = 0 := by
      rintro ⟨⟨c,p⟩, hp⟩ hz
      change c = 0 at hz
      subst c
      have he : L (0,p) = 0 := hp
      have hp0 : p = 0 := by simpa [L, Submodule.coe_eq_zero] using he
      apply Subtype.ext
      simp [hp0]
    have hi : Function.Injective pr := by
      intro x y h
      apply sub_eq_zero.mp
      apply hz'
      rw [map_sub, h, sub_self]
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  have he : Submodule.span F (Set.range (recordCode P a)) = H := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (if hi : i.val < Module.finrank F H then (b ⟨i.val, hi⟩).val else 0) ∈ H
      split
      · exact Subtype.property _
      · exact H.zero_mem
    · intro z hz
      let y : H := ⟨z,hz⟩
      have hy := congrArg Subtype.val (b.sum_repr y)
      change H.subtype (∑ j, b.repr y j • b j) = z at hy
      rw [map_sum] at hy
      rw [← hy]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hr⟩, ?_⟩
      change (if hi : j.val < Module.finrank F H then (b ⟨j.val, hi⟩).val else 0) = _
      rw [dif_pos j.isLt]
      rfl
  rw [he]
  ext ⟨c,p⟩
  change L (c,p) = 0 ↔ (∑ i, c i • a i) = p.val
  simp [L, Fintype.linearCombination_apply, ← sub_eq_add_neg, sub_eq_zero]

theorem table_bound {D E : Type} [Finite D] [Finite E]
    (code : (D → Bool) → E) (h : Function.Injective code) (j : ℕ)
    (he : Nat.card E = 2^j) : Nat.card D ≤ j := by
  have hh := Nat.card_le_card_of_injective code h
  rw [Nat.card_fun, show Nat.card Bool = 2 by simp, he] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh

def PencilOK (Y : Finset K) : Prop :=
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
    ∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0

theorem same_sample (P : Submodule F K) (s : ℕ)
    (hroom : 2 * (Module.finrank F P + s) ≤ Module.finrank F K)
    {T : Finset K} (hT : ∀ z ∈ T, z⁻¹ ∈ P) {a b : Fin s → K}
    (h : recordCode P a = recordCode P b) :
    PencilOK (sample a ∪ T) ↔ PencilOK (sample b ∪ T) := by
  have key : ∀ a b : Fin s → K, rec' P s a = rec' P s b →
      PencilOK (sample a ∪ T) → PencilOK (sample b ∪ T) := by
    rintro a b hab ⟨u,f,hh⟩
    obtain ⟨g, gP, ga⟩ := (same_iff P s a b).mp hab
    let X : Submodule F K := P ⊔ Submodule.span F (Set.range b)
    have hX : 2 * Module.finrank F X ≤ Module.finrank F K := by
      have h1 := Submodule.finrank_add_le_finrank_add_finrank P (Submodule.span F (Set.range b))
      have h2 : Module.finrank F (Submodule.span F (Set.range b)) ≤ s := by
        have h := finrank_range_le_card (R := F) b
        rwa [Fintype.card_fin] at h
      change 2 * Module.finrank F (P ⊔ Submodule.span F (Set.range b) : Submodule F K) ≤ _
      omega
    obtain ⟨u', f', htr⟩ := transport X Module.finrank_pos hX g.symm.toLinearMap u f
    refine ⟨u', f', fun z hz => ?_⟩
    have pull : z⁻¹ ∈ X ∧ ∃ w ∈ sample a ∪ T, w⁻¹ = g.symm z⁻¹ := by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨z0, hz⟩ := Finset.mem_erase.mp hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        rw [inv_inv]
        refine ⟨Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩), (a i)⁻¹, ?_, ?_⟩
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
          intro h
          rw [inv_eq_zero] at h
          apply z0
          rw [← ga i, h, map_zero, inv_zero]
        · rw [inv_inv, ← ga i, g.symm_apply_apply]
      · have m := hT z hz
        refine ⟨Submodule.mem_sup_left m, z, Finset.mem_union_right _ hz, ?_⟩
        rw [eq_comm, LinearEquiv.symm_apply_eq]
        exact (gP _ m).symm
    obtain ⟨hzX, w, hw, ew⟩ := pull
    have eH : (fun i j => f' i (z⁻¹ * u' j)) = (fun i j => f i (w⁻¹ * u j)) := by
      rw [htr _ hzX, ew]
      rfl
    rw [eH]
    exact hh w hw
  have e : rec' P s a = rec' P s b := by
    rw [← recordCode_span, ← recordCode_span, h]
  exact ⟨key a b e, key b a e.symm⟩

theorem lower_bound {n cap : ℕ} (Srv : Finset K → Prop)
    (hsrv : ∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔ PencilOK Y))
    (pin : Fin n × Bool → K) (hpn : ∀ p, pin p ≠ 0)
    (encode : ∀ f : (Fin n → Bool) → Bool, ∃ Z : Finset K, Z.card ≤ cap ∧ (0 : K) ∉ Z ∧
      ∀ x, (Srv (Z ∪ Finset.univ.image (fun i => pin (i,x i))) ↔ f x = true)) :
    2^n ≤ cap * min (Module.finrank F K) (2 * (cap + 2*n)) := by
  classical
  let k := Module.finrank F K
  have : Finite K := Module.finite_of_finite F
  let T := fun x : Fin n → Bool => Finset.univ.image (fun i => pin (i,x i))
  have hT0 (x) : (0 : K) ∉ T x := by
    rintro hz
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
    exact hpn (i,x i) hi
  have enc : ∀ f : (Fin n → Bool) → Bool, ∃ a : Fin cap → K, ∀ x,
      PencilOK (sample a ∪ T x) ↔ f x = true := by
    intro f
    obtain ⟨Z,hZc,hZ0,hZ⟩ := encode f
    obtain ⟨a,rfl⟩ := sample_surj Z hZ0 hZc
    exact ⟨a, fun x => (hsrv _ (by simpa using And.intro hZ0 (hT0 x))).symm.trans (hZ x)⟩
  choose a ha using enc
  have hcardD : Nat.card (Fin n → Bool) = 2^n := by simp [Nat.card_fun]
  have hkbound : 2^n ≤ cap*k := by
    rw [← hcardD, mul_comm]
    refine table_bound a (fun f g h => ?_) _ ?_
    · funext x
      have hfg := (ha f x).symm.trans (h ▸ ha g x)
      exact Bool.eq_iff_iff.mpr hfg
    · rw [Nat.card_fun, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, Nat.card_fin,
        ← pow_mul]
  change 2^n ≤ cap * min k (2 * (cap + 2*n))
  by_cases hdim : k ≤ 2 * (cap + 2*n)
  · simpa [min_eq_left hdim] using hkbound
  · rw [min_eq_right (by omega)]
    let P : Submodule F K := Submodule.span F (Set.range fun p => (pin p)⁻¹)
    have hp : Module.finrank F P ≤ 2*n := by
      have h := finrank_range_le_card (R := F) (fun p : Fin n × Bool => (pin p)⁻¹)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm] at h
      exact h
    have hroom : 2 * (Module.finrank F P + cap) ≤ k := by omega
    have key : 2^n ≤ (cap + Module.finrank F P) * cap := by
      rw [← hcardD]
      refine table_bound (fun f => recordCode P (a f)) (fun f g h => ?_) _ ?_
      · funext x
        have hTx : ∀ z ∈ T x, z⁻¹ ∈ P := by
          intro z hz
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
          exact Submodule.subset_span ⟨(i,x i),rfl⟩
        have hfg := (ha f x).symm.trans
          ((same_sample P cap hroom hTx h).trans (ha g x))
        exact Bool.eq_iff_iff.mpr hfg
      · rw [Nat.card_fun, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
          Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, ← pow_add, ← pow_mul]
    apply key.trans
    rw [Nat.mul_comm (cap + _)]
    exact Nat.mul_le_mul_left cap (by omega)

end Lower

section Construction

def blockLen (a b m : ℕ) (k : Fin 3) : ℕ :=
  if k = 0 then a else if k = 1 then b else m

def blockStart (a b : ℕ) (k : Fin 3) : ℕ :=
  if k = 0 then 0 else if k = 1 then a else a+b

theorem blockLen_le {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) (k : Fin 3) :
    blockLen a b m k ≤ m := by
  fin_cases k <;> simp [blockLen, ha, hb]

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
abbrev WI (n l b m : ℕ) :=
  Fin n ⊕ Fin n ⊕ Unit ⊕ Fin l ⊕ Fin (2^m) ⊕ (Fin l × Fin (2^b)) ⊕ Fin l

def tAct {n m : ℕ} (i : Fin n) : TI n m → F := Pi.single (Sum.inl i) 1
def tCh {n m : ℕ} (i : Fin (n+1)) : TI n m → F := Pi.single (Sum.inr (Sum.inl i)) 1
def tNd {n m : ℕ} (k : Fin 3) (q : ℕ) : TI n m → F :=
  if h : q < 2 * 2^m then Pi.single (Sum.inr (Sum.inr (k, ⟨q, h⟩))) 1 else 0
def wA {n l b m : ℕ} (i : Fin n) : WI n l b m → F := Pi.single (Sum.inl i) 1
def wA' {n l b m : ℕ} (i : Fin n) : WI n l b m → F := Pi.single (Sum.inr (Sum.inl i)) 1
def wU {n l b m : ℕ} : WI n l b m → F := Pi.single (Sum.inr (Sum.inr (Sum.inl ()))) 1
def wDum {n l b m : ℕ} (t : Fin l) : WI n l b m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) 1
def wY {n l b m : ℕ} (γ : Fin (2^m)) : WI n l b m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl γ))))) 1
def wS {n l b m : ℕ} (j : Fin l) (β : Fin (2^b)) : WI n l b m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, β))))))) 1
def wO {n l b m : ℕ} (j : Fin l) : WI n l b m → F :=
  Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) 1

def bit {n : ℕ} (a b : ℕ) (x : Fin n → Bool) (k : Fin 3) (d : ℕ) : Bool :=
  if h : blockStart a b k + d < n then x ⟨blockStart a b k + d, h⟩ else false

def path {n : ℕ} (a b : ℕ) (x : Fin n → Bool) (k : Fin 3) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * path a b x k d + (bit a b x k d).toNat

def ind {n l a b m : ℕ} (k : Fin 3) (d : ℕ) (β : Bool) : WI n l b m → F :=
  if h : blockStart a b k + d < n then (if β then wA ⟨blockStart a b k + d, h⟩ else wA' ⟨blockStart a b k + d, h⟩)
  else (if β then 0 else wU)

def slice {n l b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (j : Fin l) (A B : ℕ) : WI n l b m → F :=
  ∑ γ : Fin (2^m), (if Tb j A B (2^m + γ) then (1:F) else 0) • wY γ

def dumv {n l b m : ℕ} (z : Fin l → F) : WI n l b m → F := ∑ t, z t • wDum t

abbrev DN (m : ℕ) := Σ d : Fin m, Fin (2^(d:ℕ))

abbrev RC (n l a b m : ℕ) :=
  Fin n ⊕ Fin n ⊕ ((Σ k : Fin 3, DN (blockLen a b m k)) × Bool) ⊕ ((Σ k : Fin 3, DN (blockLen a b m k)) × Bool) ⊕ Fin (2^m) ⊕ Fin (2^m) ⊕
    (Fin l × Fin (2^b) × Fin (2^a)) ⊕ (Fin l × Fin (2^b)) ⊕ Unit ⊕ Fin l ⊕ Fin 3

def rc {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) :
    RC n l a b m → V × (TI n m → F) × (WI n l b m → F)
  | .inl i => (G1, tAct i, wA i + wA' i)
  | .inr (.inl i) => (G1 + G2, tCh i.succ + tCh i.castSucc, wA i + wA' i)
  | .inr (.inr (.inl (⟨k, ⟨d, r⟩⟩, β))) =>
      (G1, tNd k (2 * (2^(d:ℕ) + r) + β.toNat), ind (a := a) k d β)
  | .inr (.inr (.inr (.inl (⟨k, ⟨d, r⟩⟩, β)))) =>
      (G1 + G2, tNd k (2 * (2^(d:ℕ) + r) + β.toNat) + tNd k (2^(d:ℕ) + r), ind (a := a) k d β)
  | .inr (.inr (.inr (.inr (.inl γ)))) => (G1, tNd 2 (2^m + γ), wY γ)
  | .inr (.inr (.inr (.inr (.inr (.inl γ))))) => (G1 + G4, tNd 2 (2^m + γ), wY γ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β, α))))))) =>
      (G1 + G2, tNd 0 (2^a + α), wS j β + slice Tb j (2^a + α) (2^b + β))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β)))))))) =>
      (G1 + G2, tNd 1 (2^b + β), wO j + wS j β)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))) => (G1, tCh 0, wU)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t))))))))) =>
      (G1 + G2, tCh 0, wDum t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))))) =>
      (G1 + G2, tNd k 1 + tCh (Fin.last n), wU)

theorem rc_ne {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (r : RC n l a b m) : (rc (a := a) Tb r).1 ≠ 0 := by
  rcases r with i | i | ⟨⟨k, ⟨d, r⟩⟩, β⟩ | ⟨⟨k, ⟨d, r⟩⟩, β⟩ | γ | γ | ⟨j, β, α⟩ | ⟨j, β⟩ | _ | t | k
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

def Sat {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (ρ : (TI n m → F) →ₗ[F] F)
    (lam : (WI n l b m → F) →ₗ[F] F) : Prop :=
  ∀ r : RC n l a b m, q ((rc (a := a) Tb r).1 + (ρ (rc (a := a) Tb r).2.1 • GA + lam (rc (a := a) Tb r).2.2 • GB)) = 0

section acc
variable {n l a b m : ℕ} {Tb : Fin l → ℕ → ℕ → ℕ → Bool} {ρ : (TI n m → F) →ₗ[F] F}
  {lam : (WI n l b m → F) →ₗ[F] F}

theorem s1 (hS : Sat (a := a) Tb ρ lam) (i : Fin n) : ρ (tAct i) = 1 → lam (wA i + wA' i) = 1 :=
  (relI _ _).mp (hS (.inl i))
theorem s2 (hS : Sat (a := a) Tb ρ lam) (i : Fin n) :
    ¬(ρ (tCh i.succ + tCh i.castSucc) = 1 ∧ lam (wA i + wA' i) = 1) :=
  (relN _ _).mp (hS (.inr (.inl i)))
theorem s3a (hS : Sat (a := a) Tb ρ lam) (k : Fin 3) (d r : ℕ) (hd : d < blockLen a b m k) (hr : r < 2^d) (β : Bool) :
    ρ (tNd k (2 * (2^d + r) + β.toNat)) = 1 → lam (ind (a := a) k d β) = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inl (⟨k, ⟨⟨d, hd⟩, ⟨r, hr⟩⟩⟩, β)))))
theorem s3b (hS : Sat (a := a) Tb ρ lam) (k : Fin 3) (d r : ℕ) (hd : d < blockLen a b m k) (hr : r < 2^d) (β : Bool) :
    ¬(ρ (tNd k (2 * (2^d + r) + β.toNat) + tNd k (2^d + r)) = 1 ∧ lam (ind (a := a) k d β) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inl (⟨k, ⟨⟨d, hd⟩, ⟨r, hr⟩⟩⟩, β))))))
theorem s4a (hS : Sat (a := a) Tb ρ lam) (γ : Fin (2^m)) :
    ρ (tNd 2 (2^m + γ)) = 1 → lam (wY γ) = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inr (.inr (.inl γ))))))
theorem s4b (hS : Sat (a := a) Tb ρ lam) (γ : Fin (2^m)) :
    lam (wY γ) = 1 → ρ (tNd 2 (2^m + γ)) = 1 :=
  (relR _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inl γ)))))))
theorem s5 (hS : Sat (a := a) Tb ρ lam) (j : Fin l) (β α : ℕ) (hβ : β < 2^b) (hα : α < 2^a) :
    ¬(ρ (tNd 0 (2^a + α)) = 1 ∧
      lam (wS j ⟨β, hβ⟩ + slice Tb j (2^a + α) (2^b + β)) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, ⟨β, hβ⟩, ⟨α, hα⟩)))))))))
theorem s6 (hS : Sat (a := a) Tb ρ lam) (j : Fin l) (β : ℕ) (hβ : β < 2^b) :
    ¬(ρ (tNd 1 (2^b + β)) = 1 ∧ lam (wO j + wS j ⟨β, hβ⟩) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, ⟨β, hβ⟩))))))))))
theorem s7a (hS : Sat (a := a) Tb ρ lam) : ρ (tCh 0) = 1 → lam wU = 1 :=
  (relI _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))
theorem s7b (hS : Sat (a := a) Tb ρ lam) (t : Fin l) : ¬(ρ (tCh 0) = 1 ∧ lam (wDum t) = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t)))))))))))
theorem s8 (hS : Sat (a := a) Tb ρ lam) (k : Fin 3) :
    ¬(ρ (tNd k 1 + tCh (Fin.last n)) = 1 ∧ lam wU = 1) :=
  (relN _ _).mp (hS (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))))))

end acc

theorem path_range {n a b : ℕ} (x : Fin n → Bool) (k : Fin 3) (d : ℕ) :
    2^d ≤ path a b x k d ∧ path a b x k d < 2 * 2^d := by
  induction d with
  | zero => simp [path]
  | succ d ih =>
    have hb : (bit a b x k d).toNat ≤ 1 := Bool.toNat_le _
    rw [pow_succ]
    simp only [path]
    omega

theorem path_depth {n a b : ℕ} (x : Fin n → Bool) (k : Fin 3) (d d' : ℕ) (h1 : 2^d ≤ path a b x k d')
    (h2 : path a b x k d' < 2 * 2^d) : d' = d := by
  by_contra hne
  have hr := path_range (a := a) (b := b) x k d'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d' + 1 ≤ d by omega)
    rw [pow_succ] at this
    omega
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show d + 1 ≤ d' by omega)
    rw [pow_succ] at this
    omega

theorem forced {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool)
    (ρ : (TI n m → F) →ₗ[F] F) (lam : (WI n l b m → F) →ₗ[F] F) (hS : Sat (a := a) Tb ρ lam)
    (x : Fin n → Bool)
    (hterm : ∀ i, ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1)
    (j : Fin l) (z : Fin l → F) (hsoft : ρ (tCh 0) = 1 ∧ lam (wO j + wU + dumv z) = 1) :
    Tb j (path a b x 0 a) (path a b x 1 b) (path a b x 2 m) = false := by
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
  have hind : ∀ (k : Fin 3) (d : ℕ) (β : Bool), lam (ind (a := a) k d β) = 1 ↔ bit a b x k d = β := by
    intro k d β
    unfold ind bit
    by_cases h : blockStart a b k + d < n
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
  have hdec : ∀ (k : Fin 3) (d : ℕ), d ≤ blockLen a b m k → ∀ r, r < 2^d →
      (ρ (tNd k (2^d + r)) = 1 ↔ 2^d + r = path a b x k d) := by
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
  obtain ⟨hp0a, hp0b⟩ := path_range (a := a) (b := b) x 0 a
  obtain ⟨hp1a, hp1b⟩ := path_range (a := a) (b := b) x 1 b
  obtain ⟨hp2a, hp2b⟩ := path_range (a := a) (b := b) x 2 m
  have hY : ∀ γ : Fin (2^m), lam (wY γ) = 1 ↔ 2^m + (γ : ℕ) = path a b x 2 m := by
    intro γ
    have h : ρ (tNd 2 (2^m + γ)) = 1 ↔ 2^m + (γ : ℕ) = path a b x 2 m := hdec 2 m (by simp [blockLen]) γ γ.2
    exact ⟨fun h1 => h.mp (s4b hS γ h1), fun h1 => s4a hS γ (h.mpr h1)⟩
  have hsl : ∀ A B, lam (slice Tb j A B) = 1 ↔ Tb j A B (path a b x 2 m) = true := by
    intro A B
    have hlt : path a b x 2 m - 2^m < 2^m := by omega
    have e : 2^m + (path a b x 2 m - 2^m) = path a b x 2 m := by omega
    unfold slice
    rw [map_sum, Finset.sum_eq_single (⟨path a b x 2 m - 2^m, hlt⟩ : Fin (2^m))]
    · rw [map_smul, (hY ⟨path a b x 2 m - 2^m, hlt⟩).mpr e]
      simp only [e]
      cases Tb j A B (path a b x 2 m) <;> simp
    · intro γ _ hne
      rw [map_smul]
      have : lam (wY γ) = 0 := f01 _ (fun h => hne (Fin.ext (by
        have := (hY γ).mp h
        show (γ : ℕ) = path a b x 2 m - 2^m
        omega)))
      rw [this, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e0 : 2^a + (path a b x 0 a - 2^a) = path a b x 0 a := by omega
  have e1 : 2^b + (path a b x 1 b - 2^b) = path a b x 1 b := by omega
  have hα : ρ (tNd 0 (path a b x 0 a)) = 1 := by
    have h : ρ (tNd 0 (2^a + (path a b x 0 a - 2^a))) = 1 ↔ 2^a + (path a b x 0 a - 2^a) = path a b x 0 a :=
      hdec 0 a (by simp [blockLen]) _ (by omega)
    rw [e0] at h
    exact h.mpr rfl
  have hβ : ρ (tNd 1 (path a b x 1 b)) = 1 := by
    have h : ρ (tNd 1 (2^b + (path a b x 1 b - 2^b))) = 1 ↔ 2^b + (path a b x 1 b - 2^b) = path a b x 1 b :=
      hdec 1 b (by simp [blockLen]) _ (by omega)
    rw [e1] at h
    exact h.mpr rfl
  have hsel : ∀ β (hβ' : β < 2^b), lam (wS j ⟨β, hβ'⟩) = 1 ↔
      Tb j (path a b x 0 a) (2^b + β) (path a b x 2 m) = true := by
    intro β hβ'
    have h5 := s5 hS j β (path a b x 0 a - 2^a) hβ' (by omega)
    rw [map_add, e0] at h5
    have h5' : ¬(lam (wS j ⟨β, hβ'⟩) + lam (slice Tb j (path a b x 0 a) (2^b + β)) = 1) :=
      fun h => h5 ⟨hα, h⟩
    rw [add_one_iff, not_not] at h5'
    rw [h5', hsl]
  have h6 := s6 hS j (path a b x 1 b - 2^b) (by omega)
  rw [map_add, e1] at h6
  have h6' : ¬(lam (wO j) + lam (wS j ⟨path a b x 1 b - 2^b, by omega⟩) = 1) := fun h => h6 ⟨hβ, h⟩
  rw [add_one_iff, not_not, hsel, e1] at h6'
  cases hT : Tb j (path a b x 0 a) (path a b x 1 b) (path a b x 2 m)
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

noncomputable def valT {n a b m : ℕ} (x : Fin n → Bool) (I : Finset (Fin n)) : TI n m → F
  | .inl i => ind01 (i ∈ I)
  | .inr (.inl i) => ind01 (∀ i' : Fin n, (i' : ℕ) < (i : ℕ) → i' ∈ I)
  | .inr (.inr (k, q)) => ind01 (I = Finset.univ ∧ ∃ d, d ≤ blockLen a b m k ∧ (q : ℕ) = path a b x k d)

noncomputable def valW {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool)
    (I : Finset (Fin n)) : WI n l b m → F
  | .inl i => ind01 (i ∈ I ∧ x i = true)
  | .inr (.inl i) => ind01 (i ∈ I ∧ x i = false)
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl γ)))) => ind01 (I = Finset.univ ∧ 2^m + (γ : ℕ) = path a b x 2 m)
  | .inr (.inr (.inr (.inr (.inr (.inl (j, β)))))) =>
      ind01 (I = Finset.univ ∧ Tb j (path a b x 0 a) (2^b + (β : ℕ)) (path a b x 2 m) = true)
  | .inr (.inr (.inr (.inr (.inr (.inr j))))) =>
      ind01 (I = Finset.univ ∧ Tb j (path a b x 0 a) (path a b x 1 b) (path a b x 2 m) = true)

section ev
variable {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool) (I : Finset (Fin n))

theorem eAct (i : Fin n) : lf (valT (a := a) (b := b) (m := m) x I) (tAct i) = 1 ↔ i ∈ I := by
  unfold tAct; rw [lf_single]; exact ind01_iff _

theorem eCh (i : Fin (n+1)) :
    lf (valT (a := a) (b := b) (m := m) x I) (tCh i) = 1 ↔ ∀ i' : Fin n, (i' : ℕ) < (i : ℕ) → i' ∈ I := by
  unfold tCh; rw [lf_single]; exact ind01_iff _

theorem eNd (k : Fin 3) (q : ℕ) : lf (valT (a := a) (b := b) (m := m) x I) (tNd k q) = 1 ↔
    (q < 2 * 2^m ∧ I = Finset.univ ∧ ∃ d, d ≤ blockLen a b m k ∧ q = path a b x k d) := by
  unfold tNd
  by_cases h : q < 2 * 2^m
  · rw [dif_pos h, lf_single]
    refine (ind01_iff _).trans ?_
    simp [h]
  · rw [dif_neg h, map_zero]
    simp [h]

theorem eA (i : Fin n) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wA i) = 1 ↔ (i ∈ I ∧ x i = true) := by
  unfold wA; rw [lf_single]; exact ind01_iff _

theorem eA' (i : Fin n) :
    lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wA' i) = 1 ↔ (i ∈ I ∧ x i = false) := by
  unfold wA'; rw [lf_single]; exact ind01_iff _

theorem eU : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) wU = 1 := by
  unfold wU; rw [lf_single]; rfl

theorem eDum (t : Fin l) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wDum t) = 0 := by
  unfold wDum; rw [lf_single]; rfl

theorem eY (γ : Fin (2^m)) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wY γ) = 1 ↔
    (I = Finset.univ ∧ 2^m + (γ : ℕ) = path a b x 2 m) := by
  unfold wY; rw [lf_single]; exact ind01_iff _

theorem eS (j : Fin l) (β : Fin (2^b)) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wS j β) = 1 ↔
    (I = Finset.univ ∧ Tb j (path a b x 0 a) (2^b + (β : ℕ)) (path a b x 2 m) = true) := by
  unfold wS; rw [lf_single]; exact ind01_iff _

theorem eO (j : Fin l) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wO j) = 1 ↔
    (I = Finset.univ ∧ Tb j (path a b x 0 a) (path a b x 1 b) (path a b x 2 m) = true) := by
  unfold wO; rw [lf_single]; exact ind01_iff _

theorem eDumv (z : Fin l → F) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (dumv z) = 0 := by
  unfold dumv
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_smul, eDum, smul_zero]

theorem eInd (k : Fin 3) (d : ℕ) (β : Bool) : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (ind (a := a) k d β) = 1 ↔
    (bit a b x k d = β ∧ ∀ h : blockStart a b k + d < n, (⟨blockStart a b k + d, h⟩ : Fin n) ∈ I) := by
  unfold ind bit
  by_cases h : blockStart a b k + d < n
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
    lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (slice Tb j A B) = 1 ↔
      (I = Finset.univ ∧ Tb j A B (path a b x 2 m) = true) := by
  obtain ⟨hp2a, hp2b⟩ := path_range (a := a) (b := b) x 2 m
  have hlt : path a b x 2 m - 2^m < 2^m := by omega
  have e : 2^m + (path a b x 2 m - 2^m) = path a b x 2 m := by omega
  unfold slice
  rw [map_sum]
  by_cases hI : I = Finset.univ
  · rw [Finset.sum_eq_single (⟨path a b x 2 m - 2^m, hlt⟩ : Fin (2^m))]
    · rw [map_smul, (eY (a := a) Tb x I ⟨path a b x 2 m - 2^m, hlt⟩).mpr ⟨hI, e⟩]
      simp only [e]
      cases Tb j A B (path a b x 2 m) <;> simp [hI]
    · intro γ _ hne
      rw [map_smul]
      have : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wY γ) = 0 := f01 _ (fun h => hne (Fin.ext (by
        have := ((eY (a := a) Tb x I γ).mp h).2
        show (γ : ℕ) = path a b x 2 m - 2^m
        omega)))
      rw [this, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hI]
    · intro γ _
      rw [map_smul]
      have : lf (valW (l := l) (a := a) (b := b) (m := m) Tb x I) (wY γ) = 0 :=
        f01 _ (fun h => hI ((eY (a := a) Tb x I γ).mp h).1)
      rw [this, smul_zero]

end ev

theorem sat {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (x : Fin n → Bool)
    (I : Finset (Fin n)) (hma : a ≤ m) (hmb : b ≤ m) :
    ∃ (ρ : (TI n m → F) →ₗ[F] F) (lam : (WI n l b m → F) →ₗ[F] F), Sat (a := a) Tb ρ lam ∧
      (∀ i ∈ I, ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1) ∧
      ∀ (j : Fin l) (z : Fin l → F),
        ¬(I = Finset.univ ∧ Tb j (path a b x 0 a) (path a b x 1 b) (path a b x 2 m) = true) →
        (ρ (tCh 0) = 1 ∧ lam (wO j + wU + dumv z) = 1) := by
  refine ⟨lf (valT (a := a) (b := b) x I), lf (valW (a := a) (b := b) Tb x I), ?_, ?_, ?_⟩
  · intro r
    rcases r with i | i | ⟨⟨k, ⟨d, r⟩⟩, β⟩ | ⟨⟨k, ⟨d, r⟩⟩, β⟩ | γ | γ | ⟨j, β, α⟩ | ⟨j, β⟩ | _ | t | k
    ·
      refine (relI _ _).mpr ?_
      show lf (valT (a := a) (b := b) x I) (tAct i) = 1 → lf (valW (a := a) (b := b) Tb x I) (wA i + wA' i) = 1
      rw [eAct, map_add, add_one_iff, eA, eA']
      intro hi
      cases x i <;> simp [hi]
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT (a := a) (b := b) x I) (tCh i.succ + tCh i.castSucc) = 1 ∧
        lf (valW (a := a) (b := b) Tb x I) (wA i + wA' i) = 1)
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
      have hmk := blockLen_le hma hmb k
      have hd2 : 2 * 2^(d:ℕ) ≤ 2^m := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (d:ℕ) + 1 ≤ m by omega)
        rw [pow_succ] at this
        omega
      have hr := r.2
      refine (relI _ _).mpr ?_
      show lf (valT (a := a) (b := b) x I) (tNd k (2 * (2^(d:ℕ) + r) + β.toNat)) = 1 →
        lf (valW (a := a) (b := b) Tb x I) (ind (a := a) k d β) = 1
      rw [eNd, eInd]
      rintro ⟨-, hI, d', hd', he⟩
      have hb : β.toNat ≤ 1 := Bool.toNat_le _
      have hdd : d' = (d:ℕ) + 1 := path_depth (a := a) (b := b) x k _ d' (by rw [← he, pow_succ]; omega)
        (by rw [← he, pow_succ]; omega)
      subst hdd
      simp only [path] at he
      rw [child_eq] at he
      exact ⟨he.2.symm, fun h => by rw [hI]; exact Finset.mem_univ _⟩
    ·
      have hmk := blockLen_le hma hmb k
      have hd2 : 2 * 2^(d:ℕ) ≤ 2^m := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show (d:ℕ) + 1 ≤ m by omega)
        rw [pow_succ] at this
        omega
      have hr := r.2
      have hb : β.toNat ≤ 1 := Bool.toNat_le _
      refine (relN _ _).mpr ?_
      show ¬(lf (valT (a := a) (b := b) x I) (tNd k (2 * (2^(d:ℕ) + r) + β.toNat) + tNd k (2^(d:ℕ) + r)) = 1 ∧
        lf (valW (a := a) (b := b) Tb x I) (ind (a := a) k d β) = 1)
      rw [map_add, add_one_iff, eNd, eNd, eInd]
      rintro ⟨h1, hbit, -⟩
      apply h1
      constructor
      · rintro ⟨-, hI, d', hd', he⟩
        have hdd : d' = (d:ℕ) + 1 := path_depth (a := a) (b := b) x k _ d' (by rw [← he, pow_succ]; omega)
          (by rw [← he, pow_succ]; omega)
        subst hdd
        simp only [path] at he
        rw [child_eq] at he
        exact ⟨by omega, hI, d, by omega, he.1⟩
      · rintro ⟨-, hI, d', hd', he⟩
        have hdd : d' = (d:ℕ) := path_depth (a := a) (b := b) x k _ d' (by rw [← he]; omega) (by rw [← he]; omega)
        subst hdd
        refine ⟨by omega, hI, (d:ℕ) + 1, by omega, ?_⟩
        simp only [path]
        rw [child_eq]
        exact ⟨he, hbit.symm⟩
    ·
      refine (relI _ _).mpr ?_
      show lf (valT (a := a) (b := b) x I) (tNd 2 (2^m + γ)) = 1 → lf (valW (a := a) (b := b) Tb x I) (wY γ) = 1
      rw [eNd, eY]
      rintro ⟨-, hI, d', hd', he⟩
      have hg := γ.2
      have hdd : d' = m := path_depth (a := a) (b := b) x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst hdd
      exact ⟨hI, he⟩
    ·
      refine (relR _ _).mpr ?_
      show lf (valW (a := a) (b := b) Tb x I) (wY γ) = 1 → lf (valT (a := a) (b := b) x I) (tNd 2 (2^m + γ)) = 1
      rw [eNd, eY]
      rintro ⟨hI, he⟩
      have hg := γ.2
      exact ⟨by omega, hI, m, by simp [blockLen], he⟩
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT (a := a) (b := b) x I) (tNd 0 (2^a + α)) = 1 ∧
        lf (valW (a := a) (b := b) Tb x I) (wS j β + slice Tb j (2^a + α) (2^b + β)) = 1)
      rw [map_add, add_one_iff, eNd, eS, eSlice]
      rintro ⟨⟨-, hI, d', hd', he⟩, h2⟩
      have hg := α.2
      have hdd : d' = a := path_depth (a := a) (b := b) x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst d'
      apply h2
      rw [he]
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT (a := a) (b := b) x I) (tNd 1 (2^b + β)) = 1 ∧ lf (valW (a := a) (b := b) Tb x I) (wO j + wS j β) = 1)
      rw [map_add, add_one_iff, eNd, eO, eS]
      rintro ⟨⟨-, hI, d', hd', he⟩, h2⟩
      have hg := β.2
      have hdd : d' = b := path_depth (a := a) (b := b) x _ _ d' (by rw [← he]; omega) (by rw [← he]; omega)
      subst d'
      apply h2
      rw [he]
    ·
      refine (relI _ _).mpr ?_
      intro _
      exact eU (a := a) Tb x I
    ·
      refine (relN _ _).mpr ?_
      rintro ⟨-, h2⟩
      have h3 : lf (valW (a := a) (b := b) Tb x I) (wDum t) = 1 := h2
      rw [eDum] at h3
      exact absurd h3 (by decide)
    ·
      refine (relN _ _).mpr ?_
      show ¬(lf (valT (a := a) (b := b) x I) (tNd k 1 + tCh (Fin.last n)) = 1 ∧ lf (valW (a := a) (b := b) Tb x I) wU = 1)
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
    refine ⟨(eAct (a := a) (b := b) x I i).mpr hi, ?_⟩
    cases hx : x i
    · simp only [Bool.false_eq_true, if_false]
      exact (eA' (a := a) Tb x I i).mpr ⟨hi, hx⟩
    · simp only [if_true]
      exact (eA (a := a) Tb x I i).mpr ⟨hi, hx⟩
  · intro j z hz
    refine ⟨(eCh (a := a) (b := b) x I 0).mpr (fun i' hi' => absurd hi' (by simp)), ?_⟩
    have hO : lf (valW (a := a) (b := b) (m := m) Tb x I) (wO j) = 0 := f01 _ (fun h => hz ((eO (a := a) Tb x I j).mp h))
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


theorem path_inj {n a b : ℕ} (x x' : Fin n → Bool) (k : Fin 3) :
    ∀ D, path a b x k D = path a b x' k D → ∀ d, d < D → bit a b x k d = bit a b x' k d := by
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

abbrev CI (n l a b m : ℕ) := Fin 10 ⊕ (Fin 6 × TI n m) ⊕ (Fin 6 × WI n l b m) ⊕ RC n l a b m

def lab {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) :
    CI n l a b m → V × (TI n m → F) × (WI n l b m → F)
  | .inl mm => (z10 mm, 0, 0)
  | .inr (.inl (mm, s)) => (pa mm, Pi.single s 1, 0)
  | .inr (.inr (.inl (mm, s))) => (pb mm, 0, Pi.single s 1)
  | .inr (.inr (.inr r)) => rc (a := a) Tb r

theorem lab_ne {n l a b m : ℕ} (Tb : Fin l → ℕ → ℕ → ℕ → Bool) (idx : CI n l a b m) :
    (lab (a := a) Tb idx).1 ≠ 0 := by
  rcases idx with mm | ⟨mm, s⟩ | ⟨mm, s⟩ | r
  · exact z10_ne mm
  · exact pa_ne mm
  · exact pb_ne mm
  · exact rc_ne (a := a) Tb r

abbrev Labels (n b m : ℕ) := V × (TI n m → F) × (WI n 1 b m → F)

def pinL {n b m : ℕ} (p : Fin n × Bool) : Labels n b m :=
  (0, tAct p.1, if p.2 then wA p.1 else wA' p.1)

def softL (n b m : ℕ) : Labels n b m :=
  (0, tCh 0, wO 0 + wU)

theorem pinL_ne {n b m : ℕ} (p : Fin n × Bool) : pinL (n := n) (b := b) (m := m) p ≠ 0 := by
  intro h
  have h2 : (tAct p.1 : TI n m → F) = 0 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inl p.1)
  simp [tAct] at this

theorem soft_ne_pin {n b m : ℕ} (p : Fin n × Bool) :
    softL n b m ≠ pinL p := by
  intro h
  have h2 : (tCh 0 : TI n m → F) = tAct p.1 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inl p.1)
  simp [tCh, tAct] at this

theorem pinL_inj {n b m : ℕ} : Function.Injective (pinL (n := n) (b := b) (m := m)) := by
  rintro ⟨i, β⟩ ⟨i', β'⟩ h
  have h2 : (tAct i : TI n m → F) = tAct i' := congrArg (fun nn => nn.2.1) h
  have hi : i = i' := by
    have := congrFun h2 (Sum.inl i)
    by_contra hne
    simp [tAct, Pi.single_apply, hne] at this
  subst hi
  have h3 : ((if β then wA i else wA' i) : WI n 1 b m → F) = if β' then wA i else wA' i :=
    congrArg (fun nn => nn.2.2) h
  have hβ : β = β' := by
    have := congrFun h3 (Sum.inl i)
    cases β <;> cases β' <;> simp [wA, wA', Pi.single_apply] at this <;> rfl
  rw [hβ]

theorem softL_ne (n b m : ℕ) : softL n b m ≠ 0 := by
  intro h
  have h2 : (tCh 0 : TI n m → F) = 0 := congrArg (fun nn => nn.2.1) h
  have := congrFun h2 (Sum.inr (Sum.inl 0))
  simp [tCh] at this

theorem path_triple_inj {n a b m : ℕ} (hn : a+b+m = n) (x y : Fin n → Bool)
    (h0 : path a b x 0 a = path a b y 0 a)
    (h1 : path a b x 1 b = path a b y 1 b)
    (h2 : path a b x 2 m = path a b y 2 m) : x = y := by
  funext i
  have hi := i.isLt
  by_cases ha : i.val < a
  · have hv := path_inj x y 0 a h0 i.val ha
    simpa [bit, blockStart, hi] using hv
  · by_cases hb : i.val < a+b
    · have h : a + (i.val-a) = i.val := by omega
      have hv := path_inj x y 1 b h1 (i.val-a) (by omega)
      simpa [bit, blockStart, h, hi] using hv
    · have h : a + b + (i.val-(a+b)) = i.val := by omega
      have hv := path_inj x y 2 m h2 (i.val-(a+b)) (by omega)
      simpa [bit, blockStart, h, hi] using hv

noncomputable def tab {n : ℕ} (a b m : ℕ) (R : (Fin n → Bool) → Prop)
    (_ : Fin 1) (A B C : ℕ) : Bool :=
  @decide (∃ x : Fin n → Bool, path a b x 0 a = A ∧ path a b x 1 b = B ∧
    path a b x 2 m = C ∧ ¬R x) (Classical.propDecidable _)

theorem tab_false {n a b m : ℕ} (hn : a+b+m = n) (R : (Fin n → Bool) → Prop)
    (x : Fin n → Bool) :
    tab a b m R 0 (path a b x 0 a) (path a b x 1 b) (path a b x 2 m) = false ↔ R x := by
  classical
  unfold tab
  rw [decide_eq_false_iff_not]
  constructor
  · intro h
    by_contra hn
    exact h ⟨x,rfl,rfl,rfl,hn⟩
  · rintro hx ⟨y,h0,h1,h2,hy⟩
    exact hy (path_triple_inj hn y x h0 h1 h2 ▸ hx)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem room_and_card {n a b m : ℕ} (hn : a+b+m = n) (ha : a ≤ m) (hb : b ≤ m) :
    2 * Module.finrank F (Labels n b m) < 128 * 2^m ∧
    Fintype.card (CI n 1 a b m) + 1 ≤ 256 * 2^m + 2^(a+b) := by
  have ha' : 2^a ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (by decide) ha
  have hb' : 2^b ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (by decide) hb
  have hm' : m ≤ (2 : ℕ)^m := Nat.lt_two_pow_self.le
  have hpos : 1 ≤ (2 : ℕ)^m := Nat.one_le_two_pow
  have hV : Module.finrank F V = 4 := by simp [V, Module.finrank_prod]
  constructor
  · simp only [Labels, Module.finrank_prod, hV, Module.finrank_fintype_fun_eq_card,
      TI, WI, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  · have htree : Nat.card (Σ k : Fin 3, DN (blockLen a b m k)) =
        (2^a - 1) + (2^b - 1) + (2^m - 1) := by
      rw [Nat.card_sigma, Fin.sum_univ_three]
      simp only [Nat.card_eq_fintype_card, card_DN]
      norm_num [blockLen]
    have hbool : Nat.card Bool = 2 := by simp
    have hunit : Nat.card Unit = 1 := by simp
    rw [← Nat.card_eq_fintype_card]
    simp only [CI, RC, TI, WI, Nat.card_sum, Nat.card_prod, Nat.card_fin,
      hunit, hbool, htree]
    norm_num
    rw [pow_add, Nat.mul_comm (2^a) (2^b)]
    generalize 2^b * 2^a = x
    omega

theorem upper_construct {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] {n a b m : ℕ}
    (hn : a+b+m = n) (ha : a ≤ m) (hb : b ≤ m) (hk : 128 * 2^m ≤ Module.finrank F K) :
    ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
      ∀ R : (Fin n → Bool) → Prop, ∃ Z : Finset K,
        Z.card ≤ 256 * 2^m + 2^(a+b) ∧ (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧
        ∀ (Srv : Finset K → Prop),
          (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔ PencilOK Y)) →
          ∀ (x : Fin n → Bool) (I : Finset (Fin n)),
            (Srv (Z ∪ I.image (fun i => pin (i,x i))) ↔ I ≠ Finset.univ ∨ R x) := by
  classical
  obtain ⟨hdim, hcard⟩ := room_and_card hn ha hb
  have hdim' : 2 * Module.finrank F (Labels n b m) < Module.finrank F K := hdim.trans_le hk
  obtain ⟨ι, hι⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank F (Labels n b m) ≤ Module.finrank F K by omega)
  let κ : Labels n b m → K := fun v => (ι v)⁻¹
  have hκ : Function.Injective κ := fun v w h => hι (inv_injective h)
  have hκ0 : ∀ v, κ v = 0 → v = 0 := fun v h => hκ (h.trans (by simp [κ]))
  refine ⟨fun p => κ (pinL p), fun p p' h => pinL_inj (hκ h),
    fun p h => pinL_ne p (hκ0 _ h), ?_⟩
  intro R
  let Tb := tab a b m R
  let L := fun r : CI n 1 a b m => lab (a := a) Tb r
  let Z : Finset K := insert (κ (softL n b m)) (Finset.univ.image (fun r => κ (L r)))
  have hZ : ∀ z, z ∈ Z ↔ z = κ (softL n b m) ∨ ∃ r, z = κ (L r) := by
    intro z
    simp only [Z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact or_congr Iff.rfl ⟨fun ⟨r,h⟩ => ⟨r,h.symm⟩, fun ⟨r,h⟩ => ⟨r,h.symm⟩⟩
  have hL0 : ∀ r, (L r).1 ≠ 0 := lab_ne (a := a) Tb
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    apply le_trans (Nat.add_le_add_right Finset.card_image_le 1)
    rwa [Finset.card_univ]
  · intro hz
    rcases (hZ 0).mp hz with e | ⟨r,e⟩
    · exact softL_ne n b m (hκ0 _ e.symm)
    · exact hL0 r (congrArg Prod.fst (hκ0 _ e.symm))
  · intro p hp
    rcases (hZ _).mp hp with e | ⟨r,e⟩
    · exact soft_ne_pin p (hκ e).symm
    · exact hL0 r (congrArg Prod.fst (hκ e).symm)
  · intro Srv hsrv x I
    let P : Labels n b m → Prop := fun v =>
      v = softL n b m ∨ (∃ r, v = L r) ∨ ∃ i ∈ I, v = pinL (i,x i)
    have hP : ¬P 0 := by
      rintro (h | ⟨r,h⟩ | ⟨i,_,h⟩)
      · exact softL_ne n b m h.symm
      · exact hL0 r (congrArg Prod.fst h).symm
      · exact pinL_ne (i,x i) h.symm
    have hm z : z ∈ Z ∪ I.image (fun i => κ (pinL (i,x i))) ↔
        ∃ v, P v ∧ z = κ v := by
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with hz | hz
        · rcases (hZ z).mp hz with h | ⟨r,h⟩
          · exact ⟨_, Or.inl rfl, h⟩
          · exact ⟨_, Or.inr (Or.inl ⟨r,rfl⟩), h⟩
        · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hz
          exact ⟨_, Or.inr (Or.inr ⟨i,hi,rfl⟩), e.symm⟩
      · rintro ⟨v,(rfl | ⟨r,rfl⟩ | ⟨i,hi,rfl⟩), rfl⟩
        · exact Finset.mem_union_left _ ((hZ _).mpr (Or.inl rfl))
        · exact Finset.mem_union_left _ ((hZ _).mpr (Or.inr ⟨r,rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    rw [srv_iff ι hι hdim' Srv hsrv _ P hm hP]
    constructor
    · rintro ⟨Ψ,hΨ⟩
      by_cases hI : I = Finset.univ
      · right
        obtain ⟨ρ, lam, hr⟩ := rigid Ψ
          (fun i => hΨ _ (Or.inr (Or.inl ⟨.inl i,rfl⟩)))
          (fun i j => hΨ _ (Or.inr (Or.inl ⟨.inr (.inl (i,j)),rfl⟩)))
          (fun i j => hΨ _ (Or.inr (Or.inl ⟨.inr (.inr (.inl (i,j))),rfl⟩)))
        have hsat : Sat (a := a) Tb ρ lam := by
          intro r
          rw [← hr]
          exact hΨ _ (Or.inr (Or.inl ⟨.inr (.inr (.inr r)),rfl⟩))
        have hterm (i : Fin n) : ρ (tAct i) = 1 ∧ lam (if x i then wA i else wA' i) = 1 := by
          have hi : i ∈ I := by rw [hI]; exact Finset.mem_univ i
          have h := hΨ (pinL (i,x i)) (Or.inr (Or.inr ⟨i,hi,rfl⟩))
          change q (Ψ (0,tAct i,if x i then wA i else wA' i)) = 0 at h
          rw [hr] at h
          exact (rel0 _ _).mp h
        have hsoft := hΨ (softL n b m) (Or.inl rfl)
        change q (Ψ (0,tCh 0,wO 0 + wU)) = 0 at hsoft
        rw [hr] at hsoft
        have hsoft' := (rel0 _ _).mp hsoft
        apply (tab_false hn R x).mp
        exact forced Tb ρ lam hsat x hterm 0 0 (by simpa [dumv] using hsoft')
      · exact Or.inl hI
    · intro h
      obtain ⟨ρ,lam,hsat,hterm,hsoft⟩ := sat (a := a) (b := b) (m := m) Tb x I ha hb
      refine ⟨mk ρ lam, ?_⟩
      rintro v (rfl | ⟨idx,rfl⟩ | ⟨i,hi,rfl⟩)
      · have H := hsoft 0 0 (by
          rintro ⟨hI,hT⟩
          rcases h with h | h
          · exact h hI
          · have hf := (tab_false hn R x).mpr h
            exact Bool.noConfusion (hf.symm.trans hT))
        unfold softL
        rw [mk_apply]
        exact (rel0 _ _).mpr (by simpa [dumv] using H)
      · rcases idx with i | ⟨i,j⟩ | ⟨i,j⟩ | r
        · exact (mk_pins ρ lam).1 i
        · exact (mk_pins ρ lam).2.1 i j
        · exact (mk_pins ρ lam).2.2 i j
        · change q (mk ρ lam ((rc (a := a) Tb r).1,
            (rc (a := a) Tb r).2.1, (rc (a := a) Tb r).2.2)) = 0
          rw [mk_apply]
          exact hsat r
      · unfold pinL
        rw [mk_apply]
        exact (rel0 _ _).mpr (hterm i hi)

end Construction

theorem choose_blocks {n k : ℕ} (hn : 1 ≤ n) (hk : 128 * 2^((n+2)/3) ≤ k) :
    ∃ a b m : ℕ, a+b+m = n ∧ a ≤ m ∧ b ≤ m ∧ 128*2^m ≤ k ∧
      256*2^m + 2^(a+b) ≤ 512*(2^n/k + 2^((n+1)/2)) := by
  let j := (n+1)/2
  let l := (k/128).log2
  let m := min j l
  let a := (n-m)/2
  let b := n-m-a
  have hq : 2^((n+2)/3) ≤ k/128 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using hk)
  have hkp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hq0 : k/128 ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hq)
  have hl : (n+2)/3 ≤ l := (Nat.le_log2 hq0).mpr hq
  have hm : (n+2)/3 ≤ m := le_min (by dsimp [j]; omega) hl
  have hmj : m ≤ j := min_le_left _ _
  have hml : m ≤ l := min_le_right _ _
  have hmn : m ≤ n := by dsimp [j] at hmj; omega
  have habm : a+b+m = n := by dsimp [a,b]; omega
  have ham : a ≤ m := by dsimp [a]; omega
  have hbm : b ≤ m := by dsimp [a,b]; omega
  have hbnd : 128*2^m ≤ k := by
    have := (Nat.le_log2 hq0).mp hml
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 128)] at this
    simpa [Nat.mul_comm] using this
  have hpow : (2 : ℕ)^m ≤ 2^j := Nat.pow_le_pow_right (by decide) hmj
  have hB : 0 < (2 : ℕ)^m := by positivity
  have hH : 1 ≤ (2 : ℕ)^j := Nat.one_le_two_pow
  refine ⟨a,b,m,habm,ham,hbm,hbnd,?_⟩
  change 256*2^m + 2^(a+b) ≤ 512*(2^n/k + 2^j)
  by_cases e : m = j
  · have hab : a+b ≤ j := by dsimp [j] at e ⊢; omega
    have hh : (2 : ℕ)^(a+b) ≤ 2^j := Nat.pow_le_pow_right (by decide) hab
    calc
      256*2^m + 2^(a+b) ≤ 256*2^j + 2^j := Nat.add_le_add (Nat.mul_le_mul_left _ hpow) hh
      _ ≤ 512*(2^n/k + 2^j) := by
        rw [Nat.mul_add]
        omega
  · have eml : m = l := min_eq_right (by
      by_contra! h
      exact e (min_eq_left (by omega)))
    have hklt : k < 256 * 2^m := by
      have hh : k/128 < 2^(m+1) := by rw [eml]; exact Nat.lt_log2_self
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 128), pow_succ] at hh
      omega
    have hN : 2^(a+b) * 2^m = (2 : ℕ)^n := by rw [← pow_add, habm]
    have hdiv : (2 : ℕ)^n < k * (2^n/k + 1) := by
      have h1 := Nat.mod_add_div ((2 : ℕ)^n) k
      have h2 := Nat.mod_lt ((2 : ℕ)^n) hkp
      rw [mul_add, mul_one]
      omega
    have hs : (2 : ℕ)^(a+b) < 256 * (2^n/k + 1) := by
      have hp := hdiv.trans_le (Nat.mul_le_mul_right _ (le_of_lt hklt))
      apply Nat.lt_of_mul_lt_mul_right (a := (2:ℕ)^m)
      calc
        2^(a+b) * 2^m = 2^n := hN
        _ < (256 * 2^m) * (2^n/k + 1) := hp
        _ = (256 * (2^n/k + 1)) * 2^m := by ring
    calc
      256*2^m + 2^(a+b) ≤ 256*2^j + 256*(2^n/k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hpow) hs.le
      _ ≤ 512*(2^n/k + 2^j) := by
        rw [Nat.mul_add, Nat.mul_add]
        omega

end PEqualNP.Outside.L_meta_60361

theorem PEqualNP.Outside.L_meta_60361 : (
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
  k % 2 = 1 → ∀ n : ℕ, 1 ≤ n →
    let universal := fun (cap : ℕ) =>
      ∃ pin : Fin n × Bool → K, Function.Injective pin ∧ (∀ p, pin p ≠ 0) ∧
        ∀ R : (Fin n → Bool) → Prop,
          ∃ Z : Finset K, Z.card ≤ cap ∧ (0 : K) ∉ Z ∧ (∀ p, pin p ∉ Z) ∧
            ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
              ∀ (x : Fin n → Bool) (I : Finset (Fin n)),
                (serves basis bit (Z ∪ I.image (fun i => pin (i,x i))) ↔
                  I ≠ Finset.univ ∨ R x)
    let N := 2^n
    let h := 2^((n+1)/2)
    (128*2^((n+2)/3) ≤ k → universal (512*(N/k+h))) ∧
      (∀ cap, universal cap → N ≤ cap * min k (2*(cap+2*n)))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd n hn universal N h
  have hsrv (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
      (Y : Finset K) (hY : (0 : K) ∉ Y) :
      serves basis bit Y ↔ PEqualNP.Outside.L_meta_60361.PencilOK Y :=
    PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY
  constructor
  · intro hk
    obtain ⟨a,b,m,hn',ha,hb,hkm,hcap⟩ := PEqualNP.Outside.L_meta_60361.choose_blocks hn hk
    obtain ⟨pin,hinj,hpn,hZ⟩ :=
      PEqualNP.Outside.L_meta_60361.upper_construct (K := K) hn' ha hb hkm
    refine ⟨pin,hinj,hpn,fun R => ?_⟩
    obtain ⟨Z,hZc,hZ0,hZp,hZr⟩ := hZ R
    exact ⟨Z,hZc.trans hcap,hZ0,hZp,fun basis bit hbit => hZr (serves basis bit) (hsrv basis bit hbit)⟩
  · intro cap hcap
    classical
    obtain ⟨pin,_,hpn,hZ⟩ := hcap
    let basis := Module.finBasis F K
    let bit : K →ₗ[F] F := basis.coord ⟨0,Module.finrank_pos⟩
    have hbit : bit ≠ 0 := by
      intro hb
      have h := LinearMap.congr_fun hb (basis ⟨0,Module.finrank_pos⟩)
      simp [bit] at h
    refine PEqualNP.Outside.L_meta_60361.lower_bound (serves basis bit)
      (hsrv basis bit hbit) pin hpn ?_
    intro f
    obtain ⟨Z,hZc,hZ0,_,hz⟩ := hZ (fun x => f x = true)
    exact ⟨Z,hZc,hZ0,fun x => by simpa using hz basis bit hbit x Finset.univ⟩
