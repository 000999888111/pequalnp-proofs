import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59388

abbrev F := ZMod 2

def sv (x : Fin 4 → F) : F := x 0 + x 3 + x 0 * x 3 + x 1 * x 2
def Bv (x y : Fin 4 → F) : F := x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1

def lv (x : Fin 4 → F) : F := x 0 + x 3
def qv (x : Fin 4 → F) : F := x 0 * x 3 + x 1 * x 2
def ev (j : Fin 4) : Fin 4 → F := fun i => if i = j then 1 else 0
def dot (c x : Fin 4 → F) : F := c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3
def mv (C : Fin 4 → Fin 4 → F) (x : Fin 4 → F) : Fin 4 → F :=
  fun i => C i 0 * x 0 + C i 1 * x 1 + C i 2 * x 2 + C i 3 * x 3
def Qc (C : Fin 4 → Fin 4 → F) (i j : Fin 4) : F := C 0 i * C 3 j + C 1 i * C 2 j

def hm12 : Fin 12 → Fin 4 → Fin 4 → F := ![
  ![![0,0,0,1], ![0,0,1,0], ![0,1,0,0], ![1,0,0,0]],
  ![![0,0,0,1], ![0,1,0,0], ![0,0,1,0], ![1,0,0,0]],
  ![![0,0,1,1], ![0,0,1,0], ![1,1,1,1], ![1,0,1,0]],
  ![![0,0,1,1], ![1,1,1,1], ![0,0,1,0], ![1,0,1,0]],
  ![![0,1,0,1], ![0,1,0,0], ![1,1,1,1], ![1,1,0,0]],
  ![![0,1,0,1], ![1,1,1,1], ![0,1,0,0], ![1,1,0,0]],
  ![![1,0,0,0], ![0,0,1,0], ![0,1,0,0], ![0,0,0,1]],
  ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
  ![![1,0,1,0], ![0,0,1,0], ![1,1,1,1], ![0,0,1,1]],
  ![![1,0,1,0], ![1,1,1,1], ![0,0,1,0], ![0,0,1,1]],
  ![![1,1,0,0], ![0,1,0,0], ![1,1,1,1], ![0,1,0,1]],
  ![![1,1,0,0], ![1,1,1,1], ![0,1,0,0], ![0,1,0,1]]]

def Cm (t : Fin 12) : Fin 4 → Fin 4 → F := fun i j => hm12 t j i

theorem ff_period : ∀ t : Fin 4 → F, (∀ x : Fin 4 → F, sv (x + t) = sv x) → t = 0 := by decide

theorem ff_polar : ∀ y z : Fin 4 → F, Bv y z = sv (y + z) + sv y + sv z + sv 0 := by decide

theorem ff_l6 : ∀ v : Fin 4 → F, lv v = 1 → qv v = 0 →
    v = ![0,0,0,1] ∨ v = ![0,0,1,1] ∨ v = ![0,1,0,1] ∨ v = ![1,0,0,0] ∨ v = ![1,0,1,0] ∨ v = ![1,1,0,0] := by
  decide
theorem ff_l4 : ∀ v : Fin 4 → F, lv v = 0 → qv v = 0 →
    v = ![0,0,0,0] ∨ v = ![0,0,1,0] ∨ v = ![0,1,0,0] ∨ v = ![1,1,1,1] := by decide

theorem ff_hgood : ∀ t : Fin 12, (∀ x, sv (mv (Cm t) x) = sv x) ∧ (∀ i : Fin 4, Qc (Cm t) i i = 0) ∧
    (∀ i j : Fin 4, Bv (fun r => Cm t r i) (fun r => Cm t r j) = Bv (ev i) (ev j)) ∧
    (∀ c : Fin 4 → F, (∀ j, c 0 * Cm t 0 j + c 1 * Cm t 1 j + c 2 * Cm t 2 j + c 3 * Cm t 3 j = 0) → c = 0) := by
  decide

theorem ff_inj : ∀ t t' : Fin 12, Cm t = Cm t' → t = t' := by decide

theorem ff_dep : ∀ c : Fin 4 → F, c ≠ 0 → ∃ h1 h2 : Fin 4 → F,
    ∀ x, dot c x = 0 → dot h1 x = 0 → dot h2 x = 0 → sv x ≠ 1 := by decide

theorem ff_two : ∀ x y : Fin 4 → F, x ≠ 0 → y ≠ 0 → x ≠ y →
    sv x = 1 ∨ sv y = 1 ∨ sv (x + y) = 1 := by decide

theorem ff_span : ∀ x : Fin 4 → F, ∃ c : Fin 4 → F,
    x = c 0 • ![0,1,0,0] + c 1 • ![0,0,1,0] + c 2 • ![1,1,1,0] + c 3 • ![0,1,1,1] := by decide

theorem ff_nonS : sv ![0,1,0,0] ≠ 1 ∧ sv ![0,0,1,0] ≠ 1 ∧ sv ![1,1,1,0] ≠ 1 ∧ sv ![0,1,1,1] ≠ 1 := by decide

theorem ff_ti : ∀ P R S : F, sv ![P, R, P + R, R + S] = 1 ↔ (P ≠ 0 ∨ S ≠ 0) := by decide

theorem ff_eq : ∀ s t : F, (s = 1 ↔ t = 1) → s = t := by decide

theorem ff_sq : ∀ t : F, t ^ 2 = t := by decide

theorem ff_cnt : (Finset.univ.filter (fun x : Fin 4 → F => sv x = 1)).card = 10 := by decide

theorem ff_ms : ∀ a b c d t : F, 1 + t = (1 + a) * (1 + d) - b * c → (t ≠ 0 ↔ sv ![a, b, c, d] = 1) := by
  decide

theorem ff_h12 (c0 c1 c2 c3 : Fin 4 → F)
    (h0 : c0 = ![0,0,0,1] ∨ c0 = ![0,0,1,1] ∨ c0 = ![0,1,0,1] ∨ c0 = ![1,0,0,0] ∨ c0 = ![1,0,1,0] ∨ c0 = ![1,1,0,0])
    (h3 : c3 = ![0,0,0,1] ∨ c3 = ![0,0,1,1] ∨ c3 = ![0,1,0,1] ∨ c3 = ![1,0,0,0] ∨ c3 = ![1,0,1,0] ∨ c3 = ![1,1,0,0])
    (h1 : c1 = ![0,0,0,0] ∨ c1 = ![0,0,1,0] ∨ c1 = ![0,1,0,0] ∨ c1 = ![1,1,1,1])
    (h2 : c2 = ![0,0,0,0] ∨ c2 = ![0,0,1,0] ∨ c2 = ![0,1,0,0] ∨ c2 = ![1,1,1,1])
    (b01 : Bv c0 c1 = 0) (b02 : Bv c0 c2 = 0) (b03 : Bv c0 c3 = 1) (b12 : Bv c1 c2 = 1)
    (b13 : Bv c1 c3 = 0) (b23 : Bv c2 c3 = 0) :
    ∃ t : Fin 12, c0 = hm12 t 0 ∧ c1 = hm12 t 1 ∧ c2 = hm12 t 2 ∧ c3 = hm12 t 3 := by
  rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl|rfl <;>
    (try (exfalso; revert b12; decide)) <;>
  rcases h0 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (try (exfalso; revert b01; decide)) <;> (try (exfalso; revert b02; decide)) <;>
  rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (try (exfalso; revert b03; decide)) <;> (try (exfalso; revert b13; decide)) <;> (try (exfalso; revert b23; decide)) <;>
  first
    | exact ⟨0, rfl, rfl, rfl, rfl⟩ | exact ⟨1, rfl, rfl, rfl, rfl⟩ | exact ⟨2, rfl, rfl, rfl, rfl⟩
    | exact ⟨3, rfl, rfl, rfl, rfl⟩ | exact ⟨4, rfl, rfl, rfl, rfl⟩ | exact ⟨5, rfl, rfl, rfl, rfl⟩
    | exact ⟨6, rfl, rfl, rfl, rfl⟩ | exact ⟨7, rfl, rfl, rfl, rfl⟩ | exact ⟨8, rfl, rfl, rfl, rfl⟩
    | exact ⟨9, rfl, rfl, rfl, rfl⟩ | exact ⟨10, rfl, rfl, rfl, rfl⟩ | exact ⟨11, rfl, rfl, rfl, rfl⟩

section
variable {K : Type} [Field K] [Algebra F K]

def Lf (g : K →ₗ[F] F) (m : Fin 4 → K) : K →ₗ[F] (Fin 4 → F) :=
  LinearMap.pi (fun i => g ∘ₗ LinearMap.mulLeft F (m i))

theorem Lf_apply (g : K →ₗ[F] F) (m : Fin 4 → K) (w : K) (i : Fin 4) :
    Lf g m w i = g (m i * w) := rfl

def Ind (m : Fin 4 → K) : Prop := ∀ c : Fin 4 → F, (∑ i, c i • m i) = 0 → c = 0

theorem nondeg (g : K →ₗ[F] F) (hg : g ≠ 0) (μ : K) (h : ∀ w, g (μ * w) = 0) : μ = 0 := by
  by_contra hμ
  apply hg
  ext y
  have := h (μ⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul] at this
  simpa using this

theorem dual_rep [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (φ : K →ₗ[F] F) :
    ∃ l : K, ∀ y, φ y = g (l * y) := by
  let Φ : K →ₗ[F] Module.Dual F K := (LinearMap.mul F K).compr₂ g
  have hΦ : ∀ l y, Φ l y = g (l * y) := fun l y => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    exact nondeg g hg l (fun w => by rw [← hΦ, hl]; rfl)
  have hdim : Module.finrank F K = Module.finrank F (Module.Dual F K) :=
    (Subspace.dual_finrank_eq).symm
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨l, hl⟩ := hsurj φ
  exact ⟨l, fun y => by rw [← hl, hΦ]⟩

theorem lin_comb (g : K →ₗ[F] F) (m : Fin 4 → K) (c : Fin 4 → F) (w : K) :
    g ((∑ i, c i • m i) * w) = ∑ i, c i * g (m i * w) := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

theorem surj_of_ind [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (m : Fin 4 → K)
    (hm : Ind m) : Function.Surjective (Lf g m) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨ψ, hψ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
    inferInstance
  apply hψ
  let c : Fin 4 → F := fun i => ψ (Pi.single i 1)
  have hψv : ∀ v : Fin 4 → F, ψ v = ∑ i, c i * v i := by
    intro v
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hzero : ∀ w, ψ (Lf g m w) = 0 := by
    intro w
    have : ψ (Lf g m w) ∈ Submodule.map ψ (LinearMap.range (Lf g m)) :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
    rw [hmap] at this
    simpa using this
  have hc : c = 0 := by
    apply hm c
    apply nondeg g hg
    intro w
    rw [lin_comb, ← hzero w, hψv]
    rfl
  refine LinearMap.ext fun v => ?_
  rw [hψv]
  simp [hc]

theorem two_zero : (2 : K) = 0 := by
  have h : (2 : K) = algebraMap F K 2 := (map_ofNat (algebraMap F K) 2).symm
  rw [h, show (2 : F) = 0 by decide, map_zero]

theorem charTwo : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2

def R1 (m : Fin 4 → K) : Prop := m 0 * m 3 = m 1 * m 2

def cm (C : Fin 4 → Fin 4 → F) (m : Fin 4 → K) : Fin 4 → K := fun i => ∑ j, C i j • m j

theorem mv_add (C : Fin 4 → Fin 4 → F) (x y : Fin 4 → F) : mv C (x + y) = mv C x + mv C y := by
  funext i; simp only [mv, Pi.add_apply]; ring

theorem mv_zero (C : Fin 4 → Fin 4 → F) : mv C 0 = 0 := by
  funext i; simp [mv]

theorem mv_ev (C : Fin 4 → Fin 4 → F) (j : Fin 4) : mv C (ev j) = fun r => C r j := by
  funext r; fin_cases j <;> simp [mv, ev]

theorem Lf_cm (g : K →ₗ[F] F) (C : Fin 4 → Fin 4 → F) (m : Fin 4 → K) (w : K) :
    Lf g (cm C m) w = mv C (Lf g m w) := by
  funext i
  simp only [Lf_apply, cm, mv]
  rw [lin_comb, Fin.sum_univ_four]

theorem key_id (C : Fin 4 → Fin 4 → F) (m : Fin 4 → K) :
    cm C m 0 * cm C m 3 + cm C m 1 * cm C m 2 =
      algebraMap F K (Qc C 0 0) * m 0 ^ 2 + algebraMap F K (Qc C 1 1) * m 1 ^ 2 +
      algebraMap F K (Qc C 2 2) * m 2 ^ 2 + algebraMap F K (Qc C 3 3) * m 3 ^ 2 +
      algebraMap F K (Qc C 0 1 + Qc C 1 0) * (m 0 * m 1) +
      algebraMap F K (Qc C 0 2 + Qc C 2 0) * (m 0 * m 2) +
      algebraMap F K (Qc C 0 3 + Qc C 3 0) * (m 0 * m 3) +
      algebraMap F K (Qc C 1 2 + Qc C 2 1) * (m 1 * m 2) +
      algebraMap F K (Qc C 1 3 + Qc C 3 1) * (m 1 * m 3) +
      algebraMap F K (Qc C 2 3 + Qc C 3 2) * (m 2 * m 3) := by
  simp only [cm, Fin.sum_univ_four, Algebra.smul_def, Qc, map_add, map_mul]
  ring

theorem polar_Qc (C : Fin 4 → Fin 4 → F)
    (hB : ∀ i j : Fin 4, Bv (fun r => C r i) (fun r => C r j) = Bv (ev i) (ev j)) (i j : Fin 4) :
    Qc C i j + Qc C j i = Bv (ev i) (ev j) := by
  rw [← hB i j]
  simp only [Qc, Bv]
  ring

theorem rank_cm (C : Fin 4 → Fin 4 → F)
    (hB : ∀ i j : Fin 4, Bv (fun r => C r i) (fun r => C r j) = Bv (ev i) (ev j))
    (m : Fin 4 → K) (hm : R1 m) :
    cm C m 0 * cm C m 3 + cm C m 1 * cm C m 2 = (∑ i, Qc C i i • m i) ^ 2 := by
  rw [key_id, polar_Qc C hB 0 1, polar_Qc C hB 0 2, polar_Qc C hB 0 3, polar_Qc C hB 1 2,
    polar_Qc C hB 1 3, polar_Qc C hB 2 3]
  have e01 : Bv (ev 0) (ev 1) = 0 := by decide
  have e02 : Bv (ev 0) (ev 2) = 0 := by decide
  have e03 : Bv (ev 0) (ev 3) = 1 := by decide
  have e12 : Bv (ev 1) (ev 2) = 1 := by decide
  have e13 : Bv (ev 1) (ev 3) = 0 := by decide
  have e23 : Bv (ev 2) (ev 3) = 0 := by decide
  rw [e01, e02, e03, e12, e13, e23]
  simp only [map_zero, map_one, zero_mul, one_mul, add_zero, Fin.sum_univ_four, Algebra.smul_def]
  have hsq : ∀ t : F, (algebraMap F K t) ^ 2 = algebraMap F K t := by
    intro t; rw [← map_pow, ff_sq]
  have h2 : (2 : K) = 0 := two_zero
  have hc0 := hsq (Qc C 0 0)
  have hc1 := hsq (Qc C 1 1)
  have hc2 := hsq (Qc C 2 2)
  have hc3 := hsq (Qc C 3 3)
  unfold R1 at hm
  set c0 := algebraMap F K (Qc C 0 0)
  set c1 := algebraMap F K (Qc C 1 1)
  set c2 := algebraMap F K (Qc C 2 2)
  set c3 := algebraMap F K (Qc C 3 3)
  linear_combination (-(m 0 ^ 2)) * hc0 + (-(m 1 ^ 2)) * hc1 + (-(m 2 ^ 2)) * hc2 +
    (-(m 3 ^ 2)) * hc3 + hm +
    (m 1 * m 2 - (c0 * c1 * m 0 * m 1 + c0 * c2 * m 0 * m 2 + c0 * c3 * m 0 * m 3 +
      c1 * c2 * m 1 * m 2 + c1 * c3 * m 1 * m 3 + c2 * c3 * m 2 * m 3)) * h2

theorem char2_eq {x y : K} (h : x + y = 0) : x = y := by
  have h2 : (2 : K) = 0 := two_zero
  linear_combination h - y * h2

theorem char2_add {x y : K} (h : x = y) : x + y = 0 := by
  have h2 : (2 : K) = 0 := two_zero
  rw [h]; linear_combination y * h2

theorem ind_cm (C : Fin 4 → Fin 4 → F) (m : Fin 4 → K) (hm : Ind m)
    (hC : ∀ c : Fin 4 → F, (∀ j, c 0 * C 0 j + c 1 * C 1 j + c 2 * C 2 j + c 3 * C 3 j = 0) → c = 0) :
    Ind (cm C m) := by
  intro c hc
  apply hC
  have : (fun j => c 0 * C 0 j + c 1 * C 1 j + c 2 * C 2 j + c 3 * C 3 j) = 0 := by
    apply hm
    rw [← hc]
    simp only [cm, Fin.sum_univ_four, add_smul, smul_add, smul_smul]
    abel
  intro j
  exact congr_fun this j

theorem cm_inj (C C' : Fin 4 → Fin 4 → F) (m : Fin 4 → K) (hm : Ind m) (h : cm C m = cm C' m) :
    C = C' := by
  funext i
  have := hm (fun j => C i j - C' i j) (by
    have hi := congr_fun h i
    simp only [cm] at hi
    simp only [sub_smul, Finset.sum_sub_distrib, hi, sub_self])
  funext j
  exact sub_eq_zero.mp (congr_fun this j)

theorem rigid [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (m m' : Fin 4 → K)
    (hm : Ind m) (hm' : Ind m') (r : R1 m) (r' : R1 m')
    (heq : ∀ w, sv (Lf g m' w) = 1 ↔ sv (Lf g m w) = 1) :
    ∃ t : Fin 12, m' = cm (Cm t) m := by
  have hs := surj_of_ind g hg m hm
  have hs' := surj_of_ind g hg m' hm'
  have hker : ∀ t, Lf g m t = 0 → Lf g m' t = 0 := by
    intro t ht
    apply ff_period
    intro x
    obtain ⟨w, rfl⟩ := hs' x
    apply ff_eq
    rw [← map_add, heq, heq, map_add, ht, add_zero]
  have hC : ∀ i, ∃ c : Fin 4 → F, m' i = ∑ j, c j • m j := by
    intro i
    have hmem : g ∘ₗ LinearMap.mulLeft F (m' i) ∈
        Submodule.span F (Set.range (fun j => g ∘ₗ LinearMap.mulLeft F (m j))) := by
      apply mem_span_of_iInf_ker_le_ker
      intro w hw
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw
      have h0 : Lf g m w = 0 := funext fun j => hw j
      have := congr_fun (hker w h0) i
      simpa [Lf_apply] using this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
    refine ⟨c, ?_⟩
    have : m' i - ∑ j, c j • m j = 0 := by
      apply nondeg g hg
      intro w
      rw [sub_mul, map_sub, lin_comb]
      have := LinearMap.congr_fun hc w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, smul_eq_mul] at this
      rw [← this, sub_self]
    exact sub_eq_zero.mp this
  choose C hC using hC
  have hmC : m' = cm C m := funext hC
  have hL : ∀ w, Lf g m' w = mv C (Lf g m w) := by
    intro w; rw [hmC, Lf_cm]
  have hS : ∀ x, sv (mv C x) = sv x := by
    intro x
    obtain ⟨w, rfl⟩ := hs x
    rw [← hL]
    exact ff_eq _ _ (heq w)
  have hB : ∀ i j : Fin 4, Bv (fun r => C r i) (fun r => C r j) = Bv (ev i) (ev j) := by
    intro i j
    rw [← mv_ev, ← mv_ev, ff_polar, ff_polar (ev i), ← mv_add, hS, hS, hS, ← mv_zero C, hS]
  have hr := rank_cm C hB m r
  rw [← hmC] at hr
  have hz : (∑ i, Qc C i i • m i) ^ 2 = 0 := by
    rw [← hr]; exact char2_add r'
  have hd := hm _ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz)
  have hdiag : ∀ j, Qc C j j = 0 := fun j => congr_fun hd j
  have hq : ∀ j, qv (fun r => C r j) = 0 := fun j => hdiag j
  have hl : ∀ j, lv (fun r => C r j) = sv (ev j) := by
    intro j
    have h1 := hS (ev j)
    rw [mv_ev] at h1
    rw [← h1]
    have := hq j
    simp only [qv] at this
    simp only [lv, sv]
    rw [add_assoc (C 0 j + C 3 j), this, add_zero]
  have s0 : sv (ev 0) = 1 := by decide
  have s1 : sv (ev 1) = 0 := by decide
  have s2 : sv (ev 2) = 0 := by decide
  have s3 : sv (ev 3) = 1 := by decide
  obtain ⟨t, h0, h1, h2, h3⟩ := ff_h12 _ _ _ _
    (ff_l6 _ ((hl 0).trans s0) (hq 0)) (ff_l6 _ ((hl 3).trans s3) (hq 3))
    (ff_l4 _ ((hl 1).trans s1) (hq 1)) (ff_l4 _ ((hl 2).trans s2) (hq 2))
    ((hB 0 1).trans (by decide)) ((hB 0 2).trans (by decide)) ((hB 0 3).trans (by decide))
    ((hB 1 2).trans (by decide)) ((hB 1 3).trans (by decide)) ((hB 2 3).trans (by decide))
  refine ⟨t, ?_⟩
  rw [hmC]
  congr 1
  funext i j
  fin_cases j
  · exact congr_fun h0 i
  · exact congr_fun h1 i
  · exact congr_fun h2 i
  · exact congr_fun h3 i

theorem good_cm (g : K →ₗ[F] F) (m : Fin 4 → K) (hm : Ind m) (r : R1 m)
    (t : Fin 12) : Ind (cm (Cm t) m) ∧ R1 (cm (Cm t) m) ∧
      ∀ w, sv (Lf g (cm (Cm t) m) w) = sv (Lf g m w) := by
  obtain ⟨hS, hd, hB, hinv⟩ := ff_hgood t
  refine ⟨ind_cm _ m hm hinv, ?_, fun w => by rw [Lf_cm, hS]⟩
  have hr := rank_cm (Cm t) hB m r
  have : (∑ i, Qc (Cm t) i i • m i) = 0 := by simp [hd]
  rw [this] at hr
  apply char2_eq
  rw [hr]; ring

theorem not_ind {m : Fin 4 → K} (h : ¬ Ind m) : ∃ c : Fin 4 → F, c ≠ 0 ∧ ∑ i, c i • m i = 0 := by
  unfold Ind at h
  push Not at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h2, h1⟩

theorem dot_Lf (g : K →ₗ[F] F) (m : Fin 4 → K) (c : Fin 4 → F) (w : K) :
    dot c (Lf g m w) = g ((∑ i, c i • m i) * w) := by
  rw [lin_comb, Fin.sum_univ_four]; rfl

theorem out2 [Fintype K] [DecidableEq K] (hK : 2 < Fintype.card K) (x : K) :
    ∃ y : K, y ≠ 0 ∧ y ≠ x := by
  have : ({0, x} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two hK
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact ⟨y, hy.1, hy.2⟩

theorem choose_pair [Fintype K] [DecidableEq K] (hK : 2 < Fintype.card K) (g : K →ₗ[F] F)
    (μ1 μ2 : K) :
    ∃ γ1 γ2 : K, γ1 ≠ 0 ∧ γ2 ≠ 0 ∧ γ1 ≠ γ2 ∧
      ∀ w, g (γ1 * w) = 0 → g (γ2 * w) = 0 → g (μ1 * w) = 0 ∧ g (μ2 * w) = 0 := by
  by_cases h1 : μ1 = 0
  · by_cases h2 : μ2 = 0
    · obtain ⟨y, hy0, hy1⟩ := out2 hK 1
      exact ⟨1, y, one_ne_zero, hy0, hy1.symm, fun w _ _ => by simp [h1, h2]⟩
    · obtain ⟨y, hy0, hy1⟩ := out2 hK μ2
      exact ⟨μ2, y, h2, hy0, hy1.symm, fun w ha _ => by simp [h1, ha]⟩
  · by_cases h2 : μ2 = 0 ∨ μ2 = μ1
    · obtain ⟨y, hy0, hy1⟩ := out2 hK μ1
      refine ⟨μ1, y, h1, hy0, hy1.symm, fun w ha _ => ⟨ha, ?_⟩⟩
      rcases h2 with h2 | h2 <;> simp [h2, ha]
    · push Not at h2
      exact ⟨μ1, μ2, h1, h2.1, h2.2.symm, fun w ha hb => ⟨ha, hb⟩⟩

theorem dep_case [Fintype K] [DecidableEq K] (hK : 2 < Fintype.card K) (g : K →ₗ[F] F)
    (m : Fin 4 → K) (h : ¬ Ind m) :
    ∃ γ1 γ2 : K, γ1 ≠ 0 ∧ γ2 ≠ 0 ∧ γ1 ≠ γ2 ∧
      ∀ w, sv (Lf g m w) = 1 → g (γ1 * w) ≠ 0 ∨ g (γ2 * w) ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := not_ind h
  obtain ⟨h1, h2, hh⟩ := ff_dep c hc0
  obtain ⟨γ1, γ2, g1, g2, g12, himp⟩ :=
    choose_pair hK g (∑ i, h1 i • m i) (∑ i, h2 i • m i)
  refine ⟨γ1, γ2, g1, g2, g12, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨e1, e2⟩ := himp w hcon.1 hcon.2
  apply hh (Lf g m w) _ _ _ hw
  · rw [dot_Lf, hc, zero_mul, map_zero]
  · rw [dot_Lf]; exact e1
  · rw [dot_Lf]; exact e2

theorem ti_ach [Finite K] (g : K →ₗ[F] F) (γ1 γ2 : K) (h1 : γ1 ≠ 0) :
    ∃ m : Fin 4 → K, R1 m ∧ ∀ w, (sv (Lf g m w) = 1 ↔ (g (γ1 * w) ≠ 0 ∨ g (γ2 * w) ≠ 0)) := by
  haveI := charTwo (K := K)
  obtain ⟨a, ha⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) (γ2 * γ1⁻¹)
  have hγ2 : γ2 = γ1 * a * a := by
    have : γ2 = (γ2 * γ1⁻¹) * γ1 := by field_simp
    rw [this, ha]; ring
  refine ⟨![γ1, γ1 * a, γ1 * (1 + a), γ1 * a * (1 + a)], ?_, fun w => ?_⟩
  · show γ1 * (γ1 * a * (1 + a)) = γ1 * a * (γ1 * (1 + a))
    ring
  · have e : Lf g ![γ1, γ1 * a, γ1 * (1 + a), γ1 * a * (1 + a)] w =
        ![g (γ1 * w), g (γ1 * a * w), g (γ1 * w) + g (γ1 * a * w), g (γ1 * a * w) + g (γ2 * w)] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · show g (γ1 * (1 + a) * w) = g (γ1 * w) + g (γ1 * a * w)
        rw [← map_add]; congr 1; ring
      · show g (γ1 * a * (1 + a) * w) = g (γ1 * a * w) + g (γ2 * w)
        rw [← map_add, hγ2]; congr 1; ring
    rw [e, ff_ti]

theorem ti_not_sub [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (m : Fin 4 → K)
    (hm : Ind m) (γ1 γ2 : K) (h1 : γ1 ≠ 0)
    (hsub : ∀ w, (g (γ1 * w) ≠ 0 ∨ g (γ2 * w) ≠ 0) → sv (Lf g m w) = 1) : False := by
  have hs := surj_of_ind g hg m hm
  have hz : ∀ w, sv (Lf g m w) ≠ 1 → g (γ1 * w) = 0 := by
    intro w hw
    by_contra hne
    exact hw (hsub w (Or.inl hne))
  obtain ⟨w1, hw1⟩ := hs ![0,1,0,0]
  obtain ⟨w2, hw2⟩ := hs ![0,0,1,0]
  obtain ⟨w3, hw3⟩ := hs ![1,1,1,0]
  obtain ⟨w4, hw4⟩ := hs ![0,1,1,1]
  obtain ⟨n1, n2, n3, n4⟩ := ff_nonS
  apply h1
  apply nondeg g hg
  intro w
  obtain ⟨c, hc⟩ := ff_span (Lf g m w)
  let ψ := g ∘ₗ LinearMap.mulLeft F γ1
  have hψ : ∀ v, ψ v = g (γ1 * v) := fun v => rfl
  have hLw' : Lf g m (w - (c 0 • w1 + c 1 • w2 + c 2 • w3 + c 3 • w4)) = 0 := by
    rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hw1, hw2, hw3,
      hw4, ← hc, sub_self]
  have e0 := hz _ (by rw [hLw']; decide)
  have hw : w = (w - (c 0 • w1 + c 1 • w2 + c 2 • w3 + c 3 • w4)) +
      (c 0 • w1 + c 1 • w2 + c 2 • w3 + c 3 • w4) := by abel
  rw [← hψ, hw, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hψ, hψ,
    hψ, hψ, hψ, e0, hz w1 (by rw [hw1]; exact n1), hz w2 (by rw [hw2]; exact n2),
    hz w3 (by rw [hw3]; exact n3), hz w4 (by rw [hw4]; exact n4)]
  simp

theorem meets [Fintype K] [DecidableEq K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    (m : Fin 4 → K) (hm : Ind m) (γ1 γ2 : K) :
    ∃ w, g (γ1 * w) = 0 ∧ g (γ2 * w) = 0 ∧ sv (Lf g m w) = 1 := by
  classical
  let ψ : K →ₗ[F] (Fin 2 → F) :=
    LinearMap.pi ![g ∘ₗ LinearMap.mulLeft F γ1, g ∘ₗ LinearMap.mulLeft F γ2]
  have hs : Function.Surjective (Lf g m) := surj_of_ind g hg m hm
  have e1 := LinearMap.finrank_range_add_finrank_ker ψ
  have e2 : Module.finrank F (LinearMap.range ψ) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    simpa using this
  have e3 := LinearMap.finrank_range_add_finrank_ker (Lf g m)
  have e4 : Module.finrank F (LinearMap.range (Lf g m)) = 4 := by
    rw [LinearMap.range_eq_top.mpr hs, finrank_top]; simp
  have e5 := LinearMap.finrank_range_add_finrank_ker ((Lf g m).domRestrict (LinearMap.ker ψ))
  have e6 : Module.finrank F (LinearMap.ker ((Lf g m).domRestrict (LinearMap.ker ψ))) ≤
      Module.finrank F (LinearMap.ker (Lf g m)) := by
    rw [LinearMap.ker_domRestrict]
    let ι : ((LinearMap.ker (Lf g m)).comap (LinearMap.ker ψ).subtype) →ₗ[F]
        (LinearMap.ker (Lf g m)) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := ι)
    intro x y hxy
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : LinearMap.ker (Lf g m) => (z : K)) hxy
  have hV : 2 ≤ Module.finrank F (LinearMap.range ((Lf g m).domRestrict (LinearMap.ker ψ))) := by
    omega
  have hcard : 4 ≤ Fintype.card (LinearMap.range ((Lf g m).domRestrict (LinearMap.ker ψ))) := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by norm_num) hV
  have hlt : 1 < ((Finset.univ : Finset (LinearMap.range ((Lf g m).domRestrict
      (LinearMap.ker ψ)))).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
  have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
  have key : ∀ v : LinearMap.range ((Lf g m).domRestrict (LinearMap.ker ψ)),
      sv (v : Fin 4 → F) = 1 → ∃ w, g (γ1 * w) = 0 ∧ g (γ2 * w) = 0 ∧ sv (Lf g m w) = 1 := by
    rintro ⟨v, hv⟩ hsv
    obtain ⟨⟨w, hwW⟩, hw⟩ := LinearMap.mem_range.mp hv
    have hψw : ψ w = 0 := LinearMap.mem_ker.mp hwW
    refine ⟨w, congr_fun hψw 0, congr_fun hψw 1, ?_⟩
    have : Lf g m w = v := hw
    rw [this]; exact hsv
  rcases ff_two (x : Fin 4 → F) (y : Fin 4 → F) (fun h => hx0 (Subtype.ext h))
    (fun h => hy0 (Subtype.ext h)) (fun h => hxy (Subtype.ext h)) with h | h | h
  · exact key x h
  · exact key y h
  · exact key (x + y) h

theorem fiber_card [Fintype K] [DecidableEq K] (L : K →ₗ[F] (Fin 4 → F)) (v : Fin 4 → F) (w0 : K)
    (hw0 : L w0 = v) :
    (Finset.univ.filter (fun w => L w = v)).card = (Finset.univ.filter (fun w => L w = 0)).card := by
  apply Finset.card_nbij' (fun w => w - w0) (fun w => w + w0)
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    rw [map_sub, hw, hw0, sub_self]
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    rw [map_add, hw, hw0, zero_add]
  · intro w _; simp
  · intro w _; simp

theorem card_pre [Fintype K] [DecidableEq K] (L : K →ₗ[F] (Fin 4 → F))
    (hL : Function.Surjective L) (P : (Fin 4 → F) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun w => P (L w))).card =
      (Finset.univ.filter P).card * (Finset.univ.filter (fun w => L w = 0)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ.filter P)]
  · rw [Finset.card_eq_sum_ones (Finset.univ.filter P), Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨w0, hw0⟩ := hL v
    rw [← fiber_card L v w0 hw0]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hv, h⟩
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact hw

def Aset [Fintype K] (g : K →ₗ[F] F) (m : Fin 4 → K) : Finset K :=
  Finset.univ.filter (fun w => sv (Lf g m w) = 1)

theorem mem_Aset [Fintype K] (g : K →ₗ[F] F) (m : Fin 4 → K) (w : K) :
    w ∈ Aset g m ↔ sv (Lf g m w) = 1 := by
  simp [Aset]

theorem card_A [Fintype K] [DecidableEq K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    (m : Fin 4 → K) (hm : Ind m) : (Aset g m).card * 16 = 10 * Fintype.card K := by
  have hs := surj_of_ind g hg m hm
  have h1 := card_pre (Lf g m) hs (fun x => sv x = 1)
  have h2 := card_pre (Lf g m) hs (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
    Finset.card_univ, Finset.card_univ] at h2
  rw [ff_cnt] at h1
  have h16 : Fintype.card (Fin 4 → F) = 16 := by simp
  rw [h16] at h2
  unfold Aset
  rw [h1, h2]
  ring

end
section
variable {K : Type} [Field K] [Algebra F K]

theorem in_span2 [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (γ δ1 δ2 : K)
    (h : ∀ w, g (δ1 * w) = 0 → g (δ2 * w) = 0 → g (γ * w) = 0) :
    γ = 0 ∨ γ = δ1 ∨ γ = δ2 ∨ γ = δ1 + δ2 := by
  have hmem : g ∘ₗ LinearMap.mulLeft F γ ∈ Submodule.span F
      (Set.range ![g ∘ₗ LinearMap.mulLeft F δ1, g ∘ₗ LinearMap.mulLeft F δ2]) := by
    apply mem_span_of_iInf_ker_le_ker
    intro w hw
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw
    exact h w (hw 0) (hw 1)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
  have e : γ = c 0 • δ1 + c 1 • δ2 := by
    have : γ - (c 0 • δ1 + c 1 • δ2) = 0 := by
      apply nondeg g hg
      intro w
      have := LinearMap.congr_fun hc w
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at this
      rw [sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, this, sub_self]
    exact sub_eq_zero.mp this
  have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = t; revert t; decide
  have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = t; revert t; decide
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> simp [e, h0, h1]

theorem zp (g : K →ₗ[F] F) (x y z w : K) (hx : g (x * w) = 0) (hy : g (y * w) = 0)
    (hz : z = x ∨ z = y ∨ z = x + y) : g (z * w) = 0 := by
  rcases hz with rfl | rfl | rfl
  · exact hx
  · exact hy
  · rw [add_mul, map_add, hx, hy, add_zero]

theorem pair_back (a b x y : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx : x = a ∨ x = b ∨ x = a + b) (hy : y = a ∨ y = b ∨ y = a + b) (hxy : x ≠ y) :
    (a = x ∨ a = y ∨ a = x + y) ∧ (b = x ∨ b = y ∨ b = x + y) := by
  haveI := charTwo (K := K)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> grind

def TI [Fintype K] (g : K →ₗ[F] F) (p : K × K) : Finset K :=
  Finset.univ.filter (fun w => g (p.1 * w) ≠ 0 ∨ g (p.2 * w) ≠ 0)

theorem mem_TI [Fintype K] (g : K →ₗ[F] F) (p : K × K) (w : K) :
    w ∈ TI g p ↔ (g (p.1 * w) ≠ 0 ∨ g (p.2 * w) ≠ 0) := by
  simp [TI]

def S3 (p : K × K) (x : K) : Prop := x = p.1 ∨ x = p.2 ∨ x = p.1 + p.2

theorem ti_sub_imp [Fintype K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (p q : K × K)
    (hq1 : q.1 ≠ 0) (hq2 : q.2 ≠ 0) (h : TI g q ⊆ TI g p) : S3 p q.1 ∧ S3 p q.2 := by
  have h' : ∀ w, g (p.1 * w) = 0 → g (p.2 * w) = 0 → g (q.1 * w) = 0 ∧ g (q.2 * w) = 0 := by
    intro w h1 h2
    by_contra hc
    have hw : w ∈ TI g q := by rw [mem_TI]; tauto
    have := (mem_TI g p w).mp (h hw)
    tauto
  constructor
  · rcases in_span2 g hg q.1 p.1 p.2 (fun w h1 h2 => (h' w h1 h2).1) with h0 | h0
    · exact absurd h0 hq1
    · exact h0
  · rcases in_span2 g hg q.2 p.1 p.2 (fun w h1 h2 => (h' w h1 h2).2) with h0 | h0
    · exact absurd h0 hq2
    · exact h0

theorem ti_eq_of [Fintype K] (g : K →ₗ[F] F) (p q : K × K) (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hp12 : p.1 ≠ p.2) (h1 : S3 p q.1) (h2 : S3 p q.2) (hq12 : q.1 ≠ q.2) : TI g q = TI g p := by
  obtain ⟨ha, hb⟩ := pair_back p.1 p.2 q.1 q.2 hp1 hp2 hp12 h1 h2 hq12
  ext w
  rw [mem_TI, mem_TI]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have e1 := zp g p.1 p.2 q.1 w hc.1 hc.2 h1
    have e2 := zp g p.1 p.2 q.2 w hc.1 hc.2 h2
    tauto
  · intro h
    by_contra hc
    push Not at hc
    have e1 := zp g q.1 q.2 p.1 w hc.1 hc.2 ha
    have e2 := zp g q.1 q.2 p.2 w hc.1 hc.2 hb
    tauto

def X1 [Fintype K] [DecidableEq K] : Finset (K × K) :=
  Finset.univ.filter (fun p : K × K => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)

def six (p : K × K) [DecidableEq K] : Finset (K × K) :=
  {(p.1, p.2), (p.2, p.1), (p.1, p.1 + p.2), (p.1 + p.2, p.1), (p.2, p.1 + p.2), (p.1 + p.2, p.2)}

theorem fiber1 [Fintype K] [DecidableEq K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    (p : K × K) (hp : p ∈ X1) : (X1.filter (fun q => TI g q = TI g p)).card = 6 := by
  haveI := charTwo (K := K)
  obtain ⟨a, b⟩ := p
  simp only [X1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨ha, hb, hab⟩ := hp
  have hfib : X1.filter (fun q => TI g q = TI g (a, b)) = six (a, b) := by
    ext ⟨x, y⟩
    simp only [X1, six, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, he⟩
      obtain ⟨h1, h2⟩ := ti_sub_imp g hg (a, b) (x, y) hx hy (fun w hw => he ▸ hw)
      simp only [S3] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> grind
    · intro h
      have hxy : (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) ∧ S3 (a, b) x ∧ S3 (a, b) y := by
        simp only [S3]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          grind
      exact ⟨hxy.1, ti_eq_of g (a, b) (x, y) ha hb hab hxy.2.1 hxy.2.2 hxy.1.2.2⟩
  rw [hfib]
  simp only [six]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
  all_goals grind

theorem card_prod_filter [Fintype K] {β : Type} [Fintype β] (P : K → Prop) [DecidablePred P]
    (Q : K → β → Prop) [∀ a, DecidablePred (Q a)] :
    (Finset.univ.filter (fun p : K × β => P p.1 ∧ Q p.1 p.2)).card =
      ∑ a ∈ Finset.univ.filter P, (Finset.univ.filter (Q a)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]
  split_ifs with h <;> simp [h]

theorem card_X1 [Fintype K] [DecidableEq K] :
    (X1 (K := K)).card = (Fintype.card K - 1) * (Fintype.card K - 2) := by
  unfold X1
  refine (card_prod_filter (fun a : K => a ≠ 0) (fun a b => b ≠ 0 ∧ a ≠ b)).trans ?_
  have h1 : ∀ a ∈ Finset.univ.filter (fun a : K => a ≠ 0),
      (Finset.univ.filter (fun b => b ≠ 0 ∧ a ≠ b)).card = Fintype.card K - 2 := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have : Finset.univ.filter (fun b => b ≠ 0 ∧ a ≠ b) = ({0, a} : Finset K)ᶜ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.symm⟩
    rw [this, Finset.card_compl, Finset.card_pair (Ne.symm ha)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have : Finset.univ.filter (fun a : K => a ≠ 0) = Finset.univ.erase 0 := by
    ext a; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem fiber_count {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (c : ℕ)
    (h : ∀ a ∈ s, (s.filter (fun b => f b = f a)).card = c) : c * (s.image f).card = s.card := by
  rw [Finset.card_eq_sum_card_image f s, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact (h a ha).symm

end
section
variable {K : Type} [Field K] [Algebra F K]

instance decInd [DecidableEq K] : DecidablePred (Ind (K := K)) := fun m => by
  unfold Ind; infer_instance

instance decR1 [DecidableEq K] : DecidablePred (R1 (K := K)) := fun m => by
  unfold R1; infer_instance

def Bad [DecidableEq K] (a : K) : Finset K :=
  {0, 1, a, 1 + a, a⁻¹, (1 + a)⁻¹, a / (1 + a), (1 + a) / a}

def iota (t : K × K × K) : Fin 4 → K := ![t.1, t.1 * t.2.1, t.1 * t.2.2, t.1 * t.2.1 * t.2.2]

def X2 [Fintype K] [DecidableEq K] : Finset (Fin 4 → K) :=
  Finset.univ.filter (fun m => R1 m ∧ Ind m)

def T3 [Fintype K] [DecidableEq K] : Finset (K × K × K) :=
  Finset.univ.filter (fun t : K × K × K => t.1 ≠ 0 ∧ ((t.2.1 ≠ 0 ∧ t.2.1 ≠ 1) ∧ t.2.2 ∉ Bad t.2.1))

theorem forall_F (P : F → Prop) : (∀ c : F, P c) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · intro h c
    fin_cases c
    · exact h.1
    · exact h.2

theorem ind_four (e : Fin 4 → K) : Ind e ↔ ∀ c0 c1 c2 c3 : F,
    c0 • e 0 + c1 • e 1 + c2 • e 2 + c3 • e 3 = 0 → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  constructor
  · intro h c0 c1 c2 c3 hs
    have := h ![c0, c1, c2, c3] (by simpa [Fin.sum_univ_four] using hs)
    exact ⟨congr_fun this 0, congr_fun this 1, congr_fun this 2, congr_fun this 3⟩
  · intro h c hc
    have := h (c 0) (c 1) (c 2) (c 3) (by simpa [Fin.sum_univ_four] using hc)
    funext i
    fin_cases i
    · exact this.1
    · exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2

theorem ind_scale (x : K) (hx : x ≠ 0) (e : Fin 4 → K) : Ind (fun i => x * e i) ↔ Ind e := by
  have key : ∀ c : Fin 4 → F, ∑ i, c i • (x * e i) = x * ∑ i, c i • e i := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm]
  constructor
  · intro h c hc
    apply h c
    rw [key, hc, mul_zero]
  · intro h c hc
    apply h c
    rw [key] at hc
    exact (mul_eq_zero.mp hc).resolve_left hx

theorem ind_iff [DecidableEq K] (a b : K) :
    Ind ![1, a, b, a * b] ↔ (a ≠ 0 ∧ a ≠ 1) ∧ b ∉ Bad a := by
  haveI := charTwo (K := K)
  rw [ind_four]
  show (∀ c0 c1 c2 c3 : F, c0 • (1 : K) + c1 • a + c2 • b + c3 • (a * b) = 0 →
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0) ↔ _
  simp only [forall_F, zero_smul, one_smul, zero_add, add_zero, one_ne_zero, and_false, false_and,
    imp_false, and_true, true_and, implies_true, and_self, true_implies]
  simp only [Bad, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · rintro ⟨⟨ha0, ha1⟩, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
    and_intros <;> intro hc <;> grind

theorem no_cube [Fintype K] (k : ℕ) (hk : Fintype.card K = 2 ^ k) (hodd : k % 2 = 1) (a : K) :
    a ^ 2 + a + 1 ≠ 0 := by
  intro h
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h
  have h3 : a ^ 3 = 1 := by linear_combination (a - 1) * h
  have hq : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha0
  have hgcd : Nat.gcd 3 (Fintype.card K - 1) = 1 := by
    rw [hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have h4 : 4 ^ j % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hpos : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_two_pow
    have hm : (2 ^ (2 * j + 1) - 1) % 3 = 1 := by
      have : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
      omega
    rw [Nat.gcd_rec, hm, Nat.gcd_one_left]
  have h1 : a ^ (Nat.gcd 3 (Fintype.card K - 1)) = 1 := pow_gcd_eq_one.mpr ⟨h3, hq⟩
  rw [hgcd, pow_one] at h1
  rw [h1] at h
  have h2 : (2 : K) = 0 := two_zero
  have : (1 : K) = 0 := by linear_combination h - h2
  exact one_ne_zero this

theorem card_bad [DecidableEq K] (a : K) (h0 : a ≠ 0) (h1 : a ≠ 1) (h3 : a ^ 2 + a + 1 ≠ 0) :
    (Bad a).card = 8 := by
  haveI := charTwo (K := K)
  unfold Bad
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  all_goals grind

theorem iota_eq (t : K × K × K) : iota t = fun i => t.1 * ![1, t.2.1, t.2.2, t.2.1 * t.2.2] i := by
  funext i
  fin_cases i <;> simp [iota, mul_assoc]

theorem X2_eq [Fintype K] [DecidableEq K] : X2 (K := K) = (T3 (K := K)).image iota := by
  ext m
  simp only [X2, T3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨r, hm⟩
    have h0 : m 0 ≠ 0 := by
      intro h0
      have := hm ![1, 0, 0, 0] (by simp [Fin.sum_univ_four, h0])
      have := congr_fun this 0
      simp at this
    have he : iota (m 0, m 1 / m 0, m 2 / m 0) = m := by
      funext i
      fin_cases i
      · rfl
      · show m 0 * (m 1 / m 0) = m 1
        field_simp
      · show m 0 * (m 2 / m 0) = m 2
        field_simp
      · show m 0 * (m 1 / m 0) * (m 2 / m 0) = m 3
        unfold R1 at r
        have e : m 0 * (m 1 / m 0) = m 1 := by field_simp
        rw [e, mul_div_assoc', div_eq_iff h0, ← r]
        ring
    refine ⟨m 0, m 1 / m 0, m 2 / m 0, ⟨h0, ?_⟩, he⟩
    rw [← he, iota_eq, ind_scale _ h0, ind_iff] at hm
    exact hm
  · rintro ⟨x, a, b, ⟨hx, hab⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show x * (x * a * b) = x * a * (x * b)
      ring
    · rw [iota_eq, ind_scale _ hx, ind_iff]
      exact hab

theorem card_T3 [Fintype K] [DecidableEq K] (k : ℕ) (hk : Fintype.card K = 2 ^ k)
    (hodd : k % 2 = 1) :
    (T3 (K := K)).card = (Fintype.card K - 1) * ((Fintype.card K - 2) * (Fintype.card K - 8)) := by
  unfold T3
  refine (card_prod_filter (fun x : K => x ≠ 0)
    (fun (_ : K) (ab : K × K) => (ab.1 ≠ 0 ∧ ab.1 ≠ 1) ∧ ab.2 ∉ Bad ab.1)).trans ?_
  have hin : (Finset.univ.filter (fun ab : K × K => (ab.1 ≠ 0 ∧ ab.1 ≠ 1) ∧ ab.2 ∉ Bad ab.1)).card =
      (Fintype.card K - 2) * (Fintype.card K - 8) := by
    refine (card_prod_filter (fun a : K => a ≠ 0 ∧ a ≠ 1) (fun a b => b ∉ Bad a)).trans ?_
    have h1 : ∀ a ∈ Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1),
        (Finset.univ.filter (fun b => b ∉ Bad a)).card = Fintype.card K - 8 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have : Finset.univ.filter (fun b => b ∉ Bad a) = (Bad a)ᶜ := by
        ext b; simp
      rw [this, Finset.card_compl, card_bad a ha.1 ha.2 (no_cube k hk hodd a)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have : Finset.univ.filter (fun a : K => a ≠ 0 ∧ a ≠ 1) = ({0, 1} : Finset K)ᶜ := by
      ext a; simp
    rw [this, Finset.card_compl, Finset.card_pair zero_ne_one]
  have h1 : ∀ x ∈ Finset.univ.filter (fun x : K => x ≠ 0),
      (Finset.univ.filter (fun ab : K × K => (ab.1 ≠ 0 ∧ ab.1 ≠ 1) ∧ ab.2 ∉ Bad ab.1)).card =
        (Fintype.card K - 2) * (Fintype.card K - 8) := fun _ _ => hin
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
  have : Finset.univ.filter (fun a : K => a ≠ 0) = Finset.univ.erase 0 := by
    ext a; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem card_X2 [Fintype K] [DecidableEq K] (k : ℕ) (hk : Fintype.card K = 2 ^ k)
    (hodd : k % 2 = 1) :
    (X2 (K := K)).card = (Fintype.card K - 1) * ((Fintype.card K - 2) * (Fintype.card K - 8)) := by
  rw [X2_eq, Finset.card_image_of_injOn, card_T3 k hk hodd]
  rintro ⟨x, a, b⟩ hx ⟨x', a', b'⟩ _ he
  simp only [T3, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
  have e0 := congr_fun he 0
  have e1 := congr_fun he 1
  have e2 := congr_fun he 2
  simp only [iota, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons] at e0 e1 e2
  subst e0
  have ha : a = a' := mul_left_cancel₀ hx.1 e1
  have hb : b = b' := mul_left_cancel₀ hx.1 e2
  rw [ha, hb]

theorem fiber2 [Fintype K] [DecidableEq K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    (m : Fin 4 → K) (hm : m ∈ X2) : (X2.filter (fun m' => Aset g m' = Aset g m)).card = 12 := by
  have hm' : R1 m ∧ Ind m := by simpa [X2] using hm
  have : X2.filter (fun m' => Aset g m' = Aset g m) = Finset.univ.image (fun t => cm (Cm t) m) := by
    ext m'
    simp only [X2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨r', i'⟩, he⟩
      obtain ⟨t, ht⟩ := rigid g hg m m' hm'.2 i' hm'.1 r'
        (fun w => by rw [← mem_Aset, ← mem_Aset, he])
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨i1, r1, hs⟩ := good_cm g m hm'.2 hm'.1 t
      refine ⟨⟨r1, i1⟩, ?_⟩
      ext w
      rw [mem_Aset, mem_Aset, hs]
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro t t' h
    exact ff_inj t t' (cm_inj _ _ m hm'.2 h)

def IsMaxY [Fintype K] (g : K →ₗ[F] F) (Y : Finset K) : Prop :=
  (∃ m, R1 m ∧ Y = Aset g m) ∧ ∀ m, R1 m → Y ⊆ Aset g m → Y = Aset g m

theorem ismax_iff [Fintype K] [DecidableEq K] [FiniteDimensional F K] (hK : 2 < Fintype.card K)
    (g : K →ₗ[F] F) (hg : g ≠ 0) (Y : Finset K) :
    IsMaxY g Y ↔ (∃ p ∈ X1, Y = TI g p) ∨ (∃ m ∈ X2, Y = Aset g m) := by
  constructor
  · rintro ⟨⟨m, r, rfl⟩, hmax⟩
    by_cases hi : Ind m
    · right
      exact ⟨m, by simp [X2, r, hi], rfl⟩
    · left
      obtain ⟨γ1, γ2, g1, g2, g12, hsub⟩ := dep_case hK g m hi
      obtain ⟨m0, r0, h0⟩ := ti_ach g γ1 γ2 g1
      have e : Aset g m0 = TI g (γ1, γ2) := by
        ext w; rw [mem_Aset, mem_TI, h0]
      refine ⟨(γ1, γ2), by simp [X1, g1, g2, g12], ?_⟩
      rw [← e]
      apply hmax m0 r0
      intro w hw
      rw [mem_Aset] at hw ⊢
      exact (h0 w).mpr (hsub w hw)
  · rintro (⟨p, hp, rfl⟩ | ⟨m, hm, rfl⟩)
    · simp only [X1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hp1, hp2, hp12⟩ := hp
      obtain ⟨m0, r0, h0⟩ := ti_ach g p.1 p.2 hp1
      have e : Aset g m0 = TI g p := by
        ext w; rw [mem_Aset, mem_TI, h0]
      refine ⟨⟨m0, r0, e.symm⟩, fun m r hsub => ?_⟩
      by_cases hi : Ind m
      · exact (ti_not_sub g hg m hi p.1 p.2 hp1
          (fun w hw => (mem_Aset g m w).mp (hsub ((mem_TI g p w).mpr hw)))).elim
      · obtain ⟨γ1, γ2, g1, g2, g12, hs2⟩ := dep_case hK g m hi
        have hsub2 : Aset g m ⊆ TI g (γ1, γ2) := by
          intro w hw
          rw [mem_Aset] at hw
          rw [mem_TI]
          exact hs2 w hw
        obtain ⟨s1, s2⟩ := ti_sub_imp g hg (γ1, γ2) p hp1 hp2 (hsub.trans hsub2)
        have he := ti_eq_of g (γ1, γ2) p g1 g2 g12 s1 s2 hp12
        exact Finset.Subset.antisymm hsub (he ▸ hsub2)
    · have hm' : R1 m ∧ Ind m := by simpa [X2] using hm
      refine ⟨⟨m, hm'.1, rfl⟩, fun m' r' hsub => ?_⟩
      by_cases hi : Ind m'
      · apply Finset.eq_of_subset_of_card_le hsub
        have c1 := card_A g hg m hm'.2
        have c2 := card_A g hg m' hi
        omega
      · obtain ⟨γ1, γ2, g1, g2, g12, hs2⟩ := dep_case hK g m' hi
        obtain ⟨w, hw1, hw2, hw3⟩ := meets g hg m hm'.2 γ1 γ2
        have := hs2 w ((mem_Aset g m' w).mp (hsub ((mem_Aset g m w).mpr hw3)))
        tauto

theorem count_max [Fintype K] [DecidableEq K] [FiniteDimensional F K] (hK : 2 < Fintype.card K)
    (g : K →ₗ[F] F) (hg : g ≠ 0) [DecidablePred (IsMaxY g)] :
    12 * (Finset.univ.filter (IsMaxY g)).card = 2 * (X1 (K := K)).card + (X2 (K := K)).card := by
  have hU : Finset.univ.filter (IsMaxY g) = X1.image (TI g) ∪ X2.image (Aset g) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      ismax_iff hK g hg]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
  have hD : Disjoint (X1.image (TI g)) (X2.image (Aset g)) := by
    rw [Finset.disjoint_left]
    intro Y h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp h2
    have hm' : R1 m ∧ Ind m := by simpa [X2] using hm
    simp only [X1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ti_not_sub g hg m hm'.2 p.1 p.2 hp.1
      (fun w hw => (mem_Aset g m w).mp (he ▸ (mem_TI g p w).mpr hw))
  rw [hU, Finset.card_union_of_disjoint hD]
  have f1 := fiber_count X1 (TI g) 6 (fun p hp => fiber1 g hg p hp)
  have f2 := fiber_count X2 (Aset g) 12 (fun m hm => fiber2 g hg m hm)
  omega

end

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

theorem ms_one (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum H U ≠ 0) ↔
      sv ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] = 1 := by
  have hU : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = Finset.univ := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      simp only [Finset.mem_univ, iff_true]
      rwa [Subsingleton.elim y x]
    · rintro rfl; exact Finset.univ_nonempty
  have hc := compress H Finset.univ
  have hr : restr H ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 2))) = H := by
    funext i j
    unfold restr
    rw [if_pos (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
  rw [hr, Finset.powerset_univ] at hc
  have hpw : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  rw [hpw, Finset.sum_pair (by decide), minorSum_empty] at hc
  let e : Fin 2 ≃ Fin 1 × Fin 2 :=
    { toFun := fun p => (0, p)
      invFun := fun x => x.2
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨a, b⟩
        simp [Subsingleton.elim a 0] }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two] at hc
  have h00 : (Matrix.submatrix (1 + H) e e) 0 0 = 1 + H (0, 0) (0, 0) := by
    simp [e]
  have h01 : (Matrix.submatrix (1 + H) e e) 0 1 = H (0, 0) (0, 1) := by
    simp [e]
  have h10 : (Matrix.submatrix (1 + H) e e) 1 0 = H (0, 1) (0, 0) := by
    simp [e]
  have h11 : (Matrix.submatrix (1 + H) e e) 1 1 = 1 + H (0, 1) (0, 1) := by
    simp [e]
  rw [h00, h01, h10, h11] at hc
  have key := ff_ms _ _ _ _ _ hc.symm
  constructor
  · rintro ⟨U, hU', hne⟩
    rw [(hU U).mp hU'] at hne
    exact key.mp hne
  · intro h
    exact ⟨Finset.univ, Finset.univ_nonempty, key.mpr h⟩

section
variable {K : Type} [Field K] [Algebra F K]

theorem real (m : Fin 4 → K) (r : R1 m) : ∃ l0 l1 u0 u1 : K,
    m 0 = l0 * u0 ∧ m 1 = l0 * u1 ∧ m 2 = l1 * u0 ∧ m 3 = l1 * u1 := by
  unfold R1 at r
  by_cases h0 : m 0 = 0
  · have h12 : m 1 * m 2 = 0 := by rw [← r, h0, zero_mul]
    rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, 1, m 2, m 3, by simp [h0], by simp [h1], by simp, by simp⟩
    · exact ⟨m 1, m 3, 0, 1, by simp [h0], by simp, by simp [h2], by simp⟩
  · refine ⟨1, m 2 / m 0, m 0, m 1, by simp, by simp, ?_, ?_⟩
    · field_simp
    · rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm (m 3), r]
      ring

def Sv (g : K →ₗ[F] F) (Z : Finset K) : Prop := ∃ m, R1 m ∧ ∀ z ∈ Z, sv (Lf g m z⁻¹) = 1

theorem rhs_iff [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0) (Z : Finset K) :
    (∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Z,
        ∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0) ↔
      Sv g Z := by
  constructor
  · rintro ⟨u, f, h⟩
    obtain ⟨l0, hl0⟩ := dual_rep g hg (f (0, 0))
    obtain ⟨l1, hl1⟩ := dual_rep g hg (f (0, 1))
    refine ⟨![l0 * u (0, 0), l0 * u (0, 1), l1 * u (0, 0), l1 * u (0, 1)], ?_, fun z hz => ?_⟩
    · show l0 * u (0, 0) * (l1 * u (0, 1)) = l0 * u (0, 1) * (l1 * u (0, 0))
      ring
    · have := (ms_one _).mp (h z hz)
      convert this using 2
      funext i
      fin_cases i
      · show g (l0 * u (0, 0) * z⁻¹) = f (0, 0) (z⁻¹ * u (0, 0))
        rw [hl0]; congr 1; ring
      · show g (l0 * u (0, 1) * z⁻¹) = f (0, 0) (z⁻¹ * u (0, 1))
        rw [hl0]; congr 1; ring
      · show g (l1 * u (0, 0) * z⁻¹) = f (0, 1) (z⁻¹ * u (0, 0))
        rw [hl1]; congr 1; ring
      · show g (l1 * u (0, 1) * z⁻¹) = f (0, 1) (z⁻¹ * u (0, 1))
        rw [hl1]; congr 1; ring
  · rintro ⟨m, r, h⟩
    obtain ⟨l0, l1, u0, u1, e0, e1, e2, e3⟩ := real m r
    refine ⟨fun j => ![u0, u1] j.2, fun i => g ∘ₗ LinearMap.mulLeft F (![l0, l1] i.2),
      fun z hz => ?_⟩
    apply (ms_one _).mpr
    have := h z hz
    convert this using 2
    funext i
    fin_cases i
    · show g (l0 * (z⁻¹ * u0)) = g (m 0 * z⁻¹)
      rw [e0]; congr 1; ring
    · show g (l0 * (z⁻¹ * u1)) = g (m 1 * z⁻¹)
      rw [e1]; congr 1; ring
    · show g (l1 * (z⁻¹ * u0)) = g (m 2 * z⁻¹)
      rw [e2]; congr 1; ring
    · show g (l1 * (z⁻¹ * u1)) = g (m 3 * z⁻¹)
      rw [e3]; congr 1; ring

theorem zero_notin [Fintype K] (g : K →ₗ[F] F) (m : Fin 4 → K) : (0 : K) ∉ Aset g m := by
  rw [mem_Aset, map_zero]
  decide

theorem max_iff [Fintype K] [DecidableEq K] (g : K →ₗ[F] F) (Z : Finset K) :
    ((0 : K) ∉ Z ∧ Sv g Z ∧ ∀ z : K, z ≠ 0 → z ∉ Z → ¬ Sv g (insert z Z)) ↔
      IsMaxY g (Z.image (fun z => z⁻¹)) := by
  have memY : ∀ y, y ∈ Z.image (fun z => z⁻¹) ↔ y⁻¹ ∈ Z := by
    intro y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [inv_inv]
    · intro h; exact ⟨y⁻¹, h, inv_inv y⟩
  have sub : ∀ m, (∀ z ∈ Z, sv (Lf g m z⁻¹) = 1) ↔ Z.image (fun z => z⁻¹) ⊆ Aset g m := by
    intro m
    constructor
    · intro h y hy
      rw [memY] at hy
      rw [mem_Aset]
      have := h _ hy
      rwa [inv_inv] at this
    · intro h z hz
      rw [← mem_Aset]
      apply h
      rw [memY, inv_inv]; exact hz
  constructor
  · rintro ⟨h0, ⟨m, r, hm⟩, hins⟩
    have key : ∀ m', R1 m' → Z.image (fun z => z⁻¹) ⊆ Aset g m' →
        Z.image (fun z => z⁻¹) = Aset g m' := by
      intro m' r' hs
      apply Finset.Subset.antisymm hs
      intro w hw
      by_contra hwn
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact zero_notin g m' hw
      apply hins w⁻¹ (inv_ne_zero hw0)
      · intro hz
        apply hwn
        rw [memY]; exact hz
      · refine ⟨m', r', fun z hz => ?_⟩
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · rw [inv_inv, ← mem_Aset]; exact hw
        · exact (sub m').mpr hs z hz
    exact ⟨⟨m, r, key m r ((sub m).mp hm)⟩, key⟩
  · rintro ⟨⟨m, r, hm⟩, hmax⟩
    refine ⟨?_, ⟨m, r, (sub m).mpr hm.le⟩, ?_⟩
    · intro h0
      apply zero_notin g m
      rw [← hm, memY, inv_zero]; exact h0
    · rintro z hz0 hzZ ⟨m', r', hm'⟩
      have hs : Z.image (fun z => z⁻¹) ⊆ Aset g m' := by
        apply (sub m').mp
        intro z' hz'
        exact hm' z' (Finset.mem_insert_of_mem hz')
      have he := hmax m' r' hs
      apply hzZ
      have : z⁻¹ ∈ Aset g m' := by
        rw [mem_Aset]; exact hm' z (Finset.mem_insert_self z Z)
      rw [← he, memY, inv_inv] at this
      exact this

end

end PEqualNP.Outside.L_meta_59388

theorem PEqualNP.Outside.L_meta_59388 : (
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
  3 ≤ k → k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      let maximal := fun (Z : Finset K) =>
        (0 : K) ∉ Z ∧ serves basis bit Z ∧
          ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
      let q : ℕ := 2^k
      12 * Nat.card {Z : Finset K // maximal Z} = (q-1)*(q-2)*(q-6)
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hk3 hodd basis bit hbit maximal q
  classical
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
  have hq8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  have hK : 2 < Fintype.card K := by omega
  have hserves : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves basis bit Y ↔ PEqualNP.Outside.L_meta_59388.Sv bit Y) := by
    intro Y hY
    exact (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y hY).trans
      (PEqualNP.Outside.L_meta_59388.rhs_iff bit hbit Y)
  have hmax : ∀ Z : Finset K, maximal Z ↔
      PEqualNP.Outside.L_meta_59388.IsMaxY bit (Z.image (fun z => z⁻¹)) := by
    intro Z
    rw [← PEqualNP.Outside.L_meta_59388.max_iff]
    constructor
    · rintro ⟨h0, hs, hins⟩
      refine ⟨h0, (hserves Z h0).mp hs, fun z hz hzZ hs' => hins z hz hzZ ?_⟩
      have : (0 : K) ∉ insert z Z := by
        rw [Finset.mem_insert, not_or]; exact ⟨fun h => hz h.symm, h0⟩
      exact (hserves _ this).mpr hs'
    · rintro ⟨h0, hs, hins⟩
      refine ⟨h0, (hserves Z h0).mpr hs, fun z hz hzZ hs' => hins z hz hzZ ?_⟩
      have : (0 : K) ∉ insert z Z := by
        rw [Finset.mem_insert, not_or]; exact ⟨fun h => hz h.symm, h0⟩
      exact (hserves _ this).mp hs'
  let e : Finset K ≃ Finset K :=
    { toFun := fun Z => Z.image (fun z => z⁻¹)
      invFun := fun Z => Z.image (fun z => z⁻¹)
      left_inv := fun Z => by
        simp only [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := Z)]
        congr 1
        funext z
        simp
      right_inv := fun Z => by
        simp only [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := Z)]
        congr 1
        funext z
        simp }
  have hN : Nat.card {Z : Finset K // maximal Z} =
      Nat.card {Y : Finset K // PEqualNP.Outside.L_meta_59388.IsMaxY bit Y} :=
    Nat.card_congr (Equiv.subtypeEquiv e (fun Z => hmax Z))
  rw [hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc := PEqualNP.Outside.L_meta_59388.count_max hK bit hbit
  rw [PEqualNP.Outside.L_meta_59388.card_X1, PEqualNP.Outside.L_meta_59388.card_X2 k hcard hodd,
    hcard] at hc
  show _ = (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 6)
  have h6 : 2 ^ k - 6 = (2 ^ k - 8) + 2 := by omega
  rw [h6]
  convert hc using 1
  ring
