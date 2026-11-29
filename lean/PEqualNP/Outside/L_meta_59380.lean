import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59380

abbrev F := ZMod 2

def sv (x : Fin 4 → F) : F := x 0 + x 3 + x 0 * x 3 + x 1 * x 2
def Bv (x y : Fin 4 → F) : F := x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1

theorem ff_ms : ∀ a b c d t : F, 1 + t = (1 + a) * (1 + d) - b * c → (t ≠ 0 ↔ sv ![a, b, c, d] = 1) := by
  decide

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

def R1 (m : Fin 4 → K) : Prop := m 0 * m 3 = m 1 * m 2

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

end
section
variable {K : Type} [Field K] [Algebra F K]

theorem two_zero : (2 : K) = 0 := by
  have h : (2 : K) = algebraMap F K 2 := (map_ofNat (algebraMap F K) 2).symm
  rw [h, show (2 : F) = 0 by decide, map_zero]

theorem f_two : (2 : F) = 0 := by decide

theorem sv_add (x y : Fin 4 → F) : sv (x + y) = sv x + sv y + Bv x y := by
  simp only [sv, Bv, Pi.add_apply]
  ring

theorem Bv_add_left (x y z : Fin 4 → F) : Bv (x + y) z = Bv x z + Bv y z := by
  simp only [Bv, Pi.add_apply]
  ring

theorem Bv_add_right (x y z : Fin 4 → F) : Bv x (y + z) = Bv x y + Bv x z := by
  simp only [Bv, Pi.add_apply]
  ring

theorem Bv_zero_right (x : Fin 4 → F) : Bv x 0 = 0 := by
  simp [Bv]

theorem Bv_smul (c c' : F) (x y : Fin 4 → F) : Bv (c • x) (c' • y) = c * c' * Bv x y := by
  simp only [Bv, Pi.smul_apply, smul_eq_mul]
  ring

theorem sv_smul : ∀ (c : F) (x : Fin 4 → F), sv (c • x) = c * sv x := by decide

theorem sv_zero : sv 0 = 0 := by decide

theorem sv_triple (x y z : Fin 4 → F) :
    sv (x + y + z) = sv (x + y) + sv (x + z) + sv (y + z) + sv x + sv y + sv z := by
  rw [sv_add (x + y) z, sv_add x z, sv_add y z, Bv_add_left]
  linear_combination (-(sv x + sv y + sv z)) * f_two

theorem Bv_sum {ι : Type} (u : Fin 4 → F) (s : Finset ι) (w : ι → Fin 4 → F) :
    Bv u (∑ a ∈ s, w a) = ∑ a ∈ s, Bv u (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bv_zero_right]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Bv_add_right, ih]

theorem pi_surj [FiniteDimensional F K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (K →ₗ[F] F))
    (h : ∀ c : ι → F, (∀ u, ∑ i, c i * φ i u = 0) → c = 0) :
    Function.Surjective (LinearMap.pi φ) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have hc : (fun i => f (fun j => if i = j then 1 else 0)) = 0 := by
    apply h
    intro u
    have hu : f (LinearMap.pi φ u) = 0 := hf ⟨u, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ f] at hu
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hu
    simp only [LinearMap.pi_apply, smul_eq_mul]
    ring
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ f]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun hc i
  simp only [Pi.zero_apply] at this
  rw [this, smul_zero]

theorem lift [Fintype K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → K) (hb : LinearIndependent F b)
    (hcard : 2 * Fintype.card ι ≤ Module.finrank F K)
    (c : Fin 4 → ι → F) : ∃ m : Fin 4 → K, R1 m ∧ ∀ j i, g (m j * b i) = c j i := by
  classical
  have hli := Fintype.linearIndependent_iff.mp hb
  let comb : (ι → F) → K := fun s => ∑ i, s i • b i
  have comb_ne : ∀ s, s ≠ 0 → comb s ≠ 0 := by
    intro s hs he
    apply hs
    funext i
    exact hli s he i
  have hcK : Fintype.card K = 2 ^ Module.finrank F K := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card]
  have hcI : Fintype.card (ι → F) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card]
  let bad : Finset K := ((Finset.univ.filter (fun s : ι → F => s ≠ 0)) ×ˢ
    (Finset.univ : Finset (ι → F))).image (fun p => comb p.2 / comb p.1)
  have hbad : bad.card < (Finset.univ : Finset K).card := by
    have h1 : bad.card ≤ (2 ^ Fintype.card ι - 1) * 2 ^ Fintype.card ι := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_product, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcI]
    have h2 : (2 ^ Fintype.card ι - 1) * 2 ^ Fintype.card ι < 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
      have hp : 0 < 2 ^ Fintype.card ι := by positivity
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have h3 : 2 ^ Fintype.card ι * 2 ^ Fintype.card ι ≤ 2 ^ Module.finrank F K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Finset.card_univ, hcK]
    omega
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have good : ∀ s s' : ι → F, ρ * comb s + comb s' = 0 → s = 0 ∧ s' = 0 := by
    intro s s' he
    by_cases hs : s = 0
    · refine ⟨hs, ?_⟩
      by_contra hs'
      apply comb_ne s' hs'
      have : comb s = 0 := by simp [comb, hs]
      rw [this, mul_zero, zero_add] at he
      exact he
    · exfalso
      apply hρ
      refine Finset.mem_image.mpr ⟨(s, s'), ?_, ?_⟩
      · simp [hs]
      · have hne := comb_ne s hs
        show comb s' / comb s = ρ
        rw [div_eq_iff hne]
        linear_combination he - (ρ * comb s) * (two_zero (K := K))
  let φ : ι ⊕ ι → (K →ₗ[F] F) := Sum.elim (fun i => g ∘ₗ LinearMap.mulLeft F (ρ * b i))
    (fun i => g ∘ₗ LinearMap.mulLeft F (b i))
  have hφ : ∀ c : ι ⊕ ι → F, (∀ u, ∑ i, c i * φ i u = 0) → c = 0 := by
    intro c hc
    have hz : ρ * comb (fun i => c (Sum.inl i)) + comb (fun i => c (Sum.inr i)) = 0 := by
      apply nondeg g hg
      intro u
      have := hc u
      rw [Fintype.sum_sum_type] at this
      rw [← this]
      simp only [comb, φ, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, add_mul, Finset.mul_sum, Finset.sum_mul, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
    obtain ⟨h1, h2⟩ := good _ _ hz
    funext x
    rcases x with i | i
    · exact congrFun h1 i
    · exact congrFun h2 i
  have hs := pi_surj φ hφ
  obtain ⟨u0, hu0⟩ := hs (Sum.elim (c 0) (c 2))
  obtain ⟨u1, hu1⟩ := hs (Sum.elim (c 1) (c 3))
  refine ⟨![ρ * u0, ρ * u1, u0, u1], ?_, ?_⟩
  · show ρ * u0 * u1 = ρ * u1 * u0
    ring
  · have e0 := fun i => congrFun hu0 (Sum.inl i)
    have e2 := fun i => congrFun hu0 (Sum.inr i)
    have e1 := fun i => congrFun hu1 (Sum.inl i)
    have e3 := fun i => congrFun hu1 (Sum.inr i)
    simp only [LinearMap.pi_apply, φ, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] at e0 e1 e2 e3
    intro j i
    fin_cases j
    · show g (ρ * u0 * b i) = c 0 i
      rw [← e0 i]; congr 1; ring
    · show g (ρ * u1 * b i) = c 1 i
      rw [← e1 i]; congr 1; ring
    · show g (u0 * b i) = c 2 i
      rw [← e2 i]; congr 1; ring
    · show g (u1 * b i) = c 3 i
      rw [← e3 i]; congr 1; ring

end
section
variable {K : Type} [Field K] [Algebra F K]

def Sw (g : K →ₗ[F] F) (Y : Finset K) : Prop := ∃ m, R1 m ∧ ∀ y ∈ Y, sv (Lf g m y) = 1

theorem Sv_image [DecidableEq K] (g : K →ₗ[F] F) (Y : Finset K) :
    Sv g (Y.image (fun z => z⁻¹)) ↔ Sw g Y := by
  constructor
  · rintro ⟨m, r, h⟩
    refine ⟨m, r, fun y hy => ?_⟩
    have := h y⁻¹ (Finset.mem_image_of_mem _ hy)
    rwa [inv_inv] at this
  · rintro ⟨m, r, h⟩
    refine ⟨m, r, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [inv_inv]
    exact h y hy

theorem Lf_add (g : K →ₗ[F] F) (m : Fin 4 → K) (x y : K) :
    Lf g m (x + y) = Lf g m x + Lf g m y :=
  map_add _ x y

def vecA (P R : F) : Fin 4 → F := ![0, P, R, 0]

theorem e_q : ∀ P R : F, sv (vecA P R) = P * R := by decide
theorem e_f : ∀ P R : F, sv (![1, 0, 0, 0] + vecA P R) = 1 + P * R := by decide
theorem e_g : ∀ P R : F, sv (![0, 0, 0, 1] + vecA P R) = 1 + P * R := by decide
theorem e_fg : ∀ P R : F, sv (![1, 0, 0, 0] + ![0, 0, 0, 1] + vecA P R) = 1 + P * R := by decide
theorem e_1 : sv ![1, 0, 0, 0] = 1 := by decide
theorem e_2 : sv ![0, 0, 0, 1] = 1 := by decide
theorem e_12 : sv (![1, 0, 0, 0] + ![0, 0, 0, 1]) = 1 := by decide

theorem lower [Fintype K] [DecidableEq K] [FiniteDimensional F K] (g : K →ₗ[F] F) (hg : g ≠ 0)
    (r : ℕ) (b : (Fin 2 × Fin r) ⊕ Fin 2 → K) (hb : LinearIndependent F b)
    (hcard : 2 * (2 * r + 2) ≤ Module.finrank F K) (v : Fin r × Fin r → Bool) :
    let p : Fin r × Fin r → K := fun ab => b (Sum.inl (0, ab.1)) + b (Sum.inl (1, ab.2))
    (∀ i, p i ≠ 0) ∧ ∃ Y : Finset K, (0 : K) ∉ Y ∧ Sw g Y ∧ (∀ i, p i ∉ Y) ∧
      ∀ i, (Sw g (insert (p i) Y) ↔ v i = true) := by
  intro p
  classical
  have hcI : 2 * Fintype.card ((Fin 2 × Fin r) ⊕ Fin 2) ≤ Module.finrank F K := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let f := b (Sum.inr 0)
  let f' := b (Sum.inr 1)
  let tab := fun (A B : Fin r → F) (x : (Fin 2 × Fin r) ⊕ Fin 2) =>
    Sum.elim (fun et : Fin 2 × Fin r => if et.1 = 0 then vecA (A et.2) 0 else vecA 0 (B et.2))
      (fun e : Fin 2 => if e = 0 then (![1, 0, 0, 0] : Fin 4 → F) else ![0, 0, 0, 1]) x
  have pen : ∀ A B : Fin r → F, ∃ m : Fin 4 → K, R1 m ∧ ∀ j x, g (m j * b x) = tab A B x j :=
    fun A B => lift g hg b hb hcI (fun j x => tab A B x j)
  choose M hMr hMv using pen
  have hLb : ∀ (A B : Fin r → F) x, Lf g (M A B) (b x) = tab A B x := by
    intro A B x
    funext j
    rw [Lf_apply]
    exact hMv A B j x
  have hLp : ∀ (A B : Fin r → F) (i : Fin r × Fin r), Lf g (M A B) (p i) =
      vecA (A i.1) (B i.2) := by
    intro A B i
    rw [Lf_add, hLb, hLb]
    funext j
    fin_cases j <;> simp [tab, vecA]
  have hLf : ∀ (A B : Fin r → F), Lf g (M A B) f = ![1, 0, 0, 0] := by
    intro A B
    rw [hLb]
    simp [tab]
  have hLg : ∀ (A B : Fin r → F), Lf g (M A B) f' = ![0, 0, 0, 1] := by
    intro A B
    rw [hLb]
    simp [tab]
  let Y : Finset K := ({f, f', f + f'} : Finset K) ∪
    (Finset.univ.filter (fun i => v i = false)).biUnion
      (fun i => ({p i + f, p i + f', p i + f + f'} : Finset K))
  have memY : ∀ y, y ∈ Y ↔ (y = f ∨ y = f' ∨ y = f + f') ∨
      ∃ i, v i = false ∧ (y = p i + f ∨ y = p i + f' ∨ y = p i + f + f') := by
    intro y
    simp only [Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hpen : ∀ (A B : Fin r → F), (∀ i, v i = false → A i.1 * B i.2 = 0) →
      ∀ y ∈ Y, sv (Lf g (M A B) y) = 1 := by
    intro A B hAB y hy
    rcases (memY y).mp hy with (rfl | rfl | rfl) | ⟨i, hi, rfl | rfl | rfl⟩
    · rw [hLf]; exact e_1
    · rw [hLg]; exact e_2
    · rw [Lf_add, hLf, hLg]; exact e_12
    · rw [Lf_add, hLp, hLf, add_comm, e_f, hAB i hi, add_zero]
    · rw [Lf_add, hLp, hLg, add_comm, e_g, hAB i hi, add_zero]
    · rw [Lf_add, Lf_add, hLp, hLf, hLg]
      have : vecA (A i.1) (B i.2) + ![1, 0, 0, 0] + ![0, 0, 0, 1] =
          ![1, 0, 0, 0] + ![0, 0, 0, 1] + vecA (A i.1) (B i.2) := by abel
      rw [this, e_fg, hAB i hi, add_zero]
  let tab2 := fun (j : Fin 4) (x : (Fin 2 × Fin r) ⊕ Fin 2) =>
    if j = 0 then Sum.elim (fun et : Fin 2 × Fin r => if et.1 = 0 then (1 : F) else 0) (fun _ => 0) x
    else if j = 1 then Sum.elim (fun _ => (0 : F)) (fun e : Fin 2 => if e = 0 then 1 else 0) x
    else Sum.elim (fun _ => (0 : F)) (fun e : Fin 2 => if e = 0 then 0 else 1) x
  obtain ⟨m0, -, hm0⟩ := lift g hg b hb hcI tab2
  have l1p : ∀ i, g (m0 1 * p i) = 0 := by
    intro i
    rw [mul_add, map_add, hm0, hm0]
    simp [tab2]
  have l2p : ∀ i, g (m0 2 * p i) = 0 := by
    intro i
    rw [mul_add, map_add, hm0, hm0]
    simp [tab2]
  have l1f : g (m0 1 * f) = 1 := by rw [hm0]; simp [tab2]
  have l2f : g (m0 2 * f) = 0 := by rw [hm0]; simp [tab2]
  have l1g : g (m0 1 * f') = 0 := by rw [hm0]; simp [tab2]
  have l2g : g (m0 2 * f') = 1 := by rw [hm0]; simp [tab2]
  have hY12 : ∀ y ∈ Y, g (m0 1 * y) ≠ 0 ∨ g (m0 2 * y) ≠ 0 := by
    intro y hy
    rcases (memY y).mp hy with (rfl | rfl | rfl) | ⟨i, hi, rfl | rfl | rfl⟩ <;>
      simp only [mul_add, map_add, l1p, l2p, l1f, l2f, l1g, l2g] <;> decide
  refine ⟨fun i h => ?_, Y, fun h0 => ?_, ⟨M 0 0, hMr 0 0, hpen 0 0 (fun i _ => by simp)⟩,
    fun i hi => ?_, fun i => ?_⟩
  · have hpi : p i = 0 := h
    have : g (m0 0 * p i) = 0 := by rw [hpi, mul_zero, map_zero]
    rw [show p i = b (Sum.inl (0, i.1)) + b (Sum.inl (1, i.2)) from rfl, mul_add, map_add,
      hm0, hm0] at this
    simp [tab2] at this
  · have := hY12 0 h0
    simp at this
  · have := hY12 (p i) hi
    rw [l1p, l2p] at this
    simp at this
  · constructor
    · intro hS
      by_contra hv
      have hvf : v i = false := by simpa using hv
      obtain ⟨m, _, hm⟩ := hS
      have hin : ∀ y ∈ Y, sv (Lf g m y) = 1 := fun y hy => hm y (Finset.mem_insert_of_mem hy)
      have hpi := hm (p i) (Finset.mem_insert_self _ _)
      have h1 := hin f ((memY f).mpr (Or.inl (Or.inl rfl)))
      have h2 := hin f' ((memY f').mpr (Or.inl (Or.inr (Or.inl rfl))))
      have h12 := hin (f + f') ((memY _).mpr (Or.inl (Or.inr (Or.inr rfl))))
      have h3 := hin (p i + f) ((memY _).mpr (Or.inr ⟨i, hvf, Or.inl rfl⟩))
      have h4 := hin (p i + f') ((memY _).mpr (Or.inr ⟨i, hvf, Or.inr (Or.inl rfl)⟩))
      have h5 := hin (p i + f + f') ((memY _).mpr (Or.inr ⟨i, hvf, Or.inr (Or.inr rfl)⟩))
      have e : f + f' + (p i + f + f') = p i := by
        linear_combination (f + f') * (two_zero (K := K))
      have e2 : f + (p i + f + f') = p i + f' := by
        linear_combination f * (two_zero (K := K))
      have e3 : f' + (p i + f + f') = p i + f := by
        linear_combination f' * (two_zero (K := K))
      have t := sv_triple (Lf g m f) (Lf g m f') (Lf g m (p i + f + f'))
      rw [← Lf_add, ← Lf_add, ← Lf_add, ← Lf_add, e, e2, e3, hpi, h1, h2, h12, h3, h4, h5] at t
      exact absurd t (by decide)
    · intro hv
      let A : Fin r → F := fun a => if a = i.1 then 1 else 0
      let B : Fin r → F := fun a => if a = i.2 then 1 else 0
      have hAB : ∀ j, A j.1 * B j.2 = if j = i then 1 else 0 := by
        intro j
        simp only [A, B]
        by_cases h1 : j.1 = i.1 <;> by_cases h2 : j.2 = i.2
        · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), mul_one]
        · rw [if_neg h2, if_neg (fun h : j = i => h2 (congrArg Prod.snd h)), mul_zero]
        · rw [if_neg h1, if_neg (fun h : j = i => h1 (congrArg Prod.fst h)), zero_mul]
        · rw [if_neg h1, if_neg (fun h : j = i => h1 (congrArg Prod.fst h)), zero_mul]
      refine ⟨M A B, hMr A B, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [hLp, e_q, hAB, if_pos rfl]
      · refine hpen A B (fun j hj => ?_) y hy
        rw [hAB, if_neg]
        rintro rfl
        rw [hv] at hj
        exact absurd hj (by decide)

end
section
variable {K : Type} [Field K] [Algebra F K]

theorem quad_mem {d : ℕ} (y : Fin d → Fin 4 → F) :
    (fun c : Fin d → F => sv (∑ a, c a • y a)) ∈ Submodule.span F
      (((Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 2 : Finset (Finset (Fin d))).image
        (fun s c => ∏ a ∈ s, c a) : Finset ((Fin d → F) → F)) : Set ((Fin d → F) → F)) := by
  classical
  set S : Finset (Finset (Fin d)) := Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 2
  set μ : Finset (Fin d) → ((Fin d → F) → F) := fun s c => ∏ a ∈ s, c a
  set Msp := Submodule.span F ((S.image μ : Finset _) : Set ((Fin d → F) → F))
  have hmem : ∀ s ∈ S, μ s ∈ Msp := fun s hs =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem μ hs))
  have key : ∀ t : Finset (Fin d), (fun c : Fin d → F => sv (∑ a ∈ t, c a • y a)) ∈ Msp := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have : (fun c : Fin d → F => sv (∑ a ∈ (∅ : Finset (Fin d)), c a • y a)) = 0 := by
        funext c
        rw [Finset.sum_empty, sv_zero]
        rfl
      rw [this]
      exact Msp.zero_mem
    | insert x t hx ih =>
      have e : (fun c : Fin d → F => sv (∑ a ∈ insert x t, c a • y a)) =
          sv (y x) • μ {x} + (fun c => sv (∑ a ∈ t, c a • y a)) +
            ∑ a ∈ t, Bv (y x) (y a) • μ {x, a} := by
        funext c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [Finset.sum_insert hx, sv_add, sv_smul, Bv_sum]
        have h1 : μ {x} c = c x := Finset.prod_singleton _ _
        rw [h1]
        have h2 : ∀ a ∈ t, Bv (c x • y x) (c a • y a) = Bv (y x) (y a) * μ {x, a} c := by
          intro a ha
          have hxa : x ≠ a := fun h => hx (by rw [h]; exact ha)
          rw [Bv_smul, show μ {x, a} c = c x * c a from Finset.prod_pair hxa]
          ring
        rw [Finset.sum_congr rfl h2]
        ring
      rw [e]
      have hx1 : {x} ∈ S := Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_singleton x⟩)
      refine add_mem (add_mem (Msp.smul_mem _ (hmem _ hx1)) ih) (Submodule.sum_mem _ fun a ha => ?_)
      have hxa : x ≠ a := fun h => hx (by rw [h]; exact ha)
      have hx2 : {x, a} ∈ S := Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hxa⟩)
      exact Msp.smul_mem _ (hmem _ hx2)
  exact key Finset.univ

theorem upper [FiniteDimensional F K] (g : K →ₗ[F] F) {m : ℕ} (p : Fin m → K)
    (M : Fin m → Fin 4 → K) (hM : ∀ i j, sv (Lf g (M i) (p j)) = if j = i then 1 else 0) :
    m ≤ Module.finrank F (Submodule.span F (Set.range p)) +
      (Module.finrank F (Submodule.span F (Set.range p))).choose 2 := by
  classical
  set V := Submodule.span F (Set.range p)
  set d := Module.finrank F V
  let bs := Module.finBasis F V
  let co : Fin m → Fin d → F := fun j a => bs.repr ⟨p j, Submodule.subset_span ⟨j, rfl⟩⟩ a
  have hp : ∀ j, p j = ∑ a, co j a • (bs a : K) := by
    intro j
    have h2 : ((∑ a, bs.repr ⟨p j, Submodule.subset_span ⟨j, rfl⟩⟩ a • bs a : V) : K) = p j :=
      congrArg Subtype.val (bs.sum_repr ⟨p j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  set S : Finset (Finset (Fin d)) := Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 2
  set μ : Finset (Fin d) → ((Fin d → F) → F) := fun s c => ∏ a ∈ s, c a
  set Msp := Submodule.span F ((S.image μ : Finset _) : Set ((Fin d → F) → F))
  have hF : ∀ i, (fun c : Fin d → F => sv (Lf g (M i) (∑ a, c a • (bs a : K)))) ∈ Msp := by
    intro i
    have := quad_mem (fun a => Lf g (M i) (bs a))
    have e : (fun c : Fin d → F => sv (Lf g (M i) (∑ a, c a • (bs a : K)))) =
        (fun c : Fin d → F => sv (∑ a, c a • Lf g (M i) (bs a))) := by
      funext c
      rw [map_sum]
      simp only [map_smul]
    rw [e]
    exact this
  let ev : ((Fin d → F) → F) →ₗ[F] (Fin m → F) :=
    LinearMap.pi (fun j => LinearMap.proj (R := F) (φ := fun _ : (Fin d → F) => F) (co j))
  let ev' := ev.comp Msp.subtype
  have hval : ∀ i j, ev' ⟨_, hF i⟩ j = if j = i then 1 else 0 := by
    intro i j
    show sv (Lf g (M i) (∑ a, co j a • (bs a : K))) = _
    rw [← hp j]
    exact hM i j
  have hsurj : LinearMap.range ev' = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have ht : t = ∑ i, t i • ev' ⟨_, hF i⟩ := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hval, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    rw [ht]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have h1 : m = Module.finrank F (LinearMap.range ev') := by
    rw [hsurj, finrank_top, Module.finrank_fin_fun]
  have h2 := LinearMap.finrank_range_le ev'
  have h3 : Module.finrank F Msp ≤ (S.image μ).card := finrank_span_finset_le_card _
  have h4 : (S.image μ).card ≤ S.card := Finset.card_image_le
  have h5 : S.card ≤ d + d.choose 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_one_right]
  omega

end

end PEqualNP.Outside.L_meta_59380

theorem PEqualNP.Outside.L_meta_59380 : (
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
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      let shattered := fun {m : ℕ} (Q : Fin m → K) =>
        (∀ i, Q i ≠ 0) ∧ ∀ v : Fin m → Bool, ∃ Z : Finset K,
          (0 : K) ∉ Z ∧ serves basis bit Z ∧ (∀ i, Q i ∉ Z) ∧
          ∀ i, (serves basis bit (insert (Q i) Z) ↔ v i = true)
      (∀ (m : ℕ) (Q : Fin m → K), shattered Q →
        let d := Module.finrank F (Submodule.span F (Set.range (fun i => (Q i)⁻¹)))
        m ≤ d + Nat.choose d 2) ∧
      ∀ r : ℕ, 0 < r → 2*(4+2*r) ≤ k →
        ∃ Q : Fin (r*r) → K, shattered Q
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd basis bit hbit shattered
  classical
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  have hserves : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves basis bit Y ↔ PEqualNP.Outside.L_meta_59380.Sv bit Y) := by
    intro Y hY
    exact (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y hY).trans
      (PEqualNP.Outside.L_meta_59380.rhs_iff bit hbit Y)
  constructor
  · intro m Q hQ d
    obtain ⟨hQ1, hQ2⟩ := hQ
    have key : ∀ i, ∃ Mi : Fin 4 → K, ∀ j,
        PEqualNP.Outside.L_meta_59380.sv (PEqualNP.Outside.L_meta_59380.Lf bit Mi (Q j)⁻¹) =
          if j = i then 1 else 0 := by
      intro i
      obtain ⟨Z, hZ0, -, -, hins⟩ := hQ2 (fun j => decide (j = i))
      have h0 : ∀ j, (0 : K) ∉ insert (Q j) Z := by
        intro j h
        rcases Finset.mem_insert.mp h with h | h
        · exact hQ1 j h.symm
        · exact hZ0 h
      obtain ⟨Mi, r, hMi⟩ := (hserves _ (h0 i)).mp ((hins i).mpr (by simp))
      refine ⟨Mi, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        exact hMi (Q j) (Finset.mem_insert_self _ _)
      · rw [if_neg hji]
        by_contra hne
        have h1 : PEqualNP.Outside.L_meta_59380.sv
            (PEqualNP.Outside.L_meta_59380.Lf bit Mi (Q j)⁻¹) = 1 := by
          revert hne
          generalize PEqualNP.Outside.L_meta_59380.sv
            (PEqualNP.Outside.L_meta_59380.Lf bit Mi (Q j)⁻¹) = t
          revert t
          decide
        have hs : PEqualNP.Outside.L_meta_59380.Sv bit (insert (Q j) Z) := by
          refine ⟨Mi, r, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact h1
          · exact hMi z (Finset.mem_insert_of_mem hz)
        have := (hins j).mp ((hserves _ (h0 j)).mpr hs)
        simp only [decide_eq_true_eq] at this
        exact hji this
    choose M hM using key
    exact PEqualNP.Outside.L_meta_59380.upper bit (fun j => (Q j)⁻¹) M hM
  · intro r hr hk
    have hcI : Fintype.card ((Fin 2 × Fin r) ⊕ Fin 2) ≤ Fintype.card (Fin k) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcI
    let b : (Fin 2 × Fin r) ⊕ Fin 2 → K := fun x => basis (emb x)
    have hb : LinearIndependent F b := basis.linearIndependent.comp emb emb.injective
    have hk' : 2 * (2 * r + 2) ≤ Module.finrank F K := by
      show 2 * (2 * r + 2) ≤ k
      omega
    let p : Fin r × Fin r → K := fun ab => b (Sum.inl (0, ab.1)) + b (Sum.inl (1, ab.2))
    have hp0 : ∀ i, p i ≠ 0 :=
      (PEqualNP.Outside.L_meta_59380.lower bit hbit r b hb hk' (fun _ => true)).1
    refine ⟨fun t => (p (finProdFinEquiv.symm t))⁻¹, fun t => inv_ne_zero (hp0 _), fun v => ?_⟩
    obtain ⟨-, Y, hY0, hYs, hpY, hYi⟩ :=
      PEqualNP.Outside.L_meta_59380.lower bit hbit r b hb hk' (fun ab => v (finProdFinEquiv ab))
    have hZ0 : (0 : K) ∉ Y.image (fun z => z⁻¹) := by
      intro h
      obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp h
      rw [inv_eq_zero] at hy0
      exact hY0 (hy0 ▸ hy)
    refine ⟨Y.image (fun z => z⁻¹), hZ0, ?_, ?_, ?_⟩
    · rw [hserves _ hZ0, PEqualNP.Outside.L_meta_59380.Sv_image]
      exact hYs
    · intro i h
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      rw [inv_inj] at he
      exact hpY _ (he ▸ hy)
    · intro i
      have e : insert (p (finProdFinEquiv.symm i))⁻¹ (Y.image (fun z => z⁻¹)) =
          (insert (p (finProdFinEquiv.symm i)) Y).image (fun z => z⁻¹) := by
        rw [Finset.image_insert]
      have h0 : (0 : K) ∉ insert (p (finProdFinEquiv.symm i))⁻¹ (Y.image (fun z => z⁻¹)) := by
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact inv_ne_zero (hp0 _) h.symm
        · exact hZ0 h
      rw [hserves _ h0, e, PEqualNP.Outside.L_meta_59380.Sv_image]
      have := hYi (finProdFinEquiv.symm i)
      rw [Equiv.apply_symm_apply] at this
      exact this
