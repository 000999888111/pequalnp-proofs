import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57335_aux

private abbrev V4 := Fin 2 × Fin 2 → ZMod 2

private def isSingI (m : V4) : Bool :=
  decide ((1 + m (0, 0)) * (1 + m (1, 1)) + m (0, 1) * m (1, 0) = 0)

private theorem isSingI_zero : isSingI 0 = false := by decide

private theorem card_isSingI :
    (Finset.univ.filter (fun m : V4 => isSingI m = true)).card = 10 := by
  decide

private def M5 (i : Fin 5) : V4 :=
  match i with
  | 0 => fun p => if p = (1, 0) then 1 else 0
  | 1 => fun p => if p = (0, 1) then 1 else 0
  | 2 => fun p => if p = (0, 0) then 0 else 1
  | 3 => fun p => if p = (1, 1) then 0 else 1
  | 4 => fun _ => 1

private theorem M5_sum : (∑ i : Fin 5, M5 i) = 0 := by decide

private theorem M5_pair_singI (i j : Fin 5) (hij : i ≠ j) :
    isSingI (M5 i + M5 j) = true := by
  revert i j
  decide

private theorem M5_four_indep_aux (i : Fin 5) (c : Fin 5 → ZMod 2)
    (hci : c i = 0) (hsum : (∑ j : Fin 5, c j • M5 j) = 0) :
    ∀ j : Fin 5, c j = 0 := by
  revert i c
  decide

private theorem M5_four_indep (i : Fin 5) :
    LinearIndependent (ZMod 2) (fun j : {j : Fin 5 // j ≠ i} => M5 j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  let c : Fin 5 → ZMod 2 := fun j => if h : j = i then 0 else g ⟨j, h⟩
  have hci : c i = 0 := dite_eq_left rfl
  have hsum : (∑ j : Fin 5, c j • M5 j) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hci, zero_smul, zero_add]
    have hsub : (∑ j ∈ Finset.univ.erase i, c j • M5 j) =
        ∑ j : {j : Fin 5 // j ≠ i}, g j • M5 j.val := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun j => ?_
      have hj : (j : Fin 5) ≠ i := (Finset.mem_erase.mp j.2).1
      simp only [c, dite_eq_right hj]
      rfl
    rw [hsub]
    exact hg
  have hzero := M5_four_indep_aux i c hci hsum x.val
  simpa [c, dite_eq_right x.2] using hzero

private theorem M5_pair_surj (m : V4) (hm : isSingI m = true) :
    ∃ i j : Fin 5, i ≠ j ∧ M5 i + M5 j = m := by
  revert m
  decide

private theorem hyperplane_card_le_six (c : V4) (hc : c ≠ 0) :
    (Finset.univ.filter (fun m : V4 => (∑ p : Fin 2 × Fin 2, c p * m p) = 0 ∧ isSingI m = true)).card ≤ 6 := by
  revert c
  decide

private def mkV4 (a b c d : ZMod 2) : V4 :=
  fun p => match p with
  | (0, 0) => a
  | (0, 1) => b
  | (1, 0) => c
  | (1, 1) => d

private def avoidMissTable (m : V4) : V4 × V4 :=
  if m = mkV4 0 0 0 1 then (mkV4 0 1 1 0, mkV4 1 0 1 0)
  else if m = mkV4 0 0 1 1 then (mkV4 0 0 1 1, mkV4 1 0 0 0)
  else if m = mkV4 0 1 0 1 then (mkV4 0 1 0 1, mkV4 1 0 0 0)
  else if m = mkV4 0 1 1 0 then (mkV4 0 0 0 1, mkV4 1 0 0 0)
  else if m = mkV4 1 0 0 0 then (mkV4 0 0 1 1, mkV4 0 1 0 1)
  else if m = mkV4 1 0 0 1 then (mkV4 0 1 1 0, mkV4 1 0 1 1)
  else if m = mkV4 1 0 1 0 then (mkV4 0 0 0 1, mkV4 1 0 1 0)
  else if m = mkV4 1 0 1 1 then (mkV4 0 0 1 1, mkV4 1 0 0 1)
  else if m = mkV4 1 1 0 0 then (mkV4 0 0 0 1, mkV4 1 1 0 0)
  else (mkV4 0 1 0 1, mkV4 1 0 0 1)

private theorem avoidMiss_spec (m : V4) (hm : isSingI m = true) :
    let c1 := (avoidMissTable m).1
    let c2 := (avoidMissTable m).2
    c1 ≠ 0 ∧ c2 ≠ 0 ∧ c1 ≠ c2 ∧
      ∀ x : V4, isSingI x = true → x ≠ m →
        (∑ p : Fin 2 × Fin 2, c1 p * x p) ≠ 0 ∨
        (∑ p : Fin 2 × Fin 2, c2 p * x p) ≠ 0 := by
  revert m
  decide

private def avoidDim3Table (c0 : V4) : V4 × V4 :=
  if c0 = mkV4 0 0 0 1 then (mkV4 0 0 1 0, mkV4 1 0 0 0)
  else if c0 = mkV4 0 1 1 0 ∨ c0 = mkV4 0 1 1 1 then (mkV4 0 0 0 1, mkV4 1 0 1 0)
  else if c0 (0, 0) = 1 ∧ c0 (0, 1) = 0 then (mkV4 0 0 0 1, mkV4 0 0 1 0)
  else if c0 = mkV4 1 1 0 0 ∨ c0 = mkV4 1 1 0 1 then (mkV4 0 0 0 1, mkV4 0 1 0 0)
  else if c0 = mkV4 1 1 1 0 ∨ c0 = mkV4 1 1 1 1 then (mkV4 0 0 1 1, mkV4 0 1 0 1)
  else (mkV4 0 0 0 1, mkV4 1 0 0 0)

private theorem avoidDim3_spec (c0 : V4) (hc0 : c0 ≠ 0) :
    let c1 := (avoidDim3Table c0).1
    let c2 := (avoidDim3Table c0).2
    (∃ x ∈ (Finset.univ : Finset V4), (∑ p, c0 p * x p) = 0 ∧ (∑ p, c1 p * x p) ≠ 0) ∧
    (∃ x ∈ (Finset.univ : Finset V4), (∑ p, c0 p * x p) = 0 ∧ (∑ p, c2 p * x p) ≠ 0) ∧
    (∃ x ∈ (Finset.univ : Finset V4), (∑ p, c0 p * x p) = 0 ∧ (∑ p, c1 p * x p) ≠ (∑ p, c2 p * x p)) ∧
    ∀ x : V4, (∑ p, c0 p * x p) = 0 → isSingI x = true →
      (∑ p, c1 p * x p) ≠ 0 ∨ (∑ p, c2 p * x p) ≠ 0 := by
  revert c0
  decide

private theorem minorSum_fin1_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
      (1 + H (0, 0) (0, 0)) * (1 + H (0, 1) (0, 1)) + H (0, 0) (0, 1) * H (0, 1) (0, 0) = 0 := by
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty → U = Finset.univ := by decide
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = Finset.univ)) =
      ({ {(0, 0)}, {(0, 1)}, {(0, 0), (0, 1)} } : Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hne1 : ({(0, 0)} : Finset (Fin 1 × Fin 2)) ∉
      ({ {(0, 1)}, {(0, 0), (0, 1)} } : Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hne2 : ({(0, 1)} : Finset (Fin 1 × Fin 2)) ∉
      ({ {(0, 0), (0, 1)} } : Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hdet0 : Matrix.det (Matrix.submatrix H
      (fun i : ↥({(0, 0)} : Finset (Fin 1 × Fin 2)) => i.val)
      (fun j : ↥({(0, 0)} : Finset (Fin 1 × Fin 2)) => j.val)) = H (0, 0) (0, 0) := by
    let _ : Unique ↥({(0, 0)} : Finset (Fin 1 × Fin 2)) :=
      ⟨⟨⟨(0, 0), Finset.mem_singleton_self _⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    rw [Matrix.det_unique]
    rfl
  have hdet1 : Matrix.det (Matrix.submatrix H
      (fun i : ↥({(0, 1)} : Finset (Fin 1 × Fin 2)) => i.val)
      (fun j : ↥({(0, 1)} : Finset (Fin 1 × Fin 2)) => j.val)) = H (0, 1) (0, 1) := by
    let _ : Unique ↥({(0, 1)} : Finset (Fin 1 × Fin 2)) :=
      ⟨⟨⟨(0, 1), Finset.mem_singleton_self _⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
    rw [Matrix.det_unique]
    rfl
  have hdet01 : Matrix.det (Matrix.submatrix H
      (fun i : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => i.val)
      (fun j : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) - H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let e : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) ≃ Fin 2 :=
      { toFun := fun x => x.val.2
        invFun := fun i => ⟨(0, i), by fin_cases i <;> decide⟩
        left_inv := fun x => by
          rcases x with ⟨⟨a, b⟩, hx⟩
          have ha : a = 0 := Fin.fin_one_eq_zero a
          subst ha
          rfl
        right_inv := fun i => rfl }
    rw [← Matrix.det_reindex_self e]
    rw [Matrix.det_fin_two]
    rfl
  have hsum : (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = Finset.univ)),
      Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) =
      H (0, 0) (0, 0) + H (0, 1) (0, 1) +
        (H (0, 0) (0, 0) * H (0, 1) (0, 1) - H (0, 0) (0, 1) * H (0, 1) (0, 0)) := by
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    rw [hdet0, hdet1, hdet01, add_assoc]
  constructor
  · rintro ⟨U, hUne, hne⟩
    rw [hU_eq U hUne, hsum] at hne
    generalize H (0, 0) (0, 0) = a00 at hne ⊢
    generalize H (0, 1) (0, 1) = a11 at hne ⊢
    generalize H (0, 0) (0, 1) = a01 at hne ⊢
    generalize H (0, 1) (0, 0) = a10 at hne ⊢
    revert a00 a01 a10 a11 hne
    decide
  · intro h0
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    rw [hsum]
    generalize H (0, 0) (0, 0) = a00 at h0 ⊢
    generalize H (0, 1) (0, 1) = a11 at h0 ⊢
    generalize H (0, 0) (0, 1) = a01 at h0 ⊢
    generalize H (0, 1) (0, 0) = a10 at h0 ⊢
    revert a00 a01 a10 a11 h0
    decide

private noncomputable def evalPhi {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V4 where
  toFun w p := f p.1 (w * u p.2)
  map_add' w1 w2 := by
    ext p
    simp [add_mul, map_add]
  map_smul' c w := by
    ext p
    simp [map_smul]

private def dotV4 (c : V4) : V4 →ₗ[ZMod 2] ZMod 2 where
  toFun m := ∑ p : Fin 2 × Fin 2, c p * m p
  map_add' m1 m2 := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a m := by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum]

private theorem dotV4_single (p : Fin 2 × Fin 2) (c : V4) :
    dotV4 c (Pi.single p 1) = c p := by
  simp only [dotV4, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_eq_single p (fun q hq => by simp [Pi.single_eq_of_ne hq])]
  simp

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private theorem charTwo_add_self {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
  simpa [add_smul] using h

private theorem charTwo_eq_iff {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [charTwo_add_self, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact charTwo_add_self x

private theorem dual_rep {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (g : K →ₗ[ZMod 2] ZMod 2) : ∃ c : K, ∀ x : K, bit (c * x) = g x := by
  let _ : FiniteDimensional (ZMod 2) K := basis.finiteDimensional_of_finite
  let T : K →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    LinearMap.pi fun i => bit.comp (LinearMap.mulLeft (ZMod 2) (basis i))
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    have hzero : ∀ x : K, bit (c * x) = 0 := by
      have hbi : ∀ i : Fin k, bit (c * basis i) = 0 := fun i => by
        have := congrFun (LinearMap.mem_ker.mp hc) i
        simpa [T, mul_comm c (basis i)] using this
      intro x
      have hcomp : bit.comp (LinearMap.mulLeft (ZMod 2) c) = 0 :=
        basis.ext fun i => by simpa using hbi i
      exact DFunLike.congr_fun hcomp x
    apply hbit
    ext y
    have hy := hzero (c⁻¹ * y)
    simpa [← mul_assoc, mul_inv_cancel₀ hc0] using hy
  have hdim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
    simp [Module.finrank_eq_card_basis basis]
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj
  obtain ⟨c, hc⟩ := hTsurj (fun i => g (basis i))
  refine ⟨c, fun x => ?_⟩
  have hcomp : bit.comp (LinearMap.mulLeft (ZMod 2) c) = g := by
    apply basis.ext
    intro i
    have hi := congrFun hc i
    simpa [T, mul_comm c (basis i)] using hi
  exact DFunLike.congr_fun hcomp x

private theorem exists_sqrt_charTwo {K : Type} [Field K] [Algebra (ZMod 2) K] [Finite K]
    (γ : K) : ∃ α : K, α * α = γ := by
  let sq : K →+ K :=
    { toFun := fun x => x * x
      map_zero' := by simp
      map_add' := fun x y => by
        have h : x * y + y * x = 0 := by
          rw [mul_comm y x]
          exact charTwo_add_self (x * y)
        calc (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by ring
          _ = x * x + y * y := by rw [h, add_zero] }
  have hinj : Function.Injective sq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact mul_self_eq_zero.mp hx
  exact (Finite.surjective_of_injective hinj) γ

private theorem exists_linearMap_of_linearIndependent {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → V} (hv : LinearIndependent (ZMod 2) v)
    (t : ι → ZMod 2) : ∃ g : V →ₗ[ZMod 2] ZMod 2, ∀ i : ι, g (v i) = t i := by
  let S := Submodule.span (ZMod 2) (Set.range v)
  let bS : Module.Basis ι (ZMod 2) S := Module.Basis.span hv
  let gS : S →ₗ[ZMod 2] ZMod 2 := bS.constr (ZMod 2) t
  obtain ⟨T, hST⟩ := S.exists_isCompl
  let g : V →ₗ[ZMod 2] ZMod 2 := gS.comp (Submodule.projectionOnto S T hST)
  refine ⟨g, fun i => ?_⟩
  have hmem : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  have hproj : Submodule.projectionOnto S T hST (v i) = ⟨v i, hmem⟩ :=
    Submodule.projectionOnto_apply_left hST ⟨v i, hmem⟩
  have hbs : bS i = ⟨v i, hmem⟩ := Module.Basis.span_apply hv i
  simp only [g, LinearMap.comp_apply, hproj, ← hbs, gS, Module.Basis.constr_basis]

private theorem card_K_eq {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) : Fintype.card K = 2 ^ k := by
  rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem exists_ext_of_two_forms {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    [DecidableEq K] {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) (hk : 2 ≤ k) (Z : Finset K)
    (g1 g2 : K →ₗ[ZMod 2] ZMod 2) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg12 : g1 ≠ g2)
    (hcov : ∀ z ∈ Z, g1 z⁻¹ ≠ 0 ∨ g2 z⁻¹ ≠ 0) :
    ∃ Y : Finset K, (0 : K) ∉ Y ∧ Z ⊆ Y ∧ Y.card = 3 * 2 ^ (k - 2) ∧
      ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ y ∈ Y, isSingI (evalPhi u f y⁻¹) = true := by
  obtain ⟨c1, hc1⟩ := dual_rep basis bit hbit g1
  obtain ⟨c2, hc2⟩ := dual_rep basis bit hbit g2
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    apply hg1
    ext x
    simp [← hc1 x, h0]
  obtain ⟨α, hα⟩ := exists_sqrt_charTwo (c2 * c1⁻¹)
  let u : Fin 2 → K := ![1, α]
  let f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2) :=
    ![g1, g1.comp (LinearMap.mulLeft (ZMod 2) (1 + α))]
  have hsing : ∀ w : K, isSingI (evalPhi u f w) = true ↔ g1 w ≠ 0 ∨ g2 w ≠ 0 := by
    intro w
    have h00 : evalPhi u f w (0, 0) = g1 w := by simp [evalPhi, u, f]
    have h01 : evalPhi u f w (0, 1) = g1 (w * α) := by simp [evalPhi, u, f]
    have h10 : evalPhi u f w (1, 0) = g1 w + g1 (w * α) := by
      have hcomm : (1 + α) * w = w + w * α := by ring
      simp [evalPhi, u, f, hcomm, map_add]
    have h11 : evalPhi u f w (1, 1) = g1 (w * α) + g2 w := by
      have hαw : g1 (α * (w * α)) = g2 w := by
        rw [← hc1, ← hc2]
        have hmul : c1 * (α * (w * α)) = c2 * w := by
          calc c1 * (α * (w * α)) = c1 * (α * α) * w := by ring
            _ = c1 * (c2 * c1⁻¹) * w := by rw [hα]
            _ = c2 * w := by rw [mul_comm c2 c1⁻¹, ← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul]
        rw [hmul]
      have hcomm : (1 + α) * (w * α) = w * α + α * (w * α) := by ring
      dsimp only [evalPhi]
      change (f 1) (w * u 1) = g1 (w * α) + g2 w
      simp [f, u, hcomm, map_add, hαw]
    simp only [isSingI, h00, h01, h10, h11, decide_eq_true_eq]
    generalize g1 w = a
    generalize g1 (w * α) = b
    generalize g2 w = d
    revert a b d
    decide
  let S := Finset.univ.filter (fun w : K => g1 w ≠ 0 ∨ g2 w ≠ 0)
  let Y := S.image (·⁻¹)
  have hY0 : (0 : K) ∉ Y := by
    intro h0
    rw [Finset.mem_image] at h0
    obtain ⟨w, hwS, hw0⟩ := h0
    have hw_zero : w = 0 := by simpa using inv_eq_zero.mp hw0
    rw [Finset.mem_filter] at hwS
    subst hw_zero
    simp at hwS
  have hZY : Z ⊆ Y := by
    intro z hz
    rw [Finset.mem_image]
    refine ⟨z⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov z hz⟩, inv_inv z⟩
  let L : K →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := LinearMap.prod g1 g2
  have hLsurj : Function.Surjective L := by
    obtain ⟨x1, hx1⟩ : ∃ x1 : K, g1 x1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg1 (LinearMap.ext h)
    obtain ⟨x2, hx2⟩ : ∃ x2 : K, g2 x2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg2 (LinearMap.ext h)
    obtain ⟨x3, hx3⟩ : ∃ x3 : K, g1 x3 ≠ g2 x3 := by
      by_contra h
      push Not at h
      exact hg12 (LinearMap.ext h)
    have hx1' : g1 x1 = 1 := by
      generalize g1 x1 = v at hx1 ⊢
      revert v; decide
    have hx2' : g2 x2 = 1 := by
      generalize g2 x2 = v at hx2 ⊢
      revert v; decide
    have h10 : ∃ a : K, L a = (1, 0) := by
      by_cases h3a : g1 x3 = 1
      · have h3b : g2 x3 = 0 := by
          rw [h3a] at hx3
          generalize g2 x3 = v at hx3 ⊢
          revert v; decide
        exact ⟨x3, Prod.ext h3a h3b⟩
      · have h3a0 : g1 x3 = 0 := by
          generalize g1 x3 = v at h3a ⊢
          revert v; decide
        have h3b1 : g2 x3 = 1 := by
          rw [h3a0] at hx3
          generalize g2 x3 = v at hx3 ⊢
          revert v; decide
        by_cases h1b : g2 x1 = 0
        · exact ⟨x1, Prod.ext hx1' h1b⟩
        · have h1b1 : g2 x1 = 1 := by
            generalize g2 x1 = v at h1b ⊢
            revert v; decide
          refine ⟨x1 + x3, Prod.ext ?_ ?_⟩
          · simp [L, map_add, hx1', h3a0]
          · simp [L, map_add, h1b1, h3b1]
            decide
    have h01 : ∃ b : K, L b = (0, 1) := by
      by_cases h2a : g1 x2 = 0
      · exact ⟨x2, Prod.ext h2a hx2'⟩
      · have h2a1 : g1 x2 = 1 := by
          generalize g1 x2 = v at h2a ⊢
          revert v; decide
        obtain ⟨a, ha⟩ := h10
        refine ⟨x2 + a, ?_⟩
        rw [map_add, ha]
        have h1_eq : (L x2).1 = 1 := h2a1
        have h2_eq : (L x2).2 = 1 := hx2'
        ext <;> simp [h1_eq, h2_eq]; decide
    obtain ⟨a, ha⟩ := h10
    obtain ⟨b, hb⟩ := h01
    intro p
    rcases p with ⟨p1, p2⟩
    have hp1 : p1 = 0 ∨ p1 = 1 := by revert p1; decide
    have hp2 : p2 = 0 ∨ p2 = 1 := by revert p2; decide
    rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
    · exact ⟨0, map_zero L⟩
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · refine ⟨a + b, ?_⟩
      rw [map_add, ha, hb]
      decide
  have hfib : ∀ p : ZMod 2 × ZMod 2,
      (Finset.univ.filter (fun w : K => L w = p)).card =
        (Finset.univ.filter (fun w : K => L w = 0)).card := by
    intro p
    obtain ⟨wp, hwp⟩ := hLsurj p
    have hp2 : p + p = 0 := Prod.ext (zmod2_add_self p.1) (zmod2_add_self p.2)
    refine Finset.card_bij (fun w _ => w + wp) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, hw.2, hwp, hp2]
    · intro w1 _ w2 _ h
      exact add_right_cancel h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨w + wp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_add, hw.2, hwp, zero_add]
      · rw [add_assoc, charTwo_add_self, add_zero]
  have hsum_card : 4 * (Finset.univ.filter (fun w : K => L w = 0)).card = 2 ^ k := by
    have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset K))
      (t := (Finset.univ : Finset (ZMod 2 × ZMod 2))) (g := L)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hpart
    have h4 : ∑ p : ZMod 2 × ZMod 2, (Finset.univ.filter (fun w : K => L w = p)).card =
        4 * (Finset.univ.filter (fun w : K => L w = 0)).card := by
      simp_rw [hfib]
      simp [Finset.sum_const]
    rw [← h4, hpart, card_K_eq basis]
  have hk2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add, mul_comm]
    norm_num
  have hker_card : (Finset.univ.filter (fun w : K => L w = 0)).card = 2 ^ (k - 2) := by
    omega
  have hS_eq : S = (Finset.univ.filter (fun w : K => L w = 0))ᶜ := by
    ext w
    have hL0 : L w = 0 ↔ g1 w = 0 ∧ g2 w = 0 := by simp [L, Prod.ext_iff]
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, hL0, not_and_or]
  have hS_card : S.card = 3 * 2 ^ (k - 2) := by
    rw [hS_eq, Finset.card_compl, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
      card_K_eq basis, hker_card, hk2]
    omega
  have hY_card : Y.card = 3 * 2 ^ (k - 2) := by
    rw [Finset.card_image_of_injective S inv_injective, hS_card]
  refine ⟨Y, hY0, hZY, hY_card, u, f, fun y hy => ?_⟩
  rw [hsing]
  rw [Finset.mem_image] at hy
  obtain ⟨w, hwS, rfl⟩ := hy
  rw [inv_inv]
  exact (Finset.mem_filter.mp hwS).2

private theorem exists_annihilator_V4 (S : Submodule (ZMod 2) V4) (hSne : S ≠ ⊤) :
    ∃ ψ : V4 →ₗ[ZMod 2] ZMod 2, ψ ≠ 0 ∧ S ≤ LinearMap.ker ψ := by
  obtain ⟨T, hST⟩ := S.exists_isCompl
  have hTbot : T ≠ ⊥ := by
    intro h0
    apply hSne
    have := hST.sup_eq_top
    rwa [h0, sup_bot_eq] at this
  obtain ⟨t0, ht0_mem, ht0_ne⟩ : ∃ t0 ∈ T, t0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hTbot
    rw [Submodule.eq_bot_iff]
    exact h
  let t0T : T := ⟨t0, ht0_mem⟩
  have ht0_ind : LinearIndependent (ZMod 2) (fun _ : Fin 1 => t0T) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hg0 : g 0 • t0T = 0 := by simpa using hg
    rcases smul_eq_zero.mp hg0 with h | h
    · rw [Fin.fin_one_eq_zero x]
      exact h
    · exact absurd (congrArg Subtype.val h) ht0_ne
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_linearIndependent ht0_ind (fun _ => (1 : ZMod 2))
  let proj1 := Submodule.projectionOnto T S hST.symm
  let ψ : V4 →ₗ[ZMod 2] ZMod 2 := φ.comp proj1
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    have h1 : proj1 t0 = t0T := Submodule.projectionOnto_apply_left hST.symm t0T
    have hψ_t0 : ψ t0 = 1 := by
      simp only [ψ, LinearMap.comp_apply, h1]
      exact hφ 0
    rw [h0] at hψ_t0
    exact one_ne_zero (hψ_t0.symm.trans (by simp))
  · intro m hm
    rw [LinearMap.mem_ker]
    have h1 : proj1 m = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨m, hm⟩
    simp [ψ, h1]

private theorem V4_linear_eq_dot (ψ : V4 →ₗ[ZMod 2] ZMod 2) :
    ∃ c : V4, ψ = dotV4 c := by
  refine ⟨fun p => ψ (Pi.single p 1), ?_⟩
  apply LinearMap.ext
  intro m
  have hm : m = ∑ p : Fin 2 × Fin 2, m p • Pi.single p (1 : ZMod 2) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hm, map_sum]
  simp only [dotV4, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, mul_comm]

private theorem M5_span_four (v : Fin 5 → V4) (hsum : (∑ i : Fin 5, v i) = 0)
    (hsing : ∀ i j : Fin 5, i ≠ j → isSingI (v i + v j) = true) :
    Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
  by_contra hne
  obtain ⟨ψ, hψ_ne, hψ_ker⟩ := exists_annihilator_V4 (Submodule.span (ZMod 2) (Set.range v)) hne
  obtain ⟨c, rfl⟩ := V4_linear_eq_dot ψ
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hψ_ne
    ext m
    simp [dotV4, h0]
  have hle6 := hyperplane_card_le_six c hc_ne
  have hψ_v : ∀ i : Fin 5, dotV4 c (v i) = 0 := fun i =>
    LinearMap.mem_ker.mp (hψ_ker (Submodule.subset_span (Set.mem_range_self i)))
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne_ij
    have h1 := hsing i j hne_ij
    rw [hij] at h1
    have hvv : v j + v j = 0 := charTwo_add_self (v j)
    rw [hvv, isSingI_zero] at h1
    exact Bool.false_ne_true h1
  by_cases hzero : ∃ t : Fin 5, v t = 0
  · obtain ⟨t, ht⟩ := hzero
    have h4 : ∃ a b c' d : Fin 5, a ≠ b ∧ a ≠ c' ∧ a ≠ d ∧ b ≠ c' ∧ b ≠ d ∧ c' ≠ d ∧
        a ≠ t ∧ b ≠ t ∧ c' ≠ t ∧ d ≠ t ∧ v a + v b + v c' + v d = 0 := by
      rw [Fin.sum_univ_five] at hsum
      fin_cases t <;> dsimp at ht
      · refine ⟨1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
        rw [ht, zero_add] at hsum; simpa [add_assoc] using hsum
      · refine ⟨0, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
        rw [ht, add_zero] at hsum; simpa [add_assoc] using hsum
      · refine ⟨0, 1, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
        rw [ht, add_zero] at hsum; simpa [add_assoc] using hsum
      · refine ⟨0, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
        rw [ht, add_zero] at hsum; simpa [add_assoc] using hsum
      · refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
        rw [ht, add_zero] at hsum; simpa [add_assoc] using hsum
    obtain ⟨a, b, c', d, hab, hac, had, hbc, hbd, hcd, hat, hbt, hct, hdt, h4sum⟩ := h4
    let f : ZMod 2 × ZMod 2 × ZMod 2 → V4 := fun q => q.1 • v a + q.2.1 • v b + q.2.2 • v c'
    have hf_add : ∀ q1 q2, f (q1 + q2) = f q1 + f q2 := fun q1 q2 => by
      simp only [f, Prod.fst_add, Prod.snd_add, add_smul]
      abel
    have hf_nz : ∀ q : ZMod 2 × ZMod 2 × ZMod 2, q ≠ (0, 0, 0) →
        (∑ p : Fin 2 × Fin 2, c p * f q p) = 0 ∧ isSingI (f q) = true := by
      intro q hq
      rcases q with ⟨q1, q2, q3⟩
      rcases zmod2_cases q1 with rfl | rfl <;>
        rcases zmod2_cases q2 with rfl | rfl <;>
        rcases zmod2_cases q3 with rfl | rfl
      · exact absurd rfl hq
      · refine ⟨?_, by simpa [f, ht] using hsing c' t hct⟩
        have hfeq : f (0, 0, 1) = v c' := by simp [f]
        rw [hfeq]
        exact hψ_v c'
      · refine ⟨?_, by simpa [f, ht] using hsing b t hbt⟩
        have hfeq : f (0, 1, 0) = v b := by simp [f]
        rw [hfeq]
        exact hψ_v b
      · refine ⟨?_, by simpa [f] using hsing b c' hbc⟩
        have hfeq : f (0, 1, 1) = v b + v c' := by simp [f]
        rw [hfeq]
        have := map_add (dotV4 c) (v b) (v c')
        rw [hψ_v b, hψ_v c', zero_add] at this
        exact this
      · refine ⟨?_, by simpa [f, ht] using hsing a t hat⟩
        have hfeq : f (1, 0, 0) = v a := by simp [f]
        rw [hfeq]
        exact hψ_v a
      · refine ⟨?_, by simpa [f] using hsing a c' hac⟩
        have hfeq : f (1, 0, 1) = v a + v c' := by simp [f]
        rw [hfeq]
        have := map_add (dotV4 c) (v a) (v c')
        rw [hψ_v a, hψ_v c', zero_add] at this
        exact this
      · refine ⟨?_, by simpa [f] using hsing a b hab⟩
        have hfeq : f (1, 1, 0) = v a + v b := by simp [f]
        rw [hfeq]
        have := map_add (dotV4 c) (v a) (v b)
        rw [hψ_v a, hψ_v b, zero_add] at this
        exact this
      · have hd : v a + v b + v c' = v d := by
          have := h4sum
          rw [charTwo_eq_iff] at this
          exact this
        refine ⟨?_, ?_⟩
        · have : f (1, 1, 1) = v d := by simpa [f] using hd
          rw [this]
          exact hψ_v d
        · have : f (1, 1, 1) = v d := by simpa [f] using hd
          rw [this]
          simpa [ht] using hsing d t hdt
    have hf_inj : Function.Injective f := by
      intro q1 q2 hq
      by_contra hne_q
      have hdiff : q1 + q2 ≠ (0, 0, 0) := by
        intro h0
        apply hne_q
        have h1 : q1.1 + q2.1 = 0 := congrArg Prod.fst h0
        have h2 : q1.2.1 + q2.2.1 = 0 := congrArg (fun x => x.2.1) h0
        have h3 : q1.2.2 + q2.2.2 = 0 := congrArg (fun x => x.2.2) h0
        ext
        · exact (charTwo_eq_iff q1.1 q2.1).mp h1
        · exact (charTwo_eq_iff q1.2.1 q2.2.1).mp h2
        · exact (charTwo_eq_iff q1.2.2 q2.2.2).mp h3
      have hsum0 : f (q1 + q2) = 0 := by rw [hf_add, hq, charTwo_add_self]
      have hs := (hf_nz (q1 + q2) hdiff).2
      rw [hsum0, isSingI_zero] at hs
      exact Bool.false_ne_true hs
    let S7 := (Finset.univ.erase ((0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2)).image f
    have hS7_sub : S7 ⊆ Finset.univ.filter (fun m : V4 => (∑ p, c p * m p) = 0 ∧ isSingI m = true) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨q, hq, rfl⟩ := hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_nz q (Finset.mem_erase.mp hq).1⟩
    have hS7_card : S7.card = 7 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem (Finset.mem_univ _)]
      decide
    have hle := (Finset.card_le_card hS7_sub).trans hle6
    omega
  · push Not at hzero
    let pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 < p.2)
    have hpairs_card : pairs.card = 10 := by decide
    have hinj_p : Set.InjOn (fun p : Fin 5 × Fin 5 => v p.1 + v p.2) pairs := by
      intro p hp q hq heq
      dsimp only at heq
      by_contra hne_pq
      have hp12 : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq12 : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      by_cases h1 : p.1 = q.1
      · have : p.2 ≠ q.2 := fun h2 => hne_pq (Prod.ext h1 h2)
        have hvv : v p.2 = v q.2 := by
          have := heq
          rw [h1] at this
          have hadd := congrArg (fun x => v q.1 + x) this
          simpa [← add_assoc, charTwo_add_self] using hadd
        exact this (hv_inj hvv)
      · by_cases h2 : p.1 = q.2
        · have : p.2 ≠ q.1 := by omega
          have hvv : v p.2 = v q.1 := by
            have h1' : v q.2 + v p.2 = v q.1 + v q.2 := by simpa [h2] using heq
            have hadd' := congrArg (fun x => x + v q.2) h1'
            simpa [add_assoc, add_comm (v q.2) (v p.2), charTwo_add_self] using hadd'
          exact this (hv_inj hvv)
        · by_cases h3 : p.2 = q.1
          · have : p.1 ≠ q.2 := by omega
            have hvv : v p.1 = v q.2 := by
              have h1' : v p.1 + v q.1 = v q.1 + v q.2 := by simpa [h3] using heq
              have hadd := congrArg (fun x => x + v q.1) h1'
              simpa [add_assoc, add_comm (v q.1) (v q.2), charTwo_add_self] using hadd
            exact this (hv_inj hvv)
          · by_cases h4 : p.2 = q.2
            · have hvv : v p.1 = v q.1 := by
                have h1' : v p.1 + v q.2 = v q.1 + v q.2 := by simpa [h4] using heq
                have hadd := congrArg (fun x => x + v q.2) h1'
                simpa [add_assoc, charTwo_add_self] using hadd
              exact h1 (hv_inj hvv)
            · let S4 : Finset (Fin 5) := {p.1, p.2, q.1, q.2}
              have hS4_card : S4.card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [Fin.ne_of_lt hq12]
                · simp [Finset.mem_insert, Finset.mem_singleton, h3, h4]
                · simp [Finset.mem_insert, Finset.mem_singleton, Fin.ne_of_lt hp12, h1, h2]
              have hc_rem : (Finset.univ \ S4).card = 1 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, hS4_card]
              obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hc_rem
              have hsum4 : ∑ i ∈ S4, v i = v p.1 + v p.2 + v q.1 + v q.2 := by
                simp only [S4]
                rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
                · abel
                · simp [Fin.ne_of_lt hq12]
                · simp [Finset.mem_insert, Finset.mem_singleton, h3, h4]
                · simp [Finset.mem_insert, Finset.mem_singleton, Fin.ne_of_lt hp12, h1, h2]
              have hsplit : ∑ i : Fin 5, v i = (∑ i ∈ S4, v i) + v t := by
                have hs := Finset.sum_sdiff (Finset.subset_univ S4) (f := v)
                rw [ht, Finset.sum_singleton, add_comm] at hs
                exact hs.symm
              rw [hsplit, hsum4] at hsum
              have h4zero : v p.1 + v p.2 + (v q.1 + v q.2) = 0 := by
                rw [heq, charTwo_add_self]
              have vt0 : v t = 0 := by
                have h1' : v p.1 + v p.2 + v q.1 + v q.2 = 0 := by
                  simpa [add_assoc] using h4zero
                rw [h1', zero_add] at hsum
                exact hsum
              exact hzero t vt0
    let S10 := pairs.image (fun p : Fin 5 × Fin 5 => v p.1 + v p.2)
    have hS10_sub : S10 ⊆ Finset.univ.filter (fun m : V4 => (∑ p, c p * m p) = 0 ∧ isSingI m = true) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      have hp12 : p.1 ≠ p.2 := Fin.ne_of_lt (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hsing p.1 p.2 hp12⟩
      have := map_add (dotV4 c) (v p.1) (v p.2)
      rw [hψ_v p.1, hψ_v p.2, zero_add] at this
      exact this
    have hS10_card : S10.card = 10 := by
      rw [Finset.card_image_of_injOn hinj_p, hpairs_card]
    have hle := (Finset.card_le_card hS10_sub).trans hle6
    omega

private theorem step_bijective_on_Z {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    [DecidableEq K] {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (_hbit : bit ≠ 0) (hk : 9 ≤ k) (Z : Finset K)
    (_hZ0 : (0 : K) ∉ Z) (hZcard : Z.card = 10)
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
    (hZsat : ∀ z ∈ Z, isSingI (evalPhi u f z⁻¹) = true)
    (hNoTwo : ∀ g1 g2 : K →ₗ[ZMod 2] ZMod 2, g1 ≠ 0 → g2 ≠ 0 → g1 ≠ g2 →
      ∃ z ∈ Z, g1 z⁻¹ = 0 ∧ g2 z⁻¹ = 0) :
    Function.Surjective (evalPhi u f) ∧
      Set.InjOn (evalPhi u f) (Z.image (·⁻¹)) ∧
      (Z.image (·⁻¹)).image (evalPhi u f) =
        Finset.univ.filter (fun m : V4 => isSingI m = true) := by
  let Φ := evalPhi u f
  let Zinv := Z.image (·⁻¹)
  have hZinv_card : Zinv.card = 10 := by
    rw [Finset.card_image_of_injective Z inv_injective, hZcard]
  have hV4_rank : Module.finrank (ZMod 2) V4 = 4 := by
    simp [V4]
  have hr_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 4 := by
    simpa [hV4_rank] using Submodule.finrank_le (LinearMap.range Φ)
  have hsurj : Function.Surjective Φ := by
    by_contra hnsurj
    have hSne : LinearMap.range Φ ≠ ⊤ := fun h => hnsurj (LinearMap.range_eq_top.mp h)
    have hr_lt : Module.finrank (ZMod 2) (LinearMap.range Φ) < 4 := by
      by_contra hge
      have heq : Module.finrank (ZMod 2) (LinearMap.range Φ) = 4 := by omega
      exact hSne (Submodule.eq_top_of_finrank_eq (by rw [heq, hV4_rank]))
    have hr_cases : Module.finrank (ZMod 2) (LinearMap.range Φ) = 0 ∨
        Module.finrank (ZMod 2) (LinearMap.range Φ) = 1 ∨
        Module.finrank (ZMod 2) (LinearMap.range Φ) = 2 ∨
        Module.finrank (ZMod 2) (LinearMap.range Φ) = 3 := by omega
    rcases hr_cases with hr0 | hr1 | hr2 | hr3
    · have hbot : LinearMap.range Φ = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hZne
      have h0 : Φ z⁻¹ = 0 := by
        have : Φ z⁻¹ ∈ LinearMap.range Φ := LinearMap.mem_range_self Φ z⁻¹
        rwa [hbot, Submodule.mem_bot] at this
      have hs := hZsat z hz
      change isSingI (Φ z⁻¹) = true at hs
      rw [h0, isSingI_zero] at hs
      exact Bool.false_ne_true hs
    · let b1 := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.range Φ) hr1
      let x0 : V4 := (b1 0).val
      have hx0_ne : x0 ≠ 0 := by
        intro h0
        apply b1.ne_zero 0
        exact Subtype.ext h0
      obtain ⟨p0, hp0⟩ : ∃ p0 : Fin 2 × Fin 2, x0 p0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx0_ne (funext h)
      have hp0_1 : x0 p0 = 1 := by
        generalize x0 p0 = v at hp0 ⊢
        revert v; decide
      let g1 : K →ₗ[ZMod 2] ZMod 2 := (dotV4 (Pi.single p0 1)).comp Φ
      have hg1_val : ∀ z ∈ Z, g1 z⁻¹ = 1 := by
        intro z hz
        have hmem : Φ z⁻¹ ∈ LinearMap.range Φ := LinearMap.mem_range_self Φ z⁻¹
        have hnz : Φ z⁻¹ ≠ 0 := by
          intro h0
          have hs := hZsat z hz
          change isSingI (Φ z⁻¹) = true at hs
          rw [h0, isSingI_zero] at hs
          exact Bool.false_ne_true hs
        have hrepr := b1.sum_repr ⟨Φ z⁻¹, hmem⟩
        rw [Fin.sum_univ_one] at hrepr
        have hc_ne : (b1.repr ⟨Φ z⁻¹, hmem⟩) 0 ≠ 0 := by
          intro hc0
          apply hnz
          have := congrArg Subtype.val hrepr
          simp [hc0] at this
          exact this.symm
        have hc1 : (b1.repr ⟨Φ z⁻¹, hmem⟩) 0 = 1 := by
          generalize (b1.repr ⟨Φ z⁻¹, hmem⟩) 0 = v at hc_ne ⊢
          revert v; decide
        have hxeq : Φ z⁻¹ = x0 := by
          have := congrArg Subtype.val hrepr
          simpa [hc1, x0] using this.symm
        simp only [g1, LinearMap.comp_apply, hxeq, dotV4, LinearMap.coe_mk, AddHom.coe_mk]
        simp [Pi.single_apply, hp0_1]
      have hg1_ne : g1 ≠ 0 := by
        intro h0
        have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hz⟩ := hZne
        have hv := hg1_val z hz
        rw [h0] at hv
        simp at hv
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      let g2 : K →ₗ[ZMod 2] ZMod 2 :=
        basis.constr (ZMod 2) (fun i => if i = i0 then 1 + g1 (basis i0) else 1)
      have hg2_ne : g2 ≠ 0 := by
        intro h0
        have hv : g2 (basis i1) = 1 := by
          dsimp [g2]
          rw [Module.Basis.constr_basis]
          exact ite_eq_right hi01.symm
        rw [h0] at hv
        simp at hv
      have hg12 : g1 ≠ g2 := by
        intro h0
        have hv : g2 (basis i0) = 1 + g1 (basis i0) := by
          dsimp [g2]
          rw [Module.Basis.constr_basis]
          simp
        rw [← h0] at hv
        rcases zmod2_cases (g1 (basis i0)) with h | h <;> rw [h] at hv <;> revert hv <;> decide
      obtain ⟨z, hz, hz1, _⟩ := hNoTwo g1 g2 hg1_ne hg2_ne hg12
      rw [hg1_val z hz] at hz1
      exact one_ne_zero hz1
    · let b2 := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.range Φ) hr2
      let g1 : K →ₗ[ZMod 2] ZMod 2 := (b2.coord 0).comp Φ.rangeRestrict
      let g2 : K →ₗ[ZMod 2] ZMod 2 := (b2.coord 1).comp Φ.rangeRestrict
      have hr_surj : Function.Surjective Φ.rangeRestrict := LinearMap.surjective_rangeRestrict Φ
      obtain ⟨w0, hw0⟩ := hr_surj (b2 0)
      obtain ⟨w1, hw1⟩ := hr_surj (b2 1)
      have hg1_ne : g1 ≠ 0 := by
        intro h0
        have : g1 w0 = 1 := by simp [g1, hw0]
        rw [h0] at this; simp at this
      have hg2_ne : g2 ≠ 0 := by
        intro h0
        have : g2 w1 = 1 := by simp [g2, hw1]
        rw [h0] at this; simp at this
      have hg12 : g1 ≠ g2 := by
        intro h0
        have h1 : g1 w0 = 1 := by simp [g1, hw0]
        have h2 : g2 w0 = 0 := by simp [g2, hw0]
        rw [h0, h2] at h1
        exact one_ne_zero h1.symm
      obtain ⟨z, hz, hz1, hz2⟩ := hNoTwo g1 g2 hg1_ne hg2_ne hg12
      have hnz : Φ z⁻¹ ≠ 0 := by
        intro h0
        have hs := hZsat z hz
        change isSingI (Φ z⁻¹) = true at hs
        rw [h0, isSingI_zero] at hs
        exact Bool.false_ne_true hs
      apply hnz
      have hrr : Φ.rangeRestrict z⁻¹ = 0 := by
        apply b2.ext_elem
        intro i
        fin_cases i
        · simpa [g1] using hz1
        · simpa [g2] using hz2
      exact congrArg Subtype.val hrr
    · obtain ⟨ψ0, hψ0_ne, hψ0_ker⟩ := exists_annihilator_V4 (LinearMap.range Φ) hSne
      have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker ψ0) = 3 := by
        have hd := ψ0.finrank_range_add_finrank_ker
        rw [hV4_rank] at hd
        have hr_pos : 0 < Module.finrank (ZMod 2) (LinearMap.range ψ0) := by
          rw [Module.finrank_pos_iff]
          obtain ⟨m, hm⟩ : ∃ m : V4, ψ0 m ≠ 0 := by
            by_contra h
            push Not at h
            exact hψ0_ne (LinearMap.ext h)
          exact ⟨⟨⟨ψ0 m, LinearMap.mem_range_self ψ0 m⟩, 0,
            fun h => hm (congrArg Subtype.val h)⟩⟩
        have hr_le1 : Module.finrank (ZMod 2) (LinearMap.range ψ0) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range ψ0)
        omega
      have hker_eq : LinearMap.range Φ = LinearMap.ker ψ0 :=
        Submodule.eq_of_le_of_finrank_eq hψ0_ker (by rw [hr3, hdim_ker])
      obtain ⟨c0, rfl⟩ := V4_linear_eq_dot ψ0
      have hc0_ne : c0 ≠ 0 := by
        intro h0
        apply hψ0_ne
        ext m
        simp [dotV4, h0]
      obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩, hcov⟩ := avoidDim3_spec c0 hc0_ne
      let c1 := (avoidDim3Table c0).1
      let c2 := (avoidDim3Table c0).2
      let g1 : K →ₗ[ZMod 2] ZMod 2 := (dotV4 c1).comp Φ
      let g2 : K →ₗ[ZMod 2] ZMod 2 := (dotV4 c2).comp Φ
      have hx1_mem : x1 ∈ LinearMap.range Φ := by
        rw [hker_eq, LinearMap.mem_ker]
        exact hx1.2.1
      have hx2_mem : x2 ∈ LinearMap.range Φ := by
        rw [hker_eq, LinearMap.mem_ker]
        exact hx2.2.1
      have hx3_mem : x3 ∈ LinearMap.range Φ := by
        rw [hker_eq, LinearMap.mem_ker]
        exact hx3.2.1
      obtain ⟨w1, hw1⟩ := hx1_mem
      obtain ⟨w2, hw2⟩ := hx2_mem
      obtain ⟨w3, hw3⟩ := hx3_mem
      have hg1_ne : g1 ≠ 0 := by
        intro h0
        have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w1) h0
        simp only [g1, LinearMap.comp_apply, hw1, LinearMap.zero_apply, dotV4,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        exact hx1.2.2 this
      have hg2_ne : g2 ≠ 0 := by
        intro h0
        have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w2) h0
        simp only [g2, LinearMap.comp_apply, hw2, LinearMap.zero_apply, dotV4,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        exact hx2.2.2 this
      have hg12 : g1 ≠ g2 := by
        intro h0
        have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w3) h0
        simp only [g1, g2, LinearMap.comp_apply, hw3, dotV4,
          LinearMap.coe_mk, AddHom.coe_mk] at this
        exact hx3.2.2 this
      obtain ⟨z, hz, hz1, hz2⟩ := hNoTwo g1 g2 hg1_ne hg2_ne hg12
      have h0_mem : Φ z⁻¹ ∈ LinearMap.ker (dotV4 c0) := by
        rw [← hker_eq]
        exact LinearMap.mem_range_self Φ z⁻¹
      have hc0z : (∑ p, c0 p * Φ z⁻¹ p) = 0 := h0_mem
      rcases hcov (Φ z⁻¹) hc0z (hZsat z hz) with h | h
      · exact h hz1
      · exact h hz2
  let SI := Finset.univ.filter (fun m : V4 => isSingI m = true)
  have him_sub : Zinv.image Φ ⊆ SI := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    rw [Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZsat z hz⟩
  have him_eq : Zinv.image Φ = SI := by
    by_contra hne
    have hss : Zinv.image Φ ⊂ SI := ssubset_iff_subset_ne.mpr ⟨him_sub, hne⟩
    obtain ⟨m, hmSI, hm_nmem⟩ := Finset.exists_of_ssubset hss
    have hm_sing : isSingI m = true := (Finset.mem_filter.mp hmSI).2
    have hmiss := avoidMiss_spec m hm_sing
    let c1 := (avoidMissTable m).1
    let c2 := (avoidMissTable m).2
    let g1 : K →ₗ[ZMod 2] ZMod 2 := (dotV4 c1).comp Φ
    let g2 : K →ₗ[ZMod 2] ZMod 2 := (dotV4 c2).comp Φ
    have hg1_ne : g1 ≠ 0 := by
      intro h0
      apply hmiss.1
      ext p
      obtain ⟨w, hw⟩ := hsurj (Pi.single p 1)
      have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w) h0
      simp only [g1, LinearMap.comp_apply, hw, LinearMap.zero_apply] at this
      rwa [dotV4_single] at this
    have hg2_ne : g2 ≠ 0 := by
      intro h0
      apply hmiss.2.1
      ext p
      obtain ⟨w, hw⟩ := hsurj (Pi.single p 1)
      have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w) h0
      simp only [g2, LinearMap.comp_apply, hw, LinearMap.zero_apply] at this
      rwa [dotV4_single] at this
    have hg12 : g1 ≠ g2 := by
      intro h0
      apply hmiss.2.2.1
      ext p
      obtain ⟨w, hw⟩ := hsurj (Pi.single p 1)
      have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g w) h0
      simp only [g1, g2, LinearMap.comp_apply, hw] at this
      rwa [dotV4_single, dotV4_single] at this
    obtain ⟨z, hz, hz1, hz2⟩ := hNoTwo g1 g2 hg1_ne hg2_ne hg12
    have hne_m : Φ z⁻¹ ≠ m := by
      intro hzm
      apply hm_nmem
      rw [← hzm]
      exact Finset.mem_image_of_mem Φ (Finset.mem_image_of_mem (·⁻¹) hz)
    rcases hmiss.2.2.2 (Φ z⁻¹) (hZsat z hz) hne_m with h | h
    · exact h hz1
    · exact h hz2
  have hinj : Set.InjOn Φ Zinv := by
    rw [← Finset.card_image_iff, him_eq, card_isSingI, hZinv_card]
  exact ⟨hsurj, hinj, him_eq⟩

private theorem exists_two_compl (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e : Fin 5, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ d ≠ e := by
  revert a b c
  decide

private theorem zmod2_tri_solve (x0 x1 x2 x3 : ZMod 2)
    (h0 : x0 + x2 + x3 = 0) (h1 : x0 + x1 + x3 = 0) (h2 : x1 + x2 + x3 = 0) :
    x0 = x1 ∧ x1 = x2 ∧ x3 = 0 := by
  revert x0 x1 x2 x3
  decide

private theorem triangle_relation {K : Type} [Field K] [Algebra (ZMod 2) K]
    (Φ : K →ₗ[ZMod 2] V4) (hsurj : Function.Surjective Φ)
    (Z : Finset K) (w : Fin 5 → Fin 5 → K)
    (hZpair : ∀ z ∈ Z, ∃ i j : Fin 5, i ≠ j ∧ z⁻¹ = w i j)
    (hw_phi : ∀ i j : Fin 5, i ≠ j → Φ (w i j) = M5 i + M5 j)
    (hw_sym : ∀ i j : Fin 5, w i j = w j i)
    (hNoTwo : ∀ g1 g2 : K →ₗ[ZMod 2] ZMod 2, g1 ≠ 0 → g2 ≠ 0 → g1 ≠ g2 →
      ∃ z ∈ Z, g1 z⁻¹ = 0 ∧ g2 z⁻¹ = 0)
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    w a b + w b c + w c a = 0 := by
  by_contra htri
  obtain ⟨d, e, hda, hdb, hdc, hea, heb, hec, hde⟩ := exists_two_compl a b c hab hac hbc
  let f4 : Fin 4 → Fin 5 := ![a, b, c, d]
  have hf4_ne : ∀ i : Fin 4, f4 i ≠ e := by
    intro i
    fin_cases i <;> dsimp [f4]
    · exact hea.symm
    · exact heb.symm
    · exact hec.symm
    · exact hde
  have hf4_inj : Function.Injective f4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f4] at hij ⊢
    all_goals first
      | exact absurd hij hab
      | exact absurd hij hac
      | exact absurd hij hda.symm
      | exact absurd hij hab.symm
      | exact absurd hij hbc
      | exact absurd hij hdb.symm
      | exact absurd hij hac.symm
      | exact absurd hij hbc.symm
      | exact absurd hij hdc.symm
      | exact absurd hij hda
      | exact absurd hij hdb
      | exact absurd hij hdc
  have hm4_ind : LinearIndependent (ZMod 2) (fun i : Fin 4 => M5 (f4 i)) := by
    have hcomp := (M5_four_indep e).comp (fun i : Fin 4 => ⟨f4 i, hf4_ne i⟩) (fun i j h => by
      apply hf4_inj
      exact congrArg Subtype.val h)
    exact hcomp
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_linearIndependent hm4_ind ![0, 0, 0, 1]
  have hφa : φ (M5 a) = 0 := hφ 0
  have hφb : φ (M5 b) = 0 := hφ 1
  have hφc : φ (M5 c) = 0 := hφ 2
  have hφd : φ (M5 d) = 1 := hφ 3
  have hφe : φ (M5 e) = 1 := by
    let S4 : Finset (Fin 5) := {a, b, c, d}
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hdc.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hbc, hdb.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, hda.symm]
    have hc_rem : (Finset.univ \ S4).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hS4_card]
    have he_mem : e ∈ Finset.univ \ S4 := by
      simp [S4, hea, heb, hec, hde.symm]
    have h_univ : Finset.univ \ S4 = {e} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc_rem
      rw [hx, Finset.mem_singleton] at he_mem
      rw [hx, he_mem]
    have hsum4 : ∑ i ∈ S4, M5 i = M5 a + M5 b + M5 c + M5 d := by
      simp only [S4]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · abel
      · simp [hdc.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hbc, hdb.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, hda.symm]
    have hsum5 : M5 a + M5 b + M5 c + M5 d + M5 e = 0 := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ S4) (f := M5)
      rw [h_univ, Finset.sum_singleton, hsum4, M5_sum, add_comm] at hsp
      exact hsp
    have he_eq : M5 e = M5 a + M5 b + M5 c + M5 d :=
      (charTwo_eq_iff (M5 e) (M5 a + M5 b + M5 c + M5 d)).mp
        (by rw [add_comm]; exact hsum5)
    rw [he_eq, map_add, map_add, map_add, hφa, hφb, hφc, hφd]
    decide
  let u4 : Fin 4 → K := ![w a b, w b c, w c a, w d e]
  have hu4_ind : LinearIndependent (ZMod 2) u4 := by
    rw [Fintype.linearIndependent_iff]
    intro cs hcs
    have hφ_sum : Φ (∑ i : Fin 4, cs i • u4 i) = 0 := by
      rw [hcs, map_zero]
    rw [Fin.sum_univ_four] at hφ_sum
    dsimp [u4] at hφ_sum
    simp only [map_add, map_smul] at hφ_sum
    rw [hw_phi a b hab, hw_phi b c hbc, hw_phi c a hac.symm, hw_phi d e hde] at hφ_sum
    have hde_eq : M5 d + M5 e = M5 a + M5 b + M5 c := by
      have hS4_card : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdc.symm]
        · simp [Finset.mem_insert, Finset.mem_singleton, hbc, hdb.symm]
        · simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, hda.symm]
      have hc_rem : (Finset.univ \ ({a, b, c, d} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hS4_card]
      have he_mem : e ∈ Finset.univ \ ({a, b, c, d} : Finset (Fin 5)) := by
        simp [hea, heb, hec, hde.symm]
      have h_univ : Finset.univ \ ({a, b, c, d} : Finset (Fin 5)) = {e} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc_rem
        rw [hx, Finset.mem_singleton] at he_mem
        rw [hx, he_mem]
      have hsp := Finset.sum_sdiff (Finset.subset_univ ({a, b, c, d} : Finset (Fin 5))) (f := M5)
      rw [h_univ, Finset.sum_singleton, M5_sum] at hsp
      have hsum4 : ∑ i ∈ ({a, b, c, d} : Finset (Fin 5)), M5 i = M5 a + M5 b + M5 c + M5 d := by
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · abel
        · simp [hdc.symm]
        · simp [Finset.mem_insert, Finset.mem_singleton, hbc, hdb.symm]
        · simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, hda.symm]
      rw [hsum4] at hsp
      have h2d : M5 d + M5 d = 0 := charTwo_add_self (M5 d)
      have hsp' : M5 e + M5 a + M5 b + M5 c + M5 d = 0 := by
        simpa [add_assoc] using hsp
      calc M5 d + M5 e = M5 d + (M5 e + (M5 e + M5 a + M5 b + M5 c + M5 d)) := by
            rw [hsp', add_zero]
        _ = M5 a + M5 b + M5 c := by
            have : M5 d + (M5 e + (M5 e + M5 a + M5 b + M5 c + M5 d)) =
                (M5 d + M5 d) + (M5 e + M5 e) + M5 a + M5 b + M5 c := by abel
            rw [this, h2d, charTwo_add_self (M5 e), zero_add, zero_add]
    rw [hde_eq] at hφ_sum
    have hlin : (cs 0 + cs 2 + cs 3) • M5 a + (cs 0 + cs 1 + cs 3) • M5 b +
        (cs 1 + cs 2 + cs 3) • M5 c + (0 : ZMod 2) • M5 d = 0 := by
      have h1 : (cs 0 + cs 2 + cs 3) • M5 a + (cs 0 + cs 1 + cs 3) • M5 b +
          (cs 1 + cs 2 + cs 3) • M5 c + (0 : ZMod 2) • M5 d =
          cs 0 • (M5 a + M5 b) + cs 1 • (M5 b + M5 c) + cs 2 • (M5 c + M5 a) +
            cs 3 • (M5 a + M5 b + M5 c) := by
        simp only [smul_add, add_smul, zero_smul, add_zero]
        abel
      rw [h1, hφ_sum]
    have hcoeff := (Fintype.linearIndependent_iff.mp hm4_ind)
      ![cs 0 + cs 2 + cs 3, cs 0 + cs 1 + cs 3, cs 1 + cs 2 + cs 3, 0]
      (by simpa [Fin.sum_univ_four, f4] using hlin)
    have hc0 : cs 0 + cs 2 + cs 3 = 0 := hcoeff 0
    have hc1 : cs 0 + cs 1 + cs 3 = 0 := hcoeff 1
    have hc2 : cs 1 + cs 2 + cs 3 = 0 := hcoeff 2
    have hcs_eq := zmod2_tri_solve (cs 0) (cs 1) (cs 2) (cs 3) hc0 hc1 hc2
    rcases hcs_eq with ⟨h01, h12, h30⟩
    rw [Fin.sum_univ_four] at hcs
    simp only [u4, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, ← h01, ← h12, h30, zero_smul, add_zero] at hcs
    have hsum_u : cs 0 • (w a b + w b c + w c a) = 0 := by
      simpa [smul_add, add_assoc] using hcs
    have hcs0 : cs 0 = 0 := (smul_eq_zero.mp hsum_u).resolve_right htri
    intro i
    fin_cases i
    · exact hcs0
    · exact h01.symm.trans hcs0
    · exact (h01.trans h12).symm.trans hcs0
    · exact h30
  obtain ⟨g2, hg2⟩ := exists_linearMap_of_linearIndependent hu4_ind ![1, 1, 1, 1]
  let g1 : K →ₗ[ZMod 2] ZMod 2 := φ.comp Φ
  have hg1_ne : g1 ≠ 0 := by
    intro h0
    obtain ⟨wd, hwd⟩ := hsurj (M5 d)
    have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g wd) h0
    simp only [g1, LinearMap.comp_apply, hwd, hφd, LinearMap.zero_apply] at this
    exact one_ne_zero this
  have hg2_ne : g2 ≠ 0 := by
    intro h0
    have := congrArg (fun (g : K →ₗ[ZMod 2] ZMod 2) => g (w a b)) h0
    have hg20 : g2 (w a b) = 1 := by simpa [u4] using hg2 0
    rw [hg20] at this
    exact one_ne_zero this
  have hg12 : g1 ≠ g2 := by
    intro h0
    have h1 : g1 (w a b) = 0 := by
      simp [g1, hw_phi a b hab, hφa, hφb]
    have h2 : g2 (w a b) = 1 := by simpa [u4] using hg2 0
    rw [h0, h2] at h1
    exact one_ne_zero h1
  obtain ⟨z, hz, hz1, hz2⟩ := hNoTwo g1 g2 hg1_ne hg2_ne hg12
  obtain ⟨i, j, hij, hzw⟩ := hZpair z hz
  have h5_cases : ∀ x : Fin 5, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
    intro x
    have hS : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · rfl
      · simp [hde]
      · simp [Finset.mem_insert, Finset.mem_singleton, hdc.symm, hec.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hbc, hdb.symm, heb.symm]
      · simp [Finset.mem_insert, Finset.mem_singleton, hab, hac, hda.symm, hea.symm]
    have hx : x ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by rw [hS]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hg1_val : g1 (w i j) = φ (M5 i) + φ (M5 j) := by
    simp [g1, hw_phi i j hij]
  rw [hzw] at hz1 hz2
  have hg2_ab : g2 (w a b) = 1 := by simpa [u4] using hg2 0
  have hg2_ba : g2 (w b a) = 1 := by rw [hw_sym b a]; exact hg2_ab
  have hg2_bc : g2 (w b c) = 1 := by simpa [u4] using hg2 1
  have hg2_cb : g2 (w c b) = 1 := by rw [hw_sym c b]; exact hg2_bc
  have hg2_ca : g2 (w c a) = 1 := by simpa [u4] using hg2 2
  have hg2_ac : g2 (w a c) = 1 := by rw [hw_sym a c]; exact hg2_ca
  have hg2_de : g2 (w d e) = 1 := by simpa [u4] using hg2 3
  have hg2_ed : g2 (w e d) = 1 := by rw [hw_sym e d]; exact hg2_de
  rcases h5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases h5_cases j with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hij
  · rw [hg2_ab] at hz2; exact one_ne_zero hz2
  · rw [hg2_ac] at hz2; exact one_ne_zero hz2
  · rw [hg1_val, hφa, hφd, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφa, hφe, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg2_ba] at hz2; exact one_ne_zero hz2
  · exact absurd rfl hij
  · rw [hg2_bc] at hz2; exact one_ne_zero hz2
  · rw [hg1_val, hφb, hφd, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφb, hφe, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg2_ca] at hz2; exact one_ne_zero hz2
  · rw [hg2_cb] at hz2; exact one_ne_zero hz2
  · exact absurd rfl hij
  · rw [hg1_val, hφc, hφd, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφc, hφe, zero_add] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφd, hφa, add_zero] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφd, hφb, add_zero] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφd, hφc, add_zero] at hz1; exact one_ne_zero hz1
  · exact absurd rfl hij
  · rw [hg2_de] at hz2; exact one_ne_zero hz2
  · rw [hg1_val, hφe, hφa, add_zero] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφe, hφb, add_zero] at hz1; exact one_ne_zero hz1
  · rw [hg1_val, hφe, hφc, add_zero] at hz1; exact one_ne_zero hz1
  · rw [hg2_ed] at hz2; exact one_ne_zero hz2
  · exact absurd rfl hij

private theorem main_forward {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    [DecidableEq K] {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (_hbit : bit ≠ 0) (hk : 9 ≤ k) (Z : Finset K)
    (_hZ0 : (0 : K) ∉ Z) (hZcard : Z.card = 10)
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
    (hZsat : ∀ z ∈ Z, isSingI (evalPhi u f z⁻¹) = true)
    (hNoTwo : ∀ g1 g2 : K →ₗ[ZMod 2] ZMod 2, g1 ≠ 0 → g2 ≠ 0 → g1 ≠ g2 →
      ∃ z ∈ Z, g1 z⁻¹ = 0 ∧ g2 z⁻¹ = 0) :
    ∃ b : Fin 5 → K, (∑ i, b i) = 0 ∧
      (∀ i : Fin 5, LinearIndependent (ZMod 2) (fun j : {j : Fin 5 // j ≠ i} => b j.val)) ∧
      ∀ z : K, z ∈ Z ↔ ∃ i j : Fin 5, i ≠ j ∧ z⁻¹ = b i + b j := by
  let Φ := evalPhi u f
  let Zinv := Z.image (·⁻¹)
  obtain ⟨hsurj, hinj, him⟩ := step_bijective_on_Z basis bit _hbit hk Z _hZ0 hZcard u f hZsat hNoTwo
  have hex : ∀ i j : Fin 5, i ≠ j → ∃ w ∈ Zinv, Φ w = M5 i + M5 j := by
    intro i j hij
    have hm : M5 i + M5 j ∈ Finset.univ.filter (fun m : V4 => isSingI m = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, M5_pair_singI i j hij⟩
    rw [← him, Finset.mem_image] at hm
    exact hm
  let w : Fin 5 → Fin 5 → K := fun i j =>
    if h : i = j then 0 else Classical.choose (hex i j h)
  have hw_mem : ∀ i j : Fin 5, i ≠ j → w i j ∈ Zinv := fun i j hij => by
    simp only [w, dite_eq_right hij]
    exact (Classical.choose_spec (hex i j hij)).1
  have hw_phi : ∀ i j : Fin 5, i ≠ j → Φ (w i j) = M5 i + M5 j := fun i j hij => by
    simp only [w, dite_eq_right hij]
    exact (Classical.choose_spec (hex i j hij)).2
  have hw_sym : ∀ i j : Fin 5, w i j = w j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · apply hinj (hw_mem i j hij) (hw_mem j i (Ne.symm hij))
      rw [hw_phi i j hij, hw_phi j i (Ne.symm hij), add_comm]
  have hZpair : ∀ z ∈ Z, ∃ i j : Fin 5, i ≠ j ∧ z⁻¹ = w i j := by
    intro z hz
    have hz_im : Φ z⁻¹ ∈ Zinv.image Φ :=
      Finset.mem_image_of_mem Φ (Finset.mem_image_of_mem (·⁻¹) hz)
    rw [him, Finset.mem_filter] at hz_im
    obtain ⟨i, j, hij, hm⟩ := M5_pair_surj (Φ z⁻¹) hz_im.2
    refine ⟨i, j, hij, ?_⟩
    apply hinj (Finset.mem_image_of_mem (·⁻¹) hz) (hw_mem i j hij)
    rw [hw_phi i j hij, hm]
  have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → w a b + w b c + w c a = 0 :=
    triangle_relation Φ hsurj Z w hZpair hw_phi hw_sym hNoTwo
  have htri' : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → w x y + w y z = w x z := by
    intro x y z hxy hxz hyz
    have ht := htri x y z hxy hxz hyz
    rw [hw_sym z x] at ht
    have h1 : (w x y + w y z) + w x z = 0 := by simpa [add_assoc] using ht
    exact (charTwo_eq_iff _ _).mp h1
  let b : Fin 5 → K := fun i => match i with
    | 0 => w 1 2 + w 3 4
    | 1 => w 0 2 + w 3 4
    | 2 => w 0 1 + w 3 4
    | 3 => w 0 1 + w 2 4
    | 4 => w 0 1 + w 2 3
  have hb_sum : (∑ i : Fin 5, b i) = 0 := by
    rw [Fin.sum_univ_five]
    have h012 := htri 0 1 2 (by decide) (by decide) (by decide)
    have h234 := htri 2 3 4 (by decide) (by decide) (by decide)
    dsimp [b]
    have hsum_id : (w 1 2 + w 3 4) + (w 0 2 + w 3 4) + (w 0 1 + w 3 4) +
        (w 0 1 + w 2 4) + (w 0 1 + w 2 3) =
        (w 0 1 + w 1 2 + w 2 0) + (w 2 3 + w 3 4 + w 4 2) +
          (w 0 1 + w 0 1) + (w 3 4 + w 3 4) := by
      rw [hw_sym 2 0, hw_sym 4 2]
      abel
    simp [hsum_id, h012, h234, charTwo_add_self]
  have hb_pair : ∀ i j : Fin 5, i ≠ j → b i + b j = w i j := by
    have hlt : ∀ i j : Fin 5, i < j → b i + b j = w i j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | dsimp [b]
      · have t := htri' 0 2 1 (by decide) (by decide) (by decide)
        rw [hw_sym 2 1] at t
        calc (w 1 2 + w 3 4) + (w 0 2 + w 3 4) = (w 0 2 + w 1 2) + (w 3 4 + w 3 4) := by abel
          _ = w 0 1 := by rw [t, charTwo_add_self, add_zero]
      · have t := htri' 0 1 2 (by decide) (by decide) (by decide)
        calc (w 1 2 + w 3 4) + (w 0 1 + w 3 4) = (w 0 1 + w 1 2) + (w 3 4 + w 3 4) := by abel
          _ = w 0 2 := by rw [t, charTwo_add_self, add_zero]
      · have t1 := htri' 0 1 2 (by decide) (by decide) (by decide)
        have t2 := htri' 0 2 4 (by decide) (by decide) (by decide)
        have t3 := htri' 0 4 3 (by decide) (by decide) (by decide)
        rw [hw_sym 4 3] at t3
        calc (w 1 2 + w 3 4) + (w 0 1 + w 2 4) = ((w 0 1 + w 1 2) + w 2 4) + w 3 4 := by abel
          _ = w 0 3 := by rw [t1, t2, t3]
      · have t1 := htri' 0 1 2 (by decide) (by decide) (by decide)
        have t2 := htri' 0 2 3 (by decide) (by decide) (by decide)
        have t3 := htri' 0 3 4 (by decide) (by decide) (by decide)
        calc (w 1 2 + w 3 4) + (w 0 1 + w 2 3) = ((w 0 1 + w 1 2) + w 2 3) + w 3 4 := by abel
          _ = w 0 4 := by rw [t1, t2, t3]
      · have t := htri' 1 0 2 (by decide) (by decide) (by decide)
        rw [hw_sym 1 0] at t
        calc (w 0 2 + w 3 4) + (w 0 1 + w 3 4) = (w 0 1 + w 0 2) + (w 3 4 + w 3 4) := by abel
          _ = w 1 2 := by rw [t, charTwo_add_self, add_zero]
      · have t1 := htri' 1 0 2 (by decide) (by decide) (by decide)
        have t2 := htri' 1 2 4 (by decide) (by decide) (by decide)
        have t3 := htri' 1 4 3 (by decide) (by decide) (by decide)
        rw [hw_sym 1 0] at t1
        rw [hw_sym 4 3] at t3
        calc (w 0 2 + w 3 4) + (w 0 1 + w 2 4) = ((w 0 1 + w 0 2) + w 2 4) + w 3 4 := by abel
          _ = w 1 3 := by rw [t1, t2, t3]
      · have t1 := htri' 1 0 2 (by decide) (by decide) (by decide)
        have t2 := htri' 1 2 3 (by decide) (by decide) (by decide)
        have t3 := htri' 1 3 4 (by decide) (by decide) (by decide)
        rw [hw_sym 1 0] at t1
        calc (w 0 2 + w 3 4) + (w 0 1 + w 2 3) = ((w 0 1 + w 0 2) + w 2 3) + w 3 4 := by abel
          _ = w 1 4 := by rw [t1, t2, t3]
      · have t := htri' 2 4 3 (by decide) (by decide) (by decide)
        rw [hw_sym 4 3] at t
        calc (w 0 1 + w 3 4) + (w 0 1 + w 2 4) = (w 2 4 + w 3 4) + (w 0 1 + w 0 1) := by abel
          _ = w 2 3 := by rw [t, charTwo_add_self, add_zero]
      · have t := htri' 2 3 4 (by decide) (by decide) (by decide)
        calc (w 0 1 + w 3 4) + (w 0 1 + w 2 3) = (w 2 3 + w 3 4) + (w 0 1 + w 0 1) := by abel
          _ = w 2 4 := by rw [t, charTwo_add_self, add_zero]
      · have t := htri' 3 2 4 (by decide) (by decide) (by decide)
        rw [hw_sym 3 2] at t
        calc (w 0 1 + w 2 4) + (w 0 1 + w 2 3) = (w 2 3 + w 2 4) + (w 0 1 + w 0 1) := by abel
          _ = w 3 4 := by rw [t, charTwo_add_self, add_zero]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · rw [add_comm, hw_sym i j]
      exact hlt j i h
  have hPhi_b : ∀ i : Fin 5, Φ (b i) = M5 i := by
    intro i
    fin_cases i
    · dsimp [b]
      rw [map_add, hw_phi 1 2 (by decide), hw_phi 3 4 (by decide)]
      have : M5 1 + M5 2 + (M5 3 + M5 4) = M5 0 := by decide
      exact this
    · dsimp [b]
      rw [map_add, hw_phi 0 2 (by decide), hw_phi 3 4 (by decide)]
      have : M5 0 + M5 2 + (M5 3 + M5 4) = M5 1 := by decide
      exact this
    · dsimp [b]
      rw [map_add, hw_phi 0 1 (by decide), hw_phi 3 4 (by decide)]
      have : M5 0 + M5 1 + (M5 3 + M5 4) = M5 2 := by decide
      exact this
    · dsimp [b]
      rw [map_add, hw_phi 0 1 (by decide), hw_phi 2 4 (by decide)]
      have : M5 0 + M5 1 + (M5 2 + M5 4) = M5 3 := by decide
      exact this
    · dsimp [b]
      rw [map_add, hw_phi 0 1 (by decide), hw_phi 2 3 (by decide)]
      have : M5 0 + M5 1 + (M5 2 + M5 3) = M5 4 := by decide
      exact this
  refine ⟨b, hb_sum, fun i => ?_, fun z => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hphi_g : (∑ j : {j : Fin 5 // j ≠ i}, g j • M5 j.val) = 0 := by
      have h0 : Φ (∑ j : {j : Fin 5 // j ≠ i}, g j • b j.val) = 0 := by
        rw [hg, map_zero]
      simpa [map_sum, map_smul, hPhi_b] using h0
    exact (Fintype.linearIndependent_iff.mp (M5_four_indep i)) g hphi_g x
  · constructor
    · intro hz
      obtain ⟨i, j, hij, hzw⟩ := hZpair z hz
      exact ⟨i, j, hij, hzw.trans (hb_pair i j hij).symm⟩
    · rintro ⟨i, j, hij, hzw⟩
      rw [hb_pair i j hij] at hzw
      have hmem : w i j ∈ Zinv := hw_mem i j hij
      rw [← hzw, Finset.mem_image] at hmem
      obtain ⟨z', hz', hzz⟩ := hmem
      have : z = z' := inv_injective hzz.symm
      rwa [this]

private theorem main_backward {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    [DecidableEq K] {k : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hk : 9 ≤ k) (Z : Finset K) (_hZ0 : (0 : K) ∉ Z)
    (b : Fin 5 → K) (hb_sum : (∑ i : Fin 5, b i) = 0)
    (hb_indep : ∀ i : Fin 5, LinearIndependent (ZMod 2) (fun j : {j : Fin 5 // j ≠ i} => b j.val))
    (hZ_eq : ∀ z : K, z ∈ Z ↔ ∃ i j : Fin 5, i ≠ j ∧ z⁻¹ = b i + b j) :
    (∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, isSingI (evalPhi u f z⁻¹) = true) ∧
    ¬ ∃ Y : Finset K, (0 : K) ∉ Y ∧ Y.card = 3 * 2 ^ (k - 2) ∧ Z ⊆ Y ∧
      ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ y ∈ Y, isSingI (evalPhi u f y⁻¹) = true := by
  let b4 : Fin 4 → K := fun i => b i.castSucc
  have hb4_indep : LinearIndependent (ZMod 2) b4 := by
    have hcomp := (hb_indep 4).comp (fun i : Fin 4 => ⟨i.castSucc, Fin.castSucc_ne_last i⟩)
      (fun i j h => Fin.castSucc_inj.mp (congrArg Subtype.val h))
    exact hcomp
  let W := Submodule.span (ZMod 2) (Set.range b4)
  let _ : DecidablePred (fun w : K => w ∈ W) := Classical.decPred _
  let SW := Finset.univ.filter (fun w : K => w ∈ W ∧ w ≠ 0)
  have hSW_card : SW.card ≤ 15 := by
    let gW : (Fin 4 → ZMod 2) → K := fun c => ∑ i : Fin 4, c i • b4 i
    have hsub : SW ⊆ (Finset.univ.erase (0 : Fin 4 → ZMod 2)).image gW := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw_mem : w ∈ W := hw.2.1
      have hw_ne : w ≠ 0 := hw.2.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
      obtain ⟨c, rfl⟩ := hw_mem
      rw [Finset.mem_image]
      refine ⟨fun i => c i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro hc0
        apply hw_ne
        have hc0' : ∀ i : Fin 4, c i = 0 := congrFun hc0
        simp [Finsupp.sum, hc0']
      · simp [gW, Finsupp.sum_fintype]
    have hc_img : ((Finset.univ.erase (0 : Fin 4 → ZMod 2)).image gW).card ≤ 15 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      decide
    exact (Finset.card_le_card hsub).trans hc_img
  let bad := ((SW ×ˢ SW).image (fun p : K × K => p.1 * p.2⁻¹)) ∪ {(0 : K)}
  have hbad_card : bad.card ≤ 226 := by
    have h1 : bad.card ≤ ((SW ×ˢ SW).image (fun p : K × K => p.1 * p.2⁻¹)).card + 1 :=
      (Finset.card_union_le _ _).trans (by simp)
    have h2 : ((SW ×ˢ SW).image (fun p : K × K => p.1 * p.2⁻¹)).card ≤ SW.card * SW.card :=
      Finset.card_image_le.trans (by rw [Finset.card_product])
    nlinarith
  have hk9 : 512 ≤ 2 ^ k := by
    have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hgood : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, card_K_eq basis]
    omega
  obtain ⟨α, hα⟩ := hgood
  rw [Finset.mem_sdiff] at hα
  have hα0 : α ≠ 0 := fun h => hα.2 (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hα_disj : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 = α * w2 → w1 = 0 ∧ w2 = 0 := by
    intro w1 hw1 w2 hw2 heq
    by_cases hw20 : w2 = 0
    · rw [hw20, mul_zero] at heq
      exact ⟨heq, hw20⟩
    · exfalso
      have hw10 : w1 ≠ 0 := by
        rw [heq]
        exact mul_ne_zero hα0 hw20
      apply hα.2
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(w1, w2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw10⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hw20⟩⟩, ?_⟩
      rw [heq, mul_assoc, mul_inv_cancel₀ hw20, mul_one]
  let v8 : Fin 8 → K := Fin.append b4 (fun i => α * b4 i)
  have hv8_ind : LinearIndependent (ZMod 2) v8 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ j : Fin 8, g j • v8 j =
        (∑ i : Fin 4, g (Fin.castAdd 4 i) • b4 i) +
          α * (∑ i : Fin 4, g (Fin.natAdd 4 i) • b4 i) := by
      have hpart1 : ∑ i : Fin 4, g (Fin.castAdd 4 i) • v8 (Fin.castAdd 4 i) =
          ∑ i : Fin 4, g (Fin.castAdd 4 i) • b4 i :=
        Finset.sum_congr rfl fun i _ => by simp [v8]
      have hpart2 : ∑ i : Fin 4, g (Fin.natAdd 4 i) • v8 (Fin.natAdd 4 i) =
          α * ∑ i : Fin 4, g (Fin.natAdd 4 i) • b4 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [v8]
        rw [Fin.append_right, mul_smul_comm]
      change ∑ j : Fin (4 + 4), g j • v8 j = _
      rw [Fin.sum_univ_add, hpart1, hpart2]
    rw [hsplit] at hg
    let w1 := ∑ i : Fin 4, g (Fin.castAdd 4 i) • b4 i
    let w2 := ∑ i : Fin 4, g (Fin.natAdd 4 i) • b4 i
    have hw1 : w1 ∈ W := Submodule.sum_mem W fun i _ =>
      Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self i))
    have hw2 : w2 ∈ W := Submodule.sum_mem W fun i _ =>
      Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_range_self i))
    have heq : w1 = α * w2 := (charTwo_eq_iff w1 (α * w2)).mp hg
    obtain ⟨hz1, hz2⟩ := hα_disj w1 hw1 w2 hw2 heq
    have hg1 := Fintype.linearIndependent_iff.mp hb4_indep _ hz1
    have hg2 := Fintype.linearIndependent_iff.mp hb4_indep _ hz2
    change ∀ j : Fin (4 + 4), g j = 0
    intro j
    cases j using Fin.addCases with
    | left i => exact hg1 i
    | right i => exact hg2 i
  let t0 : Fin 8 → ZMod 2 := Fin.append (fun i : Fin 4 => M5 i.castSucc (0, 0))
    (fun i : Fin 4 => M5 i.castSucc (0, 1))
  let t1 : Fin 8 → ZMod 2 := Fin.append (fun i : Fin 4 => M5 i.castSucc (1, 0))
    (fun i : Fin 4 => M5 i.castSucc (1, 1))
  obtain ⟨f0, hf0⟩ := exists_linearMap_of_linearIndependent hv8_ind t0
  obtain ⟨f1, hf1⟩ := exists_linearMap_of_linearIndependent hv8_ind t1
  let u : Fin 2 → K := ![1, α]
  let f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := ![f0, f1]
  have hPhi_b : ∀ i : Fin 5, evalPhi u f (b i) = M5 i := by
    have hPhi4 : ∀ i : Fin 4, evalPhi u f (b i.castSucc) = M5 i.castSucc := by
      intro i
      ext p
      rcases p with ⟨r, c⟩
      fin_cases r <;> fin_cases c
      · dsimp [evalPhi, u, f]
        rw [mul_one]
        simpa [v8, t0, b4] using hf0 (Fin.castAdd 4 i)
      · dsimp [evalPhi, u, f]
        rw [mul_comm]
        have h := hf0 (Fin.natAdd 4 i)
        dsimp [v8, t0, b4] at h
        rw [Fin.append_right, Fin.append_right] at h
        exact h
      · dsimp [evalPhi, u, f]
        rw [mul_one]
        simpa [v8, t1, b4] using hf1 (Fin.castAdd 4 i)
      · dsimp [evalPhi, u, f]
        rw [mul_comm]
        have h := hf1 (Fin.natAdd 4 i)
        dsimp [v8, t1, b4] at h
        rw [Fin.append_right, Fin.append_right] at h
        exact h
    intro i
    fin_cases i <;> dsimp
    · exact hPhi4 0
    · exact hPhi4 1
    · exact hPhi4 2
    · exact hPhi4 3
    · have hb4_sum : b 4 = b 0 + b 1 + b 2 + b 3 := by
        rw [Fin.sum_univ_five] at hb_sum
        exact (charTwo_eq_iff (b 4) (b 0 + b 1 + b 2 + b 3)).mp
          (by rw [← hb_sum]; abel)
      have hm4_sum : M5 4 = M5 0 + M5 1 + M5 2 + M5 3 := by decide
      have h0 : evalPhi u f (b 0) = M5 0 := hPhi4 0
      have h1 : evalPhi u f (b 1) = M5 1 := hPhi4 1
      have h2 : evalPhi u f (b 2) = M5 2 := hPhi4 2
      have h3 : evalPhi u f (b 3) = M5 3 := hPhi4 3
      rw [hb4_sum, map_add, map_add, map_add, h0, h1, h2, h3, hm4_sum]
  constructor
  · refine ⟨u, f, fun z hz => ?_⟩
    obtain ⟨i, j, hij, hzw⟩ := (hZ_eq z).mp hz
    rw [hzw, map_add, hPhi_b i, hPhi_b j]
    exact M5_pair_singI i j hij
  · rintro ⟨Y, hY0, hYcard, hZY, u', f', hYsat⟩
    let Φ' := evalPhi u' f'
    let v : Fin 5 → V4 := fun i => Φ' (b i)
    have hv_sum : (∑ i : Fin 5, v i) = 0 := by
      simp only [v, ← map_sum, hb_sum, map_zero]
    have hv_sing : ∀ i j : Fin 5, i ≠ j → isSingI (v i + v j) = true := by
      intro i j hij
      have hne0 : b i + b j ≠ 0 := by
        intro h0
        have hi0 : ∃ t : Fin 5, t ≠ i ∧ t ≠ j := by
          fin_cases i <;> fin_cases j <;> decide
        obtain ⟨t, hti, htj⟩ := hi0
        let g : {x : Fin 5 // x ≠ t} → ZMod 2 := fun x =>
          if x.val = i ∨ x.val = j then 1 else 0
        have hg : ∑ x : {x : Fin 5 // x ≠ t}, g x • b x.val = 0 := by
          let si : {x : Fin 5 // x ≠ t} := ⟨i, hti.symm⟩
          let sj : {x : Fin 5 // x ≠ t} := ⟨j, htj.symm⟩
          have hij_s : sj ≠ si := fun h => hij (congrArg Subtype.val h).symm
          have hsub : ∑ x : {x : Fin 5 // x ≠ t}, g x • b x.val = b i + b j := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ si)]
            rw [← Finset.add_sum_erase (Finset.univ.erase si) _
              (Finset.mem_erase.mpr ⟨hij_s, Finset.mem_univ sj⟩)]
            have hrest : ∑ x ∈ (Finset.univ.erase si).erase sj, g x • b x.val = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hne_j : x ≠ sj := (Finset.mem_erase.mp hx).1
              have hne_i : x ≠ si := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxi : x.val ≠ i := fun e => hne_i (Subtype.ext e)
              have hxj : x.val ≠ j := fun e => hne_j (Subtype.ext e)
              simp [g, hxi, hxj]
            rw [hrest, add_zero]
            simp [g, si, sj]
          rw [hsub, h0]
        have hgi := (Fintype.linearIndependent_iff.mp (hb_indep t)) g hg ⟨i, hti.symm⟩
        simp [g] at hgi
      have hz_mem : (b i + b j)⁻¹ ∈ Z := (hZ_eq _).mpr ⟨i, j, hij, inv_inv (b i + b j)⟩
      have hsat := hYsat (b i + b j)⁻¹ (hZY hz_mem)
      rw [inv_inv] at hsat
      simpa [v, Φ', map_add] using hsat
    have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := M5_span_four v hv_sum hv_sing
    have hsurj : Function.Surjective Φ' := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
      rintro m ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
    have hfib : ∀ m : V4,
        (Finset.univ.filter (fun w : K => Φ' w = m)).card =
          (Finset.univ.filter (fun w : K => Φ' w = 0)).card := by
      intro m
      obtain ⟨wm, hwm⟩ := hsurj m
      have hm2 : m + m = 0 := charTwo_add_self m
      refine Finset.card_bij (fun w _ => w + wm) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, hw.2, hwm, hm2]
      · intro w1 _ w2 _ h
        exact add_right_cancel h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨w + wm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_add, hw.2, hwm, zero_add]
        · rw [add_assoc, charTwo_add_self, add_zero]
    have hsum_card : 16 * (Finset.univ.filter (fun w : K => Φ' w = 0)).card = 2 ^ k := by
      have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset K))
        (t := (Finset.univ : Finset V4)) (g := Φ')
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hpart
      have h16 : ∑ m : V4, (Finset.univ.filter (fun w : K => Φ' w = m)).card =
          16 * (Finset.univ.filter (fun w : K => Φ' w = 0)).card := by
        simp_rw [hfib]
        simp [Finset.sum_const, V4]
      rw [← h16, hpart, card_K_eq basis]
    have hk4 : 2 ^ k = 16 * 2 ^ (k - 4) := by
      have : k = (k - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add, mul_comm]
      norm_num
    have hker_card : (Finset.univ.filter (fun w : K => Φ' w = 0)).card = 2 ^ (k - 4) := by
      omega
    let SI := Finset.univ.filter (fun m : V4 => isSingI m = true)
    have hY_sub : Y.image (·⁻¹) ⊆ Finset.univ.filter (fun w : K => Φ' w ∈ SI) := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYsat y hy⟩⟩
    have hfilter_card : (Finset.univ.filter (fun w : K => Φ' w ∈ SI)).card = 10 * 2 ^ (k - 4) := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := SI) (g := Φ')]
      simp_rw [hfib, hker_card]
      rw [Finset.sum_const, card_isSingI, smul_eq_mul]
    have hle : Y.card ≤ 10 * 2 ^ (k - 4) := by
      calc Y.card = (Y.image (·⁻¹)).card := (Finset.card_image_of_injective Y inv_injective).symm
        _ ≤ (Finset.univ.filter (fun w : K => Φ' w ∈ SI)).card := Finset.card_le_card hY_sub
        _ = 10 * 2 ^ (k - 4) := hfilter_card
    have hk24 : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by
      have : k - 2 = (k - 4) + 2 := by omega
      rw [this, pow_add, mul_comm]
      norm_num
    rw [hYcard, hk24] at hle
    have hpos : 0 < 2 ^ (k - 4) := Nat.pow_pos (by decide)
    omega

end PEqualNP.Outside.L_meta_57335_aux

theorem PEqualNP.Outside.L_meta_57335 : (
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
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  9 ≤ k → k % 2 = 1 → ∀ Z : Finset K, (0 : K) ∉ Z → Z.card = 10 →
    ((serves 1 Z ∧ ¬ ∃ Y : Finset K, (0 : K) ∉ Y ∧ Z ⊆ Y ∧
      serves 1 Y ∧ Y.card = 3 * 2^(k-2)) ↔
    ∃ b : Fin 5 → K, (∑ i, b i) = 0 ∧
      (∀ i : Fin 5, LinearIndependent F (fun j : {j : Fin 5 // j ≠ i} => b j.val)) ∧
      ∀ z : K, z ∈ Z ↔ ∃ i j : Fin 5, i ≠ j ∧ z⁻¹ = b i + b j)) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves hk hodd Z hZ0 hZcard
  have hserves : ∀ W : Finset K, (0 : K) ∉ W →
      (serves 1 W ↔ ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ w ∈ W, PEqualNP.Outside.L_meta_57335_aux.isSingI
          (PEqualNP.Outside.L_meta_57335_aux.evalPhi u f w⁻¹) = true) := by
    intro W hW0
    have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 W hW0
    change (serves 1 W ↔ _) at h29
    rw [h29]
    constructor
    · rintro ⟨u, f, hf⟩
      refine ⟨fun i => u (0, i), fun i => f (0, i), fun w hw => ?_⟩
      have hmin := (PEqualNP.Outside.L_meta_57335_aux.minorSum_fin1_iff
        (fun i j => f i (w⁻¹ * u j))).mp (hf w hw)
      exact decide_eq_true hmin
    · rintro ⟨u, f, hf⟩
      refine ⟨fun p => u p.2, fun p => f p.2, fun w hw => ?_⟩
      apply (PEqualNP.Outside.L_meta_57335_aux.minorSum_fin1_iff
        (fun i j => f i.2 (w⁻¹ * u j.2))).mpr
      exact decide_eq_true_eq.mp (hf w hw)
  let _ : Finite K := Finite.of_equiv (Fin k → ZMod 2) basis.equivFun.symm
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.decEq K
  constructor
  · rintro ⟨hSZ, hnoY⟩
    obtain ⟨u, f, hZsat⟩ := (hserves Z hZ0).mp hSZ
    have hNoTwo : ∀ g1 g2 : K →ₗ[ZMod 2] ZMod 2, g1 ≠ 0 → g2 ≠ 0 → g1 ≠ g2 →
        ∃ z ∈ Z, g1 z⁻¹ = 0 ∧ g2 z⁻¹ = 0 := by
      intro g1 g2 hg1 hg2 hg12
      by_contra hcov
      push Not at hcov
      have hcov' : ∀ z ∈ Z, g1 z⁻¹ ≠ 0 ∨ g2 z⁻¹ ≠ 0 := by
        intro z hz
        by_cases h1 : g1 z⁻¹ = 0
        · exact Or.inr (hcov z hz h1)
        · exact Or.inl h1
      obtain ⟨Y, hY0, hZY, hYcard, u', f', hYsat⟩ :=
        PEqualNP.Outside.L_meta_57335_aux.exists_ext_of_two_forms basis bit hbit (by omega) Z
          g1 g2 hg1 hg2 hg12 hcov'
      exact hnoY ⟨Y, hY0, hZY, (hserves Y hY0).mpr ⟨u', f', hYsat⟩, hYcard⟩
    exact PEqualNP.Outside.L_meta_57335_aux.main_forward basis bit hbit hk Z hZ0 hZcard u f hZsat hNoTwo
  · rintro ⟨b, hb_sum, hb_indep, hZ_eq⟩
    obtain ⟨⟨u, f, hZsat⟩, hnoY⟩ :=
      PEqualNP.Outside.L_meta_57335_aux.main_backward basis hk Z hZ0 b hb_sum hb_indep hZ_eq
    refine ⟨(hserves Z hZ0).mpr ⟨u, f, hZsat⟩, ?_⟩
    rintro ⟨Y, hY0, hZY, hSY, hYcard⟩
    obtain ⟨u', f', hYsat⟩ := (hserves Y hY0).mp hSY
    exact hnoY ⟨Y, hY0, hYcard, hZY, u', f', hYsat⟩