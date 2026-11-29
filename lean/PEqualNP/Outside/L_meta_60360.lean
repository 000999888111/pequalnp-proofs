import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60360

section Count

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
  (P : Submodule (ZMod 2) K) (s : ℕ)

def rec' (a : Fin s → K) : Set ((Fin s → ZMod 2) × P) :=
  {z | (∑ i, z.1 i • a i) = z.2.val}

def graph (x : Σ H : Submodule (ZMod 2) (Fin s → ZMod 2), (H →ₗ[ZMod 2] P)) :
    Set ((Fin s → ZMod 2) × P) :=
  {z | ∃ h : z.1 ∈ x.1, x.2 ⟨z.1, h⟩ = z.2}

theorem graph_inj : Function.Injective (graph P s) := by
  rintro ⟨H, φ⟩ ⟨H', φ'⟩ e
  have key : ∀ z, z ∈ graph P s ⟨H, φ⟩ ↔ z ∈ graph P s ⟨H', φ'⟩ := fun z => by rw [e]
  have hH : H = H' := by
    ext c
    constructor
    · intro hc
      obtain ⟨h, _⟩ := (key (c, φ ⟨c, hc⟩)).mp ⟨hc, rfl⟩
      exact h
    · intro hc
      obtain ⟨h, _⟩ := (key (c, φ' ⟨c, hc⟩)).mpr ⟨hc, rfl⟩
      exact h
  subst hH
  have : φ = φ' := by
    ext ⟨c, hc⟩
    obtain ⟨h, q⟩ := (key (c, φ ⟨c, hc⟩)).mp ⟨hc, rfl⟩
    exact congrArg Subtype.val q.symm
  subst this
  rfl

theorem lc_apply (A : (Fin s → ZMod 2) →ₗ[ZMod 2] K) (c : Fin s → ZMod 2) :
    (∑ i, c i • A (Pi.single i 1)) = A c := by
  conv_rhs => rw [pi_eq_sum_univ' c]
  rw [map_sum]
  simp only [map_smul]

theorem range_eq (h : 2 * (Module.finrank (ZMod 2) P + s) ≤ Module.finrank (ZMod 2) K) :
    Set.range (rec' P s) = Set.range (graph P s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    let A : (Fin s → ZMod 2) →ₗ[ZMod 2] K := Fintype.linearCombination (ZMod 2) a
    have hA : ∀ c, A c = ∑ i, c i • a i := fun c => Fintype.linearCombination_apply _ _ _
    let H : Submodule (ZMod 2) (Fin s → ZMod 2) := P.comap A
    let φ : H →ₗ[ZMod 2] P := (A.comp H.subtype).codRestrict P (fun c => c.2)
    refine ⟨⟨H, φ⟩, ?_⟩
    ext ⟨c, p⟩
    constructor
    · rintro ⟨hc, e⟩
      change (∑ i, c i • a i) = p.val
      rw [← hA]
      exact congrArg Subtype.val e
    · intro e
      change (∑ i, c i • a i) = p.val at e
      rw [← hA] at e
      have hc : c ∈ H := by
        change A c ∈ P
        rw [e]
        exact p.2
      exact ⟨hc, Subtype.ext e⟩
  · rintro _ ⟨⟨H, φ⟩, rfl⟩
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl H
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
    have d1 := Submodule.finrank_add_eq_of_isCompl hC
    have d2 := Submodule.finrank_add_eq_of_isCompl hQ
    rw [Module.finrank_fin_fun] at d1
    have le : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) Q := by omega
    let e1 : C ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) C) → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
    let e2 : (Fin (Module.finrank (ZMod 2) Q) → ZMod 2) ≃ₗ[ZMod 2] Q :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
    let m : (Fin (Module.finrank (ZMod 2) C) → ZMod 2) →ₗ[ZMod 2]
        (Fin (Module.finrank (ZMod 2) Q) → ZMod 2) :=
      Function.ExtendByZero.linearMap (ZMod 2) (ZMod 2) (Fin.castLE le)
    have minj : Function.Injective m := by
      intro x y e
      funext i
      have := congrFun e (Fin.castLE le i)
      change Function.extend (Fin.castLE le) x 0 _ = Function.extend (Fin.castLE le) y 0 _ at this
      rwa [(Fin.castLE_injective le).extend_apply, (Fin.castLE_injective le).extend_apply] at this
    let ι : C →ₗ[ZMod 2] Q := e2.toLinearMap.comp (m.comp e1.toLinearMap)
    have ιinj : Function.Injective ι := e2.injective.comp (minj.comp e1.injective)
    let E := Submodule.prodEquivOfIsCompl H C hC
    let A : (Fin s → ZMod 2) →ₗ[ZMod 2] K :=
      ((P.subtype.comp φ).coprod (Q.subtype.comp ι)).comp E.symm.toLinearMap
    refine ⟨fun i => A (Pi.single i 1), ?_⟩
    ext ⟨c, p⟩
    change (∑ i, c i • A (Pi.single i 1)) = p.val ↔ ∃ h : c ∈ H, φ ⟨c, h⟩ = p
    rw [lc_apply]
    obtain ⟨⟨x, y⟩, rfl⟩ := E.surjective c
    have hAc : A (E (x, y)) = (φ x).val + (ι y).val := by
      simp [A]
    have hE : E (x, y) = x.val + y.val := Submodule.coe_prodEquivOfIsCompl' H C hC (x, y)
    rw [hAc]
    constructor
    · intro e
      have mem : (ι y).val ∈ P := by
        have : (ι y).val = p.val - (φ x).val := by rw [← e]; abel
        rw [this]
        exact P.sub_mem p.2 (φ x).2
      have z : (ι y).val = 0 := Submodule.disjoint_def.mp hQ.disjoint _ mem (ι y).2
      have y0 : y = 0 := by
        apply ιinj
        rw [map_zero]
        exact Subtype.ext z
      have hx : E (x, y) = x.val := by rw [hE, y0]; simp
      have hm : E (x, y) ∈ H := hx ▸ x.2
      refine ⟨hm, ?_⟩
      have : (⟨E (x, y), hm⟩ : H) = x := Subtype.ext hx
      rw [this]
      apply Subtype.ext
      rw [← e, z, add_zero]
    · rintro ⟨hm, e⟩
      have yH : y.val ∈ H := by
        have : y.val = E (x, y) - x.val := by rw [hE]; abel
        rw [this]
        exact H.sub_mem hm x.2
      have y0 : y = 0 := Subtype.ext (Submodule.disjoint_def.mp hC.disjoint _ yH y.2)
      have hx : (⟨E (x, y), hm⟩ : H) = x := by
        apply Subtype.ext
        change E (x, y) = x.val
        rw [hE, y0]; simp
      rw [hx] at e
      rw [e, y0, map_zero]
      simp

theorem count (h : 2 * (Module.finrank (ZMod 2) P + s) ≤ Module.finrank (ZMod 2) K) :
    Nat.card (Set.range (rec' P s)) = ∑ d ∈ Finset.range (s+1),
      Nat.card {H : Submodule (ZMod 2) (Fin s → ZMod 2) // Module.finrank (ZMod 2) H = d} *
        2^(Module.finrank (ZMod 2) P * d) := by
  classical
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have : Finite (Submodule (ZMod 2) (Fin s → ZMod 2)) :=
    Finite.of_injective (fun H => (H : Set (Fin s → ZMod 2))) SetLike.coe_injective
  have : Fintype (Submodule (ZMod 2) (Fin s → ZMod 2)) := Fintype.ofFinite _
  have : ∀ H : Submodule (ZMod 2) (Fin s → ZMod 2), Finite (H →ₗ[ZMod 2] P) := fun H =>
    Finite.of_injective (fun f => (f : H → P)) DFunLike.coe_injective
  rw [range_eq P s h, Nat.card_range_of_injective (graph_inj P s), Nat.card_sigma]
  have each : ∀ H : Submodule (ZMod 2) (Fin s → ZMod 2),
      Nat.card (H →ₗ[ZMod 2] P) =
        2^(Module.finrank (ZMod 2) P * Module.finrank (ZMod 2) H) := by
    intro H
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap,
      mul_comm]
  simp only [each]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s+1))
    (g := fun H : Submodule (ZMod 2) (Fin s → ZMod 2) => Module.finrank (ZMod 2) H)]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_congr rfl (g := fun _ => 2^(Module.finrank (ZMod 2) P * d)),
      Finset.sum_const, smul_eq_mul]
    intro H hH
    rw [(Finset.mem_filter.mp hH).2]
  · intro H _
    rw [Finset.mem_range]
    have := Submodule.finrank_le H
    rw [Module.finrank_fin_fun] at this
    omega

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

end PEqualNP.Outside.L_meta_60360

theorem PEqualNP.Outside.L_meta_60360 : (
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
  k % 2 = 1 → ∀ (P : Submodule F K) (s : ℕ),
    let r := Module.finrank F P
    2*(r+s) ≤ k →
    let V := Fin s → F
    let dep := fun (a : Fin s → K) =>
      {z : V × P | (∑ i, z.1 i • a i) = z.2.val}
    let sample := fun (a : Fin s → K) =>
      (Finset.univ.image (fun i => (a i)⁻¹)).erase 0
    Nat.card (Set.range dep) = (∑ d ∈ Finset.range (s+1),
      Nat.card {H : Submodule F V // Module.finrank F H = d} * 2^(r*d)) ∧
    (∀ a b : Fin s → K, dep a = dep b ↔
      ∃ f : K ≃ₗ[F] K, (∀ u ∈ P, f u = u) ∧ ∀ i, f (a i) = b i) ∧
    ∀ a b : Fin s → K, dep a = dep b →
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ T : Finset K, (0 : K) ∉ T → (∀ z ∈ T, z⁻¹ ∈ P) →
          (serves basis bit (sample a ∪ T) ↔ serves basis bit (sample b ∪ T))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd P s r hrs V dep sample
  refine ⟨PEqualNP.Outside.L_meta_60360.count P s hrs,
    fun a b => PEqualNP.Outside.L_meta_60360.same_iff P s a b, ?_⟩
  intro a b hab basis bit hbit T hT hTP
  have h0 : ∀ c : Fin s → K, (0 : K) ∉ sample c ∪ T := by
    intro c h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_erase.mp h).1 rfl
    · exact hT h
  have key : ∀ a b : Fin s → K, dep a = dep b →
      serves basis bit (sample a ∪ T) → serves basis bit (sample b ∪ T) := by
    intro a b hab hs
    have ca : serves basis bit (sample a ∪ T) ↔ _ :=
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 (sample a ∪ T) (h0 a)
    have cb : serves basis bit (sample b ∪ T) ↔ _ :=
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 (sample b ∪ T) (h0 b)
    obtain ⟨u, f, hh⟩ := ca.mp hs
    apply cb.mpr
    obtain ⟨g, gP, ga⟩ := (PEqualNP.Outside.L_meta_60360.same_iff P s a b).mp hab
    let X : Submodule (ZMod 2) K := P ⊔ Submodule.span (ZMod 2) (Set.range b)
    have hX : 2 * Module.finrank (ZMod 2) X ≤ Module.finrank (ZMod 2) K := by
      have h1 : Module.finrank (ZMod 2)
          (P ⊔ Submodule.span (ZMod 2) (Set.range b) : Submodule (ZMod 2) K) ≤
          Module.finrank (ZMod 2) P +
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) :=
        Submodule.finrank_add_le_finrank_add_finrank P _
      have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) ≤ s := by
        have := finrank_range_le_card (R := ZMod 2) b
        rwa [Fintype.card_fin] at this
      have h3 : 2 * (Module.finrank (ZMod 2) P + s) ≤ Module.finrank (ZMod 2) K := hrs
      change 2 * Module.finrank (ZMod 2)
        (P ⊔ Submodule.span (ZMod 2) (Set.range b) : Submodule (ZMod 2) K) ≤ _
      omega
    obtain ⟨u', f', htr⟩ := PEqualNP.Outside.L_meta_60360.transport X Module.finrank_pos hX
      g.symm.toLinearMap u f
    refine ⟨u', f', fun z hz => ?_⟩
    have pull : z⁻¹ ∈ X ∧ ∃ w ∈ sample a ∪ T, w⁻¹ = g.symm z⁻¹ := by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨z0, hz⟩ := Finset.mem_erase.mp hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        rw [inv_inv]
        refine ⟨Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩),
          (a i)⁻¹, ?_, ?_⟩
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
          intro h
          rw [inv_eq_zero] at h
          apply z0
          rw [← ga i, h, map_zero, inv_zero]
        · rw [inv_inv, ← ga i, g.symm_apply_apply]
      · have m := hTP z hz
        refine ⟨Submodule.mem_sup_left m, z, Finset.mem_union_right _ hz, ?_⟩
        have e : g.symm z⁻¹ = z⁻¹ := by
          rw [LinearEquiv.symm_apply_eq]
          exact (gP _ m).symm
        rw [e]
    obtain ⟨hzX, w, hw, ew⟩ := pull
    have eH : (fun i j => f' i (z⁻¹ * u' j)) = (fun i j => f i (w⁻¹ * u j)) := by
      rw [htr _ hzX, ew]
      rfl
    have res := hh w hw
    intro H
    have : H = fun i j => f i (w⁻¹ * u j) := eH
    rw [this]
    exact res
  exact ⟨key a b hab, key b a hab.symm⟩
