import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59373

open Module

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

private theorem zmod2_or_ne_zero (x y : ZMod 2) :
    x + y + x * y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  revert x y; decide

private theorem card_subspace_eq {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype E] :
    Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  simpa [ZMod.card] using h

private theorem det_one_sum {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (w : K) :
    let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) := fun i j => f i (w * u j)
    let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
      Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))), Matrix.det (sub J)) =
      f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
      f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) +
      f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0)) := by
  intro H sub
  let a0 : Fin 1 × Fin 2 := (0, 0)
  let a1 : Fin 1 × Fin 2 := (0, 1)
  have hflt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) =
      {{a0}, {a1}, {a0, a1}} := by
    decide
  rw [hflt]
  have h1 : ({a0} : Finset (Fin 1 × Fin 2)) ∉ ({{a1}, {a0, a1}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  have h2 : ({a1} : Finset (Fin 1 × Fin 2)) ∉ ({{a0, a1}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  have hd0 : Matrix.det (sub {a0}) = H a0 a0 := by
    let e : ↥({a0} : Finset (Fin 1 × Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨a0, Finset.mem_singleton_self a0⟩
        left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [Matrix.det_fin_one, sub, e]
  have hd1 : Matrix.det (sub {a1}) = H a1 a1 := by
    let e : ↥({a1} : Finset (Fin 1 × Fin 2)) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨a1, Finset.mem_singleton_self a1⟩
        left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
        right_inv := fun i => Subsingleton.elim _ _ }
    rw [← Matrix.det_reindex_self e]
    simp [Matrix.det_fin_one, sub, e]
  have hd01 : Matrix.det (sub {a0, a1}) = H a0 a0 * H a1 a1 + H a0 a1 * H a1 a0 := by
    let e : ↥({a0, a1} : Finset (Fin 1 × Fin 2)) ≃ Fin 2 :=
      { toFun := fun x => if x.1 = a0 then 0 else 1
        invFun := fun i => if i = 0 then ⟨a0, Finset.mem_insert_self _ _⟩ else ⟨a1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        left_inv := fun x => by
          rcases x with ⟨v, hv⟩
          have hv' : v = a0 ∨ v = a1 := by simpa using hv
          rcases hv' with rfl | rfl <;> simp [a0, a1]
        right_inv := fun i => by fin_cases i <;> simp [a0, a1] }
    rw [← Matrix.det_reindex_self e]
    rw [Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, sub, e, Equiv.coe_fn_symm_mk]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, ite_eq_right h10]
    have hneg : ∀ t : ZMod 2, -t = t := by intro t; revert t; decide
    rw [sub_eq_add_neg, hneg]
  rw [hd0, hd1, hd01]
  simp only [H, a0, a1]
  ring

private theorem sum_linear_eq_zero {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [Fintype U]
    (hdim : 2 ≤ Module.finrank (ZMod 2) U) (g : U →ₗ[ZMod 2] ZMod 2) :
    ∑ w : U, g w = 0 := by
  classical
  by_cases hg : g = 0
  · simp [hg]
  · have hrange : LinearMap.range g ≠ ⊥ := by
      intro hr
      apply hg
      ext x
      have hx : g x ∈ LinearMap.range g := ⟨x, rfl⟩
      rw [hr] at hx
      exact hx
    have hrdim : Module.finrank (ZMod 2) (LinearMap.range g) = 1 := by
      have hle : Module.finrank (ZMod 2) (LinearMap.range g) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range g)
      have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.range g) := by
        by_contra h0
        have h0' : Module.finrank (ZMod 2) (LinearMap.range g) = 0 := by omega
        exact hrange (Submodule.finrank_eq_zero.mp h0')
      omega
    have hkdim : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker g) := by
      have h := LinearMap.finrank_range_add_finrank_ker g
      omega
    have : Finite (LinearMap.ker g) := Module.finite_of_finite (ZMod 2)
    let : Fintype (LinearMap.ker g) := Fintype.ofFinite (LinearMap.ker g)
    have hcard_ker : 2 ∣ Fintype.card (LinearMap.ker g) := by
      rw [card_subspace_eq]
      exact dvd_pow_self 2 (by omega)
    have hcnt : ∑ w : U, g w = ((Finset.univ.filter (fun w : U => g w = 1)).card : ZMod 2) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      have hc : g w = 0 ∨ g w = 1 := by generalize g w = t; revert t; decide
      rcases hc with h | h <;> simp [h]
    rw [hcnt]
    obtain ⟨w1, hw1⟩ : ∃ w1 : U, g w1 = 1 := by
      by_contra hnone
      push Not at hnone
      apply hg
      ext x
      have hc : g x = 0 ∨ g x = 1 := by generalize g x = t; revert t; decide
      rcases hc with h | h
      · exact h
      · exact absurd h (hnone x)
    have hbij : (Finset.univ.filter (fun w : U => g w = 1)).card = Fintype.card (LinearMap.ker g) := by
      rw [Fintype.card]
      symm
      refine Finset.card_bij (fun x _ => w1 + (x : U)) ?_ ?_ ?_
      · intro x _
        simp [map_add, hw1, LinearMap.mem_ker.mp x.2]
      · intro x _ y _ hxy
        exact Subtype.ext (add_left_cancel hxy)
      · intro y hy
        have hgy : g y = 1 := (Finset.mem_filter.mp hy).2
        have hker : y - w1 ∈ LinearMap.ker g := by
          rw [LinearMap.mem_ker, map_sub, hgy, hw1, sub_self]
        refine ⟨⟨y - w1, hker⟩, Finset.mem_univ _, ?_⟩
        exact add_sub_cancel w1 y
    rw [hbij]
    obtain ⟨m, hm⟩ := hcard_ker
    rw [hm, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

private theorem sum_prod_linear_eq_zero {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] [Fintype U]
    (hdim : 3 ≤ Module.finrank (ZMod 2) U) (g₁ g₂ : U →ₗ[ZMod 2] ZMod 2) :
    ∑ w : U, g₁ w * g₂ w = 0 := by
  classical
  let K0 : Submodule (ZMod 2) U := LinearMap.ker g₁ ⊓ LinearMap.ker g₂
  have : Finite K0 := Module.finite_of_finite (ZMod 2)
  let : Fintype K0 := Fintype.ofFinite K0
  have hk1 : Module.finrank (ZMod 2) U - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker g₁) := by
    have h := LinearMap.finrank_range_add_finrank_ker g₁
    have hr : Module.finrank (ZMod 2) (LinearMap.range g₁) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range g₁)
    omega
  have hk2 : Module.finrank (ZMod 2) U - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker g₂) := by
    have h := LinearMap.finrank_range_add_finrank_ker g₂
    have hr : Module.finrank (ZMod 2) (LinearMap.range g₂) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range g₂)
    omega
  have hk0 : 1 ≤ Module.finrank (ZMod 2) K0 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker g₁) (LinearMap.ker g₂)
    have hle : Module.finrank (ZMod 2) ↥(LinearMap.ker g₁ ⊔ LinearMap.ker g₂) ≤ Module.finrank (ZMod 2) U :=
      Submodule.finrank_le _
    dsimp only [K0]
    omega
  have hcard_K0 : 2 ∣ Fintype.card K0 := by
    rw [card_subspace_eq]
    exact dvd_pow_self 2 (by omega)
  have hcnt : ∑ w : U, g₁ w * g₂ w =
      ((Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).card : ZMod 2) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : g₁ w = 0 ∨ g₁ w = 1 := by generalize g₁ w = t; revert t; decide
    have h2 : g₂ w = 0 ∨ g₂ w = 1 := by generalize g₂ w = t; revert t; decide
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  rw [hcnt]
  by_cases hempty : (Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).Nonempty
  · obtain ⟨w0, hw0⟩ := hempty
    obtain ⟨hg1, hg2⟩ := (Finset.mem_filter.mp hw0).2
    have hbij : (Finset.univ.filter (fun w : U => g₁ w = 1 ∧ g₂ w = 1)).card = Fintype.card K0 := by
      rw [Fintype.card]
      symm
      refine Finset.card_bij (fun x _ => w0 + (x : U)) ?_ ?_ ?_
      · intro x _
        have hx1 : g₁ x = 0 := LinearMap.mem_ker.mp x.2.1
        have hx2 : g₂ x = 0 := LinearMap.mem_ker.mp x.2.2
        simp [map_add, hg1, hg2, hx1, hx2]
      · intro x _ y _ hxy
        exact Subtype.ext (add_left_cancel hxy)
      · intro y hy
        obtain ⟨hy1, hy2⟩ := (Finset.mem_filter.mp hy).2
        have hker : y - w0 ∈ K0 := by
          refine ⟨?_, ?_⟩
          · show g₁ (y - w0) = 0; rw [map_sub, hy1, hg1, sub_self]
          · show g₂ (y - w0) = 0; rw [map_sub, hy2, hg2, sub_self]
        refine ⟨⟨y - w0, hker⟩, Finset.mem_univ _, ?_⟩
        exact add_sub_cancel w0 y
    rw [hbij]
    obtain ⟨m, hm⟩ := hcard_K0
    rw [hm, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simp

private theorem exists_mul_rep {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (φ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ a : K, ∀ w : K, φ w = bit (a * w) := by
  let Φ : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun a =>
        { toFun := fun w => bit (a * w)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun a b => by ext w; simp [add_mul, map_add]
      map_smul' := fun c a => by ext w; simp [smul_mul_assoc, map_smul] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    apply hbit
    ext y
    have h1 := LinearMap.congr_fun ha (a⁻¹ * y)
    simpa [Φ, ← mul_assoc, mul_inv_cancel₀ ha0] using h1
  have hsurj : Function.Surjective Φ := by
    have hdim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := K)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨a, ha⟩ := hsurj φ
  exact ⟨a, fun w => (LinearMap.congr_fun ha w).symm⟩

private theorem exists_sq_root {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (y : K) : ∃ x : K, x * x = y := by
  have : Finite K := Module.finite_of_finite (ZMod 2)
  have hchar : ∀ a : K, a + a = 0 := by
    intro a
    have h2 : (1 + 1 : ZMod 2) • a = 0 := by
      have : (1 + 1 : ZMod 2) = 0 := by decide
      rw [this, zero_smul]
    simpa [add_smul] using h2
  have hinj : Function.Injective (fun x : K => x * x) := by
    intro a b hab
    dsimp only at hab
    have hsq : (a - b) * (a - b) = 0 := by
      have hsub : a - b = a + b := by
        calc a - b = a - b + (b + b) := by rw [hchar b, add_zero]
          _ = a + b := by abel
      rw [hsub]
      calc (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by ring
        _ = a * a + 0 + b * b := by rw [hchar (a * b)]
        _ = a * a + b * b := by rw [add_zero]
        _ = b * b + b * b := by rw [hab]
        _ = 0 := hchar (b * b)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
  exact Finite.surjective_of_injective hinj y

private theorem prescribe_avoiding {K : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (φ₀ φ₁ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ w : K,
        f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
        f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) +
        f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0)) =
        φ₀ w + φ₁ w + φ₀ w * φ₁ w := by
  obtain ⟨a, ha⟩ := exists_mul_rep bit hbit φ₀
  obtain ⟨b, hb⟩ := exists_mul_rep bit hbit φ₁
  by_cases ha0 : a = 0
  · refine ⟨fun i => if i = (0, 0) then 1 else 0, fun i => if i = (0, 0) then φ₁ else 0, fun w => ?_⟩
    have hφ0 : φ₀ w = 0 := by rw [ha w, ha0, zero_mul, map_zero]
    simp [hφ0]
  · obtain ⟨x, hx⟩ := exists_sq_root (b * a⁻¹)
    let f₀ : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => bit (a * y)
        map_add' := fun y z => by rw [mul_add, map_add]
        map_smul' := fun c y => by rw [mul_smul_comm, map_smul]; rfl }
    let f₁ : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => bit (a * (x + 1) * y)
        map_add' := fun y z => by rw [mul_add, map_add]
        map_smul' := fun c y => by rw [mul_smul_comm, map_smul]; rfl }
    refine ⟨fun i => if i = (0, 0) then 1 else x, fun i => if i = (0, 0) then f₀ else f₁, fun w => ?_⟩
    have hax2 : a * (x * x) = b := by
      rw [hx]
      calc a * (b * a⁻¹) = b * (a * a⁻¹) := by ring
        _ = b * 1 := by rw [mul_inv_cancel₀ ha0]
        _ = b := mul_one b
    let t : ZMod 2 := bit (a * x * w)
    have hl1 : f₀ (w * 1) = φ₀ w := by simp [f₀, ha w]
    have hl3 : f₀ (w * x) = t := by simp [f₀, t]; congr 1; ring
    have hl4 : f₁ (w * 1) = t + φ₀ w := by
      simp only [f₁, mul_one, LinearMap.coe_mk, AddHom.coe_mk]
      have : a * (x + 1) * w = a * x * w + a * w := by ring
      rw [this, map_add, ha w]
    have hl2 : f₁ (w * x) = φ₁ w + t := by
      simp only [f₁, LinearMap.coe_mk, AddHom.coe_mk]
      have : a * (x + 1) * (w * x) = b * w + a * x * w := by
        calc a * (x + 1) * (w * x) = (a * (x * x)) * w + a * x * w := by ring
          _ = b * w + a * x * w := by rw [hax2]
      rw [this, map_add, hb w]
    have hne01 : ((0, 1) : Fin 1 × Fin 2) ≠ (0, 0) := by decide
    simp only [↓reduceIte, ite_eq_right hne01]
    rw [hl1, hl2, hl3, hl4]
    have ht2 : t * t = t := zmod2_mul_self t
    have h2t : t + t = 0 := zmod2_add_self t
    have h2ft : φ₀ w * t + φ₀ w * t = 0 := zmod2_add_self (φ₀ w * t)
    calc φ₀ w + (φ₁ w + t) + φ₀ w * (φ₁ w + t) + t * (t + φ₀ w)
        = φ₀ w + φ₁ w + φ₀ w * φ₁ w + (t + t * t) + (φ₀ w * t + φ₀ w * t) := by ring
      _ = φ₀ w + φ₁ w + φ₀ w * φ₁ w + (t + t) + 0 := by rw [ht2, h2ft]
      _ = φ₀ w + φ₁ w + φ₀ w * φ₁ w := by rw [h2t, add_zero, add_zero]

private def evalPoly {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (w : K) : ZMod 2 :=
  f (0, 0) (w * u (0, 0)) + f (0, 1) (w * u (0, 1)) +
  f (0, 0) (w * u (0, 0)) * f (0, 1) (w * u (0, 1)) +
  f (0, 0) (w * u (0, 1)) * f (0, 1) (w * u (0, 0))

private theorem serves_iff_evalPoly {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (k : ℕ) (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) (hodd : k % 2 = 1)
    (Y : Finset K) (hY : (0 : K) ∉ Y) :
    (let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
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
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)) ↔
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Y, evalPoly u f z⁻¹ ≠ 0 := by
  have h29 := PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 Y hY
  dsimp only at h29 ⊢
  rw [h29]
  constructor
  · rintro ⟨u, f, h⟩
    refine ⟨u, f, fun z hz => ?_⟩
    obtain ⟨U, hUne, hsum⟩ := h z hz
    have hU : U = {0} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim i 0
      · intro hi; subst hi
        obtain ⟨j, hj⟩ := hUne
        have : j = 0 := Subsingleton.elim j 0
        exact this ▸ hj
    rw [hU] at hsum
    have hdet := det_one_sum u f z⁻¹
    dsimp only at hdet
    rw [hdet] at hsum
    exact hsum
  · rintro ⟨u, f, h⟩
    refine ⟨u, f, fun z hz => ⟨{0}, Finset.singleton_nonempty 0, ?_⟩⟩
    have hdet := det_one_sum u f z⁻¹
    dsimp only at hdet
    rw [hdet]
    exact h z hz

private theorem card_lt_pairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = Nat.choose k 2 := by
  have h1 : Fintype.card {p : Fin k × Fin k // p.1 < p.2} =
      ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
    rw [Fintype.card]
    refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩
    · intro p _ q _ hpq
      apply Subtype.ext
      rcases p with ⟨⟨a, b⟩, hab⟩
      rcases q with ⟨⟨c, d⟩, hcd⟩
      have h1 : a ∈ ({c, d} : Finset (Fin k)) := hpq ▸ Finset.mem_insert_self a {b}
      have h2 : b ∈ ({c, d} : Finset (Fin k)) := hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have h3 : c ∈ ({a, b} : Finset (Fin k)) := hpq.symm ▸ Finset.mem_insert_self c {d}
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      rcases h1 with rfl | rfl
      · rcases h2 with hba | rfl
        · exact absurd hba (ne_of_gt hab)
        · rfl
      · rcases h2 with rfl | hbd
        · exact absurd (lt_trans hab hcd) (lt_irrefl _)
        · exact absurd hbd (ne_of_gt hab)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · refine ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, ?_⟩
        exact Finset.pair_comm b a
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private abbrev LiftSpace (k : ℕ) :=
  ZMod 2 × (Fin k → ZMod 2) × ({p : Fin k × Fin k // p.1 < p.2} → ZMod 2)

private def liftVec {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) (w : K) : LiftSpace k :=
  (1, fun i => basis.repr w i, fun p => basis.repr w p.1.1 * basis.repr w p.1.2)

private theorem finrank_liftSpace (k : ℕ) :
    Module.finrank (ZMod 2) (LiftSpace k) = 1 + k + Nat.choose k 2 := by
  dsimp only [LiftSpace]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, card_lt_pairs, add_assoc]

private theorem eval_linear_as_lift {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) (ℓ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ ψ : LiftSpace k →ₗ[ZMod 2] ZMod 2, ∀ w : K, ℓ w = ψ (liftVec basis w) := by
  let ψ : LiftSpace k →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ i : Fin k, ℓ (basis i) * v.2.1 i
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  refine ⟨ψ, fun w => ?_⟩
  dsimp only [ψ, liftVec, LinearMap.coe_mk, AddHom.coe_mk]
  have hw := (basis.sum_repr w).symm
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem eval_prod_as_lift {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K) (ℓ₁ ℓ₂ : K →ₗ[ZMod 2] ZMod 2) :
    ∃ ψ : LiftSpace k →ₗ[ZMod 2] ZMod 2, ∀ w : K, ℓ₁ w * ℓ₂ w = ψ (liftVec basis w) := by
  let ψ : LiftSpace k →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v =>
        (∑ i : Fin k, ℓ₁ (basis i) * ℓ₂ (basis i) * v.2.1 i) +
        (∑ p : {p : Fin k × Fin k // p.1 < p.2},
          (ℓ₁ (basis p.1.1) * ℓ₂ (basis p.1.2) + ℓ₁ (basis p.1.2) * ℓ₂ (basis p.1.1)) * v.2.2 p)
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun p _ => by ring }
  refine ⟨ψ, fun w => ?_⟩
  have hw1 : ℓ₁ w = ∑ i : Fin k, ℓ₁ (basis i) * basis.repr w i := by
    conv_lhs => rw [(basis.sum_repr w).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hw2 : ℓ₂ w = ∑ j : Fin k, ℓ₂ (basis j) * basis.repr w j := by
    conv_lhs => rw [(basis.sum_repr w).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hw1, hw2, Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  let term : Fin k × Fin k → ZMod 2 := fun p =>
    ℓ₁ (basis p.1) * basis.repr w p.1 * (ℓ₂ (basis p.2) * basis.repr w p.2)
  have hpart : (Finset.univ : Finset (Fin k × Fin k)) =
      (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) ∪
      ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
       (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2))
      ((Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) ∪
       (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp1).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases hp2 with h | h <;> rw [heq] at h <;> exact lt_irrefl _ h
  have hd2 : Disjoint (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  change ∑ p : Fin k × Fin k, term p = _
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2), term p =
      ∑ i : Fin k, ℓ₁ (basis i) * ℓ₂ (basis i) * basis.repr w i := by
    symm
    refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro a _ b _ h; exact congrArg Prod.fst h
    · intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩
    · intro i _
      dsimp only [term]
      have hsq : basis.repr w i * basis.repr w i = basis.repr w i := zmod2_mul_self _
      calc ℓ₁ (basis i) * ℓ₂ (basis i) * basis.repr w i
          = ℓ₁ (basis i) * ℓ₂ (basis i) * (basis.repr w i * basis.repr w i) := by rw [hsq]
        _ = ℓ₁ (basis i) * basis.repr w i * (ℓ₂ (basis i) * basis.repr w i) := by ring
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), term p =
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        ℓ₁ (basis p.1.1) * ℓ₂ (basis p.1.2) * (basis.repr w p.1.1 * basis.repr w p.1.2) := by
    symm
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro p _; dsimp only [term]; ring
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), term p =
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        ℓ₁ (basis p.1.2) * ℓ₂ (basis p.1.1) * (basis.repr w p.1.1 * basis.repr w p.1.2) := by
    symm
    refine Finset.sum_bij (fun p _ => (p.1.2, p.1.1)) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro a _ b _ h
      apply Subtype.ext
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨⟨(p.2, p.1), (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl rfl
    · intro p _; dsimp only [term]; ring
  rw [hdiag, hlt, hgt, ← Finset.sum_add_distrib]
  dsimp only [ψ, liftVec, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

private theorem evalPoly_iff_lift_ker {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}
    (basis : Module.Basis (Fin k) (ZMod 2) K)
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    ∃ ψ : LiftSpace k →ₗ[ZMod 2] ZMod 2,
      ∀ w : K, evalPoly u f w ≠ 0 ↔ ψ (liftVec basis w) = 0 := by
  let l00 : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 0) (w * u (0, 0))
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
  let l11 : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 1) (w * u (0, 1))
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
  let l01 : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 0) (w * u (0, 1))
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
  let l10 : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 1) (w * u (0, 0))
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }
  obtain ⟨ψ1, h1⟩ := eval_linear_as_lift basis l00
  obtain ⟨ψ2, h2⟩ := eval_linear_as_lift basis l11
  obtain ⟨ψ3, h3⟩ := eval_prod_as_lift basis l00 l11
  obtain ⟨ψ4, h4⟩ := eval_prod_as_lift basis l01 l10
  let ψ0 : LiftSpace k →ₗ[ZMod 2] ZMod 2 := LinearMap.fst (ZMod 2) (ZMod 2) _
  refine ⟨ψ0 + ψ1 + ψ2 + ψ3 + ψ4, fun w => ?_⟩
  have hval : (ψ0 + ψ1 + ψ2 + ψ3 + ψ4) (liftVec basis w) = 1 + evalPoly u f w := by
    have h0 : ψ0 (liftVec basis w) = 1 := rfl
    simp only [LinearMap.add_apply, h0, ← h1 w, ← h2 w, ← h3 w, ← h4 w]
    dsimp only [evalPoly, l00, l11, l01, l10, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [hval]
  generalize evalPoly u f w = t
  revert t; decide

private theorem exists_spanning_subset {α : Type} [DecidableEq α] {V : Type}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (g : α → V) (Z : Finset α) :
    ∃ B ⊆ Z, B.card ≤ Module.finrank (ZMod 2) V ∧
      Submodule.span (ZMod 2) (g '' (B : Set α)) = Submodule.span (ZMod 2) (g '' (Z : Set α)) := by
  classical
  have haux : ∀ Z : Finset α, ∃ B ⊆ Z, LinearIndependent (ZMod 2) (fun b : ↥B => g b.1) ∧
      Submodule.span (ZMod 2) (g '' (B : Set α)) = Submodule.span (ZMod 2) (g '' (Z : Set α)) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty =>
      refine ⟨∅, Finset.Subset.refl _, ?_, rfl⟩
      exact linearIndependent_empty_type
    | insert a s ha ih =>
      obtain ⟨B, hBs, hli, hspan⟩ := ih
      by_cases hmem : g a ∈ Submodule.span (ZMod 2) (g '' (B : Set α))
      · refine ⟨B, Finset.Subset.trans hBs (Finset.subset_insert a s), hli, ?_⟩
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hspan]
        exact (sup_eq_right.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hmem)).symm
      · have haB : a ∉ B := fun h => ha (hBs h)
        refine ⟨insert a B, Finset.insert_subset_insert a hBs, ?_, ?_⟩
        · rw [linearIndependent_iff']
          intro t c hsum i hi
          by_cases hia : i.1 = a
          · by_contra hci
            have hci1 : c i = 1 := by
              generalize c i = x at hci ⊢; revert x hci; decide
            have hga : g a = ∑ j ∈ t.erase i, c j • g j.1 := by
              have h1 := Finset.add_sum_erase t (fun j : ↥(insert a B) => c j • g j.1) hi
              rw [hsum, hia, hci1, one_smul] at h1
              have hchar : ∀ v : V, v + v = 0 := by
                intro v
                have h2 : (1 + 1 : ZMod 2) • v = 0 := by
                  have : (1 + 1 : ZMod 2) = 0 := by decide
                  rw [this, zero_smul]
                simpa [add_smul] using h2
              calc g a = g a + 0 := (add_zero _).symm
                _ = g a + (g a + ∑ j ∈ t.erase i, c j • g j.1) := by rw [← h1]
                _ = (g a + g a) + ∑ j ∈ t.erase i, c j • g j.1 := by abel
                _ = ∑ j ∈ t.erase i, c j • g j.1 := by rw [hchar, zero_add]
            apply hmem
            rw [hga]
            refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            have hne : j.1 ≠ a := fun e => (Finset.ne_of_mem_erase hj) (Subtype.ext (e.trans hia.symm))
            exact ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hne, rfl⟩
          · have hca : ∀ j ∈ t, j.1 = a → c j = 0 := by
              intro j hj hja
              by_contra hcj
              have hcj1 : c j = 1 := by
                generalize c j = x at hcj ⊢; revert x hcj; decide
              have hga : g a = ∑ m ∈ t.erase j, c m • g m.1 := by
                have h1 := Finset.add_sum_erase t (fun m : ↥(insert a B) => c m • g m.1) hj
                rw [hsum, hja, hcj1, one_smul] at h1
                have hchar : ∀ v : V, v + v = 0 := by
                  intro v
                  have h2 : (1 + 1 : ZMod 2) • v = 0 := by
                    have : (1 + 1 : ZMod 2) = 0 := by decide
                    rw [this, zero_smul]
                  simpa [add_smul] using h2
                calc g a = g a + 0 := (add_zero _).symm
                  _ = g a + (g a + ∑ m ∈ t.erase j, c m • g m.1) := by rw [← h1]
                  _ = (g a + g a) + ∑ m ∈ t.erase j, c m • g m.1 := by abel
                  _ = ∑ m ∈ t.erase j, c m • g m.1 := by rw [hchar, zero_add]
              apply hmem
              rw [hga]
              refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
              have hne : m.1 ≠ a := fun e => (Finset.ne_of_mem_erase hm) (Subtype.ext (e.trans hja.symm))
              exact ⟨m.1, Finset.mem_of_mem_insert_of_ne m.2 hne, rfl⟩
            let tB : Finset ↥B := (t.filter (fun j => j.1 ≠ a)).attach.image
              (fun j => ⟨j.1.1, by
                have hj := Finset.mem_filter.mp j.2
                exact Finset.mem_of_mem_insert_of_ne j.1.2 hj.2⟩)
            let cB : ↥B → ZMod 2 := fun b => c ⟨b.1, Finset.mem_insert_of_mem b.2⟩
            have hsumB : ∑ b ∈ tB, cB b • g b.1 = 0 := by
              rw [← hsum]
              have hfilt : ∑ j ∈ t, c j • g j.1 = ∑ j ∈ t.filter (fun j => j.1 ≠ a), c j • g j.1 := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ t) fun j hjt hjn => ?_
                have hja : j.1 = a := by
                  by_contra hne; exact hjn (Finset.mem_filter.mpr ⟨hjt, hne⟩)
                rw [hca j hjt hja, zero_smul]
              rw [hfilt]
              symm
              refine Finset.sum_bij (fun j hj => ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
              · intro x _ y _ hxy
                exact Subtype.ext (congrArg (fun b : ↥B => b.1) hxy)
              · intro b hb
                obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hb
                exact ⟨j, hj, rfl⟩
              · intro j _
                rfl
            have hiB : (⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 hia⟩ : ↥B) ∈ tB :=
              Finset.mem_image.mpr ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hia⟩⟩, Finset.mem_attach _ _, rfl⟩
            exact (linearIndependent_iff'.mp hli) tB cB hsumB _ hiB
        · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
            Submodule.span_insert, Submodule.span_insert, hspan]
  obtain ⟨B, hBZ, hli, hspan⟩ := haux Z
  refine ⟨B, hBZ, ?_, hspan⟩
  have hle := hli.fintype_card_le_finrank
  simpa using hle

private theorem upper_bound {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (k : ℕ) (hk : Module.finrank (ZMod 2) K = k)
    (hodd : k % 2 = 1) (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) :
    let D := 1 + k + Nat.choose k 2
    ∃ (encode : Finset K → Fin (2 ^ (k * D))) (decode : Fin (2 ^ (k * D)) → Finset K → Prop),
      ∀ Z : Finset K, (0 : K) ∉ Z →
        ∀ T : Finset K, (0 : K) ∉ T →
          (decode (encode Z) T ↔
            ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
              ∀ z ∈ Z ∪ T, evalPoly u f z⁻¹ ≠ 0) := by
  classical
  intro D
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ k := by rw [card_subspace_eq, hk]
  have hcardTuple : Fintype.card (Fin D → K) = 2 ^ (k * D) := by
    rw [Fintype.card_fun, hcardK, Fintype.card_fin, ← pow_mul]
  let eTuple : (Fin D → K) ≃ Fin (2 ^ (k * D)) := Fintype.equivFinOfCardEq hcardTuple
  let pickB : Finset K → Finset K := fun Z =>
    Classical.choose (exists_spanning_subset (fun z : K => liftVec basis z⁻¹) Z)
  have hpickB : ∀ Z : Finset K,
      pickB Z ⊆ Z ∧ (pickB Z).card ≤ D ∧
      Submodule.span (ZMod 2) ((fun z : K => liftVec basis z⁻¹) '' (pickB Z : Set K)) =
        Submodule.span (ZMod 2) ((fun z : K => liftVec basis z⁻¹) '' (Z : Set K)) := by
    intro Z
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (exists_spanning_subset (fun z : K => liftVec basis z⁻¹) Z)
    exact ⟨h1, le_trans h2 (le_of_eq (finrank_liftSpace k)), h3⟩
  let pack : Finset K → (Fin D → K) := fun Z =>
    let B := pickB Z
    let eB : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    fun i => if h : i.val < B.card then (eB ⟨i.val, h⟩).1 else 0
  let unpack : (Fin D → K) → Finset K := fun g =>
    ((Finset.univ : Finset (Fin D)).image g).erase 0
  have hunpack : ∀ Z : Finset K, (0 : K) ∉ Z → unpack (pack Z) = pickB Z := by
    intro Z h0Z
    have hBsub := (hpickB Z).1
    have hBcard := (hpickB Z).2.1
    have h0B : (0 : K) ∉ pickB Z := fun h => h0Z (hBsub h)
    ext x
    simp only [unpack, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, i, rfl⟩
      dsimp only [pack] at hx0 ⊢
      by_cases hi : i.val < (pickB Z).card
      · rw [dite_eq_left hi]
        exact ((Fintype.equivFinOfCardEq (Fintype.card_coe (pickB Z))).symm ⟨i.val, hi⟩).2
      · rw [dite_eq_right hi] at hx0
        exact absurd rfl hx0
    · intro hxB
      refine ⟨fun e => h0B (e ▸ hxB), ?_⟩
      let eB : Fin (pickB Z).card ≃ ↥(pickB Z) :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe (pickB Z))).symm
      let idx := eB.symm ⟨x, hxB⟩
      refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hBcard⟩, ?_⟩
      dsimp only [pack]
      rw [dite_eq_left idx.isLt]
      have hidx : (⟨idx.val, idx.isLt⟩ : Fin (pickB Z).card) = idx := Fin.ext rfl
      rw [hidx]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
  let encode : Finset K → Fin (2 ^ (k * D)) := fun Z => eTuple (pack Z)
  let decode : Fin (2 ^ (k * D)) → Finset K → Prop := fun c T =>
    ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ unpack (eTuple.symm c) ∪ T, evalPoly u f z⁻¹ ≠ 0
  refine ⟨encode, decode, fun Z h0Z T _ => ?_⟩
  dsimp only [encode, decode]
  rw [eTuple.symm_apply_apply, hunpack Z h0Z]
  have hBsub := (hpickB Z).1
  have hBspan := (hpickB Z).2.2
  constructor
  · rintro ⟨u, f, hBT⟩
    refine ⟨u, f, fun z hz => ?_⟩
    rcases Finset.mem_union.mp hz with hzZ | hzT
    · obtain ⟨ψ, hψ⟩ := evalPoly_iff_lift_ker basis u f
      rw [hψ z⁻¹]
      have hBker : Submodule.span (ZMod 2) ((fun z : K => liftVec basis z⁻¹) '' (pickB Z : Set K)) ≤ LinearMap.ker ψ := by
        rw [Submodule.span_le]
        rintro _ ⟨b, hb, rfl⟩
        exact (hψ b⁻¹).mp (hBT b (Finset.mem_union_left T hb))
      rw [hBspan] at hBker
      exact hBker (Submodule.subset_span ⟨z, hzZ, rfl⟩)
    · exact hBT z (Finset.mem_union_right _ hzT)
  · rintro ⟨u, f, hZT⟩
    refine ⟨u, f, fun z hz => ?_⟩
    rcases Finset.mem_union.mp hz with hzB | hzT
    · exact hZT z (Finset.mem_union_left T (hBsub hzB))
    · exact hZT z (Finset.mem_union_right Z hzT)

private theorem no_serve_of_subspace3 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (U : Submodule (ZMod 2) K)
    (hUdim : Module.finrank (ZMod 2) U = 3)
    (Y : Finset K) (hcov : ∀ w ∈ U, w ≠ 0 → w⁻¹ ∈ Y) :
    ¬ ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ Y, evalPoly u f z⁻¹ ≠ 0 := by
  rintro ⟨u, f, hY⟩
  have : Finite U := Module.finite_of_finite (ZMod 2)
  let : Fintype U := Fintype.ofFinite U
  have hUcard : Fintype.card U = 8 := by rw [card_subspace_eq, hUdim]; rfl
  let l00 : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 0) (w.1 * u (0, 0))
      map_add' := fun x y => by simp [add_mul, map_add]
      map_smul' := fun c x => by simp [smul_mul_assoc, map_smul] }
  let l11 : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 1) (w.1 * u (0, 1))
      map_add' := fun x y => by simp [add_mul, map_add]
      map_smul' := fun c x => by simp [smul_mul_assoc, map_smul] }
  let l01 : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 0) (w.1 * u (0, 1))
      map_add' := fun x y => by simp [add_mul, map_add]
      map_smul' := fun c x => by simp [smul_mul_assoc, map_smul] }
  let l10 : U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f (0, 1) (w.1 * u (0, 0))
      map_add' := fun x y => by simp [add_mul, map_add]
      map_smul' := fun c x => by simp [smul_mul_assoc, map_smul] }
  have hsum0 : ∑ w : U, evalPoly u f w.1 = 0 := by
    have hrew : ∀ w : U, evalPoly u f w.1 = l00 w + l11 w + l00 w * l11 w + l01 w * l10 w := fun _ => rfl
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [sum_linear_eq_zero (by omega) l00, sum_linear_eq_zero (by omega) l11,
      sum_prod_linear_eq_zero (by omega) l00 l11, sum_prod_linear_eq_zero (by omega) l01 l10]
    simp
  have hsum1 : ∑ w : U, evalPoly u f w.1 = 1 := by
    have h0 : evalPoly u f (0 : K) = 0 := by simp [evalPoly, zero_mul, map_zero]
    have hnz : ∀ w : U, w ≠ 0 → evalPoly u f w.1 = 1 := by
      intro w hw
      have hw0 : w.1 ≠ 0 := fun e => hw (Subtype.ext e)
      have hz := hY w.1⁻¹ (hcov w.1 w.2 hw0)
      rw [inv_inv] at hz
      generalize evalPoly u f w.1 = t at hz ⊢
      revert t hz; decide
    rw [← Finset.add_sum_erase Finset.univ (fun w : U => evalPoly u f w.1) (Finset.mem_univ (0 : U))]
    have hz0 : evalPoly u f (0 : U).1 = 0 := h0
    rw [hz0, zero_add]
    have hsum_er : ∑ w ∈ Finset.univ.erase (0 : U), evalPoly u f w.1 =
        ∑ _w ∈ Finset.univ.erase (0 : U), (1 : ZMod 2) :=
      Finset.sum_congr rfl fun w hw => hnz w (Finset.ne_of_mem_erase hw)
    rw [hsum_er, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hUcard]
    decide
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

private theorem lower_bound {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (k : ℕ) (hk : Module.finrank (ZMod 2) K = k)
    (hk3 : 3 ≤ k) (basis : Module.Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) (b : ℕ)
    (encode : Finset K → Fin (2 ^ b)) (decode : Fin (2 ^ b) → Finset K → Prop)
    (hsum : ∀ Z : Finset K, (0 : K) ∉ Z →
      (Z.card = (k / 3) ^ 2 ∧
        ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
          ∀ z ∈ Z, evalPoly u f z⁻¹ ≠ 0) →
      ∀ T : Finset K, (0 : K) ∉ T → T.card ≤ 36 * k →
        (decode (encode Z) T ↔
          ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
            ∀ z ∈ Z ∪ T, evalPoly u f z⁻¹ ≠ 0)) :
    (k / 3) ^ 3 ≤ b := by
  classical
  let r := k / 3
  have hr1 : 1 ≤ r := by omega
  have h3r : 3 * r ≤ k := by omega
  let idxR : Fin r → Fin k := fun i => ⟨i.val, by omega⟩
  let idxS : Fin r → Fin k := fun j => ⟨r + j.val, by omega⟩
  let idxP : Fin r → Fin k := fun m => ⟨2 * r + m.val, by omega⟩
  let xA : (Fin r → Fin r → Fin r → ZMod 2) → Fin r → Fin r → K := fun A i j =>
    basis (idxR i) + basis (idxS j) + ∑ m : Fin r, A i j m • basis (idxP m)
  have hfs_apply : ∀ (s : Finset (Fin r)) (g : Fin r → (Fin k →₀ ZMod 2)) (idx : Fin k),
      (∑ m ∈ s, g m) idx = ∑ m ∈ s, g m idx := by
    intro s g idx
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hreprR : ∀ A i j (i' : Fin r), basis.repr (xA A i j) (idxR i') = if i' = i then 1 else 0 := by
    intro A i j i'
    simp only [xA, map_add, map_sum, map_smul, Finsupp.add_apply, hfs_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
    have hRS : idxS j ≠ idxR i' := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxS] at this; omega
    have hRP : ∀ m : Fin r, idxP m ≠ idxR i' := fun m e => by have := congrArg Fin.val e; dsimp only [idxR, idxP] at this; omega
    have hsum0 : ∑ m : Fin r, A i j m * (if idxP m = idxR i' then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (hRP m), mul_zero]
    rw [ite_eq_right hRS, hsum0, add_zero, add_zero]
    by_cases h : i' = i
    · subst h; simp
    · have hne : idxR i ≠ idxR i' := fun e => h (Fin.ext (by have := congrArg Fin.val e; dsimp only [idxR] at this; omega))
      rw [ite_eq_right hne, ite_eq_right h]
  have hreprS : ∀ A i j (j' : Fin r), basis.repr (xA A i j) (idxS j') = if j' = j then 1 else 0 := by
    intro A i j j'
    simp only [xA, map_add, map_sum, map_smul, Finsupp.add_apply, hfs_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
    have hRS : idxR i ≠ idxS j' := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxS] at this; omega
    have hSP : ∀ m : Fin r, idxP m ≠ idxS j' := fun m e => by have := congrArg Fin.val e; dsimp only [idxS, idxP] at this; omega
    have hsum0 : ∑ m : Fin r, A i j m * (if idxP m = idxS j' then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (hSP m), mul_zero]
    rw [ite_eq_right hRS, zero_add, hsum0, add_zero]
    by_cases h : j' = j
    · subst h; simp
    · have hne : idxS j ≠ idxS j' := fun e => h (Fin.ext (by have := congrArg Fin.val e; dsimp only [idxS] at this; omega))
      rw [ite_eq_right hne, ite_eq_right h]
  have hreprP : ∀ A i j (m' : Fin r), basis.repr (xA A i j) (idxP m') = A i j m' := by
    intro A i j m'
    simp only [xA, map_add, map_sum, map_smul, Finsupp.add_apply, hfs_apply,
      Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply]
    have hRP : idxR i ≠ idxP m' := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxP] at this; omega
    have hSP : idxS j ≠ idxP m' := fun e => by have := congrArg Fin.val e; dsimp only [idxS, idxP] at this; omega
    rw [ite_eq_right hRP, ite_eq_right hSP, add_zero, zero_add]
    rw [Finset.sum_eq_single m']
    · simp
    · intro m _ hne
      have hne' : idxP m ≠ idxP m' := fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only [idxP] at this; omega))
      rw [ite_eq_right hne', mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m') hm
  have hxA_ne0 : ∀ A i j, xA A i j ≠ 0 := by
    intro A i j h0
    have h1 := hreprR A i j i
    rw [h0, map_zero, Finsupp.zero_apply, ite_eq_left rfl] at h1
    exact absurd h1 (by decide)
  have hxA_inj : ∀ A, Function.Injective (fun p : Fin r × Fin r => (xA A p.1 p.2)⁻¹) := by
    intro A p q hpq
    have hxy : xA A p.1 p.2 = xA A q.1 q.2 := inv_injective hpq
    have hp1 : p.1 = q.1 := by
      have h1 := congrArg (fun v => basis.repr v (idxR p.1)) hxy
      rw [hreprR, hreprR, ite_eq_left rfl] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact absurd h1 (by decide)
    have hp2 : p.2 = q.2 := by
      have h2 := congrArg (fun v => basis.repr v (idxS p.2)) hxy
      rw [hreprS, hreprS, ite_eq_left rfl] at h2
      by_contra hne
      rw [ite_eq_right hne] at h2
      exact absurd h2 (by decide)
    exact Prod.ext hp1 hp2
  let ZA : (Fin r → Fin r → Fin r → ZMod 2) → Finset K := fun A =>
    (Finset.univ : Finset (Fin r × Fin r)).image (fun p => (xA A p.1 p.2)⁻¹)
  have hZA_no0 : ∀ A, (0 : K) ∉ ZA A := by
    intro A h0
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h0
    exact hxA_ne0 A p.1 p.2 (inv_eq_zero.mp hp)
  have hZA_card : ∀ A, (ZA A).card = r ^ 2 := by
    intro A
    rw [Finset.card_image_of_injective _ (hxA_inj A), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hZA_serves : ∀ A, ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ ZA A, evalPoly u f z⁻¹ ≠ 0 := by
    intro A
    let φ₀ : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ i : Fin r, basis.repr v (idxR i)
        map_add' := fun x y => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
    obtain ⟨u, f, huf⟩ := prescribe_avoiding bit hbit φ₀ 0
    refine ⟨u, f, fun z hz => ?_⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
    rw [inv_inv]
    change evalPoly u f (xA A p.1 p.2) ≠ 0
    rw [evalPoly, huf (xA A p.1 p.2), zmod2_or_ne_zero]
    left
    dsimp only [φ₀, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [hreprR A p.1 p.2]
    rw [Finset.sum_ite_eq' Finset.univ p.1]
    simp
  have henc_inj : Function.Injective (fun A => encode (ZA A)) := by
    intro A A' heq
    by_contra hne
    have hex : ∃ i₀ j₀ m₀ : Fin r, A i₀ j₀ m₀ ≠ A' i₀ j₀ m₀ := by
      by_contra hall
      push Not at hall
      apply hne
      funext i j m
      exact hall i j m
    obtain ⟨i₀, j₀, m₀, hdiff⟩ := hex
    let w : Fin r → ZMod 2 := fun j => A i₀ j m₀
    let α : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => basis.repr v (idxR i₀) + ∑ j : Fin r, basis.repr v (idxS j)
        map_add' := fun x y => by simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun c x => by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add] }
    let β : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v =>
          basis.repr v (idxR i₀) + (∑ j : Fin r, w j * basis.repr v (idxS j)) + basis.repr v (idxP m₀)
        map_add' := fun x y => by
          simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c x => by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_add, mul_add, Finset.mul_sum]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hα_x : ∀ (M : Fin r → Fin r → Fin r → ZMod 2) (i j : Fin r),
        α (xA M i j) = if i = i₀ then 0 else 1 := by
      intro M i j
      dsimp only [α, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hreprR M i j i₀]
      simp_rw [hreprS M i j]
      rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
      by_cases hi : i = i₀
      · subst hi; simp [zmod2_add_self]
      · have hne' : i₀ ≠ i := Ne.symm hi
        rw [ite_eq_right hne', ite_eq_right hi, zero_add]
    have hβ_x : ∀ (M : Fin r → Fin r → Fin r → ZMod 2) (j : Fin r),
        β (xA M i₀ j) = 1 + w j + M i₀ j m₀ := by
      intro M j
      dsimp only [β, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hreprR M i₀ j i₀, ite_eq_left rfl, hreprP M i₀ j m₀]
      simp_rw [hreprS M i₀ j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne'; rw [ite_eq_right hne', mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hZA_ok : ∀ z ∈ ZA A, α z⁻¹ ≠ 0 ∨ β z⁻¹ ≠ 0 := by
      intro z hz
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hz
      rw [inv_inv]
      by_cases hi : i = i₀
      · subst hi
        right
        rw [hβ_x A j]
        dsimp only [w]
        rw [add_assoc, zmod2_add_self, add_zero]
        decide
      · left
        rw [hα_x A i j, ite_eq_right hi]
        decide
    let x₀ : K := xA A' i₀ j₀
    have hx₀_ne0 : x₀ ≠ 0 := hxA_ne0 A' i₀ j₀
    have hα_x₀ : α x₀ = 0 := by rw [hα_x A' i₀ j₀, ite_eq_left rfl]
    have hβ_x₀ : β x₀ = 0 := by
      rw [hβ_x A' j₀]
      dsimp only [w]
      generalize A i₀ j₀ m₀ = a at hdiff ⊢
      generalize A' i₀ j₀ m₀ = a' at hdiff ⊢
      revert a a' hdiff; decide
    let v₂ : K := basis (idxP m₀)
    let v₁ : K := basis (idxR i₀) + v₂
    have hα_v₂ : α v₂ = 0 := by
      dsimp only [α, v₂, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Basis.repr_self, Finsupp.single_apply]
      have h1 : idxP m₀ ≠ idxR i₀ := fun e => by have := congrArg Fin.val e; dsimp only [idxP, idxR] at this; omega
      rw [ite_eq_right h1, zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 : idxP m₀ ≠ idxS j := fun e => by have := congrArg Fin.val e; dsimp only [idxP, idxS] at this; omega
      exact ite_eq_right h2
    have hβ_v₂ : β v₂ = 1 := by
      dsimp only [β, v₂, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Basis.repr_self, Finsupp.single_apply, ↓reduceIte]
      have h1 : idxP m₀ ≠ idxR i₀ := fun e => by have := congrArg Fin.val e; dsimp only [idxP, idxR] at this; omega
      rw [ite_eq_right h1, zero_add]
      have hsum0 : ∑ j : Fin r, w j * (if idxP m₀ = idxS j then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h2 : idxP m₀ ≠ idxS j := fun e => by have := congrArg Fin.val e; dsimp only [idxP, idxS] at this; omega
          rw [ite_eq_right h2, mul_zero]
      rw [hsum0, zero_add]
    have hα_v₁ : α v₁ = 1 := by
      dsimp only [v₁]
      rw [map_add, hα_v₂, add_zero]
      dsimp only [α, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Basis.repr_self, Finsupp.single_apply, ↓reduceIte]
      have hsum0 : ∑ j : Fin r, (if idxR i₀ = idxS j then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have h2 : idxR i₀ ≠ idxS j := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxS] at this; omega
          exact ite_eq_right h2
      rw [hsum0, add_zero]
    have hβ_v₁ : β v₁ = 0 := by
      dsimp only [v₁]
      rw [map_add, hβ_v₂]
      have hβ_R : β (basis (idxR i₀)) = 1 := by
        dsimp only [β, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Basis.repr_self, Finsupp.single_apply, ↓reduceIte]
        have hsum0 : ∑ j : Fin r, w j * (if idxR i₀ = idxS j then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have h2 : idxR i₀ ≠ idxS j := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxS] at this; omega
            rw [ite_eq_right h2, mul_zero]
        have h3 : idxR i₀ ≠ idxP m₀ := fun e => by have := congrArg Fin.val e; dsimp only [idxR, idxP] at this; omega
        rw [hsum0, add_zero, ite_eq_right h3, add_zero]
      rw [hβ_R]
      decide
    let WT : Finset K := {v₁, v₂, v₁ + v₂, v₁ + x₀, v₂ + x₀, v₁ + v₂ + x₀}
    have hWT_ok : ∀ y ∈ WT, α y ≠ 0 ∨ β y ≠ 0 := by
      intro y hy
      simp only [WT, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · left; rw [hα_v₁]; decide
      · right; rw [hβ_v₂]; decide
      · left; rw [map_add, hα_v₁, hα_v₂, add_zero]; decide
      · left; rw [map_add, hα_v₁, hα_x₀, add_zero]; decide
      · right; rw [map_add, hβ_v₂, hβ_x₀, add_zero]; decide
      · left; rw [map_add, map_add, hα_v₁, hα_v₂, hα_x₀, add_zero, add_zero]; decide
    let T : Finset K := WT.image (·⁻¹)
    have hT_no0 : (0 : K) ∉ T := by
      intro h0
      obtain ⟨y, hyW, hy0⟩ := Finset.mem_image.mp h0
      have hyz : y = 0 := inv_eq_zero.mp hy0
      rcases hWT_ok y hyW with h | h <;> rw [hyz, map_zero] at h <;> exact h rfl
    have hT_card : T.card ≤ 36 * k := by
      have h1 : T.card ≤ WT.card := Finset.card_image_le
      have h2 : WT.card ≤ 6 := by
        calc WT.card ≤ ({v₂, v₁ + v₂, v₁ + x₀, v₂ + x₀, v₁ + v₂ + x₀} : Finset K).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({v₁ + v₂, v₁ + x₀, v₂ + x₀, v₁ + v₂ + x₀} : Finset K).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({v₁ + x₀, v₂ + x₀, v₁ + v₂ + x₀} : Finset K).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({v₂ + x₀, v₁ + v₂ + x₀} : Finset K).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({v₁ + v₂ + x₀} : Finset K).card + 1 + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 6 := by simp
      omega
    have hserveA : ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ ZA A ∪ T, evalPoly u f z⁻¹ ≠ 0 := by
      obtain ⟨u, f, huf⟩ := prescribe_avoiding bit hbit α β
      refine ⟨u, f, fun z hz => ?_⟩
      change evalPoly u f z⁻¹ ≠ 0
      rw [evalPoly, huf z⁻¹, zmod2_or_ne_zero]
      rcases Finset.mem_union.mp hz with hzA | hzT
      · exact hZA_ok z hzA
      · obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp hzT
        rw [inv_inv]
        exact hWT_ok y hyW
    let vecs : Fin 3 → K := ![v₁, v₂, x₀]
    have hli : LinearIndependent (ZMod 2) vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hsum
      have hsum' : g 0 • v₁ + g 1 • v₂ + g 2 • x₀ = 0 := by
        simpa [Fin.sum_univ_three, vecs, add_assoc] using hsum
      have hg0 : g 0 = 0 := by
        have h := congrArg α hsum'
        simp [map_add, map_smul, hα_v₁, hα_v₂, hα_x₀] at h
        exact h
      have hg1 : g 1 = 0 := by
        have h := congrArg β hsum'
        simp [map_add, map_smul, hβ_v₁, hβ_v₂, hβ_x₀] at h
        exact h
      have hg2 : g 2 = 0 := by
        rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hsum'
        exact (smul_eq_zero.mp hsum').resolve_right hx₀_ne0
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    let U : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range vecs)
    have hUdim : Module.finrank (ZMod 2) U = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hUcov : ∀ y ∈ U, y ≠ 0 → y⁻¹ ∈ ZA A' ∪ T := by
      intro y hy hy0
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, rfl⟩ := hy
      have hval : ∑ i : Fin 3, c i • vecs i = c 0 • v₁ + c 1 • v₂ + c 2 • x₀ := by
        simp [Fin.sum_univ_three, vecs, add_assoc]
      rw [hval] at hy0 ⊢
      have hc0 : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = t; revert t; decide
      have hc1 : c 1 = 0 ∨ c 1 = 1 := by generalize c 1 = t; revert t; decide
      have hc2 : c 2 = 0 ∨ c 2 = 1 := by generalize c 2 = t; revert t; decide
      rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
      · rw [h0, h1, h2] at hy0; simp at hy0
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, zero_add]
        exact Finset.mem_union_left T (Finset.mem_image.mpr ⟨(i₀, j₀), Finset.mem_univ _, rfl⟩)
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, zero_add, add_zero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₂, by simp [WT], rfl⟩)
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, zero_add]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₂ + x₀, by simp [WT], rfl⟩)
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, add_zero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₁, by simp [WT], rfl⟩)
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, add_zero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₁ + x₀, by simp [WT], rfl⟩)
      · rw [h0, h1, h2]; simp only [zero_smul, one_smul, add_zero]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₁ + v₂, by simp [WT], rfl⟩)
      · rw [h0, h1, h2]; simp only [one_smul]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v₁ + v₂ + x₀, by simp [WT], rfl⟩)
    have hnotA' := no_serve_of_subspace3 U hUdim (ZA A' ∪ T) hUcov
    have hdecA := (hsum (ZA A) (hZA_no0 A) ⟨hZA_card A, hZA_serves A⟩ T hT_no0 hT_card).mpr hserveA
    dsimp only at heq
    rw [heq] at hdecA
    have hserveA' := (hsum (ZA A') (hZA_no0 A') ⟨hZA_card A', hZA_serves A'⟩ T hT_no0 hT_card).mp hdecA
    exact hnotA' hserveA'
  have hcard_le : Fintype.card (Fin r → Fin r → Fin r → ZMod 2) ≤ Fintype.card (Fin (2 ^ b)) :=
    Fintype.card_le_of_injective _ henc_inj
  have hcard_lhs : Fintype.card (Fin r → Fin r → Fin r → ZMod 2) = 2 ^ (r ^ 3) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hcard_lhs, Fintype.card_fin] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le

private theorem main_proof : (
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
      let r := k/3
      let summaries := fun (b : ℕ) (allow query : Finset K → Prop) =>
        ∃ (encode : Finset K → Fin (2^b)) (decode : Fin (2^b) → Finset K → Prop),
          ∀ Z : Finset K, (0 : K) ∉ Z → allow Z →
            ∀ T : Finset K, (0 : K) ∉ T → query T →
              (decode (encode Z) T ↔ serves basis bit (Z ∪ T))
      summaries (k*(1+k+Nat.choose k 2)) (fun _ => True) (fun _ => True) ∧
        ∀ b : ℕ, summaries b (fun Z => Z.card = r^2 ∧ serves basis bit Z)
          (fun T => T.card ≤ 36*k) → r^3 ≤ b
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hk3 hodd basis bit hbit r summaries
  constructor
  · obtain ⟨enc, dec, h⟩ := upper_bound k rfl hodd basis bit hbit
    refine ⟨enc, dec, fun Z h0Z _ T h0T _ => ?_⟩
    have h0ZT : (0 : K) ∉ Z ∪ T := by simp [h0Z, h0T]
    rw [h Z h0Z T h0T]
    exact (serves_iff_evalPoly k basis bit hbit hodd (Z ∪ T) h0ZT).symm
  · intro b ⟨enc, dec, h⟩
    refine lower_bound k rfl hk3 basis bit hbit b enc dec fun Z h0Z hZ T h0T hT => ?_
    have h0ZT : (0 : K) ∉ Z ∪ T := by simp [h0Z, h0T]
    have hZs : serves basis bit Z := (serves_iff_evalPoly k basis bit hbit hodd Z h0Z).mpr hZ.2
    rw [h Z h0Z ⟨hZ.1, hZs⟩ T h0T hT]
    exact serves_iff_evalPoly k basis bit hbit hodd (Z ∪ T) h0ZT

end PEqualNP.Outside.L_meta_59373

theorem PEqualNP.Outside.L_meta_59373 : (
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
      let r := k/3
      let summaries := fun (b : ℕ) (allow query : Finset K → Prop) =>
        ∃ (encode : Finset K → Fin (2^b)) (decode : Fin (2^b) → Finset K → Prop),
          ∀ Z : Finset K, (0 : K) ∉ Z → allow Z →
            ∀ T : Finset K, (0 : K) ∉ T → query T →
              (decode (encode Z) T ↔ serves basis bit (Z ∪ T))
      summaries (k*(1+k+Nat.choose k 2)) (fun _ => True) (fun _ => True) ∧
        ∀ b : ℕ, summaries b (fun Z => Z.card = r^2 ∧ serves basis bit Z)
          (fun T => T.card ≤ 36*k) → r^3 ≤ b
) :=
  PEqualNP.Outside.L_meta_59373.main_proof
