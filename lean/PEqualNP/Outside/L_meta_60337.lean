import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60337

abbrev F2 := ZMod 2
abbrev V := Fin 4 → ZMod 2

def q (x : V) : ZMod 2 := x 0 + x 3 + x 0 * x 3 + x 1 * x 2
def bil (x y : V) : ZMod 2 := x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1
def pt : Fin 5 → V := ![![0,0,1,0], ![0,1,0,0], ![1,1,1,0], ![0,1,1,1], ![1,1,1,1]]

def coords : V →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v := ![v 1, v 2, v 1 + v 2 + v 3, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem q_zero : q 0 = 0 := by decide
theorem q_polar : ∀ x y : V, q (x+y) + q x + q y = bil x y := by decide +kernel
theorem bil_nondeg : ∀ x : V, (∀ y : V, bil x y = 0) → x = 0 := by decide +kernel
theorem bil_sep : ∀ x y : V, (∀ z : V, bil x z = bil y z) → x = y := by decide +kernel
theorem coords_bil : ∀ (v : V) (i : Fin 5), coords v i = bil (pt i) v := by decide +kernel
theorem coords_inj : ∀ x y : V, coords x = coords y → x = y := by decide +kernel
theorem coords_sum : ∀ v : V, ∑ i, coords v i = 0 := by decide +kernel
theorem coords_onto : ∀ c : Fin 5 → ZMod 2, ∑ i, c i = 0 → ∃ v : V, coords v = c := by
  decide +kernel
theorem q_coords : ∀ v : V,
    q v = if (Finset.univ.filter (fun i => coords v i = 1)).card = 2 then 1 else 0 := by
  decide +kernel
theorem pt_ne : ∀ i, pt i ≠ 0 := by decide +kernel
theorem pt_sing : ∀ i, q (pt i) = 0 := by decide +kernel
theorem sing_pt : ∀ x : V, x ≠ 0 → q x = 0 → ∃ j, x = pt j := by decide +kernel
theorem pt_inj : ∀ i j, pt i = pt j → i = j := by decide +kernel
theorem pt_coords : ∀ i j : Fin 5, coords (pt j) i = if i = j then 0 else 1 := by decide +kernel
theorem pt_add : ∀ i j : Fin 5, i ≠ j → q (pt i + pt j) ≠ 0 := by decide +kernel
theorem plane_hits (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    q x = 1 ∨ q y = 1 ∨ q (x+y) = 1 := by
  have h : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y → q x = 1 ∨ q y = 1 ∨ q (x+y) = 1 := by
    decide +kernel
  exact h x y hx hy hxy
def dot4 (a x : V) : ZMod 2 := a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3
theorem blind_in_hyperplane : ∀ a : V, a ≠ 0 →
    ∃ x : V, x ≠ 0 ∧ dot4 a x = 0 ∧ q x = 0 := by decide +kernel
theorem ten : (Finset.univ.filter (fun v : V => q v = 1)).card = 10 := by decide +kernel
theorem z2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
theorem z2_eq (a b : ZMod 2) (h : a = 1 ↔ b = 1) : a = b := by
  revert h
  revert a b
  decide

theorem uniform_count {E D : Type} [AddCommGroup E] [AddCommGroup D]
    [Module (ZMod 2) E] [Module (ZMod 2) D] [Fintype E] [Fintype D] [DecidableEq D]
    (f : E →ₗ[ZMod 2] D) (hf : Function.Surjective f) (S : Finset D) :
    (Finset.univ.filter (fun x => f x ∈ S)).card * Fintype.card D = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => f x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => f x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have hc (T : Finset D) : (Finset.univ.filter (fun x => f x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht]
  ring

section Field
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

noncomputable def detector (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

theorem realize (E : Submodule (ZMod 2) K)
    (hE : 2 * Module.finrank (ZMod 2) E < Module.finrank (ZMod 2) K)
    (φ : E →ₗ[ZMod 2] V) :
    ∃ u l, ∀ e : E, detector (K := K) u l e = φ e := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  have ht : ∃ t : K, ∀ e : E, t * (e : K) ∈ E → e = 0 := by
    let B : Finset K := (Finset.univ : Finset (E × E)).image
      (fun p => (p.2 : K) * (p.1 : K)⁻¹)
    have hB : B.card < Fintype.card K := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_prod,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := E),
        Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card, ← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have : ∃ t, t ∉ B := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (show Finset.univ ⊆ B from fun x _ => h x)
      rw [Finset.card_univ] at this
      omega
    obtain ⟨t, ht⟩ := this
    refine ⟨t, fun e he => ?_⟩
    by_contra hne
    apply ht
    have h0 : (e : K) ≠ 0 := fun h => hne (Subtype.ext h)
    refine Finset.mem_image.mpr ⟨(e, ⟨t * e, he⟩), Finset.mem_univ _, ?_⟩
    change t * (e:K) * (e:K)⁻¹ = t
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
  obtain ⟨t, ht⟩ := ht
  let m : E × E →ₗ[ZMod 2] K :=
    E.subtype.coprod ((LinearMap.mulLeft (ZMod 2) t).comp E.subtype)
  have hm : LinearMap.ker m = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ h
    have h' : (a : K) + t * (b : K) = 0 := h
    have hb : b = 0 := by
      apply ht
      have : t * (b:K) = -(a:K) := eq_neg_of_add_eq_zero_right h'
      rw [this]
      exact E.neg_mem a.2
    subst hb
    have ha : a = 0 := Subtype.ext (by simpa using h')
    simp [ha]
  obtain ⟨g, hg⟩ := m.exists_leftInverse_of_injective hm
  have hg' (p : E × E) : g (m p) = p := DFunLike.congr_fun hg p
  let c : Fin 4 → (E →ₗ[ZMod 2] ZMod 2) := fun i => (LinearMap.proj i).comp φ
  refine ⟨![1, t], ![((c 0).coprod (c 1)).comp g, ((c 2).coprod (c 3)).comp g], fun e => ?_⟩
  have h1 : g ((e : K) * 1) = (e, 0) := by
    have := hg' (e, 0)
    simpa [m] using this
  have h2 : g ((e : K) * t) = (0, e) := by
    have := hg' (0, e)
    simpa [m, mul_comm] using this
  rw [detector_apply]
  ext i
  fin_cases i
  · change c 0 (g ((e:K)*1)).1 + c 1 (g ((e:K)*1)).2 = φ e 0
    rw [h1]; simp [c]
  · change c 0 (g ((e:K)*t)).1 + c 1 (g ((e:K)*t)).2 = φ e 1
    rw [h2]; simp [c]
  · change c 2 (g ((e:K)*1)).1 + c 3 (g ((e:K)*1)).2 = φ e 2
    rw [h1]; simp [c]
  · change c 2 (g ((e:K)*t)).1 + c 3 (g ((e:K)*t)).2 = φ e 3
    rw [h2]; simp [c]

theorem maximal_zero (d d' : K →ₗ[ZMod 2] V) (hd : Function.Surjective d)
    (h : ∀ x, q (d x) = 1 → q (d' x) = 1) :
    ∀ x, q (d' x) = 1 → q (d x) = 1 := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  have kerd := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd, finrank_top, h4] at kerd
  by_cases hd' : Function.Surjective d'
  · have c1 := uniform_count d hd (Finset.univ.filter (fun v : V => q v = 1))
    have c2 := uniform_count d' hd' (Finset.univ.filter (fun v : V => q v = 1))
    have hV : Fintype.card V = 16 := by decide
    rw [ten, hV] at c1 c2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at c1 c2
    have hsub : Finset.univ.filter (fun x => q (d x) = 1) ⊆
        Finset.univ.filter (fun x => q (d' x) = 1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h x hx
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    have : x ∈ Finset.univ.filter (fun x => q (d' x) = 1) := by simpa using hx
    rw [← he] at this
    simpa using this
  · exfalso
    have kerd' := d'.finrank_range_add_finrank_ker
    have hlt : LinearMap.range d' < ⊤ :=
      lt_top_iff_ne_top.mpr (fun e => hd' (LinearMap.range_eq_top.mp e))
    have hr := Submodule.finrank_lt (lt_top_iff_ne_top.mp hlt)
    rw [h4] at hr
    have hL : ∃ L : Submodule (ZMod 2) K, Module.finrank (ZMod 2) K - 2 ≤ Module.finrank (ZMod 2) L
        ∧ ∀ x ∈ L, q (d' x) = 0 := by
      by_cases h2 : Module.finrank (ZMod 2) (LinearMap.range d') ≤ 2
      · refine ⟨LinearMap.ker d', by omega, fun x hx => ?_⟩
        rw [LinearMap.mem_ker.mp hx, q_zero]
      · obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
        let a : V := fun i => f (fun j => if i = j then 1 else 0)
        have hfa (x : V) : f x = dot4 a x := by
          rw [LinearMap.pi_apply_eq_sum_univ f x]
          simp [Fin.sum_univ_four, dot4, a, mul_comm]
        have ha : a ≠ 0 := by
          intro e
          apply hf
          apply LinearMap.ext
          intro x
          rw [hfa, e]
          simp [dot4]
        have hk : Module.finrank (ZMod 2) (LinearMap.ker f) < 4 := by
          have := Submodule.finrank_lt (s := LinearMap.ker f)
            (fun e => hf (LinearMap.ker_eq_top.mp e))
          omega
        have heq : LinearMap.range d' = LinearMap.ker f :=
          Submodule.eq_of_le_of_finrank_le hle (by omega)
        obtain ⟨v, hv0, hva, hvq⟩ := blind_in_hyperplane a ha
        have hv : v ∈ LinearMap.range d' := by
          rw [heq, LinearMap.mem_ker, hfa]
          exact hva
        obtain ⟨y, hy⟩ := hv
        refine ⟨(Submodule.span (ZMod 2) {v}).comap d', ?_, ?_⟩
        · have hlt2 : LinearMap.ker d' < (Submodule.span (ZMod 2) {v}).comap d' := by
            refine lt_of_le_of_ne (fun x hx => ?_) (fun e => ?_)
            · rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
              exact Submodule.zero_mem _
            · have : y ∈ LinearMap.ker d' := by
                rw [e, Submodule.mem_comap, hy]
                exact Submodule.mem_span_singleton_self v
              exact hv0 (hy ▸ LinearMap.mem_ker.mp this)
          have := Submodule.finrank_lt_finrank_of_lt hlt2
          omega
        · intro x hx
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
          rw [← hc]
          rcases z2_cases c with rfl | rfl
          · rw [zero_smul, q_zero]
          · rw [one_smul, hvq]
    obtain ⟨L, hdim, hz⟩ := hL
    let r := d.domRestrict L
    have hr2 := r.finrank_range_add_finrank_ker
    have hker : Module.finrank (ZMod 2) (LinearMap.ker r) ≤
        Module.finrank (ZMod 2) (LinearMap.ker d) := by
      let i : LinearMap.ker r →ₗ[ZMod 2] LinearMap.ker d :=
        LinearMap.codRestrict _ (L.subtype.comp (LinearMap.ker r).subtype) (fun x => x.2)
      refine LinearMap.finrank_le_finrank_of_injective (f := i) (fun a b e => ?_)
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker d => (z : K)) e
    have hk4 : 4 ≤ Module.finrank (ZMod 2) K := by omega
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2)
      (M := LinearMap.range r) (n := 2) (by omega)
    let w : Fin 2 → V := fun i => (v i).val
    have hw : LinearIndependent (ZMod 2) w := hv.map' _ (Submodule.ker_subtype _)
    have hxy : w 0 ≠ w 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hw.injective e)
    have hzero : ∀ y ∈ LinearMap.range r, q y ≠ 1 := by
      rintro y ⟨x, rfl⟩ e
      have := h x.val e
      rw [hz x.val x.2] at this
      exact zero_ne_one this
    rcases plane_hits _ _ (hw.ne_zero 0) (hw.ne_zero 1) hxy with e | e | e
    · exact hzero _ (v 0).2 e
    · exact hzero _ (v 1).2 e
    · exact hzero _ (Submodule.add_mem _ (v 0).2 (v 1).2) e

end Field

section Linear
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]

theorem same_form (α β : M →ₗ[ZMod 2] V) (hα : Function.Surjective α)
    (h : ∀ x, q (β x) = q (α x)) :
    Function.Surjective β ∧ ∃ π : Equiv.Perm (Fin 5), ∀ x i, coords (α x) i = coords (β x) (π i) := by
  have hb (x y : M) : bil (β x) (β y) = bil (α x) (α y) := by
    rw [← q_polar, ← q_polar, ← map_add, ← map_add, h, h, h]
  have hker : LinearMap.ker β ≤ LinearMap.ker α := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply bil_nondeg
    intro y
    obtain ⟨y', rfl⟩ := hα y
    rw [← hb, LinearMap.mem_ker.mp hx]
    simp [bil]
  have h1 := α.finrank_range_add_finrank_ker
  have h2 := β.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hker
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  rw [LinearMap.range_eq_top.mpr hα, finrank_top] at h1
  have hβ : Function.Surjective β := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range β)
    omega
  refine ⟨hβ, ?_⟩
  obtain ⟨s, hs⟩ := β.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hβ)
  have hs' (v : V) : β (s v) = v := DFunLike.congr_fun hs v
  let σ : V →ₗ[ZMod 2] V := α.comp s
  have hσ (x : M) : σ (β x) = α x := by
    have : s (β x) - x ∈ LinearMap.ker β := by
      rw [LinearMap.mem_ker, map_sub, hs', sub_self]
    have := LinearMap.mem_ker.mp (hker this)
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hq (v : V) : q (σ v) = q v := by
    change q (α (s v)) = q v
    rw [← h, hs']
  have hsurj : Function.Surjective σ := by
    intro v
    obtain ⟨x, rfl⟩ := hα v
    exact ⟨β x, hσ x⟩
  have hinj : Function.Injective σ := Finite.injective_iff_surjective.mpr hsurj
  have hpre : ∀ i, ∃ j, σ (pt j) = pt i := by
    intro i
    obtain ⟨v, hv⟩ := hsurj (pt i)
    have hv0 : v ≠ 0 := by
      intro e
      rw [e, map_zero] at hv
      exact pt_ne i hv.symm
    obtain ⟨j, hj⟩ := sing_pt v hv0 (by rw [← hq, hv, pt_sing])
    exact ⟨j, hj ▸ hv⟩
  choose π hπ using hpre
  have πinj : Function.Injective π := by
    intro a b e
    apply pt_inj
    rw [← hπ a, ← hπ b, e]
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp πinj), fun x i => ?_⟩
  change coords (α x) i = coords (β x) (π i)
  rw [coords_bil, coords_bil, ← hσ, ← hπ i, ← q_polar, ← q_polar, ← map_add, hq, hq, hq]

theorem perm_map (π : Equiv.Perm (Fin 5)) :
    ∃ σ : V →ₗ[ZMod 2] V, ∀ v i, coords (σ v) i = coords v (π i) := by
  have hk : LinearMap.ker coords = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun a b e => coords_inj a b e)
  obtain ⟨g, hg⟩ := coords.exists_leftInverse_of_injective hk
  have hg' (v : V) : g (coords v) = v := DFunLike.congr_fun hg v
  refine ⟨g.comp ((LinearMap.funLeft (ZMod 2) (ZMod 2) π).comp coords), fun v i => ?_⟩
  have hs : ∑ i, coords v (π i) = 0 := by
    rw [Equiv.sum_comp π (fun i => coords v i)]
    exact coords_sum v
  obtain ⟨w, hw⟩ := coords_onto _ hs
  change coords (g (LinearMap.funLeft (ZMod 2) (ZMod 2) π (coords v))) i = _
  have : LinearMap.funLeft (ZMod 2) (ZMod 2) π (coords v) = coords w := by
    rw [hw]
    rfl
  rw [this, hg', hw]

theorem perm_q (v w : V) (π : Equiv.Perm (Fin 5)) (h : ∀ i, coords w i = coords v (π i)) :
    q w = q v := by
  rw [q_coords, q_coords]
  have : (Finset.univ.filter (fun i => coords w i = 1)).card =
      (Finset.univ.filter (fun i => coords v i = 1)).card := by
    apply Finset.card_equiv π
    intro i
    simp [h]
  rw [this]

noncomputable def typ (a : M →ₗ[ZMod 2] V) : Multiset (Module.Dual (ZMod 2) M) :=
  (Finset.univ : Finset (Fin 5)).val.map (fun i => (LinearMap.proj i).comp (coords.comp a))

theorem univ_perm {D : Type} (f : Fin 5 → D) (π : Equiv.Perm (Fin 5)) :
    (Finset.univ : Finset (Fin 5)).val.map (fun i => f (π i)) =
      (Finset.univ : Finset (Fin 5)).val.map f := by
  have h := congrArg Finset.val (Finset.map_univ_equiv π)
  rw [Finset.map_val] at h
  conv_rhs => rw [← h, Multiset.map_map]
  rfl

theorem typ_perm (a b : M →ₗ[ZMod 2] V) (π : Equiv.Perm (Fin 5))
    (h : ∀ x i, coords (a x) i = coords (b x) (π i)) : typ a = typ b := by
  have : (fun i => (LinearMap.proj i).comp (coords.comp a)) =
      fun i => (fun j => (LinearMap.proj j).comp (coords.comp b)) (π i) := by
    funext i
    ext x
    exact h x i
  unfold typ
  rw [this]
  exact univ_perm (fun j => (LinearMap.proj j).comp (coords.comp b)) π

theorem perm_of_map {D : Type} [DecidableEq D] (f g : Fin 5 → D)
    (h : (Finset.univ : Finset (Fin 5)).val.map f = (Finset.univ : Finset (Fin 5)).val.map g) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, g i = f (π i) := by
  have hc (d : D) : Fintype.card {i // g i = d} = Fintype.card {i // f i = d} := by
    have := congrArg (Multiset.count d) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := d)] at this
    exact this.symm
  let e (d : D) := Fintype.equivOfCardEq (hc d)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem typ_eq (a b : M →ₗ[ZMod 2] V) (h : typ a = typ b) :
    ∃ π : Equiv.Perm (Fin 5), ∀ x i, coords (b x) i = coords (a x) (π i) := by
  classical
  obtain ⟨π, hπ⟩ := perm_of_map _ _ h
  exact ⟨π, fun x i => DFunLike.congr_fun (hπ i) x⟩

theorem typ_card (a : M →ₗ[ZMod 2] V) : (typ a).card = 5 := by
  simp [typ]

theorem typ_sum (a : M →ₗ[ZMod 2] V) : (typ a).sum = 0 := by
  change ∑ i : Fin 5, (LinearMap.proj i).comp (coords.comp a) = 0
  ext x
  rw [LinearMap.sum_apply]
  exact coords_sum (a x)

theorem typ_onto (m : Multiset (Module.Dual (ZMod 2) M)) (hc : m.card = 5) (hs : m.sum = 0) :
    ∃ a : M →ₗ[ZMod 2] V, typ a = m := by
  have hf : ∃ f : Fin 5 → Module.Dual (ZMod 2) M, (Finset.univ : Finset (Fin 5)).val.map f = m := by
    induction m using Quotient.inductionOn with
    | h l =>
      change l.length = 5 at hc
      refine ⟨fun i => l[i.val]'(by omega), ?_⟩
      rw [Fin.univ_val_map]
      apply congrArg
      apply List.ext_getElem
      · simp [hc]
      · intro i h1 h2
        rw [List.getElem_ofFn]
  obtain ⟨f, hf⟩ := hf
  have hsum : ∑ i, f i = 0 := by
    change ((Finset.univ : Finset (Fin 5)).val.map f).sum = 0
    rw [hf, hs]
  have hk : LinearMap.ker coords = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun a b e => coords_inj a b e)
  obtain ⟨g, hg⟩ := coords.exists_leftInverse_of_injective hk
  have hg' (v : V) : g (coords v) = v := DFunLike.congr_fun hg v
  let a := g.comp (LinearMap.pi f)
  have ha (x : M) (i : Fin 5) : coords (a x) i = f i x := by
    have h0 : ∑ i, f i x = 0 := by
      rw [← LinearMap.sum_apply, hsum]
      rfl
    obtain ⟨w, hw⟩ := coords_onto (fun i => f i x) h0
    change coords (g (LinearMap.pi f x)) i = _
    have : LinearMap.pi f x = coords w := by
      rw [hw]
      rfl
    rw [this, hg', hw]
  refine ⟨a, ?_⟩
  rw [← hf]
  unfold typ
  refine Multiset.map_congr rfl (fun i _ => ?_)
  ext x
  exact ha x i

def quiet (l : Module.Dual (ZMod 2) M) : Multiset (Module.Dual (ZMod 2) M) :=
  0 ::ₘ Multiset.replicate 4 l

theorem quiet_inj : Function.Injective (quiet (M := M)) := by
  classical
  intro a b h
  unfold quiet at h
  rw [Multiset.cons_inj_right] at h
  have : a ∈ Multiset.replicate 4 b := by
    rw [← h]
    exact Multiset.mem_replicate.mpr ⟨by norm_num, rfl⟩
  exact (Multiset.mem_replicate.mp this).2

theorem typ_smul (l : Module.Dual (ZMod 2) M) (j : Fin 5) (a : M →ₗ[ZMod 2] V)
    (h : ∀ x, a x = l x • pt j) : typ a = quiet l := by
  have : (fun i => (LinearMap.proj i).comp (coords.comp a)) =
      fun i => if i = j then 0 else l := by
    funext i
    ext x
    change coords (a x) i = _
    rw [h, map_smul, Pi.smul_apply, pt_coords]
    split_ifs <;> simp
  unfold typ quiet
  rw [this, ← Finset.insert_erase (Finset.mem_univ j),
    Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons, if_pos rfl]
  congr 1
  rw [Multiset.eq_replicate]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hb
  rw [if_neg (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1]

theorem quiet_shape (a : M →ₗ[ZMod 2] V) (h : ∀ x, q (a x) = 0) :
    ∃ l : Module.Dual (ZMod 2) M, typ a = quiet l := by
  by_cases h0 : ∀ x, a x = 0
  · exact ⟨0, typ_smul 0 0 a (fun x => by simp [h0])⟩
  push Not at h0
  obtain ⟨y, hy⟩ := h0
  obtain ⟨j, hj⟩ := sing_pt _ hy (h y)
  have hall (x : M) : a x = 0 ∨ a x = pt j := by
    by_cases hx : a x = 0
    · exact Or.inl hx
    obtain ⟨i, hi⟩ := sing_pt _ hx (h x)
    by_cases e : i = j
    · exact Or.inr (e ▸ hi)
    · exact absurd (by rw [← hi, ← hj, ← map_add]; exact h _) (pt_add i j e)
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, pt j c ≠ 0 := by
    by_contra hh
    push Not at hh
    exact pt_ne j (funext hh)
  have hc1 : pt j c = 1 := (z2_cases _).resolve_left hc
  refine ⟨(LinearMap.proj c).comp a, typ_smul _ j a (fun x => ?_)⟩
  change a x = a x c • pt j
  rcases hall x with e | e
  · rw [e]; simp
  · rw [e, hc1, one_smul]

theorem count_zero_sum (D : Type) [AddCommGroup D] [Module (ZMod 2) D] [Fintype D] :
    Nat.card {m : Multiset D | m.card = 5 ∧ m.sum = 0} =
      (Fintype.card D + 1) * (Fintype.card D + 2) * (Fintype.card D + 3) *
        (Fintype.card D + 4) / 120 := by
  classical
  have two (w : D) : w + w = 0 := by
    have h : ((1 : ZMod 2) + 1) • w = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
    rwa [add_smul, one_smul] at h
  have shift (m : Multiset D) (hm : m.card = 5) (w : D) :
      (m.map (fun x => x + w)).sum = m.sum + w := by
    rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, hm]
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, add_nsmul, add_nsmul, two_nsmul, two, one_nsmul]
    simp
  have back (m : Multiset D) (w : D) : (m.map (fun x => x + w)).map (fun x => x + w) = m := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    refine Multiset.map_congr rfl (fun x _ => ?_)
    simp [add_assoc, two]
  let e : {s : Sym D 5 // s.val.sum = 0} × D ≃ Sym D 5 :=
    { toFun := fun p => ⟨p.1.val.val.map (fun x => x + p.2), by simp⟩
      invFun := fun s => (⟨⟨s.val.map (fun x => x + s.val.sum), by simp⟩, by
        change (s.val.map (fun x => x + s.val.sum)).sum = 0
        rw [shift _ s.2, two]⟩, s.val.sum)
      left_inv := by
        rintro ⟨⟨⟨m, hm⟩, h0⟩, w⟩
        change m.sum = 0 at h0
        have hw : (m.map (fun x => x + w)).sum = w := by rw [shift m hm, h0, zero_add]
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) hw
        change (m.map (fun x => x + w)).map (fun x => x + (m.map (fun x => x + w)).sum) = m
        rw [hw, back]
      right_inv := fun s => Subtype.ext (back _ _) }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Sym.card_sym_eq_choose] at hc
  have hZ : Nat.card {m : Multiset D | m.card = 5 ∧ m.sum = 0} =
      Fintype.card {s : Sym D 5 // s.val.sum = 0} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun m : Multiset D => m.card = 5) (fun m => m.sum = 0)).symm
  rw [hZ]
  generalize Fintype.card {s : Sym D 5 // s.val.sum = 0} = Z at hc
  have hn : 0 < Fintype.card D := Fintype.card_pos
  generalize Fintype.card D = n at hc hn ⊢
  have hd := Nat.descFactorial_eq_factorial_mul_choose (n + 5 - 1) 5
  rw [← hc] at hd
  rw [show n + 5 - 1 = n + 4 by omega] at hd
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at hd
  rw [show n + 4 - 4 = n by omega, show n + 4 - 3 = n + 1 by omega,
    show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega,
    show n + 4 - 0 = n + 4 by omega, show Nat.factorial 5 = 120 from rfl] at hd
  have : (n + 1) * (n + 2) * (n + 3) * (n + 4) = Z * 120 := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc n * ((n + 1) * (n + 2) * (n + 3) * (n + 4))
        = n * ((n + 1) * ((n + 2) * ((n + 3) * ((n + 4) * 1)))) := by ring
      _ = 120 * (Z * n) := hd
      _ = n * (Z * 120) := by ring
  rw [this, Nat.mul_div_cancel _ (by norm_num)]

end Linear

theorem range_card {A B C : Type} (f : A → B) (g : A → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  have hf (x : Set.range f) : ∃ a, f a = x.val := x.2
  choose s hs using hf
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => (⟨g (s x), s x, rfl⟩ : Set.range g)) ⟨?_, ?_⟩)
  · intro x y e
    have := (h _ _).mpr (congrArg Subtype.val e)
    rw [hs, hs] at this
    exact Subtype.ext this
  · rintro ⟨c, a, rfl⟩
    refine ⟨⟨f a, a, rfl⟩, Subtype.ext ?_⟩
    exact (h _ _).mp (hs _)

theorem onto_V (N : Type) [AddCommGroup N] [Module (ZMod 2) N] [FiniteDimensional (ZMod 2) N]
    (h : 4 ≤ Module.finrank (ZMod 2) N) : ∃ e : N →ₗ[ZMod 2] V, Function.Surjective e := by
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  let b := Module.finBasis (ZMod 2) N
  let bV := Module.finBasisOfFinrankEq (ZMod 2) V h4
  let j : V →ₗ[ZMod 2] N := bV.constr (ZMod 2) (fun t => b (Fin.castLE h t))
  have hj : LinearMap.ker j = ⊥ := by
    apply LinearMap.ker_eq_bot_of_injective
    have hli : LinearIndependent (ZMod 2) (fun t => b (Fin.castLE h t)) :=
      b.linearIndependent.comp _ (Fin.castLE_injective h)
    intro x y e
    apply bV.repr.injective
    have key (z : V) : j z = Finsupp.linearCombination (ZMod 2)
        (fun t => b (Fin.castLE h t)) (bV.repr z) := by
      simp only [j, Module.Basis.constr_apply, Finsupp.linearCombination_apply]
    rw [key, key] at e
    exact hli e
  obtain ⟨e, he⟩ := j.exists_leftInverse_of_injective hj
  exact ⟨e, fun y => ⟨j y, DFunLike.congr_fun he y⟩⟩

section Main
variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

def good (S : Finset K) (d : K →ₗ[ZMod 2] V) : Prop := ∀ x : K, x⁻¹ ∈ S ↔ q (d x) = 1

set_option maxHeartbeats 2000000 in
theorem glue (serves : Finset K → Prop)
    (char : ∀ Z : Finset K, (0 : K) ∉ Z →
      (serves Z ↔ ∃ u l, ∀ z ∈ Z, q (detector u l z⁻¹) = 1))
    (maximal : Finset K → Prop)
    (hmax : ∀ Z, maximal Z ↔ ((0 : K) ∉ Z ∧ serves Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves (insert z Z)))
    (X Y : Submodule (ZMod 2) K)
    (hk : 2 * Module.finrank (ZMod 2) (X ⊔ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) K)
    (labels : Submodule (ZMod 2) K → (K → ZMod 2) → Finset K → Prop)
    (hlab : ∀ W h S, labels W h S ↔ ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S)
    (polar : (K → ZMod 2) → K → K → ZMod 2)
    (hpol : ∀ h u v, polar h u v = h (u+v) + h u + h v)
    (full : Submodule (ZMod 2) K → (K → ZMod 2) → Prop)
    (hfull : ∀ W h, full W h ↔ ((∃ S : Finset K, maximal S ∧ labels W h S) ∧
      Nat.card (Set.range (fun u : W => fun v : W => polar h u.val v.val)) = 16))
    (joins : (K → ZMod 2) → (K → ZMod 2) → Prop)
    (hjoins : ∀ h g, joins h g ↔ ∃ S : Finset K, maximal S ∧ labels X h S ∧ labels Y g S)
    (hX : Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) X)
    (hY : Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) Y)
    (tests : {h : K → ZMod 2 // full X h} → Set {g : K → ZMod 2 // full Y g})
    (htests : ∀ h, tests h = {g | joins h.val g.val}) :
    let n : ℕ := 2^(Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K))
    Nat.card (Set.range tests) = (n+1)*(n+2)*(n+3)*(n+4)/120 ∧
      Nat.card (Set.range (fun h : {h : {h : K → ZMod 2 // full X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => tests h.val)) = n := by
  classical
  intro n
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  -- maximal sets
  have M1 (S : Finset K) (hS : maximal S) : ∃ d : K →ₗ[ZMod 2] V,
      (∃ u l, d = detector u l) ∧ good S d := by
    obtain ⟨h0, hs, hm⟩ := (hmax S).mp hS
    obtain ⟨u, l, hz⟩ := (char S h0).mp hs
    refine ⟨detector u l, ⟨u, l, rfl⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · simpa using hz _ hx
    · by_contra hn
      have hx0 : x ≠ 0 := by
        intro e
        rw [e, map_zero, q_zero] at hx
        exact zero_ne_one hx
      refine hm x⁻¹ (inv_ne_zero hx0) hn ((char _ ?_).mpr ⟨u, l, fun z hz' => ?_⟩)
      · rw [Finset.mem_insert]
        push Not
        exact ⟨(inv_ne_zero hx0).symm, h0⟩
      · rcases Finset.mem_insert.mp hz' with rfl | hz'
        · rwa [inv_inv]
        · exact hz z hz'
  have M2 (u : Fin 2 → K) (l) (hd : Function.Surjective (detector u l)) :
      ∃ S, maximal S ∧ good S (detector u l) := by
    let S := Finset.univ.filter (fun z : K => q (detector u l z⁻¹) = 1)
    have hg : good S (detector u l) := fun x => by simp [S]
    have h0 : (0 : K) ∉ S := by simp [S, q_zero]
    have hs : serves S := (char S h0).mpr ⟨u, l, fun z hz => (Finset.mem_filter.mp hz).2⟩
    refine ⟨S, (hmax S).mpr ⟨h0, hs, fun z hz hzS hser => ?_⟩, hg⟩
    have h0' : (0 : K) ∉ insert z S := by
      rw [Finset.mem_insert]
      push Not
      exact ⟨hz.symm, h0⟩
    obtain ⟨u', l', h'⟩ := (char _ h0').mp hser
    have := maximal_zero (detector u l) (detector u' l') hd (fun x hx => by
      have := h' x⁻¹ (Finset.mem_insert_of_mem ((hg x).mpr hx))
      rwa [inv_inv] at this) z⁻¹ (h' z (Finset.mem_insert_self _ _))
    exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
  -- restriction forms
  have lab (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (S : Finset K) (d : K →ₗ[ZMod 2] V)
      (hg : good S d) : labels W h S ↔ ∀ w : W, h w.val = q (d w.val) := by
    rw [hlab]
    constructor
    · intro H w
      apply z2_eq
      rw [H _ w.2, hg]
    · intro H w hw
      rw [H ⟨w, hw⟩, hg]
  have pol (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (a : W →ₗ[ZMod 2] V)
      (ha : ∀ w : W, h w.val = q (a w)) :
      (fun u : W => fun v : W => polar h u.val v.val) =
        (fun (y : V) (v : W) => bil y (a v)) ∘ a := by
    funext u v
    change polar h u.val v.val = bil (a u) (a v)
    rw [hpol, ← q_polar, ← map_add, ← ha, ← ha, ← ha]
    rfl
  have pol16 (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (a : W →ₗ[ZMod 2] V)
      (hs : Function.Surjective a) (ha : ∀ w : W, h w.val = q (a w)) :
      Nat.card (Set.range (fun u : W => fun v : W => polar h u.val v.val)) = 16 := by
    rw [pol W h a ha, hs.range_comp, Nat.card_range_of_injective, Nat.card_eq_fintype_card]
    · decide
    · intro y y' e
      apply bil_sep
      intro z
      obtain ⟨v, rfl⟩ := hs z
      exact congrFun e v
  have form (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (hf : full W h) :
      ∃ a : W →ₗ[ZMod 2] V, Function.Surjective a ∧ ∀ w : W, h w.val = q (a w) := by
    obtain ⟨⟨S, hS, hl⟩, hc⟩ := (hfull W h).mp hf
    obtain ⟨d, _, hg⟩ := M1 S hS
    let a := d.comp W.subtype
    have ha : ∀ w : W, h w.val = q (a w) := (lab W h S d hg).mp hl
    refine ⟨a, ?_, ha⟩
    by_contra hn
    have hlt : LinearMap.range a ≠ ⊤ := fun e => hn (LinearMap.range_eq_top.mp e)
    have hr := Submodule.finrank_lt hlt
    rw [h4] at hr
    have hcard : Nat.card (LinearMap.range a) ≤ 8 := by
      rw [Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range a), ZMod.card]
      exact Nat.pow_le_pow_right (n := 2) (by norm_num)
        (show Module.finrank (ZMod 2) (LinearMap.range a) ≤ 3 by omega)
    rw [pol W h a ha, Set.range_comp, Nat.card_coe_set_eq] at hc
    have h1 := Set.ncard_image_le (f := fun (y : V) (v : W) => bil y (a v))
      (s := Set.range a) (Set.toFinite _)
    have h2 : (Set.range a).ncard = Nat.card (LinearMap.range a) := by
      rw [← Nat.card_coe_set_eq]
      rfl
    omega
  have hXk : 2 * Module.finrank (ZMod 2) X < Module.finrank (ZMod 2) K := by
    have := Submodule.finrank_mono (le_sup_left : X ≤ X ⊔ Y)
    omega
  have hYk : 2 * Module.finrank (ZMod 2) Y < Module.finrank (ZMod 2) K := by
    have := Submodule.finrank_mono (le_sup_right : Y ≤ X ⊔ Y)
    omega
  have build (W : Submodule (ZMod 2) K) (hW : 2 * Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) K)
      (a : W →ₗ[ZMod 2] V) (hs : Function.Surjective a) :
      ∃ h : K → ZMod 2, full W h ∧ ∀ w : W, h w.val = q (a w) := by
    obtain ⟨u, l, hd⟩ := realize W hW a
    have hds : Function.Surjective (detector u l) := by
      intro v
      obtain ⟨w, hw⟩ := hs v
      exact ⟨w.val, by rw [hd, hw]⟩
    obtain ⟨S, hS, hg⟩ := M2 u l hds
    let h : K → ZMod 2 := fun x => q (detector u l x)
    have ha : ∀ w : W, h w.val = q (a w) := fun w => by
      change q (detector u l w.val) = _
      rw [hd]
    refine ⟨h, (hfull W h).mpr ⟨⟨S, hS, (lab W h S _ hg).mpr (fun _ => rfl)⟩,
      pol16 W h a hs ha⟩, ha⟩
  -- shared part
  let U : Submodule (ZMod 2) K := X ⊓ Y
  let iX : U →ₗ[ZMod 2] X := Submodule.inclusion (inf_le_left : X ⊓ Y ≤ X)
  let iY : U →ₗ[ZMod 2] Y := Submodule.inclusion (inf_le_right : X ⊓ Y ≤ Y)
  have extend (W : Submodule (ZMod 2) K) (i : U →ₗ[ZMod 2] W) (hi : Function.Injective i)
      (hW : Module.finrank (ZMod 2) U + 4 ≤ Module.finrank (ZMod 2) W)
      (b : U →ₗ[ZMod 2] V) :
      ∃ a : W →ₗ[ZMod 2] V, Function.Surjective a ∧ a.comp i = b := by
    have hr : Module.finrank (ZMod 2) (LinearMap.range i) = Module.finrank (ZMod 2) U :=
      LinearMap.finrank_range_of_inj hi
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range i)
    have hdim := Submodule.finrank_add_eq_of_isCompl hC
    have hCV : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) C := by omega
    obtain ⟨e, he⟩ := onto_V C (by omega)
    obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    have hg' (x : U) : g (i x) = x := DFunLike.congr_fun hg x
    let p := Submodule.linearProjOfIsCompl _ _ hC
    let p' := Submodule.linearProjOfIsCompl _ _ hC.symm
    let a : W →ₗ[ZMod 2] V := (b.comp g).comp ((LinearMap.range i).subtype.comp p) + e.comp p'
    refine ⟨a, ?_, ?_⟩
    · intro v
      obtain ⟨c, hc⟩ := he v
      refine ⟨c.val, ?_⟩
      have h1 : p c.val = 0 := Submodule.linearProjOfIsCompl_apply_right hC c
      have h2 : p' c.val = c := Submodule.linearProjOfIsCompl_apply_left hC.symm c
      simp [a, h1, h2, hc]
    · ext1 x
      let y : LinearMap.range i := ⟨i x, x, rfl⟩
      have h1 : p (i x) = y := Submodule.linearProjOfIsCompl_apply_left hC y
      have h2 : p' (i x) = 0 := Submodule.linearProjOfIsCompl_apply_right hC.symm y
      simp [a, h1, h2, y, hg']
  have iXinj : Function.Injective iX := Submodule.inclusion_injective _
  have iYinj : Function.Injective iY := Submodule.inclusion_injective _
  have fx (h : {h : K → ZMod 2 // full X h}) := form X h.val h.2
  have fy (g : {g : K → ZMod 2 // full Y g}) := form Y g.val g.2
  choose α αs αq using fx
  choose β βs βq using fy
  let tx := fun h => typ ((α h).comp iX)
  let ty := fun g => typ ((β g).comp iY)
  have key (h g) : joins h.val g.val ↔ tx h = ty g := by
    rw [hjoins]
    constructor
    · rintro ⟨S, hS, h1, h2⟩
      obtain ⟨d, _, hg⟩ := M1 S hS
      have e1 := (lab X h.val S d hg).mp h1
      have e2 := (lab Y g.val S d hg).mp h2
      obtain ⟨_, π, hπ⟩ := same_form (α h) (d.comp X.subtype) (αs h)
        (fun x => (e1 x).symm.trans (αq h x))
      obtain ⟨_, τ, hτ⟩ := same_form (β g) (d.comp Y.subtype) (βs g)
        (fun x => (e2 x).symm.trans (βq g x))
      have a1 : tx h = typ (d.comp U.subtype) :=
        typ_perm _ _ π (fun x i => hπ (iX x) i)
      have a2 : ty g = typ (d.comp U.subtype) :=
        typ_perm _ _ τ (fun x i => hτ (iY x) i)
      rw [a1, a2]
    · intro ht
      obtain ⟨π, hπ⟩ := typ_eq _ _ ht
      obtain ⟨σ, hσ⟩ := perm_map π
      let a := σ.comp (α h)
      have haq (x : X) : q (a x) = q (α h x) := perm_q _ _ π (fun i => hσ _ i)
      have hau (x : U) : a (iX x) = β g (iY x) := by
        apply coords_inj
        funext i
        exact (hσ _ i).trans (hπ x i).symm
      have has : Function.Surjective a := by
        have hb : ∀ x : X, q (α h x) = q (a x) := fun x => (haq x).symm
        have hσs : Function.Surjective σ := by
          apply Finite.injective_iff_surjective.mp
          intro v w e
          apply coords_inj
          funext i
          have := congrArg (fun z => coords z (π.symm i)) e
          simpa [hσ] using this
        exact hσs.comp (αs h)
      let s : X × Y →ₗ[ZMod 2] (X ⊔ Y : Submodule (ZMod 2) K) :=
        (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
      have ss : Function.Surjective s := by
        rintro ⟨z, hz⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
      obtain ⟨r, hr⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ss)
      have hr' (z) : s (r z) = z := DFunLike.congr_fun hr z
      let m : X × Y →ₗ[ZMod 2] V := a.coprod (β g)
      have hm (p : X × Y) (hp : s p = 0) : m p = 0 := by
        obtain ⟨x, y⟩ := p
        have e : (x : K) + (y : K) = 0 := congrArg Subtype.val hp
        have exy : (x : K) = (y : K) := by
          have two : (y : K) + (y : K) = 0 := by
            have h : ((1 : ZMod 2) + 1) • (y : K) = 0 := by
              rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
            rwa [add_smul, one_smul] at h
          exact add_right_cancel (e.trans two.symm)
        let z : U := ⟨x.val, x.2, exy ▸ y.2⟩
        have ex : x = iX z := Subtype.ext rfl
        have ey : y = iY z := Subtype.ext exy.symm
        change a x + β g y = 0
        rw [ex, ey, hau]
        have two : ∀ v : V, v + v = 0 := by decide
        exact two _
      let φ := m.comp r
      have hφ (p : X × Y) : φ (s p) = m p := by
        have : s (r (s p) - p) = 0 := by rw [map_sub, hr', sub_self]
        have := hm _ this
        rw [map_sub, sub_eq_zero] at this
        exact this
      obtain ⟨u, l, hd⟩ := realize (X ⊔ Y) (by omega) φ
      have dX (x : X) : detector u l x.val = a x := by
        have e1 : s (x, 0) = Submodule.inclusion le_sup_left x := by simp [s]
        have := hd (s (x, 0))
        rw [hφ, e1] at this
        simpa [m] using this
      have dY (y : Y) : detector u l y.val = β g y := by
        have e1 : s (0, y) = Submodule.inclusion le_sup_right y := by simp [s]
        have := hd (s (0, y))
        rw [hφ, e1] at this
        simpa [m] using this
      have ds : Function.Surjective (detector u l) := by
        intro v
        obtain ⟨x, hx⟩ := has v
        exact ⟨x.val, by rw [dX, hx]⟩
      obtain ⟨S, hS, hg⟩ := M2 u l ds
      refine ⟨S, hS, (lab X _ S _ hg).mpr (fun x => ?_), (lab Y _ S _ hg).mpr (fun y => ?_)⟩
      · rw [dX, haq, αq]
      · rw [dY, βq]
  -- every type occurs on both sides
  have occX (b : U →ₗ[ZMod 2] V) : ∃ h, tx h = typ b ∧ ∀ u : U, h.val u.val = q (b u) := by
    obtain ⟨a, as, ab⟩ := extend X iX iXinj hX b
    obtain ⟨h, hf, ha⟩ := build X hXk a as
    refine ⟨⟨h, hf⟩, ?_, fun u => ?_⟩
    · obtain ⟨_, π, hπ⟩ := same_form (α ⟨h, hf⟩) a (αs _)
        (fun x => (ha x).symm.trans (αq ⟨h, hf⟩ x))
      rw [← ab]
      exact typ_perm _ _ π (fun x i => hπ (iX x) i)
    · rw [← ab]
      exact ha (iX u)
  have occY (b : U →ₗ[ZMod 2] V) : ∃ g, ty g = typ b := by
    obtain ⟨a, as, ab⟩ := extend Y iY iYinj hY b
    obtain ⟨g, hf, ha⟩ := build Y hYk a as
    refine ⟨⟨g, hf⟩, ?_⟩
    obtain ⟨_, π, hπ⟩ := same_form (β ⟨g, hf⟩) a (βs _)
      (fun x => (ha x).symm.trans (βq ⟨g, hf⟩ x))
    rw [← ab]
    exact typ_perm _ _ π (fun x i => hπ (iY x) i)
  have same (h h') : tests h = tests h' ↔ tx h = tx h' := by
    rw [htests, htests]
    constructor
    · intro e
      obtain ⟨g, hg⟩ := occY ((α h).comp iX)
      have m1 : g ∈ {g : {g : K → ZMod 2 // full Y g} | joins h.val g.val} :=
        (key h g).mpr hg.symm
      rw [e] at m1
      exact hg.symm.trans ((key h' g).mp m1).symm
    · intro e
      ext g
      change joins h.val g.val ↔ joins h'.val g.val
      rw [key, key, e]
  letI : Finite (Module.Dual (ZMod 2) U) :=
    Finite.of_injective (fun f => (f : U → ZMod 2)) DFunLike.coe_injective
  letI := Fintype.ofFinite (Module.Dual (ZMod 2) U)
  have hD : Fintype.card (Module.Dual (ZMod 2) U) = n := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  constructor
  · rw [range_card tests tx same]
    have : Set.range tx = {m : Multiset (Module.Dual (ZMod 2) U) | m.card = 5 ∧ m.sum = 0} := by
      ext m
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨typ_card _, typ_sum _⟩
      · rintro ⟨hc, hs⟩
        obtain ⟨b, hb⟩ := typ_onto m hc hs
        obtain ⟨h, hh, _⟩ := occX b
        exact ⟨h, hh.trans hb⟩
    rw [this, count_zero_sum, hD]
  · rw [range_card _ (fun h : {h : {h : K → ZMod 2 // full X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => tx h.val) (fun a b => same a.val b.val)]
    have : Set.range (fun h : {h : {h : K → ZMod 2 // full X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => tx h.val) =
        Set.range (quiet (M := U)) := by
      ext m
      constructor
      · rintro ⟨h, rfl⟩
        obtain ⟨l, hl⟩ := quiet_shape ((α h.val).comp iX) (fun u => by
          change q (α h.val (iX u)) = 0
          rw [← αq]
          exact h.2 u.val u.2)
        exact ⟨l, hl.symm⟩
      · rintro ⟨l, rfl⟩
        let b : U →ₗ[ZMod 2] V := l.smulRight (pt 0)
        obtain ⟨h, hh, hv⟩ := occX b
        have hs : ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0 := by
          intro u hu
          rw [hv ⟨u, hu⟩]
          change q (l ⟨u, hu⟩ • pt 0) = 0
          rcases z2_cases (l ⟨u, hu⟩) with e | e
          · rw [e, zero_smul, q_zero]
          · rw [e, one_smul, pt_sing]
        exact ⟨⟨h, hs⟩, hh.trans (typ_smul l 0 b (fun _ => rfl))⟩
    rw [this, Nat.card_range_of_injective quiet_inj, Nat.card_eq_fintype_card, hD]

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ q v = 1 := by decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ q (pack H) = 1 := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩

end Main

end PEqualNP.Outside.L_meta_60337

theorem PEqualNP.Outside.L_meta_60337 : (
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
    ∀ X Y : Submodule F K, 2 * Module.finrank F (X ⊔ Y : Submodule F K) + 4 ≤ k →
    let labels := fun (W : Submodule F K) (h : K → F) (S : Finset K) =>
      ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
    let polar := fun (h : K → F) (u v : K) => h (u+v) + h u + h v
    let full := fun (W : Submodule F K) (h : K → F) =>
      (∃ S : Finset K, maximal basis bit S ∧ labels W h S) ∧
      Nat.card (Set.range (fun u : W => fun v : W => polar h u.val v.val)) = 16
    let joins := fun (h g : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧ labels X h S ∧ labels Y g S
    let U := X ⊓ Y
    let d := Module.finrank F U
    d+4 ≤ Module.finrank F X → d+4 ≤ Module.finrank F Y →
    let left := {h : K → F // full X h}
    let right := {g : K → F // full Y g}
    let tests := fun h : left => {g : right | joins h.val g.val}
    let silent := {h : left // ∀ u ∈ U, h.val u = 0}
    let n : ℕ := 2^d
    Nat.card (Set.range tests) = (n+1)*(n+2)*(n+3)*(n+4)/120 ∧
      Nat.card (Set.range (fun h : silent => tests h.val)) = n
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit X Y hk labels polar
    full joins U d hX hY left right tests silent n
  have char (Z : Finset K) (h0 : (0 : K) ∉ Z) : serves basis bit Z ↔
      ∃ u l, ∀ z ∈ Z, PEqualNP.Outside.L_meta_60337.q
        (PEqualNP.Outside.L_meta_60337.detector u l z⁻¹) = 1 := by
    rw [show serves basis bit Z ↔ _ from
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z h0]
    constructor
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u (0,j)), (fun i => f (0,i)), ?_⟩
      intro z hz
      rw [PEqualNP.Outside.L_meta_60337.detector_apply]
      exact (PEqualNP.Outside.L_meta_60337.minor_iff _).mp (hh z hz)
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
      intro z hz
      apply (PEqualNP.Outside.L_meta_60337.minor_iff _).mpr
      simpa only [PEqualNP.Outside.L_meta_60337.detector_apply,
        PEqualNP.Outside.L_meta_60337.pack] using hh z hz
  exact PEqualNP.Outside.L_meta_60337.glue (serves basis bit) char (maximal basis bit)
    (fun _ => Iff.rfl) X Y hk labels (fun _ _ _ => Iff.rfl) polar (fun _ _ _ => rfl)
    full (fun _ _ => Iff.rfl) joins (fun _ _ => Iff.rfl) hX hY tests (fun _ => rfl)
