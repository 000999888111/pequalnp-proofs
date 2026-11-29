import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60345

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

section Linear0
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
noncomputable def typ (a : M →ₗ[ZMod 2] V) : Multiset (Module.Dual (ZMod 2) M) :=
  (Finset.univ : Finset (Fin 5)).val.map (fun i => (LinearMap.proj i).comp (coords.comp a))
end Linear0


section Shapes
variable {D : Type} [AddCommGroup D]

def shZ (e p1 p2 : D) : Multiset D := 0 ::ₘ e ::ₘ (e + p1) ::ₘ (e + p2) ::ₘ {e + p1 + p2}
def shD (c g1 g2 : D) : Multiset D := c ::ₘ c ::ₘ g1 ::ₘ g2 ::ₘ {g1 + g2}
def fam (w1 w2 : D) : Set (Multiset D) := {m | ∃ e, m = shZ e w1 w2}
def quiet (l : D) : Multiset D := 0 ::ₘ Multiset.replicate 4 l

end Shapes

section Func
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

def Qm (m : Multiset (Module.Dual (ZMod 2) M)) (x : M) : ZMod 2 :=
  if m.countP (fun f => f x = 1) = 2 then 1 else 0

def NR (m : Multiset (Module.Dual (ZMod 2) M)) : Prop :=
  (∃ c g1 g2, m = shD c g1 g2) ∨ (∃ e p1 p2, m = shZ e p1 p2)

end Func


-- Credits: the sections below up to onto_V are copied from the merged file
-- PEqualNP.Outside.L_meta_60337; separates_subspaces to coordinates_onto are copied
-- from the merged file PEqualNP.Outside.L_meta_60331.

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

theorem quiet_inj : Function.Injective (quiet (D := Module.Dual (ZMod 2) M)) := by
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


theorem separates_subspaces {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0 := by
  classical
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have space : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  have ambient : Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  letI : Finite V := Nat.finite_of_card_ne_zero (space ▸ by positivity)
  let ratio (p : V × V) := (p.1 : K) / (p.2 : K)
  have ns : ¬ Function.Surjective ratio := by
    intro h
    have small := Nat.card_le_card_of_surjective _ h
    rw [Nat.card_prod, space, ambient, ← pow_add] at small
    have large : 2 ^ (Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) V) <
        2 ^ Module.finrank (ZMod 2) K :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨a,ha⟩ := not_forall.mp ns
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨(0,0),by simp [ratio]⟩
  refine ⟨a,ha0,?_⟩
  intro x y hxy
  by_cases hy : y = 0
  · subst y
    exact ⟨Subtype.ext (by simpa using hxy), rfl⟩
  · exfalso
    have hy' : (y : K) ≠ 0 := fun e => hy (Subtype.ext e)
    exact ha ⟨(x,y), (div_eq_iff hy').2 hxy⟩

theorem injective_sum {K : Type} [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (a : K)
    (sep : ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0) :
    Function.Injective (fun p : V × V => (p.1 : K) + a * (p.2 : K)) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  change (x : K) + a * (y : K) = (z : K) + a * (w : K) at h
  obtain ⟨hx,hy⟩ := sep (x-z) (w-y) (by
    change (x : K) - (z : K) = a * ((w : K) - (y : K))
    rw [mul_sub]
    linear_combination h)
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy).symm

theorem extend_on_both {K : Type} [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (a : K)
    (sep : ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0)
    (u v : V →ₗ[ZMod 2] ZMod 2) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2, ∀ x y : V, f ((x : K) + a * (y : K)) = u x + v y := by
  let embed : (V × V) →ₗ[ZMod 2] K :=
    { toFun := fun p => (p.1 : K) + a * (p.2 : K)
      map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; simp [mul_add]; abel
      map_smul' := by
        rintro c ⟨x,y⟩
        change c • (x : K) + a * (c • (y : K)) = c • ((x : K) + a * (y : K))
        rw [smul_add, mul_smul_comm] }
  obtain ⟨back,hback⟩ := embed.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_sum V a sep))
  refine ⟨(u.coprod v).comp back, ?_⟩
  intro x y
  have e : back (embed (x,y)) = (x,y) := LinearMap.congr_fun hback (x,y)
  change u ((back (embed (x,y))).1) + v ((back (embed (x,y))).2) = _
  rw [e]


theorem extension_count {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module (ZMod 2) U] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) W]
    (e : U →ₗ[ZMod 2] W) (inj : Function.Injective e) (h : U →ₗ[ZMod 2] ZMod 2) :
    Nat.card {f : W →ₗ[ZMod 2] ZMod 2 // f.comp e = h} =
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) U) := by
  classical
  let R := LinearMap.lcomp (ZMod 2) (ZMod 2) e
  obtain ⟨back,hb⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have onto : Function.Surjective R := by
    intro g
    refine ⟨g.comp back, ?_⟩
    change (g.comp back).comp e = g
    rw [LinearMap.comp_assoc, hb, LinearMap.comp_id]
  obtain ⟨f0,hf⟩ := onto h
  let equiv : {f : W →ₗ[ZMod 2] ZMod 2 // R f = h} ≃ LinearMap.ker R :=
    { toFun := fun f => ⟨f.val-f0, by change R (f.val-f0) = 0; rw [map_sub, f.property,hf,sub_self]⟩
      invFun := fun z => ⟨z.val+f0, by rw [map_add, show R z.val = 0 from z.property,hf,zero_add]⟩
      left_inv := fun f => Subtype.ext (sub_add_cancel ..)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right ..) }
  have dims := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top,
    Module.finrank_linearMap_self, Module.finrank_linearMap_self] at dims
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  change Nat.card {f : W →ₗ[ZMod 2] ZMod 2 // R f = h} = _
  rw [Nat.card_congr equiv, Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  congr 1
  omega


theorem avoid_values {A I : Type*} [Finite I] (P : A → Prop) (bad : I → A)
    (room : Nat.card I < Nat.card {x // P x}) : ∃ x, P x ∧ ∀ i, x ≠ bad i := by
  classical
  by_contra! h
  choose key eq using fun x : {x // P x} => h x.val x.property
  have inj : Function.Injective key := by
    intro x y hh
    apply Subtype.ext
    exact (eq x).trans ((congrArg bad hh).trans (eq y).symm)
  exact (Nat.not_lt_of_ge (Nat.card_le_card_of_injective key inj)) room

def mix {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) (s : ZMod 2 × ZMod 2) : K :=
  algebraMap (ZMod 2) K s.1 + algebraMap (ZMod 2) K s.2 * a

theorem mix_nonzero {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) (ha : a ≠ 0)
    (h1 : a ≠ 1) (s : ZMod 2 × ZMod 2) (hs : s ≠ 0) : mix a s ≠ 0 := by
  have sum : (1 : K) + 1 = 0 := by
    have h := congrArg (algebraMap (ZMod 2) K) (show (1 : ZMod 2) + 1 = 0 by decide)
    simpa only [map_add,map_one,map_zero] using h
  have nz : 1 + a ≠ 0 := fun h => h1 (add_left_cancel (h.trans sum.symm))
  rcases s with ⟨p,q⟩
  fin_cases p <;> fin_cases q
  · exact (hs rfl).elim
  · change algebraMap (ZMod 2) K 0 + algebraMap (ZMod 2) K 1 * a ≠ 0
    simpa using ha
  · change algebraMap (ZMod 2) K 1 + algebraMap (ZMod 2) K 0 * a ≠ 0
    simp
  · change algebraMap (ZMod 2) K 1 + algebraMap (ZMod 2) K 1 * a ≠ 0
    simpa using nz

def pullRow {K : Type} [Field K] [Algebra (ZMod 2) K] (f : K →ₗ[ZMod 2] ZMod 2) (c : K) :
    K →ₗ[ZMod 2] ZMod 2 where
  toFun x := f (c*x)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' b x := by simp

theorem independent_extensions {K U : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (e : U →ₗ[ZMod 2] K) (inj : Function.Injective e)
    (room : Module.finrank (ZMod 2) U + 4 ≤ Module.finrank (ZMod 2) K)
    (a : K) (ha : a ≠ 0) (h1 : a ≠ 1) (u v : U →ₗ[ZMod 2] ZMod 2) :
    ∃ f g : K →ₗ[ZMod 2] ZMod 2, f.comp e = u ∧ g.comp e = v ∧
      ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
        s = 0 ∧ t = 0 := by
  classical
  have count (w : U →ₗ[ZMod 2] ZMod 2) :
      16 ≤ Nat.card {f : K →ₗ[ZMod 2] ZMod 2 // f.comp e = w} := by
    rw [extension_count e inj]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ _ by omega)
  obtain ⟨f,hf,avoid0⟩ := avoid_values (fun f : K →ₗ[ZMod 2] ZMod 2 => f.comp e = u)
    (fun _ : Unit => (0 : K →ₗ[ZMod 2] ZMod 2))
    (lt_of_lt_of_le (by simp) (count u))
  have fne := avoid0 ()
  let Pair := ZMod 2 × ZMod 2
  let Bad := Pair × {t : Pair // t ≠ 0}
  let bad (i : Bad) := -pullRow f (mix a i.1 / mix a i.2.val)
  have small : Nat.card Bad < 16 := by
    change Nat.card ((ZMod 2 × ZMod 2) × {t : ZMod 2 × ZMod 2 // t ≠ 0}) < 16
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  obtain ⟨g,hg,avoid⟩ := avoid_values (fun g : K →ₗ[ZMod 2] ZMod 2 => g.comp e = v) bad
    (lt_of_lt_of_le small (count v))
  refine ⟨f,g,hf,hg,?_⟩
  intro s t rel
  by_cases ht : t = 0
  · refine ⟨?_,ht⟩
    by_contra hs
    apply fne
    have hns := mix_nonzero a ha h1 s hs
    ext y
    have h := rel ((mix a s)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hns] at h
    simpa [ht,mix] using h
  · exfalso
    apply avoid (s,⟨t,ht⟩)
    have hnt := mix_nonzero a ha h1 t ht
    ext y
    change g y = -f ((mix a s / mix a t) * y)
    have h := rel ((mix a t)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hnt, ← mul_assoc, ← div_eq_mul_inv] at h
    exact eq_neg_of_add_eq_zero_right h


theorem separate_nontrivial {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0 := by
  classical
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have vcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  have kcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [base] at vcard kcard
  let d := Module.finrank (ZMod 2) V
  let k := Module.finrank (ZMod 2) K
  letI : Finite V := Nat.finite_of_card_ne_zero (vcard ▸ by positivity)
  let forbidden : Option (V × V) → K := fun p => p.elim 1 (fun q => (q.1 : K) / (q.2 : K))
  have ns : ¬ Function.Surjective forbidden := by
    intro h
    have le := Nat.card_le_card_of_surjective forbidden h
    rw [Finite.card_option,Nat.card_prod,vcard,kcard,← pow_add] at le
    change 2^k ≤ 2^(d+d)+1 at le
    have big : 2^(d+d+2) ≤ 2^k :=
      Nat.pow_le_pow_right (by decide) (show d+d+2 ≤ k by dsimp [d,k]; omega)
    rw [pow_add] at big
    have pos : 0 < 2^(d+d) := by positivity
    omega
  obtain ⟨a,bad⟩ := not_forall.mp ns
  have a0 : a ≠ 0 := by rintro rfl; exact bad ⟨some (0,0),by simp [forbidden]⟩
  have a1 : a ≠ 1 := by rintro rfl; exact bad ⟨none,rfl⟩
  refine ⟨a,a0,a1,?_⟩
  intro x y h
  by_cases hy : y = 0
  · subst y
    exact ⟨Subtype.ext (by simpa using h),rfl⟩
  · exfalso
    exact bad ⟨some (x,y),(div_eq_iff (fun e => hy (Subtype.ext e))).2 h⟩

theorem lift_four {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (u v w z : V →ₗ[ZMod 2] ZMod 2) :
    ∃ (a : K) (f g : K →ₗ[ZMod 2] ZMod 2),
      (∀ x y : V, f ((x : K) + a * (y : K)) = u x + v y ∧
                   g ((x : K) + a * (y : K)) = w x + z y) ∧
      ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
          s = 0 ∧ t = 0 := by
  obtain ⟨a,a0,a1,sep⟩ := separate_nontrivial V room
  let e : (V × V) →ₗ[ZMod 2] K :=
    { toFun p := (p.1 : K) + a * (p.2 : K)
      map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; simp [mul_add]; abel
      map_smul' := by rintro c ⟨x,y⟩; change c • (x : K) + a * (c • (y : K)) = c • ((x : K) + a * (y : K)); rw [smul_add,mul_smul_comm] }
  have dim : Module.finrank (ZMod 2) (V × V) + 4 ≤ Module.finrank (ZMod 2) K := by
    rw [Module.finrank_prod]; omega
  obtain ⟨f,g,ef,eg,ind⟩ := independent_extensions e (injective_sum V a sep) dim a a0 a1
    (u.coprod v) (w.coprod z)
  exact ⟨a,f,g,fun x y => ⟨LinearMap.congr_fun ef (x,y), LinearMap.congr_fun eg (x,y)⟩,ind⟩


def rowCoordinates {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K)
    (f g : K →ₗ[ZMod 2] ZMod 2) : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  LinearMap.pi ![f, pullRow f a, g, pullRow g a]

theorem mix_apply {K : Type} [Field K] [Algebra (ZMod 2) K] (a x : K)
    (s : ZMod 2 × ZMod 2) (f : K →ₗ[ZMod 2] ZMod 2) :
    f (mix a s * x) = s.1 * f x + s.2 * f (a*x) := by
  unfold mix
  rw [add_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul]
  rfl

theorem coordinates_onto {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K)
    (f g : K →ₗ[ZMod 2] ZMod 2)
    (ind : ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
      s = 0 ∧ t = 0) : Function.Surjective (rowCoordinates a f g) := by
  classical
  let M := rowCoordinates a f g
  by_contra ns
  have proper : LinearMap.range M < ⊤ := lt_top_iff_ne_top.mpr
    (fun eq => ns (LinearMap.range_eq_top.mp eq))
  obtain ⟨h,hn,kill⟩ := (LinearMap.range M).exists_le_ker_of_lt_top proper
  let c (i : Fin 4) := h (Pi.basisFun (ZMod 2) (Fin 4) i)
  have expand (y : Fin 4 → ZMod 2) : h y = ∑ i, y i * c i := by
    conv_lhs => rw [← (Pi.basisFun (ZMod 2) (Fin 4)).sum_repr y]
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,c]
  obtain ⟨hs,ht⟩ := ind (c 0,c 1) (c 2,c 3) (fun x => by
    have v : h (M x) = 0 := kill ⟨x,rfl⟩
    rw [expand,Fin.sum_univ_four] at v
    change f x * c 0 + f (a * x) * c 1 + g x * c 2 + g (a*x) * c 3 = 0 at v
    rw [mix_apply,mix_apply]
    simpa only [mul_comm,add_assoc] using v)
  have c0 : ∀ i, c i = 0 := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst hs
    · exact congrArg Prod.snd hs
    · exact congrArg Prod.fst ht
    · exact congrArg Prod.snd ht
  apply hn
  apply LinearMap.ext
  intro x
  change h x = 0
  rw [expand]
  simp [c0]


section P2
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

-- generic char two facts
theorem two_D {D : Type} [AddCommGroup D] [Module (ZMod 2) D] (v : D) : v + v = 0 := by
  have h : ((1 : ZMod 2) + 1) • v = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at h

theorem cancel_D {D : Type} [AddCommGroup D] [Module (ZMod 2) D] (a b : D) : a + (a + b) = b := by
  rw [← add_assoc, two_D, zero_add]

theorem eq_of_add_D {D : Type} [AddCommGroup D] [Module (ZMod 2) D] (a b : D) (h : a + b = 0) :
    a = b := by
  calc a = a + (b + b) := by rw [two_D, add_zero]
    _ = (a + b) + b := (add_assoc _ _ _).symm
    _ = b := by rw [h, zero_add]

theorem z2_cases' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

def chi (g1 g2 : Module.Dual (ZMod 2) M) (x : M) : ZMod 2 := g1 x + g2 x + g1 x * g2 x

def Ind (g1 g2 : Module.Dual (ZMod 2) M) : Prop :=
  ∃ x1 x2 : M, g1 x1 = 1 ∧ g2 x1 = 0 ∧ g1 x2 = 0 ∧ g2 x2 = 1

theorem Qm_eval (m : Multiset (Module.Dual (ZMod 2) M)) (x : M) :
    Qm m x = if (m.map (fun f => f x)).countP (fun v => v = 1) = 2 then 1 else 0 := by
  unfold Qm
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]

theorem vZ : ∀ a b c : ZMod 2, (if (0 ::ₘ a ::ₘ (a+b) ::ₘ (a+c) ::ₘ {a+b+c} :
    Multiset (ZMod 2)).countP (fun v => v = 1) = 2 then (1:ZMod 2) else 0) = b + c + b*c := by
  decide

theorem vD : ∀ c a b : ZMod 2, (if (c ::ₘ c ::ₘ a ::ₘ b ::ₘ {a+b} :
    Multiset (ZMod 2)).countP (fun v => v = 1) = 2 then (1:ZMod 2) else 0) = c + (a + b + a*b) := by
  decide

theorem Qm_shZ (e p1 p2 : Module.Dual (ZMod 2) M) (x : M) :
    Qm (shZ e p1 p2) x = p1 x + p2 x + p1 x * p2 x := by
  rw [Qm_eval]
  simp only [shZ, Multiset.map_cons, Multiset.map_singleton, LinearMap.add_apply,
    LinearMap.zero_apply]
  exact vZ _ _ _

theorem Qm_shD (c g1 g2 : Module.Dual (ZMod 2) M) (x : M) :
    Qm (shD c g1 g2) x = c x + chi g1 g2 x := by
  rw [Qm_eval]
  simp only [shD, Multiset.map_cons, Multiset.map_singleton, LinearMap.add_apply]
  exact vD _ _ _

theorem Qm_map {N : Type} [AddCommGroup N] [Module (ZMod 2) N] (i : N →ₗ[ZMod 2] M)
    (m : Multiset (Module.Dual (ZMod 2) M)) (x : N) :
    Qm (m.map (fun f => f.comp i)) x = Qm m (i x) := by
  rw [Qm_eval, Qm_eval, Multiset.map_map]
  rfl

theorem vpol : ∀ a1 a2 b1 b2 d1 d2 : ZMod 2,
    (a1 + a2 + ((b1 + b2) + (d1 + d2) + (b1 + b2) * (d1 + d2))) + (a1 + (b1 + d1 + b1 * d1)) +
      (a2 + (b2 + d2 + b2 * d2)) = b1 * d2 + b2 * d1 := by decide

theorem polar_chi (c g1 g2 : Module.Dual (ZMod 2) M) (x y : M) :
    (c (x+y) + chi g1 g2 (x+y)) + (c x + chi g1 g2 x) + (c y + chi g1 g2 y) =
      g1 x * g2 y + g1 y * g2 x := by
  simp only [chi, map_add]
  exact vpol _ _ _ _ _ _

theorem not_ind (g1 g2 : Module.Dual (ZMod 2) M) (h : ¬ Ind g1 g2) :
    g1 = 0 ∨ g2 = 0 ∨ g1 = g2 := by
  by_contra hc
  push Not at hc
  obtain ⟨n1, n2, n12⟩ := hc
  have e1 : ∃ y, g1 y = 1 := by
    by_contra hh
    push Not at hh
    apply n1
    ext y
    exact (z2_cases' (g1 y)).resolve_right (hh y)
  have e2 : ∃ y, g2 y = 1 := by
    by_contra hh
    push Not at hh
    apply n2
    ext y
    exact (z2_cases' (g2 y)).resolve_right (hh y)
  have e12 : ∃ w, g1 w ≠ g2 w := by
    by_contra hh
    push Not at hh
    exact n12 (LinearMap.ext hh)
  obtain ⟨y, hy⟩ := e1
  obtain ⟨z, hz⟩ := e2
  obtain ⟨w, hw⟩ := e12
  rcases z2_cases' (g1 w) with a | a <;> rcases z2_cases' (g2 w) with b | b
  · exact hw (a.trans b.symm)
  · -- w gives (0,1)
    rcases z2_cases' (g2 y) with c | c
    · exact h ⟨y, w, hy, c, a, b⟩
    · exact h ⟨y + w, w, by rw [map_add, hy, a]; decide, by rw [map_add, c, b]; decide, a, b⟩
  · rcases z2_cases' (g1 z) with c | c
    · exact h ⟨w, z, a, b, c, hz⟩
    · exact h ⟨w, z + w, a, b, by rw [map_add, c, a]; decide, by rw [map_add, hz, b]; decide⟩
  · exact hw (a.trans b.symm)

-- multiset rearrangements
section Perm
variable {D : Type} [AddCommGroup D] [Module (ZMod 2) D]

theorem last_swap (a b : D) : (a ::ₘ {b} : Multiset D) = b ::ₘ {a} := Multiset.cons_swap a b 0

theorem shZ_swap (e p q : D) : shZ e p q = shZ e q p := by
  simp only [shZ]
  rw [add_right_comm e q p, Multiset.cons_swap (e+q) (e+p)]

theorem shZ_shear (e p q : D) : shZ e p q = shZ e p (p + q) := by
  simp only [shZ]
  rw [show e + p + (p + q) = e + q by rw [add_assoc, cancel_D], ← add_assoc e p q, last_swap]

theorem shD_swap (c p q : D) : shD c p q = shD c q p := by
  simp only [shD]
  rw [add_comm q p, Multiset.cons_swap q p]

theorem shD_shear (c p q : D) : shD c p q = shD c p (p + q) := by
  simp only [shD]
  rw [cancel_D, last_swap]

theorem shZ_f1 (e p q : D) : shZ e p q = shZ e q (p + q) := by
  rw [shZ_swap, shZ_shear, add_comm q p]

theorem shZ_f2 (e p q : D) : shZ e p q = shZ e (p + q) q := by
  rw [shZ_f1, shZ_swap]

theorem shZ_f3 (e p q : D) : shZ e p q = shZ e (p + q) p := by
  rw [shZ_shear, shZ_swap]

theorem shD_f1 (c p q : D) : shD c p q = shD c q (p + q) := by
  rw [shD_swap, shD_shear, add_comm q p]

theorem shD_f2 (c p q : D) : shD c p q = shD c (p + q) q := by
  rw [shD_f1, shD_swap]

theorem shD_f3 (c p q : D) : shD c p q = shD c (p + q) p := by
  rw [shD_shear, shD_swap]

theorem shD_zero (p q : D) : shD 0 p q = shZ 0 p q := by
  simp only [shD, shZ, zero_add]

end Perm

theorem vchi : ∀ a : ZMod 2, a + a + a * a = a := by decide

-- wedge uniqueness
set_option maxHeartbeats 1000000 in
theorem span_lemma (g1 g2 g1' g2' : Module.Dual (ZMod 2) M) (x1 x2 : M)
    (h1 : g1 x1 = 1) (h2 : g2 x1 = 0) (h3 : g1 x2 = 0) (h4 : g2 x2 = 1)
    (hw : ∀ x y, g1' x * g2' y + g1' y * g2' x = g1 x * g2 y + g1 y * g2 x) :
    (∀ e, shZ e g1' g2' = shZ e g1 g2) ∧ (∀ c, shD c g1' g2' = shD c g1 g2) ∧
      (∀ x, chi g1' g2' x = chi g1 g2 x) := by
  have hg1 : g1 = (g2' x2) • g1' + (g1' x2) • g2' := by
    ext y
    have := hw x2 y
    rw [h3, h4] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -this
  have hg2 : g2 = (g2' x1) • g1' + (g1' x1) • g2' := by
    ext y
    have := hw x1 y
    rw [h1, h2] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination -this
  clear hw
  rcases z2_cases' (g2' x2) with hA | hA <;> rcases z2_cases' (g1' x2) with hB | hB <;>
    rcases z2_cases' (g2' x1) with hC | hC <;> rcases z2_cases' (g1' x1) with hD | hD <;>
    rw [hA, hB] at hg1 <;> rw [hC, hD] at hg2 <;>
    simp only [zero_smul, one_smul, zero_add, add_zero] at hg1 hg2 <;> subst g1 g2 <;>
    (try (simp [hA, hB, hC, hD] at h1; done)) <;>
    (try (simp [hA, hB, hC, hD] at h4; done)) <;>
    refine ⟨fun e => ?_, fun c => ?_, fun x => ?_⟩ <;>
    first
    | rfl
    | exact shZ_swap _ _ _
    | exact shZ_shear _ _ _
    | exact shZ_f1 _ _ _
    | exact shZ_f2 _ _ _
    | exact shZ_f3 _ _ _
    | exact shD_swap _ _ _
    | exact shD_shear _ _ _
    | exact shD_f1 _ _ _
    | exact shD_f2 _ _ _
    | exact shD_f3 _ _ _
    | (simp only [chi, LinearMap.add_apply]
       generalize g1' x = a
       generalize g2' x = b
       revert a b
       decide)

theorem rep (m : Multiset (Module.Dual (ZMod 2) M)) (hm : NR m) :
    ∃ c g1 g2 : Module.Dual (ZMod 2) M, (∀ x, Qm m x = c x + chi g1 g2 x) ∧
      (m = shD c g1 g2 ∨ (c = 0 ∧ ∃ e, m = shZ e g1 g2)) := by
  rcases hm with ⟨c, g1, g2, rfl⟩ | ⟨e, p1, p2, rfl⟩
  · exact ⟨c, g1, g2, fun x => Qm_shD c g1 g2 x, Or.inl rfl⟩
  · refine ⟨0, p1, p2, fun x => ?_, Or.inr ⟨rfl, e, rfl⟩⟩
    rw [Qm_shZ]
    simp [chi]

theorem sol_ind (c g1 g2 : Module.Dual (ZMod 2) M) (hI : Ind g1 g2)
    (m' : Multiset (Module.Dual (ZMod 2) M)) (hm' : NR m')
    (hq : ∀ x, Qm m' x = c x + chi g1 g2 x) :
    m' = shD c g1 g2 ∨ (c = 0 ∧ ∃ e, m' = shZ e g1 g2) := by
  obtain ⟨x1, x2, h1, h2, h3, h4⟩ := hI
  obtain ⟨c', g1', g2', hq', hform⟩ := rep m' hm'
  have hw : ∀ x y, g1' x * g2' y + g1' y * g2' x = g1 x * g2 y + g1 y * g2 x := by
    intro x y
    have e1 := polar_chi c' g1' g2' x y
    have e2 := polar_chi c g1 g2 x y
    rw [← hq', ← hq', ← hq'] at e1
    rw [← hq, ← hq, ← hq] at e2
    rw [← e1, ← e2]
  obtain ⟨sZ, sD, sC⟩ := span_lemma g1 g2 g1' g2' x1 x2 h1 h2 h3 h4 hw
  have hcc : c' = c := by
    ext x
    have := (hq' x).symm.trans (hq x)
    rw [sC] at this
    exact add_right_cancel this
  subst hcc
  rcases hform with h | ⟨h0, e, h⟩
  · left
    rw [h, sD]
  · right
    exact ⟨h0, e, by rw [h, sZ]⟩

theorem vlin : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide

theorem sol_lin (lam : Module.Dual (ZMod 2) M)
    (m' : Multiset (Module.Dual (ZMod 2) M)) (hm' : NR m')
    (hq : ∀ x, Qm m' x = lam x) : ∃ e, m' = shZ e lam 0 := by
  obtain ⟨c', g1', g2', hq', hform⟩ := rep m' hm'
  have hw : ∀ x y, g1' x * g2' y + g1' y * g2' x = 0 := by
    intro x y
    rw [← polar_chi c' g1' g2' x y, ← hq', ← hq', ← hq', hq, hq, hq, map_add]
    exact vlin _ _
  have hnI : ¬ Ind g1' g2' := by
    rintro ⟨x1, x2, a1, a2, a3, a4⟩
    have := hw x1 x2
    rw [a1, a2, a3, a4] at this
    exact absurd this (by decide)
  rcases not_ind _ _ hnI with h | h | h
  · subst h
    have hl : lam = c' + g2' := by
      ext x
      rw [← hq, hq']
      simp [chi]
    subst hl
    rcases hform with h | ⟨h0, e, h⟩
    · refine ⟨c', ?_⟩
      rw [h]
      simp only [shD, shZ, add_zero, zero_add, cancel_D]
      rw [Multiset.cons_swap c' (0 : Module.Dual (ZMod 2) M), Multiset.cons_swap c' 0,
        Multiset.cons_swap c' g2']
    · subst h0
      refine ⟨e, ?_⟩
      rw [h, zero_add, shZ_swap]
  · subst h
    have hl : lam = c' + g1' := by
      ext x
      rw [← hq, hq']
      simp [chi]
    subst hl
    rcases hform with h | ⟨h0, e, h⟩
    · refine ⟨c', ?_⟩
      rw [h]
      simp only [shD, shZ, add_zero, zero_add, cancel_D]
      rw [Multiset.cons_swap g1' (0 : Module.Dual (ZMod 2) M), Multiset.cons_swap c' 0,
        Multiset.cons_swap c' 0, Multiset.cons_swap c' g1']
    · subst h0
      refine ⟨e, ?_⟩
      rw [h, zero_add]
  · rw [h] at hq' hform
    have hl : lam = c' + g2' := by
      ext x
      rw [← hq, hq']
      simp only [chi, LinearMap.add_apply]
      rw [vchi]
    subst hl
    rcases hform with h | ⟨h0, e, h⟩
    · refine ⟨c', ?_⟩
      rw [h]
      simp only [shD, shZ, add_zero, zero_add, cancel_D, two_D]
      rw [last_swap g2' (0 : Module.Dual (ZMod 2) M), Multiset.cons_swap g2' 0,
        Multiset.cons_swap c' 0, Multiset.cons_swap c' 0, Multiset.cons_swap c' g2']
    · subst h0
      refine ⟨e, ?_⟩
      rw [h, zero_add]
      simp only [shZ, add_zero, add_assoc, two_D]
      rw [last_swap (e + g2') e, Multiset.cons_swap (e + g2') e]

theorem classify (m : Multiset (Module.Dual (ZMod 2) M)) (hm : NR m) :
    (∀ m', NR m' → Qm m' = Qm m → m' = m) ∨
    ∃ g1 g2 : Module.Dual (ZMod 2) M,
      ∀ m', NR m' → (Qm m' = Qm m ↔ ∃ e, m' = shZ e g1 g2) := by
  obtain ⟨c, g1, g2, hq, hform⟩ := rep m hm
  by_cases hI : Ind g1 g2
  · by_cases hc : c = 0
    · right
      refine ⟨g1, g2, fun m' hm' => ⟨fun e => ?_, fun ⟨e, he⟩ => ?_⟩⟩
      · rcases sol_ind c g1 g2 hI m' hm' (fun x => by rw [e]; exact hq x) with h | ⟨_, e', h⟩
        · exact ⟨0, by rw [h, hc, shD_zero]⟩
        · exact ⟨e', h⟩
      · funext x
        rw [he, Qm_shZ, hq, hc]
        simp [chi]
    · left
      intro m' hm' e
      rcases sol_ind c g1 g2 hI m' hm' (fun x => by rw [e]; exact hq x) with h | ⟨h0, _⟩
      · rcases hform with h' | ⟨h0', _⟩
        · rw [h, h']
        · exact absurd h0' hc
      · exact absurd h0 hc
  · have hlam : ∃ lam : Module.Dual (ZMod 2) M, ∀ x, c x + chi g1 g2 x = lam x := by
      rcases not_ind g1 g2 hI with h | h | h
      · subst h
        exact ⟨c + g2, fun x => by simp [chi]⟩
      · subst h
        exact ⟨c + g1, fun x => by simp [chi]⟩
      · subst h
        exact ⟨c + g1, fun x => by simp only [chi, LinearMap.add_apply]; rw [vchi]⟩
    obtain ⟨lam, hl⟩ := hlam
    right
    refine ⟨lam, 0, fun m' hm' => ⟨fun e => sol_lin lam m' hm' (fun x => by rw [e, hq, hl]),
      fun ⟨e, he⟩ => ?_⟩⟩
    funext x
    rw [he, Qm_shZ, hq, hl]
    simp

theorem classify_Z (g1 g2 : Module.Dual (ZMod 2) M) (x1 x2 : M)
    (h1 : g1 x1 = 1) (h2 : g2 x1 = 0) (h3 : g1 x2 = 0) (h4 : g2 x2 = 1) :
    ∀ m', NR m' → (Qm m' = Qm (shZ 0 g1 g2) ↔ ∃ e, m' = shZ e g1 g2) := by
  intro m' hm'
  constructor
  · intro e
    rcases sol_ind 0 g1 g2 ⟨x1, x2, h1, h2, h3, h4⟩ m' hm'
      (fun x => by rw [e, Qm_shZ]; simp [chi]) with h | ⟨_, e', h⟩
    · exact ⟨0, by rw [h, shD_zero]⟩
    · exact ⟨e', h⟩
  · rintro ⟨e, rfl⟩
    funext x
    rw [Qm_shZ, Qm_shZ]

theorem classify_zero (m' : Multiset (Module.Dual (ZMod 2) M)) (hm : NR m') :
    (Qm m' = fun _ => 0) ↔ ∃ e, m' = shZ e 0 0 := by
  constructor
  · intro e
    exact sol_lin 0 m' hm (fun x => by rw [e]; rfl)
  · rintro ⟨e, rfl⟩
    funext x
    rw [Qm_shZ]
    simp

theorem qm_typ (a : M →ₗ[ZMod 2] V) (x : M) : Qm (typ a) x = q (a x) := by
  rw [q_coords]
  unfold Qm typ
  rw [Multiset.countP_map]
  rfl

def dotv (a x : V) : ZMod 2 := a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3

theorem hyper : ∀ c : V, c ≠ 0 → (∃ j : Fin 5, ∀ x : V, dotv c x = coords x j) ∨
    (∃ i j : Fin 5, i ≠ j ∧ ∀ x : V, dotv c x = coords x i + coords x j) := by
  decide +kernel

theorem map5 {D : Type} (G : Fin 5 → D) :
    (Finset.univ : Finset (Fin 5)).val.map G = G 0 ::ₘ G 1 ::ₘ G 2 ::ₘ G 3 ::ₘ {G 4} := by
  rw [Fin.univ_val_map]
  rfl

theorem five_zero {D : Type} [AddCommGroup D] [Module (ZMod 2) D] (F : Fin 5 → D) (j : Fin 5)
    (hj : F j = 0) (hs : ∑ i, F i = 0) :
    ∃ e p1 p2, (Finset.univ : Finset (Fin 5)).val.map F = shZ e p1 p2 := by
  let G := fun i => F (Equiv.swap 0 j i)
  have hG : (Finset.univ : Finset (Fin 5)).val.map F = (Finset.univ : Finset (Fin 5)).val.map G :=
    (univ_perm F (Equiv.swap 0 j)).symm
  have hG0 : G 0 = 0 := by simp [G, hj]
  have hGs : ∑ i, G i = 0 := by
    rw [Equiv.sum_comp (Equiv.swap 0 j) F]
    exact hs
  rw [Fin.sum_univ_five, hG0, zero_add] at hGs
  have h4 : G 1 + G 2 + G 3 = G 4 := eq_of_add_D _ _ hGs
  refine ⟨G 1, G 1 + G 2, G 1 + G 3, ?_⟩
  rw [hG, map5, hG0]
  simp only [shZ]
  rw [cancel_D, cancel_D, ← h4]
  congr 4
  congr 1
  abel

theorem five_dup {D : Type} [AddCommGroup D] [Module (ZMod 2) D] (F : Fin 5 → D) (i j : Fin 5)
    (hij : i ≠ j) (he : F i = F j) (hs : ∑ k, F k = 0) :
    ∃ c g1 g2, (Finset.univ : Finset (Fin 5)).val.map F = shD c g1 g2 := by
  let σ := Equiv.swap (0 : Fin 5) i
  let j' := σ j
  have hj' : j' ≠ 0 := by
    intro e
    apply hij
    have : σ (σ j) = σ 0 := by rw [show σ j = 0 from e]
    rw [Equiv.swap_apply_self] at this
    rw [this]
    simp [σ]
  let τ := Equiv.swap (1 : Fin 5) j'
  let H := fun k => F (σ (τ k))
  have hH : (Finset.univ : Finset (Fin 5)).val.map F = (Finset.univ : Finset (Fin 5)).val.map H :=
    (univ_perm F (τ.trans σ)).symm
  have hτ0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj')
  have hH0 : H 0 = F i := by simp [H, hτ0, σ]
  have hH1 : H 1 = F j := by
    simp only [H, τ, Equiv.swap_apply_left, j', σ, Equiv.swap_apply_self]
  have hHs : ∑ k, H k = 0 := by
    have : ∑ k, H k = ∑ k, F ((τ.trans σ) k) := rfl
    rw [this, Equiv.sum_comp (τ.trans σ) F]
    exact hs
  rw [Fin.sum_univ_five, hH1, ← he, ← hH0, two_D, zero_add, add_assoc] at hHs
  have h4 : H 2 + H 3 = H 4 := by
    rw [← add_assoc] at hHs
    exact eq_of_add_D _ _ hHs
  refine ⟨H 0, H 2, H 3, ?_⟩
  rw [hH, map5, hH1, ← he, ← hH0, ← h4]
  rfl

theorem nr_of_not_surj [FiniteDimensional (ZMod 2) M] (a : M →ₗ[ZMod 2] V)
    (h : ¬ Function.Surjective a) : NR (typ a) := by
  have hlt : LinearMap.range a < ⊤ :=
    lt_top_iff_ne_top.mpr (fun e => h (LinearMap.range_eq_top.mp e))
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let c : V := fun i => f (fun j => if i = j then 1 else 0)
  have hfa (x : V) : f x = dotv c x := by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp [Fin.sum_univ_four, dotv, c, mul_comm]
  have hc : c ≠ 0 := by
    intro e
    apply hf
    apply LinearMap.ext
    intro x
    rw [hfa, e]
    simp [dotv]
  have hz (m : M) : dotv c (a m) = 0 := by
    rw [← hfa]
    exact LinearMap.mem_ker.mp (hle ⟨m, rfl⟩)
  let F : Fin 5 → Module.Dual (ZMod 2) M := fun i => (LinearMap.proj i).comp (coords.comp a)
  have hT : typ a = (Finset.univ : Finset (Fin 5)).val.map F := rfl
  have hsum : ∑ i, F i = 0 := by
    ext x
    rw [LinearMap.sum_apply]
    exact coords_sum (a x)
  rcases hyper c hc with ⟨j, hj⟩ | ⟨i, j, hij, hj⟩
  · have hFj : F j = 0 := by
      ext m
      change coords (a m) j = 0
      rw [← hj]
      exact hz m
    obtain ⟨e, p1, p2, he⟩ := five_zero F j hFj hsum
    exact Or.inr ⟨e, p1, p2, hT.trans he⟩
  · have hFij : F i = F j := by
      ext m
      change coords (a m) i = coords (a m) j
      have := hj (a m)
      rw [hz] at this
      exact (by decide : ∀ u v : ZMod 2, 0 = u + v → u = v) _ _ this
    obtain ⟨c, g1, g2, he⟩ := five_dup F i j hij hFij hsum
    exact Or.inl ⟨c, g1, g2, hT.trans he⟩
end P2

-- The counting section P1h below also reuses count_zero_sum from L_meta_60337.
section P1h
variable {D : Type} [AddCommGroup D] [Module (ZMod 2) D] [DecidableEq D]

theorem c2_two (x : D) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at h

theorem c2_l (x y : D) : x + (x + y) = y := by rw [← add_assoc, c2_two, zero_add]
theorem c2_r (x y : D) : x + y + y = x := by rw [add_assoc, c2_two, add_zero]
theorem c2_m (x y : D) : y + (x + y) = x := by rw [add_comm x y, c2_l]
theorem c2_n (x y : D) : x + y + x = y := by rw [add_comm, c2_l]

def spn (w1 w2 : D) : Finset D := {0, w1, w2, w1 + w2}
def Wm (w1 w2 : D) : Multiset D := 0 ::ₘ w1 ::ₘ w2 ::ₘ {w1 + w2}

theorem shZ_eq (e w1 w2 : D) : shZ e w1 w2 = 0 ::ₘ (Wm w1 w2).map (fun x => e + x) := by
  simp [shZ, Wm, add_assoc]

theorem sum_ne {a b : D} (hab : a ≠ b) : a + b ≠ 0 := by
  intro h
  apply hab
  have := congrArg (· + b) h
  simpa [c2_r] using this

theorem spn_card4 {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) : (spn a b).card = 4 := by
  have h1 : a + b ≠ 0 := sum_ne hab
  have h2 : a + b ≠ a := by
    intro h; apply hb; have := congrArg (a + ·) h; simpa [c2_l, c2_two] using this
  have h3 : a + b ≠ b := by
    intro h; apply ha; have := congrArg (· + b) h; simpa [c2_r, c2_two] using this
  rw [spn, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · exact fun e => h3 e.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, fun e => h2 e.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => ha e.symm, fun e => hb e.symm, fun e => h1 e.symm⟩

theorem spn_card_le (a b : D) : (spn a b).card ≤ 4 := by
  unfold spn
  refine (Finset.card_insert_le _ _).trans ?_
  have := (Finset.card_insert_le a ({b, a+b} : Finset D))
  have := Finset.card_le_two (a := b) (b := a + b)
  omega

theorem spn_nd {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (spn a b).val = Wm a b := by
  have h1 : a + b ≠ 0 := sum_ne hab
  have h2 : a + b ≠ a := by
    intro h; apply hb; have := congrArg (a + ·) h; simpa [c2_l, c2_two] using this
  have h3 : a + b ≠ b := by
    intro h; apply ha; have := congrArg (· + b) h; simpa [c2_r, c2_two] using this
  unfold spn Wm
  rw [Finset.insert_val_of_notMem, Finset.insert_val_of_notMem, Finset.insert_val_of_notMem]
  · rfl
  · simp only [Finset.mem_singleton]; exact fun e => h3 e.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, fun e => h2 e.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => ha e.symm, fun e => hb e.symm, fun e => h1 e.symm⟩

theorem Wm_eq (w1 w2 : D) : Wm w1 w2 = (4 / (spn w1 w2).card) • (spn w1 w2).val := by
  by_cases h1 : w1 = 0
  · subst h1
    by_cases h2 : w2 = 0
    · subst h2
      have : spn (0:D) 0 = {0} := by simp [spn]
      rw [this]
      simp [Wm, Multiset.nsmul_singleton, Multiset.replicate_succ]
    · have : spn (0:D) w2 = {0, w2} := by simp [spn]
      rw [this, Finset.card_pair (fun e => h2 e.symm)]
      simp [Wm, Ne.symm h2, two_nsmul, Multiset.cons_swap]
  · by_cases h2 : w2 = 0
    · subst h2
      have : spn w1 (0:D) = {0, w1} := by ext; simp [spn]
      rw [this, Finset.card_pair (fun e => h1 e.symm)]
      simp [Wm, Ne.symm h1, two_nsmul, Multiset.cons_swap]
    · by_cases h12 : w1 = w2
      · subst h12
        have : spn w1 w1 = {0, w1} := by ext; simp [spn, c2_two]; tauto
        rw [this, Finset.card_pair (fun e => h1 e.symm)]
        simp [Wm, Ne.symm h1, two_nsmul, Multiset.cons_swap, c2_two]
        rw [Multiset.cons_swap]
        exact congrArg (0 ::ₘ ·) (Multiset.pair_comm w1 0)
      · rw [spn_card4 h1 h2 h12, spn_nd h1 h2 h12]
        simp

theorem mem_Wm (a b y : D) : y ∈ Wm a b ↔ y ∈ spn a b := by simp [Wm, spn]

theorem spn_add {a b x y : D} (hx : x ∈ spn a b) (hy : y ∈ spn a b) : x + y ∈ spn a b := by
  simp only [spn, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp [c2_two, c2_l, c2_r, c2_m, c2_n, add_comm, add_left_comm]

theorem mem_shift (a b e x : D) : x ∈ (Wm a b).map (fun y => e + y) ↔ e + x ∈ spn a b := by
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [c2_l]; exact (mem_Wm a b y).mp hy
  · intro h
    exact ⟨e + x, (mem_Wm a b _).mpr h, c2_l e x⟩

theorem shZ_card (e a b : D) : (shZ e a b).card = 5 := by simp [shZ]

theorem shZ_sum (e a b : D) : (shZ e a b).sum = 0 := by
  have t : ∀ x : D, (2:ℕ) • x = 0 := fun x => by rw [two_nsmul, c2_two]
  simp only [shZ, Multiset.sum_cons, Multiset.sum_singleton]
  have t2 : ∀ x : D, (2:ℤ) • x = 0 := fun x => by rw [two_zsmul, c2_two]
  have t4 : ∀ x : D, (4:ℤ) • x = 0 := fun x => by
    rw [show (4:ℤ) = 2 * 2 from rfl, mul_zsmul, t2]
  abel_nf
  simp [t2, t4]

theorem zero_mem_spn (a b : D) : (0 : D) ∈ spn a b := by simp [spn]

theorem shift_iff {a b e x : D} (he : e ∈ spn a b) : e + x ∈ spn a b ↔ x ∈ spn a b := by
  constructor
  · intro h
    have := spn_add he h
    rwa [c2_l] at this
  · exact spn_add he

theorem fam_inj {w1 w2 v1 v2 : D} (h : fam w1 w2 = fam v1 v2) : spn w1 w2 = spn v1 v2 := by
  have hm : shZ 0 w1 w2 ∈ fam v1 v2 := h ▸ ⟨0, rfl⟩
  obtain ⟨e, he⟩ := hm
  rw [shZ_eq, shZ_eq, Multiset.cons_inj_right] at he
  have key (x : D) : x ∈ spn w1 w2 ↔ e + x ∈ spn v1 v2 := by
    rw [← mem_shift, ← he, mem_shift, zero_add]
  have he0 : e ∈ spn v1 v2 := by
    have := (key 0).mp (zero_mem_spn _ _)
    rwa [add_zero] at this
  ext x
  rw [key, shift_iff he0]

theorem fam_univ {w1 w2 : D} [Fintype D] (h : spn w1 w2 = Finset.univ) :
    fam w1 w2 = {shZ 0 w1 w2} := by
  ext m
  simp only [fam, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl⟩
    rw [shZ_eq, shZ_eq]
    congr 1
    rw [Wm_eq, Multiset.map_nsmul, Multiset.map_nsmul]
    congr 1
    have e1 : (spn w1 w2).val.map (fun x => e + x) = ((spn w1 w2).map (Equiv.addLeft e).toEmbedding).val := by
      rw [Finset.map_val]; rfl
    have e2 : (spn w1 w2).val.map (fun x => 0 + x) = ((spn w1 w2).map (Equiv.addLeft 0).toEmbedding).val := by
      rw [Finset.map_val]; rfl
    rw [e1, e2, h, Finset.map_univ_equiv, Finset.map_univ_equiv]
  · intro hm; exact ⟨0, hm⟩

theorem fam_not_single [Fintype D] {w1 w2 : D} (h : spn w1 w2 ≠ Finset.univ)
    (c : Multiset D) : fam w1 w2 ≠ {c} := by
  intro hc
  obtain ⟨e, he⟩ : ∃ e, e ∉ spn w1 w2 := by
    by_contra hh
    push Not at hh
    exact h (Finset.eq_univ_of_forall hh)
  have m1 : shZ e w1 w2 ∈ fam w1 w2 := ⟨e, rfl⟩
  have m0 : shZ 0 w1 w2 ∈ fam w1 w2 := ⟨0, rfl⟩
  rw [hc] at m1 m0
  have eq : shZ e w1 w2 = shZ 0 w1 w2 := m1.trans m0.symm
  have hm : e ∈ shZ e w1 w2 := by simp [shZ]
  rw [eq, shZ_eq, Multiset.mem_cons, mem_shift, zero_add] at hm
  rcases hm with h0 | h0
  · exact he (h0 ▸ zero_mem_spn _ _)
  · exact he h0

theorem spn_zero_left (w : D) : spn 0 w = spn w 0 := by ext; simp [spn]
theorem spn_same (w : D) : spn w w = spn w 0 := by ext; simp [spn, c2_two]; tauto
theorem spn_w0 (w : D) : spn w 0 = {0, w} := by ext; simp [spn]
theorem spn00 : spn (0:D) 0 = {0} := by simp [spn]

theorem spn_w0_card {w : D} (hw : w ≠ 0) : (spn w 0).card = 2 := by
  rw [spn_w0, Finset.card_pair (Ne.symm hw)]

theorem spn_basis {a b x y : D} (hx : x ∈ spn a b) (hx0 : x ≠ 0) (hy : y ∈ spn a b)
    (hy0 : y ≠ 0) (hxy : x ≠ y) : spn x y = spn a b := by
  simp only [spn, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hx0
    | exact absurd rfl hy0
    | exact absurd rfl hxy
    | (ext z; simp [spn, c2_two, c2_l, c2_r, c2_m, c2_n, add_comm] <;> tauto)

variable (D) in
def spans [Fintype D] : Finset (Finset D) := Finset.univ.image (fun p : D × D => spn p.1 p.2)
variable (D) in
def I2 [Fintype D] : Finset (Finset D) := ((Finset.univ : Finset D).erase 0).image (fun w => spn w 0)
variable (D) in
def I4 [Fintype D] : Finset (Finset D) :=
  ((Finset.univ : Finset D).erase 0).offDiag.image (fun p => spn p.1 p.2)

theorem spans_eq [Fintype D] : spans D = insert (spn 0 0) (I2 D ∪ I4 D) := by
  ext P
  rw [Finset.mem_insert, Finset.mem_union]
  constructor
  · intro hP
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hP
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨b, by simp [hb], (spn_zero_left b).symm⟩))
    · by_cases hb : b = 0
      · subst hb; exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨a, by simp [ha], rfl⟩))
      · by_cases hab : a = b
        · subst hab
          exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨a, by simp [ha], (spn_same a).symm⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨(a, b), by simp [ha, hb, hab], rfl⟩))
  · rintro (rfl | h | h)
    · exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(w, 0), Finset.mem_univ _, rfl⟩
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

theorem I2_card [Fintype D] : (I2 D).card = Fintype.card D - 1 := by
  rw [I2, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  intro w hw w' hw' e
  have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
  have : w ∈ spn w' 0 := by
    have : w ∈ spn w 0 := by simp [spn]
    simpa [e] using this
  rw [spn_w0] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h
  · exact absurd h hw0
  · exact h

theorem fiber_eq [Fintype D] {a b : D} (hab : (a, b) ∈ ((Finset.univ : Finset D).erase 0).offDiag) :
    (((Finset.univ : Finset D).erase 0).offDiag.filter (fun p => spn p.1 p.2 = spn a b)) =
      ((spn a b).erase 0).offDiag := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨hx, hy, hxy⟩, e⟩
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, hxy⟩
    · rw [← e]; simp [spn]
    · rw [← e]; simp [spn]
  · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hxy⟩
    exact ⟨⟨hx, hy, hxy⟩, spn_basis hx' hx hy' hy hxy⟩

theorem I4_card [Fintype D] : (I4 D).card * 6 = (Fintype.card D - 1) * (Fintype.card D - 2) := by
  have h := Finset.card_eq_sum_card_image (fun p : D × D => spn p.1 p.2)
    ((Finset.univ : Finset D).erase 0).offDiag
  rw [Finset.sum_const_nat (m := 6)] at h
  · rw [I4, ← h, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    have : 1 ≤ Fintype.card D := Fintype.card_pos
    generalize Fintype.card D = n at this ⊢
    rcases n with _ | _ | n
    · omega
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [show n + 1 + 1 - 2 = n by omega]
      ring_nf
      omega
  · intro P hP
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hP
    rw [fiber_eq hab, Finset.offDiag_card, Finset.card_erase_of_mem (zero_mem_spn _ _)]
    simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hab
    rw [spn_card4 hab.1 hab.2.1 hab.2.2]

theorem card_of_I2 [Fintype D] {P : Finset D} (h : P ∈ I2 D) : P.card = 2 := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
  exact spn_w0_card (Finset.mem_erase.mp hw).1

theorem card_of_I4 [Fintype D] {P : Finset D} (h : P ∈ I4 D) : P.card = 4 := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at hab
  exact spn_card4 hab.1 hab.2.1 hab.2.2

theorem spans_card [Fintype D] : (spans D).card =
    1 + (Fintype.card D - 1) + (Fintype.card D - 1) * (Fintype.card D - 2) / 6 := by
  have h00 : (spn (0:D) 0).card = 1 := by rw [spn00]; rfl
  rw [spans_eq, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, I2_card]
  · have h4 := I4_card (D := D)
    rw [← h4, Nat.mul_div_cancel _ (by norm_num)]
    omega
  · rw [Finset.disjoint_left]
    intro P h2 h4
    have := (card_of_I2 h2).symm.trans (card_of_I4 h4)
    omega
  · rw [Finset.mem_union]
    rintro (h | h)
    · have := h00.symm.trans (card_of_I2 h); omega
    · have := h00.symm.trans (card_of_I4 h); omega

theorem univ_mem_spans [Fintype D] {d : ℕ} (hD : Fintype.card D = 2^d) :
    Finset.univ ∈ spans D ↔ d ≤ 2 := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, -, hab⟩ := Finset.mem_image.mp h
    have h1 := spn_card_le a b
    simp only at hab
    rw [hab, Finset.card_univ, hD] at h1
    by_contra hd
    have : 2^3 ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro hd
    have mk : ∀ a b : D, spn a b = Finset.univ → Finset.univ ∈ spans D := fun a b e =>
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, e⟩
    interval_cases d
    · refine mk 0 0 (Finset.eq_univ_of_card _ ?_)
      rw [spn00, hD]; rfl
    · obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hD]; norm_num) (0 : D)
      exact mk w 0 (Finset.eq_univ_of_card _ (by rw [spn_w0_card hw, hD]; rfl))
    · obtain ⟨w1, hw1⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hD]; norm_num) (0 : D)
      obtain ⟨w2, hw2⟩ : ∃ w2 : D, w2 ∉ ({0, w1} : Finset D) := by
        by_contra hh
        push Not at hh
        have hs : (Finset.univ : Finset D) ⊆ {0, w1} := fun x _ => hh x
        have := Finset.card_le_card hs
        rw [Finset.card_univ, hD, Finset.card_pair (Ne.symm hw1)] at this
        norm_num at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw2
      exact mk w1 w2 (Finset.eq_univ_of_card _ (by
        rw [spn_card4 hw1 hw2.1 (fun e => hw2.2 e.symm), hD]; rfl))

def famF (P : Finset D) : Set (Multiset D) :=
  {m | ∃ e, m = 0 ::ₘ ((4 / P.card) • P.val).map (fun x => e + x)}

theorem fam_eq_famF (w1 w2 : D) : fam w1 w2 = famF (spn w1 w2) := by
  ext m
  simp only [fam, famF, Set.mem_ofPred_eq, shZ_eq, Wm_eq]

theorem quiet_inj' : Function.Injective (quiet (D := D)) := by
  intro a b h
  unfold quiet at h
  rw [Multiset.cons_inj_right] at h
  have : a ∈ Multiset.replicate 4 b := by
    rw [← h]
    exact Multiset.mem_replicate.mpr ⟨by norm_num, rfl⟩
  exact (Multiset.mem_replicate.mp this).2

end P1h

section P1
variable {D : Type} [AddCommGroup D] [Module (ZMod 2) D] [Fintype D] [DecidableEq D]

theorem count_family (d : ℕ) (hD : Fintype.card D = 2^d) :
    Nat.card {s : Set (Multiset D) | (∃ c : Multiset D, c.card = 5 ∧ c.sum = 0 ∧ s = {c}) ∨
      ∃ w1 w2 : D, s = fam w1 w2} =
      (2^d+1)*(2^d+2)*(2^d+3)*(2^d+4)/120 + (if 0 < d then 1 else 0) +
      (if 1 < d then 2^d-1 else 0) + (if 2 < d then (2^d-1)*(2^d-2)/6 else 0) := by
  let M5 : Set (Multiset D) := {c | c.card = 5 ∧ c.sum = 0}
  let A : Set (Set (Multiset D)) := (fun c => ({c} : Set (Multiset D))) '' M5
  let B : Set (Set (Multiset D)) := famF '' ↑((spans D).erase Finset.univ)
  have hM5 : Nat.card M5 = (2^d+1)*(2^d+2)*(2^d+3)*(2^d+4)/120 := by
    rw [← hD]; exact count_zero_sum D
  have hS : {s : Set (Multiset D) | (∃ c : Multiset D, c.card = 5 ∧ c.sum = 0 ∧ s = {c}) ∨
      ∃ w1 w2 : D, s = fam w1 w2} = A ∪ B := by
    ext s
    constructor
    · rintro (⟨c, h5, h0, rfl⟩ | ⟨w1, w2, rfl⟩)
      · exact Or.inl ⟨c, ⟨h5, h0⟩, rfl⟩
      · by_cases hU : spn w1 w2 = Finset.univ
        · rw [fam_univ hU]
          exact Or.inl ⟨shZ 0 w1 w2, ⟨shZ_card _ _ _, shZ_sum _ _ _⟩, rfl⟩
        · refine Or.inr ⟨spn w1 w2, ?_, (fam_eq_famF w1 w2).symm⟩
          rw [Finset.coe_erase, Set.mem_sdiff]
          exact ⟨Finset.mem_image.mpr ⟨(w1, w2), Finset.mem_univ _, rfl⟩, hU⟩
    · rintro (⟨c, ⟨h5, h0⟩, rfl⟩ | ⟨P, hP, rfl⟩)
      · exact Or.inl ⟨c, h5, h0, rfl⟩
      · rw [Finset.coe_erase, Set.mem_sdiff] at hP
        obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hP.1
        exact Or.inr ⟨a, b, (fam_eq_famF a b).symm⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro s ⟨c, -, rfl⟩ ⟨P, hP, hc⟩
    rw [Finset.coe_erase, Set.mem_sdiff] at hP
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hP.1
    rw [← fam_eq_famF] at hc
    exact fam_not_single hP.2 c hc
  have hAfin : A.Finite := by
    refine Set.Finite.image _ (Set.finite_of_ncard_ne_zero ?_)
    rw [← Nat.card_coe_set_eq, hM5]
    apply Nat.ne_of_gt
    apply Nat.div_pos _ (by norm_num)
    have h1 : 1 ≤ 2^d := Nat.one_le_two_pow
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ 2^d+1 by omega)
      (show 3 ≤ 2^d+2 by omega)) (show 4 ≤ 2^d+3 by omega)) (show 5 ≤ 2^d+4 by omega)
    simpa using this
  have hBfin : B.Finite := Set.Finite.image _ (Finset.finite_toSet _)
  have hinj : Set.InjOn famF (↑((spans D).erase Finset.univ) : Set (Finset D)) := by
    intro P hP P' hP' e
    rw [Finset.coe_erase, Set.mem_sdiff] at hP hP'
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.mp hP.1
    obtain ⟨⟨a', b'⟩, -, rfl⟩ := Finset.mem_image.mp hP'.1
    simp only at e ⊢
    rw [← fam_eq_famF, ← fam_eq_famF] at e
    exact fam_inj e
  rw [Nat.card_coe_set_eq, hS, Set.ncard_union_eq hdisj hAfin hBfin,
    Set.ncard_image_of_injective _ Set.singleton_injective, Set.InjOn.ncard_image hinj,
    Set.ncard_coe_finset, ← Nat.card_coe_set_eq, hM5]
  have hsp := spans_card (D := D)
  rw [hD] at hsp
  by_cases hd : d ≤ 2
  · rw [Finset.card_erase_of_mem ((univ_mem_spans hD).mpr hd), hsp]
    interval_cases d <;> norm_num
  · rw [Finset.erase_eq_of_notMem (fun h => hd ((univ_mem_spans hD).mp h)), hsp,
      if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega


theorem count_silent (d : ℕ) (hD : Fintype.card D = 2^d) :
    Nat.card {s : Set (Multiset D) | (∃ l : D, s = {quiet l}) ∨ s = fam 0 0} =
      2^d + (if 0 < d then 1 else 0) := by
  have hq : fam (0:D) 0 = Set.range quiet := by
    ext m
    simp only [fam, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨e, rfl⟩; exact ⟨e, by simp [shZ, quiet, Multiset.replicate_succ]⟩
    · rintro ⟨e, rfl⟩; exact ⟨e, by simp [shZ, quiet, Multiset.replicate_succ]⟩
  have hset : {s : Set (Multiset D) | (∃ l : D, s = {quiet l}) ∨ s = fam 0 0} =
      insert (fam 0 0) (Set.range (fun l : D => ({quiet l} : Set (Multiset D)))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (⟨l, rfl⟩ | rfl)
      · exact Or.inr ⟨l, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨l, rfl⟩
  have hinj : Function.Injective (fun l : D => ({quiet l} : Set (Multiset D))) :=
    Set.singleton_injective.comp quiet_inj'
  rw [Nat.card_coe_set_eq, hset]
  by_cases hd : 0 < d
  · rw [Set.ncard_insert_of_notMem, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      hD, if_pos hd]
    · rintro ⟨l, hl⟩
      obtain ⟨e, he⟩ := Fintype.exists_ne_of_one_lt_card (by
        rw [hD]; exact Nat.one_lt_two_pow (by omega)) l
      have : quiet e ∈ fam (0:D) 0 := by rw [hq]; exact ⟨e, rfl⟩
      simp only at hl
      rw [← hl] at this
      exact he (quiet_inj' this)
  · have hd0 : d = 0 := by omega
    subst hd0
    have hsub : ∀ x : D, x = 0 := by
      intro x
      exact Fintype.card_le_one_iff.mp (by rw [hD]; rfl) x 0
    have hmem : fam (0:D) 0 ∈ Set.range (fun l : D => ({quiet l} : Set (Multiset D))) := by
      refine ⟨0, ?_⟩
      rw [hq]
      ext m
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro rfl; exact ⟨0, rfl⟩
      · rintro ⟨e, rfl⟩; rw [hsub e]
    rw [Set.insert_eq_of_mem hmem, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, hD]
    rfl


end P1

section Main
variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

def good (S : Finset K) (d : K →ₗ[ZMod 2] V) : Prop := ∀ x : K, x⁻¹ ∈ S ↔ q (d x) = 1


end Main

-- New for L-meta-60345: helpers on types of maps

section Extra
variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

theorem dual_two (f : Module.Dual (ZMod 2) M) : f + f = 0 := by
  have h : ((1 : ZMod 2) + 1) • f = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  rwa [add_smul, one_smul] at h

theorem typ_comp {N : Type} [AddCommGroup N] [Module (ZMod 2) N] (a : M →ₗ[ZMod 2] V)
    (i : N →ₗ[ZMod 2] M) : typ (a.comp i) = (typ a).map (fun f => f.comp i) := by
  unfold typ
  rw [Multiset.map_map]
  rfl

theorem map_shZ {N : Type} [AddCommGroup N] [Module (ZMod 2) N] (i : N →ₗ[ZMod 2] M)
    (e p1 p2 : Module.Dual (ZMod 2) M) :
    (shZ e p1 p2).map (fun f => f.comp i) = shZ (e.comp i) (p1.comp i) (p2.comp i) := by
  simp [shZ, LinearMap.add_comp]

theorem shZ_card1 (e p1 p2 : Module.Dual (ZMod 2) M) : (shZ e p1 p2).card = 5 := by
  simp [shZ]

theorem shZ_sum1 (e p1 p2 : Module.Dual (ZMod 2) M) : (shZ e p1 p2).sum = 0 := by
  have h : (shZ e p1 p2).sum = (e + e) + (e + e) + (p1 + p1) + (p2 + p2) := by
    simp only [shZ, Multiset.sum_cons, Multiset.sum_singleton]
    abel
  rw [h]
  simp [dual_two]

theorem zero_mem_not_surj (a : M →ₗ[ZMod 2] V) (h0 : (0 : Module.Dual (ZMod 2) M) ∈ typ a) :
    ¬ Function.Surjective a := by
  intro hs
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h0
  have hpt : ∀ i : Fin 5, ∃ j : Fin 5, coords (pt j) i = 1 := by decide
  obtain ⟨j, hj⟩ := hpt i
  obtain ⟨x, hx⟩ := hs (pt j)
  have := LinearMap.congr_fun hi x
  change coords (a x) i = 0 at this
  rw [hx, hj] at this
  exact one_ne_zero this

theorem shZ_zero_mem (e p1 p2 : Module.Dual (ZMod 2) M) : (0 : Module.Dual (ZMod 2) M) ∈ shZ e p1 p2 := by
  simp [shZ]

end Extra

section Main2
variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

theorem realize_onto (E : Submodule (ZMod 2) K)
    (hE : 2 * Module.finrank (ZMod 2) E + 4 ≤ Module.finrank (ZMod 2) K) (φ : E →ₗ[ZMod 2] V) :
    ∃ u l, Function.Surjective (detector (K := K) u l) ∧ ∀ e : E, detector u l e = φ e := by
  obtain ⟨a, f, g, agree, ind⟩ := lift_four E hE ((LinearMap.proj 0).comp φ)
    ((LinearMap.proj 1).comp φ) ((LinearMap.proj 2).comp φ) ((LinearMap.proj 3).comp φ)
  have onto := coordinates_onto a f g ind
  have hrow : ∀ x, detector ![1, a] ![f, g] x = rowCoordinates a f g x := by
    intro x
    rw [detector_apply]
    funext i
    fin_cases i <;> simp [rowCoordinates, pullRow, mul_comm]
  refine ⟨![1, a], ![f, g], ?_, ?_⟩
  · intro v
    obtain ⟨x, hx⟩ := onto v
    exact ⟨x, by rw [hrow, hx]⟩
  · intro e
    rw [hrow]
    obtain ⟨ha, hc⟩ := agree e 0
    obtain ⟨hb, hd⟩ := agree 0 e
    simp only [ZeroMemClass.coe_zero, mul_zero, add_zero, zero_add, map_zero] at ha hb hc hd
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd

set_option maxHeartbeats 4000000 in
theorem glue2 (serves : Finset K → Prop)
    (char : ∀ Z : Finset K, (0 : K) ∉ Z →
      (serves Z ↔ ∃ u l, ∀ z ∈ Z, q (detector u l z⁻¹) = 1))
    (maximal : Finset K → Prop)
    (hmax : ∀ Z, maximal Z ↔ ((0 : K) ∉ Z ∧ serves Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves (insert z Z)))
    (X Y : Submodule (ZMod 2) K)
    (hk : 2 * Module.finrank (ZMod 2) (X ⊔ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) K)
    (labels : Submodule (ZMod 2) K → (K → ZMod 2) → Finset K → Prop)
    (hlab : ∀ W h S, labels W h S ↔ ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S)
    (seen : Submodule (ZMod 2) K → (K → ZMod 2) → Prop)
    (hseen : ∀ W h, seen W h ↔ ∃ S : Finset K, maximal S ∧ labels W h S)
    (joins : (K → ZMod 2) → (K → ZMod 2) → Prop)
    (hjoins : ∀ h g, joins h g ↔ ∃ S : Finset K, maximal S ∧ labels X h S ∧ labels Y g S)
    (hX : Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) X)
    (hY : Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K) + 4 ≤ Module.finrank (ZMod 2) Y)
    (tests : {h : K → ZMod 2 // seen X h} → Set {g : K → ZMod 2 // seen Y g})
    (htests : ∀ h, tests h = {g | joins h.val g.val}) :
    let d := Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) K)
    let n : ℕ := 2^d
    Nat.card (Set.range tests) = (n+1)*(n+2)*(n+3)*(n+4)/120 +
      (if 0 < d then 1 else 0) + (if 1 < d then n-1 else 0) +
      (if 2 < d then (n-1)*(n-2)/6 else 0) ∧
      Nat.card (Set.range (fun h : {h : {h : K → ZMod 2 // seen X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => tests h.val)) =
        n + (if 0 < d then 1 else 0) := by
  classical
  intro d n
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  -- maximal sets (from L_meta_60337)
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
  have lab (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (S : Finset K) (d : K →ₗ[ZMod 2] V)
      (hg : good S d) : labels W h S ↔ ∀ w : W, h w.val = q (d w.val) := by
    rw [hlab]
    constructor
    · intro H w
      apply z2_eq
      rw [H _ w.2, hg]
    · intro H w hw
      rw [H ⟨w, hw⟩, hg]
  have hXk : 2 * Module.finrank (ZMod 2) X + 4 ≤ Module.finrank (ZMod 2) K := by
    have := Submodule.finrank_mono (le_sup_left : X ≤ X ⊔ Y)
    omega
  have hYk : 2 * Module.finrank (ZMod 2) Y + 4 ≤ Module.finrank (ZMod 2) K := by
    have := Submodule.finrank_mono (le_sup_right : Y ≤ X ⊔ Y)
    omega
  -- seen patterns are exactly forms q of linear maps
  have form (W : Submodule (ZMod 2) K) (h : K → ZMod 2) (hf : seen W h) :
      ∃ a : W →ₗ[ZMod 2] V, ∀ w : W, h w.val = q (a w) := by
    obtain ⟨S, hS, hl⟩ := (hseen W h).mp hf
    obtain ⟨d, _, hg⟩ := M1 S hS
    exact ⟨d.comp W.subtype, (lab W h S d hg).mp hl⟩
  have build (W : Submodule (ZMod 2) K)
      (hW : 2 * Module.finrank (ZMod 2) W + 4 ≤ Module.finrank (ZMod 2) K)
      (a : W →ₗ[ZMod 2] V) : ∃ h : K → ZMod 2, seen W h ∧ ∀ w : W, h w.val = q (a w) := by
    obtain ⟨u, l, hds, hd⟩ := realize_onto W hW a
    obtain ⟨S, hS, hg⟩ := M2 u l hds
    let h : K → ZMod 2 := fun x => q (detector u l x)
    have ha : ∀ w : W, h w.val = q (a w) := fun w => by
      change q (detector u l w.val) = _
      rw [hd]
    exact ⟨h, (hseen W h).mpr ⟨S, hS, (lab W h S _ hg).mpr (fun _ => rfl)⟩, ha⟩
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
  -- joins in terms of maps
  have joinIff (h g : K → ZMod 2) : joins h g ↔ ∃ (a : X →ₗ[ZMod 2] V) (b : Y →ₗ[ZMod 2] V),
      a.comp iX = b.comp iY ∧ (∀ x : X, h x.val = q (a x)) ∧ ∀ y : Y, g y.val = q (b y) := by
    rw [hjoins]
    constructor
    · rintro ⟨S, hS, h1, h2⟩
      obtain ⟨d, _, hg⟩ := M1 S hS
      refine ⟨d.comp X.subtype, d.comp Y.subtype, ?_, (lab X h S d hg).mp h1,
        (lab Y g S d hg).mp h2⟩
      ext1 x
      rfl
    · rintro ⟨a, b, hab, ha, hb⟩
      have hau (x : U) : a (iX x) = b (iY x) := LinearMap.congr_fun hab x
      let s : X × Y →ₗ[ZMod 2] (X ⊔ Y : Submodule (ZMod 2) K) :=
        (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
      have ss : Function.Surjective s := by
        rintro ⟨z, hz⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
      obtain ⟨r, hr⟩ := s.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ss)
      have hr' (z) : s (r z) = z := DFunLike.congr_fun hr z
      let m : X × Y →ₗ[ZMod 2] V := a.coprod b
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
        change a x + b y = 0
        rw [ex, ey, hau]
        have two : ∀ v : V, v + v = 0 := by decide
        exact two _
      let φ := m.comp r
      have hφ (p : X × Y) : φ (s p) = m p := by
        have : s (r (s p) - p) = 0 := by rw [map_sub, hr', sub_self]
        have := hm _ this
        rw [map_sub, sub_eq_zero] at this
        exact this
      obtain ⟨u, l, hds, hd⟩ := realize_onto (X ⊔ Y) hk φ
      have dX (x : X) : detector u l x.val = a x := by
        have e1 : s (x, 0) = Submodule.inclusion le_sup_left x := by simp [s]
        have := hd (s (x, 0))
        rw [hφ, e1] at this
        simpa [m] using this
      have dY (y : Y) : detector u l y.val = b y := by
        have e1 : s (0, y) = Submodule.inclusion le_sup_right y := by simp [s]
        have := hd (s (0, y))
        rw [hφ, e1] at this
        simpa [m] using this
      obtain ⟨S, hS, hg⟩ := M2 u l hds
      refine ⟨S, hS, (lab X _ S _ hg).mpr (fun x => ?_), (lab Y _ S _ hg).mpr (fun y => ?_)⟩
      · rw [dX, ha]
      · rw [dY, hb]
  -- compatibility sets
  let TT : (K → ZMod 2) → Set (Multiset (Module.Dual (ZMod 2) U)) := fun h =>
    {c | ∃ a : X →ₗ[ZMod 2] V, (∀ x : X, h x.val = q (a x)) ∧ c = typ (a.comp iX)}
  let BB : (K → ZMod 2) → Set (Multiset (Module.Dual (ZMod 2) U)) := fun g =>
    {c | ∃ b : Y →ₗ[ZMod 2] V, (∀ y : Y, g y.val = q (b y)) ∧ c = typ (b.comp iY)}
  have key (h g : K → ZMod 2) : joins h g ↔ ∃ c, c ∈ TT h ∧ c ∈ BB g := by
    rw [joinIff]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      exact ⟨typ (a.comp iX), ⟨a, ha, rfl⟩, ⟨b, hb, by rw [hab]⟩⟩
    · rintro ⟨c, ⟨a, ha, rfl⟩, ⟨b, hb, hbc⟩⟩
      obtain ⟨π, hπ⟩ := typ_eq _ _ hbc
      obtain ⟨σ, hσ⟩ := perm_map π
      let a' := σ.comp a
      have haq (x : X) : q (a' x) = q (a x) := perm_q _ _ π (fun i => hσ _ i)
      have hau (x : U) : a' (iX x) = b (iY x) := by
        apply coords_inj
        funext i
        exact (hσ _ i).trans (hπ x i).symm
      refine ⟨a', b, ?_, fun x => by rw [haq, ha], hb⟩
      ext1 x
      exact hau x
  -- rigid maps have a single type
  have rigid (W : Submodule (ZMod 2) K) (i : U →ₗ[ZMod 2] W) (a : W →ₗ[ZMod 2] V)
      (hs : Function.Surjective a) (a' : W →ₗ[ZMod 2] V) (h : ∀ w, q (a' w) = q (a w)) :
      typ (a'.comp i) = typ (a.comp i) := by
    obtain ⟨_, π, hπ⟩ := same_form a a' hs h
    exact (typ_perm _ _ π (fun x j => hπ (i x) j)).symm
  have occB (b0 : U →ₗ[ZMod 2] V) : ∃ g : {g : K → ZMod 2 // seen Y g}, BB g.val = {typ b0} := by
    obtain ⟨b, bs, bb⟩ := extend Y iY iYinj hY b0
    obtain ⟨g, hg, hgb⟩ := build Y hYk b
    refine ⟨⟨g, hg⟩, ?_⟩
    ext c
    constructor
    · rintro ⟨b', hb', rfl⟩
      rw [← bb]
      exact rigid Y iY b bs b' (fun y => (hb' y).symm.trans (hgb y))
    · intro hc
      rw [Set.mem_singleton_iff.mp hc]
      exact ⟨b, hgb, by rw [bb]⟩
  have TTsub (h : K → ZMod 2) (c) (hc : c ∈ TT h) : ∃ b0 : U →ₗ[ZMod 2] V, c = typ b0 := by
    obtain ⟨a, _, rfl⟩ := hc
    exact ⟨_, rfl⟩
  have same (h h' : {h : K → ZMod 2 // seen X h}) : tests h = tests h' ↔ TT h.val = TT h'.val := by
    rw [htests, htests]
    have one (h h' : {h : K → ZMod 2 // seen X h})
        (e : {g : {g : K → ZMod 2 // seen Y g} | joins h.val g.val} =
          {g : {g : K → ZMod 2 // seen Y g} | joins h'.val g.val}) :
        TT h.val ⊆ TT h'.val := by
      intro c hc
      obtain ⟨b0, rfl⟩ := TTsub _ _ hc
      obtain ⟨g, hg⟩ := occB b0
      have m1 : g ∈ {g : {g : K → ZMod 2 // seen Y g} | joins h.val g.val} :=
        (key _ _).mpr ⟨_, hc, by rw [hg]; rfl⟩
      rw [e] at m1
      obtain ⟨c', hc', hc'g⟩ := (key _ _).mp m1
      rw [hg] at hc'g
      rw [← Set.mem_singleton_iff.mp hc'g]
      exact hc'
    constructor
    · intro e
      exact Set.Subset.antisymm (one h h' e) (one h' h e.symm)
    · intro e
      ext g
      change joins h.val g.val ↔ joins h'.val g.val
      rw [key, key, e]
  -- the types of a seen pattern
  have nonsurj (a a' : X →ₗ[ZMod 2] V) (ha : ¬ Function.Surjective a)
      (h : ∀ x, q (a' x) = q (a x)) : ¬ Function.Surjective a' := by
    intro hs
    exact ha (same_form a' a hs (fun x => (h x).symm)).1
  have lift (e' : Module.Dual (ZMod 2) U) : ∃ e : Module.Dual (ZMod 2) X, e.comp iX = e' := by
    obtain ⟨g, hg⟩ := iX.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iXinj)
    refine ⟨e'.comp g, ?_⟩
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
  have TT_surj (h : K → ZMod 2) (a : X →ₗ[ZMod 2] V) (hs : Function.Surjective a)
      (ha : ∀ x : X, h x.val = q (a x)) : TT h = {typ (a.comp iX)} := by
    ext c
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact rigid X iX a hs a' (fun x => (ha' x).symm.trans (ha x))
    · intro hc
      rw [Set.mem_singleton_iff.mp hc]
      exact ⟨a, ha, rfl⟩
  have TT_one (h : K → ZMod 2) (a : X →ₗ[ZMod 2] V) (hs : ¬ Function.Surjective a)
      (ha : ∀ x : X, h x.val = q (a x))
      (H : ∀ m', NR m' → Qm m' = Qm (typ a) → m' = typ a) : TT h = {typ (a.comp iX)} := by
    ext c
    constructor
    · rintro ⟨a', ha', rfl⟩
      have hq : ∀ x, q (a' x) = q (a x) := fun x => (ha' x).symm.trans (ha x)
      have e := H (typ a') (nr_of_not_surj a' (nonsurj a a' hs hq))
        (funext fun x => by rw [qm_typ, qm_typ, hq])
      rw [Set.mem_singleton_iff, typ_comp, typ_comp, e]
    · intro hc
      rw [Set.mem_singleton_iff.mp hc]
      exact ⟨a, ha, rfl⟩
  have TT_fam (h : K → ZMod 2) (a : X →ₗ[ZMod 2] V) (hs : ¬ Function.Surjective a)
      (ha : ∀ x : X, h x.val = q (a x)) (g1 g2 : Module.Dual (ZMod 2) X)
      (H : ∀ m', NR m' → (Qm m' = Qm (typ a) ↔ ∃ e, m' = shZ e g1 g2)) :
      TT h = fam (g1.comp iX) (g2.comp iX) := by
    ext c
    constructor
    · rintro ⟨a', ha', rfl⟩
      have hq : ∀ x, q (a' x) = q (a x) := fun x => (ha' x).symm.trans (ha x)
      obtain ⟨e, he⟩ := (H (typ a') (nr_of_not_surj a' (nonsurj a a' hs hq))).mp
        (funext fun x => by rw [qm_typ, qm_typ, hq])
      refine ⟨e.comp iX, ?_⟩
      rw [typ_comp, he, map_shZ]
    · rintro ⟨e', rfl⟩
      obtain ⟨e, rfl⟩ := lift e'
      have hn : NR (shZ e g1 g2) := Or.inr ⟨e, g1, g2, rfl⟩
      have hQ := (H _ hn).mpr ⟨e, rfl⟩
      obtain ⟨a', ha'⟩ := typ_onto (shZ e g1 g2) (shZ_card1 _ _ _) (shZ_sum1 _ _ _)
      refine ⟨a', fun x => ?_, ?_⟩
      · rw [ha, ← qm_typ, ← qm_typ, ha', hQ]
      · rw [typ_comp, ha', map_shZ]
  letI : Finite (Module.Dual (ZMod 2) U) :=
    Finite.of_injective (fun f => (f : U → ZMod 2)) DFunLike.coe_injective
  letI := Fintype.ofFinite (Module.Dual (ZMod 2) U)
  have hD : Fintype.card (Module.Dual (ZMod 2) U) = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  -- classification of every seen pattern
  have classX (h : {h : K → ZMod 2 // seen X h}) :
      (∃ a : X →ₗ[ZMod 2] V, (∀ x : X, h.val x.val = q (a x)) ∧ TT h.val = {typ (a.comp iX)}) ∨
      (∃ (a : X →ₗ[ZMod 2] V) (g1 g2 : Module.Dual (ZMod 2) X), (∀ x : X, h.val x.val = q (a x)) ∧
        Qm (shZ 0 g1 g2) = Qm (typ a) ∧ TT h.val = fam (g1.comp iX) (g2.comp iX)) := by
    obtain ⟨a, ha⟩ := form X h.val h.2
    by_cases hs : Function.Surjective a
    · exact Or.inl ⟨a, ha, TT_surj h.val a hs ha⟩
    · rcases classify (typ a) (nr_of_not_surj a hs) with H | ⟨g1, g2, H⟩
      · exact Or.inl ⟨a, ha, TT_one h.val a hs ha H⟩
      · refine Or.inr ⟨a, g1, g2, ha, ?_, TT_fam h.val a hs ha g1 g2 H⟩
        exact (H _ (Or.inr ⟨0, g1, g2, rfl⟩)).mpr ⟨0, rfl⟩
  -- realizations
  have occX (b0 : U →ₗ[ZMod 2] V) : ∃ h : {h : K → ZMod 2 // seen X h},
      TT h.val = {typ b0} ∧ ∀ u : U, h.val u.val = q (b0 u) := by
    obtain ⟨a, as, ab⟩ := extend X iX iXinj hX b0
    obtain ⟨h, hf, ha⟩ := build X hXk a
    refine ⟨⟨h, hf⟩, ?_, fun u => ?_⟩
    · rw [TT_surj h a as ha, ab]
    · rw [← ab]
      exact ha (iX u)
  have occFam (w1 w2 : Module.Dual (ZMod 2) U) : ∃ h : {h : K → ZMod 2 // seen X h},
      TT h.val = fam w1 w2 := by
    let b0 : U →ₗ[ZMod 2] V := LinearMap.pi ![w1, w2, 0, 0]
    obtain ⟨a0, as0, ab0⟩ := extend X iX iXinj hX b0
    let g1 : Module.Dual (ZMod 2) X := (LinearMap.proj 0).comp a0
    let g2 : Module.Dual (ZMod 2) X := (LinearMap.proj 1).comp a0
    obtain ⟨x1, hx1⟩ := as0 ![1, 0, 0, 0]
    obtain ⟨x2, hx2⟩ := as0 ![0, 1, 0, 0]
    have e1 : g1.comp iX = w1 := by
      rw [LinearMap.comp_assoc, ab0]
      ext u
      rfl
    have e2 : g2.comp iX = w2 := by
      rw [LinearMap.comp_assoc, ab0]
      ext u
      rfl
    obtain ⟨a, ha⟩ := typ_onto (shZ 0 g1 g2) (shZ_card1 _ _ _) (shZ_sum1 _ _ _)
    have hs : ¬ Function.Surjective a := zero_mem_not_surj a (by rw [ha]; exact shZ_zero_mem _ _ _)
    obtain ⟨h, hf, hh⟩ := build X hXk a
    refine ⟨⟨h, hf⟩, ?_⟩
    rw [← e1, ← e2]
    refine TT_fam h a hs hh g1 g2 ?_
    rw [ha]
    exact classify_Z g1 g2 x1 x2 (by simp [g1, hx1]) (by simp [g2, hx1])
      (by simp [g1, hx2]) (by simp [g2, hx2])
  constructor
  · rw [range_card tests (fun h => TT h.val) same]
    have hR : Set.range (fun h : {h : K → ZMod 2 // seen X h} => TT h.val) =
        {s : Set (Multiset (Module.Dual (ZMod 2) U)) |
          (∃ c : Multiset (Module.Dual (ZMod 2) U), c.card = 5 ∧ c.sum = 0 ∧ s = {c}) ∨
          ∃ w1 w2 : Module.Dual (ZMod 2) U, s = fam w1 w2} := by
      ext s
      constructor
      · rintro ⟨h, rfl⟩
        rcases classX h with ⟨a, _, e⟩ | ⟨a, g1, g2, _, _, e⟩
        · exact Or.inl ⟨_, typ_card _, typ_sum _, e⟩
        · exact Or.inr ⟨_, _, e⟩
      · rintro (⟨c, hc, hs, rfl⟩ | ⟨w1, w2, rfl⟩)
        · obtain ⟨b0, rfl⟩ := typ_onto c hc hs
          obtain ⟨h, hh, _⟩ := occX b0
          exact ⟨h, hh⟩
        · obtain ⟨h, hh⟩ := occFam w1 w2
          exact ⟨h, hh⟩
    rw [hR]
    exact count_family d hD
  · rw [range_card _ (fun h : {h : {h : K → ZMod 2 // seen X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => TT h.val.val)
        (fun a b => same a.val b.val)]
    have hR : Set.range (fun h : {h : {h : K → ZMod 2 // seen X h} //
        ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0} => TT h.val.val) =
        {s : Set (Multiset (Module.Dual (ZMod 2) U)) |
          (∃ l : Module.Dual (ZMod 2) U, s = {quiet l}) ∨ s = fam 0 0} := by
      ext s
      constructor
      · rintro ⟨h, rfl⟩
        dsimp only
        have hU (u : U) : h.val.val u.val = 0 := h.2 u.val u.2
        rcases classX h.val with ⟨a, ha, e⟩ | ⟨a, g1, g2, ha, hQ, e⟩
        · refine Or.inl ?_
          obtain ⟨l, hl⟩ := quiet_shape (a.comp iX) (fun u => by
            change q (a (iX u)) = 0
            rw [← ha]
            exact hU u)
          exact ⟨l, by rw [e, hl]⟩
        · refine Or.inr ?_
          rw [e]
          have hz (u : U) : (g1.comp iX) u = 0 ∧ (g2.comp iX) u = 0 := by
            have h1 := congrFun hQ (iX u)
            rw [Qm_shZ, qm_typ, ← ha] at h1
            have h2 := hU u
            change h.val.val (iX u).val = 0 at h2
            rw [h2] at h1
            change g1 (iX u) = 0 ∧ g2 (iX u) = 0
            revert h1
            generalize g1 (iX u) = s
            generalize g2 (iX u) = t
            revert s t
            decide
          have z1 : g1.comp iX = 0 := LinearMap.ext fun u => (hz u).1
          have z2 : g2.comp iX = 0 := LinearMap.ext fun u => (hz u).2
          rw [z1, z2]
      · rintro (⟨l, rfl⟩ | rfl)
        · let b : U →ₗ[ZMod 2] V := l.smulRight (pt 0)
          obtain ⟨h, hh, hv⟩ := occX b
          have hs : ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h.val u = 0 := by
            intro u hu
            rw [hv ⟨u, hu⟩]
            change q (l ⟨u, hu⟩ • pt 0) = 0
            rcases z2_cases (l ⟨u, hu⟩) with e | e
            · rw [e, zero_smul, q_zero]
            · rw [e, one_smul, pt_sing]
          exact ⟨⟨h, hs⟩, hh.trans (by rw [typ_smul l 0 b (fun _ => rfl)])⟩
        · obtain ⟨h, hf, hh⟩ := build X hXk 0
          have hs : ∀ u ∈ (X ⊓ Y : Submodule (ZMod 2) K), h u = 0 := by
            intro u hu
            have := hh ⟨u, (inf_le_left : X ⊓ Y ≤ X) hu⟩
            rw [this]
            exact q_zero
          refine ⟨⟨⟨h, hf⟩, hs⟩, ?_⟩
          have hs0 : ¬ Function.Surjective (0 : X →ₗ[ZMod 2] V) := by
            intro hs
            obtain ⟨x, hx⟩ := hs (pt 0)
            exact pt_ne 0 hx.symm
          have hq0 : Qm (typ (0 : X →ₗ[ZMod 2] V)) = fun _ => 0 := funext fun x => by
            rw [qm_typ, LinearMap.zero_apply]
            exact q_zero
          have e := TT_fam h 0 hs0 hh 0 0 (fun m' hm' => by
            rw [hq0]
            exact classify_zero m' hm')
          change TT h = fam 0 0
          rw [e]
          simp
    rw [hR]
    exact count_silent d hD

end Main2

section Main
variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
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

end PEqualNP.Outside.L_meta_60345

theorem PEqualNP.Outside.L_meta_60345 : (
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
    let seen := fun (W : Submodule F K) (h : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧ labels W h S
    ∀ X Y : Submodule F K, 2 * Module.finrank F (X ⊔ Y : Submodule F K) + 4 ≤ k →
    let U := X ⊓ Y
    let joins := fun (h g : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧ labels X h S ∧ labels Y g S
    let d := Module.finrank F U
    d+4 ≤ Module.finrank F X → d+4 ≤ Module.finrank F Y →
    let left := {h : K → F // seen X h}
    let right := {g : K → F // seen Y g}
    let tests := fun h : left => {g : right | joins h.val g.val}
    let silent := {h : left // ∀ u ∈ U, h.val u = 0}
    let n : ℕ := 2^d
    Nat.card (Set.range tests) =
      (n+1)*(n+2)*(n+3)*(n+4)/120 +
      (if 0 < d then 1 else 0) + (if 1 < d then n-1 else 0) +
      (if 2 < d then (n-1)*(n-2)/6 else 0) ∧
      Nat.card (Set.range (fun h : silent => tests h.val)) =
        n + (if 0 < d then 1 else 0)
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit labels seen X Y hk U
    joins d hX hY left right tests silent n
  have char (Z : Finset K) (h0 : (0 : K) ∉ Z) : serves basis bit Z ↔
      ∃ u l, ∀ z ∈ Z, PEqualNP.Outside.L_meta_60345.q
        (PEqualNP.Outside.L_meta_60345.detector u l z⁻¹) = 1 := by
    rw [show serves basis bit Z ↔ _ from
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z h0]
    constructor
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u (0,j)), (fun i => f (0,i)), ?_⟩
      intro z hz
      rw [PEqualNP.Outside.L_meta_60345.detector_apply]
      exact (PEqualNP.Outside.L_meta_60345.minor_iff _).mp (hh z hz)
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
      intro z hz
      apply (PEqualNP.Outside.L_meta_60345.minor_iff _).mpr
      simpa only [PEqualNP.Outside.L_meta_60345.detector_apply,
        PEqualNP.Outside.L_meta_60345.pack] using hh z hz
  exact PEqualNP.Outside.L_meta_60345.glue2 (serves basis bit) char (maximal basis bit)
    (fun _ => Iff.rfl) X Y hk labels (fun _ _ _ => Iff.rfl) seen (fun _ _ => Iff.rfl)
    joins (fun _ _ => Iff.rfl) hX hY tests (fun _ => rfl)
