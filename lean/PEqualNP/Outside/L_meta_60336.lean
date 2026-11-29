import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60336

abbrev V := Fin 4 → ZMod 2

def qf (x : V) : ZMod 2 := x 0 + x 3 + x 0 * x 3 - x 1 * x 2

abbrev detects (x : V) : Prop := qf x ≠ 0

def visible : Finset V := Finset.univ.filter (fun x => qf x ≠ 0)

theorem ten_visible : visible.card = 10 := by decide

theorem zero_blind : ¬ detects 0 := by
  unfold detects qf
  decide

set_option synthInstance.maxSize 2000 in
theorem sum_of_blind : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y →
    ¬ detects x → ¬ detects y → detects (x + y) := by
  unfold detects qf
  decide

theorem plane_hits_visible (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    detects x ∨ detects y ∨ detects (x + y) := by
  by_cases h : detects x
  · exact Or.inl h
  by_cases h' : detects y
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (sum_of_blind x y hx hy hxy h h'))

abbrev Two := Fin 2 → ZMod 2

theorem hit_kernel (p : V →ₗ[ZMod 2] Two) : ∃ v : V, detects v ∧ p v = 0 := by
  have hdim := p.finrank_range_add_finrank_ker
  have hr := (LinearMap.range p).finrank_le
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  have h2 : Module.finrank (ZMod 2) Two = 2 := by simp [Two]
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2)
    (M := LinearMap.ker p) (n := 2) (by omega)
  let w : Fin 2 → V := fun i => (v i).val
  have hw : LinearIndependent (ZMod 2) w := hv.map' _ (Submodule.ker_subtype _)
  have hxy : w 0 ≠ w 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hw.injective e)
  have hmem (i : Fin 2) : p (w i) = 0 := (v i).property
  rcases plane_hits_visible _ _ (hw.ne_zero 0) (hw.ne_zero 1) hxy with h | h | h
  · exact ⟨w 0, h, hmem 0⟩
  · exact ⟨w 1, h, hmem 1⟩
  · exact ⟨w 0+w 1, h, by simp [hmem]⟩

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by
  unfold detects qf
  decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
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

noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

def dot4 (a x : V) : ZMod 2 :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3

def form4 (a : V) : V →ₗ[ZMod 2] ZMod 2 where
  toFun := dot4 a
  map_add' x y := by simp [dot4, mul_add]; ring
  map_smul' c x := by simp [dot4]; ring

theorem hyperplane_cover : ∀ a : V, a ≠ 0 → ∃ b : V, ∃ c : V,
    ∀ v : V, dot4 a v = 0 → detects v → dot4 b v ≠ 0 ∨ dot4 c v ≠ 0 := by
  unfold detects qf dot4
  decide +kernel

theorem uniform_count {E D : Type} [AddCommGroup E] [AddCommGroup D]
    [Module (ZMod 2) E] [Module (ZMod 2) D] [Fintype E] [Fintype D] [DecidableEq D]
    (q : E →ₗ[ZMod 2] D) (hq : Function.Surjective q) (S : Finset D) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card D = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset D) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht]
  ring

theorem contain {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    (d e : E →ₗ[ZMod 2] V) (hd : Function.Surjective d)
    (hsub : ∀ x, detects (d x) → detects (e x)) : ∀ x, detects (e x) → detects (d x) := by
  classical
  letI := Fintype.ofFinite E
  by_cases he : Function.Surjective e
  · let A := Finset.univ.filter (fun x => d x ∈ visible)
    let B := Finset.univ.filter (fun x => e x ∈ visible)
    have hAB : A ⊆ B := by
      intro x hx
      simp only [A, B, visible, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hsub x hx
    have h1 := uniform_count d hd visible
    have h2 := uniform_count e he visible
    have hD : Fintype.card V = 16 := by decide
    rw [hD] at h1 h2
    have hc : B.card ≤ A.card := by
      change A.card * 16 = _ at h1
      change B.card * 16 = _ at h2
      omega
    have heq := Finset.eq_of_subset_of_card_le hAB hc
    intro x hx
    have : x ∈ B := by simpa [B, visible] using hx
    rw [← heq] at this
    simpa [A, visible] using this
  · exfalso
    have hlt : LinearMap.range e < ⊤ :=
      lt_top_iff_ne_top.mpr (fun h => he (LinearMap.range_eq_top.mp h))
    obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let a : V := fun i => l (Pi.single i 1)
    have hrep : ∀ v : V, l v = dot4 a v := by
      intro v
      have hv : v = ∑ i : Fin 4, v i • (Pi.single i 1 : V) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_four, dot4, a]
      ring
    have ha : a ≠ 0 := by
      intro h
      apply hl
      apply LinearMap.ext
      intro v
      rw [hrep, h]
      simp [dot4]
    obtain ⟨b, c, hbc⟩ := hyperplane_cover a ha
    obtain ⟨s, hs⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
    have hs' (v : V) : d (s v) = v := DFunLike.congr_fun hs v
    let p : E →ₗ[ZMod 2] Two := (LinearMap.pi ![form4 b, form4 c]).comp e
    obtain ⟨v, hv, hp⟩ := hit_kernel (p.comp s)
    have h1 : detects (e (s v)) := hsub _ (by rw [hs']; exact hv)
    have h2 : dot4 a (e (s v)) = 0 := by
      rw [← hrep]
      exact LinearMap.mem_ker.mp (hle (LinearMap.mem_range_self e (s v)))
    rcases hbc _ h2 h1 with h | h
    · exact h (congrFun hp 0)
    · exact h (congrFun hp 1)

def phi : V →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v := ![v 0 + v 3 + v 1 + v 2, v 0 + v 1 + v 2, v 3 + v 1 + v 2, v 2, v 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

def psi : (Fin 5 → ZMod 2) →ₗ[ZMod 2] V where
  toFun x := ![x 1 + x 3 + x 4, x 4, x 3, x 2 + x 3 + x 4]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

def sgn (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

theorem sgn_add : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b := by decide

theorem phi_sum : ∀ v : V, ∑ i, phi v i = 0 := by decide

theorem phi_psi : ∀ x : Fin 5 → ZMod 2, ∑ i, x i = 0 → phi (psi x) = x := by decide

theorem weight_of : ∀ v w : V, qf v = qf w → (v = 0 ↔ w = 0) →
    ∑ i, sgn (phi v i) = ∑ i, sgn (phi w i) := by
  unfold qf
  decide +kernel

theorem of_weight : ∀ v w : V, ∑ i, sgn (phi v i) = ∑ i, sgn (phi w i) → qf v = qf w := by
  unfold qf
  decide +kernel

theorem char_sum {I : Type} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I]
    (l : I →ₗ[ZMod 2] ZMod 2) (hl : l ≠ 0) : ∑ u, sgn (l u) = 0 := by
  have : ∃ u0, l u0 ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨u0, h0⟩ := this
  have h1 : l u0 = 1 := by
    have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    exact this _ h0
  have h := Equiv.sum_comp (Equiv.addRight u0) (fun u => sgn (l u))
  have hn : ∀ u, sgn (l (Equiv.addRight u0 u)) = - sgn (l u) := by
    intro u
    rw [Equiv.coe_addRight, map_add, sgn_add, h1]
    simp [sgn]
  simp only [hn, Finset.sum_neg_distrib] at h
  omega

theorem align {I : Type} [AddCommGroup I] [Module (ZMod 2) I] [Finite I]
    (A B : Fin 5 → (I →ₗ[ZMod 2] ZMod 2))
    (h : ∀ u, ∑ i, sgn (A i u) = ∑ i, sgn (B i u)) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, B (π i) = A i := by
  classical
  letI := Fintype.ofFinite I
  have count (C : Fin 5 → (I →ₗ[ZMod 2] ZMod 2)) (x : I →ₗ[ZMod 2] ZMod 2) :
      ∑ u, sgn (x u) * ∑ i, sgn (C i u) =
        (Fintype.card {i // C i = x} : ℤ) * Fintype.card I := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ u, sgn (x u) * sgn (C i u) = if C i = x then (Fintype.card I : ℤ) else 0 := by
      intro i
      simp only [← sgn_add]
      split_ifs with hi
      · have : ∀ u, sgn (x u + C i u) = 1 := by
          intro u
          rw [hi]
          have : ∀ t : ZMod 2, sgn (t + t) = 1 := by decide
          exact this _
        simp [this]
      · have hne : x + C i ≠ 0 := by
          intro e
          apply hi
          ext u
          have hu := DFunLike.congr_fun e u
          have : ∀ s t : ZMod 2, s + t = 0 → t = s := by decide
          exact this _ _ hu
        exact char_sum (x + C i) hne
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype]
  have hc : ∀ x, Fintype.card {i // A i = x} = Fintype.card {i // B i = x} := by
    intro x
    have h1 := count A x
    have h2 := count B x
    simp only [h] at h1
    rw [h1] at h2
    have hpos : (Fintype.card I : ℤ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := I)).ne'
    exact_mod_cast mul_right_cancel₀ hpos h2
  let e := fun x => Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

theorem solve {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) {ι : Type} (E : ι → K)
    (hE : LinearIndependent (ZMod 2) E) (val : ι → ZMod 2) :
    ∃ s : K, ∀ i, bit (s * E i) = val i := by
  let Φ : K →ₗ[ZMod 2] Module.Dual (ZMod 2) K :=
    { toFun := fun s => bit.comp (LinearMap.mulLeft (ZMod 2) s)
      map_add' := by
        intro x y
        ext z
        simp [add_mul]
      map_smul' := by
        intro c x
        ext z
        simp }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    apply hbit
    ext y
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (x⁻¹ * y)
    change bit (x * (x⁻¹ * y)) = 0 at h
    rwa [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at h
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := K)).symm).mp hinj
  let b := Module.Basis.span hE
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (b.constr (ZMod 2) val)
  obtain ⟨s, hs⟩ := hsurj l
  refine ⟨s, fun i => ?_⟩
  have h1 := DFunLike.congr_fun hs (E i)
  change bit (s * E i) = l (E i) at h1
  have h2 := DFunLike.congr_fun hl (b i)
  rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply] at h2
  have h3 : (b i : K) = E i := congrArg Subtype.val (Module.Basis.span_apply hE i)
  rw [h3] at h2
  rw [h1, h2]

theorem interpolate {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) (W : Submodule (ZMod 2) K)
    (hW : 2 * Module.finrank (ZMod 2) W + 4 ≤ Module.finrank (ZMod 2) K)
    (c : W →ₗ[ZMod 2] V) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ x : W, detector u f x.val = c x := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let e := Module.finBasis (ZMod 2) W
  have ht : ∃ t : K, ∀ x y : W, x.val + t * y.val = 0 → y = 0 := by
    let bad : Finset K := (Finset.univ : Finset (W × W)).image (fun p => p.1.val * p.2.val⁻¹)
    have hK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    have hWc : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    have hlt : bad.card < Fintype.card K := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_prod, hWc, hK, ← pow_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have : ∃ t : K, t ∉ bad := by
      by_contra! h
      have : bad = Finset.univ := Finset.eq_univ_of_forall h
      rw [this, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, ht⟩ := this
    refine ⟨t, fun x y h => ?_⟩
    by_contra hy
    have hy' : y.val ≠ 0 := fun z => hy (Subtype.ext z)
    apply ht
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, ?_⟩
    have hx : x.val = t * y.val := by
      have h2 : t * y.val + t * y.val = 0 := by
        have h0 : (1 + 1 : ZMod 2) • (t * y.val) = 0 := by
          rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
        simpa [add_smul] using h0
      exact add_right_cancel (h.trans h2.symm)
    change x.val * y.val⁻¹ = t
    rw [hx, mul_inv_cancel_right₀ hy']
  obtain ⟨t, ht⟩ := ht
  let E : Fin (Module.finrank (ZMod 2) W) ⊕ Fin (Module.finrank (ZMod 2) W) → K :=
    Sum.elim (fun i => (e i).val) (fun i => t * (e i).val)
  have hE : LinearIndependent (ZMod 2) E := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x : W := ∑ i, g (Sum.inl i) • e i
    let y : W := ∑ i, g (Sum.inr i) • e i
    have hxy : x.val + t * y.val = 0 := by
      rw [← hg, Fintype.sum_sum_type]
      simp only [x, y, E, Sum.elim_inl, Sum.elim_inr, Submodule.coe_sum, Submodule.coe_smul,
        Finset.mul_sum, mul_smul_comm]
    have hy : y = 0 := ht x y hxy
    have hx : x = 0 := by
      apply Subtype.ext
      rw [hy] at hxy
      simpa using hxy
    have li := Fintype.linearIndependent_iff.mp e.linearIndependent
    rintro (i | i)
    · exact li (fun i => g (Sum.inl i)) hx i
    · exact li (fun i => g (Sum.inr i)) hy i
  obtain ⟨s0, h0⟩ := solve bit hbit E hE
    (Sum.elim (fun i => c (e i) 0) (fun i => c (e i) 1))
  obtain ⟨s1, h1⟩ := solve bit hbit E hE
    (Sum.elim (fun i => c (e i) 2) (fun i => c (e i) 3))
  refine ⟨![1, t], ![bit.comp (LinearMap.mulLeft (ZMod 2) s0),
    bit.comp (LinearMap.mulLeft (ZMod 2) s1)], ?_⟩
  have heq : (detector ![1, t] ![bit.comp (LinearMap.mulLeft (ZMod 2) s0),
      bit.comp (LinearMap.mulLeft (ZMod 2) s1)]).comp W.subtype = c := by
    apply e.ext
    intro i
    have a0 : bit (s0 * (e i).val) = c (e i) 0 := h0 (Sum.inl i)
    have a1 : bit (s0 * (t * (e i).val)) = c (e i) 1 := h0 (Sum.inr i)
    have a2 : bit (s1 * (e i).val) = c (e i) 2 := h1 (Sum.inl i)
    have a3 : bit (s1 * (t * (e i).val)) = c (e i) 3 := h1 (Sum.inr i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, detector_apply]
    ext j
    fin_cases j
    · change bit (s0 * ((e i).val * 1)) = c (e i) 0
      rw [mul_one, a0]
    · change bit (s0 * ((e i).val * t)) = c (e i) 1
      rw [mul_comm (e i).val, a1]
    · change bit (s1 * ((e i).val * 1)) = c (e i) 2
      rw [mul_one, a2]
    · change bit (s1 * ((e i).val * t)) = c (e i) 3
      rw [mul_comm (e i).val, a3]
  exact fun x => DFunLike.congr_fun heq x

def bf (z w : V) : ZMod 2 := qf (z + w) + qf z + qf w

theorem bf_nondeg : ∀ z : V, (∀ w : V, bf z w = 0) → z = 0 := by
  unfold bf qf
  decide

theorem bf_zero : ∀ w : V, bf 0 w = 0 := by
  unfold bf qf
  decide

theorem zmod_eq : ∀ a b : ZMod 2, (a = 1 ↔ b ≠ 0) ↔ a = b := by decide

theorem full_surj {K : Type} [Field K] [Algebra (ZMod 2) K] (W : Submodule (ZMod 2) K)
    (h : K → ZMod 2) (d : K →ₗ[ZMod 2] V) (hd : ∀ w ∈ W, h w = qf (d w))
    (hc : Nat.card (Set.range (fun u : W => fun v : W =>
      h (u.val + v.val) + h u.val + h v.val)) = 16) :
    ∀ z : V, ∃ x ∈ W, d x = z := by
  classical
  have heq : (fun u : W => fun v : W => h (u.val + v.val) + h u.val + h v.val) =
      (fun z : V => fun v : W => bf z (d v.val)) ∘ (fun u : W => d u.val) := by
    funext u v
    simp only [Function.comp, bf, ← map_add]
    rw [hd _ (W.add_mem u.2 v.2), hd _ u.2, hd _ v.2]
  rw [heq, Set.range_comp, Nat.card_coe_set_eq] at hc
  have h1 := Set.ncard_image_le (f := fun z : V => fun v : W => bf z (d v.val))
    (s := Set.range (fun u : W => d u.val)) (Set.toFinite _)
  rw [hc] at h1
  have h2 : Set.range (fun u : W => d u.val) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    have : Fintype.card V = 16 := by decide
    omega
  intro z
  have : z ∈ Set.range (fun u : W => d u.val) := by
    rw [h2]
    trivial
  obtain ⟨x, hx⟩ := this
  exact ⟨x.val, x.2, hx⟩

theorem core {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (bit : K →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (Sv : Finset K → Prop)
    (hchar : ∀ Z : Finset K, (0 : K) ∉ Z → (Sv Z ↔
      ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ Z, detects (detector u f z⁻¹)))
    (Mx : Finset K → Prop)
    (hMx : ∀ Z, Mx Z ↔ ((0 : K) ∉ Z ∧ Sv Z ∧ ∀ z : K, z ≠ 0 → z ∉ Z → ¬ Sv (insert z Z)))
    (X Y : Submodule (ZMod 2) K)
    (hXY : 2 * Module.finrank (ZMod 2) (X ⊔ Y : Submodule (ZMod 2) K) + 4 ≤
      Module.finrank (ZMod 2) K)
    (h g : K → ZMod 2)
    (hS : ∃ S : Finset K, Mx S ∧ ∀ w ∈ X, h w = 1 ↔ w⁻¹ ∈ S)
    (hc : Nat.card (Set.range (fun u : X => fun v : X =>
      h (u.val + v.val) + h u.val + h v.val)) = 16)
    (gS : ∃ S : Finset K, Mx S ∧ ∀ w ∈ Y, g w = 1 ↔ w⁻¹ ∈ S)
    (gc : Nat.card (Set.range (fun u : Y => fun v : Y =>
      g (u.val + v.val) + g u.val + g v.val)) = 16) :
    (∃ S : Finset K, Mx S ∧ (∀ w ∈ X, h w = 1 ↔ w⁻¹ ∈ S) ∧ (∀ w ∈ Y, g w = 1 ↔ w⁻¹ ∈ S)) ↔
      ∀ u ∈ X ⊓ Y, h u = g u ∧
        ((∀ x ∈ X, h (u + x) + h u + h x = 0) ↔ (∀ y ∈ Y, g (u + y) + g u + g y = 0)) := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let supp : (K →ₗ[ZMod 2] V) → Finset K := fun d =>
    Finset.univ.filter (fun z => z ≠ 0 ∧ detects (d z⁻¹))
  have mem_supp (d : K →ₗ[ZMod 2] V) (z : K) : z ∈ supp d ↔ z ≠ 0 ∧ detects (d z⁻¹) := by
    simp [supp]
  have inv_supp (d : K →ₗ[ZMod 2] V) (w : K) : w⁻¹ ∈ supp d ↔ detects (d w) := by
    rw [mem_supp, inv_inv]
    constructor
    · exact fun h => h.2
    · intro hw
      refine ⟨fun e => ?_, hw⟩
      rw [inv_eq_zero.mp e, map_zero] at hw
      exact zero_blind hw
  have h0supp (d : K →ₗ[ZMod 2] V) : (0 : K) ∉ supp d := by
    rw [mem_supp]
    exact fun h => h.1 rfl
  have labels_iff (d : K →ₗ[ZMod 2] V) (W : Submodule (ZMod 2) K) (l : K → ZMod 2) :
      (∀ w ∈ W, l w = 1 ↔ w⁻¹ ∈ supp d) ↔ ∀ w ∈ W, l w = qf (d w) := by
    refine forall₂_congr fun w _ => ?_
    rw [inv_supp]
    exact zmod_eq _ _
  have max_form (S : Finset K) (hm : Mx S) :
      ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)), S = supp (detector u f) := by
    obtain ⟨h0, hs, hmax⟩ := (hMx S).mp hm
    obtain ⟨u, f, hh⟩ := (hchar S h0).mp hs
    refine ⟨u, f, ?_⟩
    have hsub : S ⊆ supp (detector u f) := by
      intro z hz
      exact (mem_supp _ _).mpr ⟨fun e => h0 (e ▸ hz), hh z hz⟩
    refine Finset.Subset.antisymm hsub (fun z hz => ?_)
    by_contra hn
    have hz' := (mem_supp _ _).mp hz
    apply hmax z hz'.1 hn
    have h0' : (0 : K) ∉ insert z S := by
      rw [Finset.mem_insert]
      rintro (e | e)
      · exact hz'.1 e.symm
      · exact h0 e
    refine (hchar _ h0').mpr ⟨u, f, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hz'.2
    · exact hh w hw
  have max_surj (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
      (hsur : Function.Surjective (detector u f)) : Mx (supp (detector u f)) := by
    refine (hMx _).mpr ⟨h0supp _, ?_, ?_⟩
    · exact (hchar _ (h0supp _)).mpr ⟨u, f, fun z hz => ((mem_supp _ _).mp hz).2⟩
    · intro z hz hn hs
      have h0' : (0 : K) ∉ insert z (supp (detector u f)) := by
        rw [Finset.mem_insert]
        rintro (e | e)
        · exact hz e.symm
        · exact h0supp _ e
      obtain ⟨u', f', hh⟩ := (hchar _ h0').mp hs
      have hsub : ∀ x, detects (detector u f x) → detects (detector u' f' x) := by
        intro x hx
        have := hh x⁻¹ (Finset.mem_insert_of_mem ((inv_supp _ _).mpr hx))
        rwa [inv_inv] at this
      have := contain _ _ hsur hsub z⁻¹ (hh z (Finset.mem_insert_self _ _))
      exact hn ((mem_supp _ _).mpr ⟨hz, this⟩)
  have radical (d : K →ₗ[ZMod 2] V) (W : Submodule (ZMod 2) K) (l : K → ZMod 2)
      (hl : ∀ w ∈ W, l w = qf (d w)) (hsur : ∀ z : V, ∃ x ∈ W, d x = z)
      (u : K) (hu : u ∈ W) : (∀ x ∈ W, l (u + x) + l u + l x = 0) ↔ d u = 0 := by
    have key : ∀ x ∈ W, l (u + x) + l u + l x = bf (d u) (d x) := by
      intro x hx
      rw [hl _ (W.add_mem hu hx), hl _ hu, hl _ hx, map_add]
      rfl
    constructor
    · intro hh
      apply bf_nondeg
      intro w
      obtain ⟨x, hx, rfl⟩ := hsur w
      rw [← key x hx]
      exact hh x hx
    · intro h0 x hx
      rw [key x hx, h0, bf_zero]
  constructor
  · rintro ⟨S, hm, hX, hY⟩ u hu
    obtain ⟨v, f, rfl⟩ := max_form S hm
    have hX' := (labels_iff _ _ _).mp hX
    have hY' := (labels_iff _ _ _).mp hY
    have hu' := Submodule.mem_inf.mp hu
    refine ⟨(hX' u hu'.1).trans (hY' u hu'.2).symm, ?_⟩
    rw [radical _ X h hX' (full_surj X h _ hX' hc) u hu'.1,
      radical _ Y g hY' (full_surj Y g _ hY' gc) u hu'.2]
  · intro hcond
    obtain ⟨S, hm, hX⟩ := hS
    obtain ⟨T, tm, hY⟩ := gS
    obtain ⟨v, f, rfl⟩ := max_form S hm
    obtain ⟨v', f', rfl⟩ := max_form T tm
    have hX' := (labels_iff _ _ _).mp hX
    have hY' := (labels_iff _ _ _).mp hY
    have sX := full_surj X h _ hX' hc
    have sY := full_surj Y g _ hY' gc
    let a : X →ₗ[ZMod 2] V := (detector v f).comp X.subtype
    let b : Y →ₗ[ZMod 2] V := (detector v' f').comp Y.subtype
    let I : Submodule (ZMod 2) K := X ⊓ Y
    let aI : I →ₗ[ZMod 2] V := (detector v f).comp I.subtype
    let bI : I →ₗ[ZMod 2] V := (detector v' f').comp I.subtype
    obtain ⟨π, hπ⟩ := align (fun i => (LinearMap.proj i).comp (phi.comp aI))
      (fun i => (LinearMap.proj i).comp (phi.comp bI)) (by
        intro u
        have hu := Submodule.mem_inf.mp u.2
        obtain ⟨hv, hr⟩ := hcond u.val u.2
        change ∑ i, sgn (phi (detector v f u.val) i) = ∑ i, sgn (phi (detector v' f' u.val) i)
        apply weight_of
        · rw [← hX' _ hu.1, ← hY' _ hu.2, hv]
        · rw [← radical _ X h hX' sX u.val hu.1, ← radical _ Y g hY' sY u.val hu.2]
          exact hr)
    let σ : V →ₗ[ZMod 2] V := psi.comp ((LinearMap.funLeft (ZMod 2) (ZMod 2) π).comp phi)
    have hσ (z : V) : phi (σ z) = fun i => phi z (π i) := by
      change phi (psi (fun i => phi z (π i))) = _
      apply phi_psi
      rw [Equiv.sum_comp π (fun i => phi z i), phi_sum]
    have hσq (z : V) : qf (σ z) = qf z := by
      apply of_weight
      rw [hσ]
      exact Equiv.sum_comp π (fun i => sgn (phi z i))
    have hphi : Function.Injective phi := by
      have : ∀ z : V, psi (phi z) = z := by decide
      exact Function.LeftInverse.injective this
    have agree : ∀ u : K, u ∈ X → u ∈ Y → detector v f u = σ (detector v' f' u) := by
      intro u h1 h2
      apply hphi
      rw [hσ]
      funext i
      have := DFunLike.congr_fun (hπ i) ⟨u, Submodule.mem_inf.mpr ⟨h1, h2⟩⟩
      exact this.symm
    let pa : K →ₗ.[ZMod 2] V := ⟨X, a⟩
    let pb : K →ₗ.[ZMod 2] V := ⟨Y, σ.comp b⟩
    have compat : ∀ (x : pa.domain) (y : pb.domain), (x : K) = y → pa x = pb y := by
      intro x y e
      have hx : (x : K) ∈ Y := by
        rw [e]
        exact y.2
      have := agree x.val x.2 hx
      change detector v f x.val = σ (detector v' f' y.val)
      rw [this]
      exact congrArg (fun t => σ (detector v' f' t)) e
    let c : (X ⊔ Y : Submodule (ZMod 2) K) →ₗ[ZMod 2] V := (pa.sup pb compat).toFun
    obtain ⟨u, l, hul⟩ := interpolate bit hbit (X ⊔ Y) hXY c
    have onX : ∀ w ∈ X, detector u l w = detector v f w := by
      intro w hw
      have hw' : w ∈ X ⊔ Y := Submodule.mem_sup_left hw
      rw [hul ⟨w, hw'⟩]
      have := LinearPMap.sup_apply compat ⟨w, hw⟩ (0 : pb.domain) ⟨w, hw'⟩ (by simp)
      rw [LinearPMap.map_zero, add_zero] at this
      exact this
    have onY : ∀ w ∈ Y, detector u l w = σ (detector v' f' w) := by
      intro w hw
      have hw' : w ∈ X ⊔ Y := Submodule.mem_sup_right hw
      rw [hul ⟨w, hw'⟩]
      have := LinearPMap.sup_apply compat (0 : pa.domain) ⟨w, hw⟩ ⟨w, hw'⟩ (by simp)
      rw [LinearPMap.map_zero, zero_add] at this
      exact this
    have hsur : Function.Surjective (detector u l) := by
      intro z
      obtain ⟨x, hx, e⟩ := sX z
      exact ⟨x, (onX x hx).trans e⟩
    refine ⟨supp (detector u l), max_surj u l hsur, ?_, ?_⟩
    · apply (labels_iff _ _ _).mpr
      intro w hw
      rw [onX w hw]
      exact hX' w hw
    · apply (labels_iff _ _ _).mpr
      intro w hw
      rw [onY w hw, hσq]
      exact hY' w hw

end PEqualNP.Outside.L_meta_60336

theorem PEqualNP.Outside.L_meta_60336 : (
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
    ∀ h g : K → F, full X h → full Y g →
      (joins h g ↔ ∀ u ∈ X ⊓ Y, h u = g u ∧
        ((∀ x ∈ X, polar h u x = 0) ↔ (∀ y ∈ Y, polar g u y = 0)))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit X Y hXY
    labels polar full joins h g hh hg
  have characterization (Z : Finset K) (h0 : (0 : K) ∉ Z) : serves basis bit Z ↔
      ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ Z, PEqualNP.Outside.L_meta_60336.detects
          (PEqualNP.Outside.L_meta_60336.detector u f z⁻¹) := by
    rw [show serves basis bit Z ↔ _ from
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z h0]
    constructor
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u (0,j)), (fun i => f (0,i)), ?_⟩
      intro z hz
      rw [PEqualNP.Outside.L_meta_60336.detector_apply]
      exact (PEqualNP.Outside.L_meta_60336.minor_iff _).mp (hh z hz)
    · rintro ⟨u, f, hh⟩
      refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
      intro z hz
      apply (PEqualNP.Outside.L_meta_60336.minor_iff _).mpr
      simpa only [PEqualNP.Outside.L_meta_60336.detector_apply,
        PEqualNP.Outside.L_meta_60336.pack] using hh z hz
  exact PEqualNP.Outside.L_meta_60336.core bit hbit (serves basis bit) characterization
    (maximal basis bit) (fun _ => Iff.rfl) X Y hXY h g hh.1 hh.2 hg.1 hg.2
