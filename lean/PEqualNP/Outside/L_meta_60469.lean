import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60469_aux

open Classical

section FiniteQ

abbrev F4 := Fin 4 → ZMod 2

def Q (x : F4) : ZMod 2 :=
  x 0 + x 3 + x 0 * x 3 + x 1 * x 2

def u1 : F4 := ![0, 0, 0, 1]
def u2 : F4 := ![1, 0, 0, 1]
def u3 : F4 := ![0, 1, 0, 1]
def u4 : F4 := ![0, 0, 1, 1]
def uF : F4 := ![1, 0, 0, 0]
def uT : F4 := ![0, 1, 0, 0]
def v0 : F4 := ![1, 0, 0, 0]

def S1Q : Finset F4 := Finset.univ.filter (fun x : F4 => Q x = 1)
def U4 : Finset F4 := {u1, u2, u3, u4}

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma card_S1Q : S1Q.card = 10 := by decide

lemma card_U4 : U4.card = 4 := by decide

lemma u4_ne_zero : ∀ u ∈ U4, u ≠ 0 := by decide

lemma uF_ne_zero : uF ≠ 0 := by decide

lemma uT_ne_zero : uT ≠ 0 := by decide

lemma uF_ne_uT : uF ≠ uT := by decide

lemma uF_not_mem_U4 : uF ∉ U4 := by decide

lemma uT_not_mem_U4 : uT ∉ U4 := by decide

lemma S1Q_ne_zero : ∀ x ∈ S1Q, x ≠ 0 := by decide

lemma Q_zero : Q 0 = 0 := by decide

lemma Q_v0 : Q v0 = 1 := by decide

lemma Q_smul_v0 (c : ZMod 2) : Q (c • v0) = c := by
  revert c; decide

lemma Q_pin_complete (c : ZMod 2) :
    (∀ u ∈ U4, Q (c • v0 + u) = 1) ∧
    Q (c • v0 + if c ≠ 0 then uT else uF) = 1 := by
  revert c; decide

lemma Q_pin_sound (y : F4) (c : ZMod 2)
    (h4 : ∀ u ∈ U4, Q (y + u) = 1)
    (hp : Q (y + if c ≠ 0 then uT else uF) = 1) :
    y = c • v0 := by
  revert y c
  decide

lemma coset_hits_S1Q (v : F4) (hv0 : v ≠ 0) (hvQ : Q v = 0) (x : F4) (hx0 : x ≠ 0) (hxv : x ≠ v) :
    Q x = 1 ∨ Q (x + v) = 1 := by
  revert v x
  decide

lemma hyperplane_S1Q_le_six (c : F4) (hc : c ≠ 0) :
    (Finset.univ.filter (fun y : F4 => (∑ i : Fin 4, c i * y i) = 0 ∧ Q y = 1)).card ≤ 6 := by
  revert c
  decide

lemma linear_preserves_S1Q_bij (M : F4 →ₗ[ZMod 2] F4)
    (hM : ∀ x : F4, Q x = 1 → Q (M x) = 1) :
    Function.Bijective M ∧ ∀ x : F4, Q (M x) = Q x := by
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvQ : Q v = 0 := by
      rcases zmod2_cases (Q v) with h0 | h1
      · exact h0
      · exfalso
        have := hM v h1
        rw [hv, Q_zero] at this
        exact absurd this (by decide)
    have hker : ∀ x : F4, M x = 0 ↔ x = 0 ∨ x = v := by
      intro x
      constructor
      · intro hMx
        by_contra hne
        push_neg at hne
        rcases coset_hits_S1Q v hv0 hvQ x hne.1 hne.2 with h1 | h2
        · have := hM x h1
          rw [hMx, Q_zero] at this
          exact absurd this (by decide)
        · have := hM (x + v) h2
          rw [map_add, hMx, hv, add_zero, Q_zero] at this
          exact absurd this (by decide)
      · rintro (rfl | rfl)
        · exact map_zero M
        · exact hv
    have hrange_lt : LinearMap.range M ≠ ⊤ := by
      intro htop
      have hsurj : Function.Surjective M := LinearMap.range_eq_top.mp htop
      have hbij : Function.Bijective M := Finite.surjective_iff_bijective.mp hsurj
      exact hv0 (hbij.1 (hv.trans (map_zero M).symm))
    have hdual : ∃ c : F4, c ≠ 0 ∧ ∀ x : F4, (∑ i : Fin 4, c i * (M x) i) = 0 := by
      obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range M)
      have hNne : N ≠ ⊥ := by
        intro hbot
        have : LinearMap.range M = ⊤ := by
          rw [← hN.sup_eq_top, hbot, sup_bot_eq]
        exact hrange_lt this
      have hNpos : 0 < Module.finrank (ZMod 2) N := by
        by_contra h0
        have h0' : Module.finrank (ZMod 2) N = 0 := by omega
        exact hNne (Submodule.finrank_eq_zero.mp h0')
      let bN : Module.Basis (Fin (Module.finrank (ZMod 2) N)) (ZMod 2) N := Module.finBasis (ZMod 2) N
      let idx0 : Fin (Module.finrank (ZMod 2) N) := ⟨0, hNpos⟩
      let ψ : N →ₗ[ZMod 2] ZMod 2 := bN.coord idx0
      have hψw : ψ (bN idx0) ≠ 0 := by
        simp [ψ]
      let eRN : (LinearMap.range M × N) ≃ₗ[ZMod 2] F4 :=
        Submodule.prodEquivOfIsCompl (LinearMap.range M) N hN
      let projN : F4 →ₗ[ZMod 2] N :=
        (LinearMap.snd (ZMod 2) (LinearMap.range M) N).comp eRN.symm.toLinearMap
      let φ : F4 →ₗ[ZMod 2] ZMod 2 := ψ.comp projN
      let c : F4 := fun i => φ (Pi.single i 1)
      refine ⟨c, ?_, ?_⟩
      · intro hc0
        have hφ0 : φ = 0 := by
          apply LinearMap.ext
          intro x
          have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : ZMod 2) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hx, map_sum]
          simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
          apply Finset.sum_eq_zero
          intro i _
          have : c i = 0 := congrFun hc0 i
          simp [c, this]
        have hφw : φ (bN idx0 : F4) ≠ 0 := by
          have he : eRN (0, bN idx0) = (bN idx0 : F4) := by
            change (0 : F4) + (bN idx0 : F4) = (bN idx0 : F4)
            exact zero_add _
          have hpr : projN (bN idx0 : F4) = bN idx0 := by
            dsimp only [projN]
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he,
              LinearEquiv.symm_apply_apply, LinearMap.snd_apply]
          dsimp only [φ]
          rw [LinearMap.comp_apply, hpr]
          exact hψw
        rw [hφ0] at hφw
        exact hφw rfl
      · intro x
        have hMx : M x = ∑ i : Fin 4, (M x) i • Pi.single i (1 : ZMod 2) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hφMx : φ (M x) = 0 := by
          have he : eRN (⟨M x, LinearMap.mem_range_self M x⟩, 0) = M x := by
            change M x + 0 = M x
            exact add_zero _
          have hpr : projN (M x) = 0 := by
            dsimp only [projN]
            rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he,
              LinearEquiv.symm_apply_apply, LinearMap.snd_apply]
          dsimp only [φ]
          rw [LinearMap.comp_apply, hpr, map_zero]
        rw [hMx, map_sum] at hφMx
        simp only [map_smul, smul_eq_mul] at hφMx
        simpa [c, mul_comm] using hφMx
    obtain ⟨c, hc0, hcM⟩ := hdual
    have himg_card : (Finset.univ.image M).card = 8 := by
      have hfib : ∑ y ∈ Finset.univ.image M, (Finset.univ.filter (fun x : F4 => M x = y)).card = 16 := by
        rw [← Finset.card_biUnion]
        · have hun : (Finset.univ.image M).biUnion (fun y => Finset.univ.filter (fun x : F4 => M x = y)) =
              (Finset.univ : Finset F4) := by
            ext x; simp
          rw [hun]; decide
        · intro y1 _ y2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have heach : ∀ y ∈ Finset.univ.image M, (Finset.univ.filter (fun x : F4 => M x = y)).card = 2 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x0, _, rfl⟩
        have heq : Finset.univ.filter (fun x : F4 => M x = M x0) = {x0, x0 + v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          have hsub : M x = M x0 ↔ M (x - x0) = 0 := by rw [map_sub, sub_eq_zero]
          rw [hsub, hker]
          constructor
          · rintro (h0 | hv')
            · left; exact sub_eq_zero.mp h0
            · right; rw [← hv']; abel
          · rintro (rfl | rfl)
            · left; simp
            · right; simp
        rw [heq, Finset.card_pair]
        intro heq'
        have : v = 0 := by simpa using (congrArg (fun z => z - x0) heq').symm
        exact hv0 this
      have hsum : ∑ y ∈ Finset.univ.image M, (Finset.univ.filter (fun x : F4 => M x = y)).card =
          (Finset.univ.image M).card * 2 := by
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      omega
    have hsub : (Finset.univ.image M).erase 0 ⊆
        Finset.univ.filter (fun y : F4 => (∑ i : Fin 4, c i * y i) = 0 ∧ Q y = 1) := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hy0, hyim⟩
      rcases Finset.mem_image.mp hyim with ⟨x, _, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hcM x, ?_⟩
      have hx0 : x ≠ 0 := by intro h; subst h; exact hy0 (map_zero M)
      have hxv : x ≠ v := by intro h; subst h; exact hy0 hv
      rcases coset_hits_S1Q v hv0 hvQ x hx0 hxv with h1 | h2
      · exact hM x h1
      · have := hM (x + v) h2
        rwa [map_add, hv, add_zero] at this
    have h0mem : (0 : F4) ∈ Finset.univ.image M := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, map_zero M⟩
    have her : ((Finset.univ.image M).erase 0).card = 7 := by
      have := Finset.card_erase_add_one h0mem
      omega
    have hle6 := hyperplane_S1Q_le_six c hc0
    have hle := Finset.card_le_card hsub
    omega
  have hbij : Function.Bijective M := Finite.injective_iff_bijective.mp hinj
  refine ⟨hbij, fun x => ?_⟩
  have himg_eq : S1Q.image M = S1Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM z (Finset.mem_filter.mp hz).2⟩
    · rw [Finset.card_image_of_injective S1Q hinj]
  rcases zmod2_cases (Q x) with hx0 | hx1
  · rw [hx0]
    rcases zmod2_cases (Q (M x)) with hM0 | hM1
    · exact hM0
    · exfalso
      have hmem : M x ∈ S1Q.image M := by rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1⟩
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hMz⟩
      have hzx : z = x := hinj hMz
      have := (Finset.mem_filter.mp hz).2
      rw [hzx, hx0] at this
      exact absurd this (by decide)
  · rw [hx1, hM x hx1]

lemma det_sum_eq_Q (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    Q ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] = 1 := by
  let a := H (0, 0) (0, 0)
  let b := H (0, 0) (0, 1)
  let c := H (0, 1) (0, 0)
  let d := H (0, 1) (0, 1)
  have hH : H = fun i j =>
      if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1; fin_cases j1; fin_cases i2 <;> fin_cases j2 <;> rfl
  rw [hH]
  suffices h : ∀ a b c d : ZMod 2,
      (∃ U : Finset (Fin 1), U.Nonempty ∧
        (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
          (fun J => J.image Prod.fst = U)),
          Matrix.det (Matrix.submatrix
            (fun (i j : Fin 1 × Fin 2) =>
              if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d))
            (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
      Q ![a, b, c, d] = 1 by
    simpa [a, b, c, d] using h a b c d
  decide

end FiniteQ

section Gadget

lemma add_self_K {K : Type} [Field K] [Algebra (ZMod 2) K] (x : K) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  simpa [two_smul] using h

lemma exists_disjoint_mul {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (W : Submodule (ZMod 2) K) (hdim : 2 * Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) K) :
    ∃ α : K, α ≠ 0 ∧ ∀ w1 ∈ W, ∀ w2 ∈ W, w1 + α * w2 = 0 → w1 = 0 ∧ w2 = 0 := by
  haveI : Finite K := Module.finite_of_finite (ZMod 2)
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype W := Fintype.ofFinite W
  let W0 : Finset K := (Finset.univ : Finset W).image Subtype.val |>.erase 0
  let bad : Finset K := insert 0 (W0.biUnion (fun w1 => W0.image (fun w2 => w1 * w2⁻¹)))
  have hW_card : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    simpa using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
  have hK_card : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  have hW0_card : W0.card = 2 ^ Module.finrank (ZMod 2) W - 1 := by
    have h0mem : (0 : K) ∈ (Finset.univ : Finset W).image Subtype.val :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    have himg : ((Finset.univ : Finset W).image Subtype.val).card = Fintype.card W := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    have her := Finset.card_erase_add_one h0mem
    dsimp only [W0]
    omega
  have hbad_le : bad.card ≤ 1 + W0.card * W0.card := by
    calc bad.card
        ≤ (W0.biUnion (fun w1 => W0.image (fun w2 => w1 * w2⁻¹))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ w1 ∈ W0, (W0.image (fun w2 => w1 * w2⁻¹)).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _w1 ∈ W0, W0.card) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)) 1
      _ = 1 + W0.card * W0.card := by simp; ring
  have hlt : bad.card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hK_card]
    set d := Module.finrank (ZMod 2) W
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow : 2 ^ (2 * d) ≤ 2 ^ Module.finrank (ZMod 2) K :=
      Nat.pow_le_pow_right (by omega) hdim
    by_cases hd0 : d = 0
    · rw [hd0] at hW0_card
      have hbad1 : bad.card ≤ 1 := by rw [hW0_card] at hbad_le; simpa using hbad_le
      have hK_ge2 : 2 ≤ 2 ^ Module.finrank (ZMod 2) K := by
        have hpos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos
        simpa using this
      omega
    · have hge2 : 2 ≤ 2 ^ d := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ d)
        simpa using this
      have hsq2 : 1 + (2 ^ d - 1) * (2 ^ d - 1) < 2 ^ (2 * d) := by
        have h2d : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, Nat.pow_add]
        rw [h2d]
        zify [h1]
        nlinarith
      rw [hW0_card] at hbad_le
      omega
  obtain ⟨α, _, hα_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hα0 : α ≠ 0 := fun h => hα_not (h ▸ Finset.mem_insert_self 0 _)
  refine ⟨α, hα0, ?_⟩
  intro w1 hw1 w2 hw2 hsum
  by_cases hw2_0 : w2 = 0
  · subst hw2_0; simp at hsum; exact ⟨hsum, rfl⟩
  · exfalso
    have hw1_0 : w1 ≠ 0 := by
      intro h; subst h; simp at hsum
      rcases hsum with rfl | rfl
      · exact hα0 rfl
      · exact hw2_0 rfl
    have hα_eq : α = w1 * w2⁻¹ := by
      have h1 : α * w2 = w1 := by
        have : w1 + α * w2 + w1 = w1 := by rw [hsum, zero_add]
        calc α * w2 = (w1 + w1) + α * w2 := by rw [add_self_K w1, zero_add]
          _ = w1 + α * w2 + w1 := by ring
          _ = w1 := this
      rw [← h1, mul_assoc, mul_inv_cancel₀ hw2_0, mul_one]
    have hw1_mem : w1 ∈ W0 := Finset.mem_erase.mpr ⟨hw1_0, Finset.mem_image.mpr ⟨⟨w1, hw1⟩, Finset.mem_univ _, rfl⟩⟩
    have hw2_mem : w2 ∈ W0 := Finset.mem_erase.mpr ⟨hw2_0, Finset.mem_image.mpr ⟨⟨w2, hw2⟩, Finset.mem_univ _, rfl⟩⟩
    apply hα_not
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨w1, hw1_mem, Finset.mem_image.mpr ⟨w2, hw2_mem, hα_eq.symm⟩⟩

lemma gadget_equiv {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (h t : ℕ)
    (ι : ((Fin h → ZMod 2) × (Fin t → ZMod 2)) →ₗ[ZMod 2] K) (hι : Function.Injective ι)
    (embE : F4 →ₗ[ZMod 2] K)
    (stdV : Fin (h + t) → (Fin h → ZMod 2) × (Fin t → ZMod 2))
    (hstdV_def : ∀ i : Fin (h + t), stdV i =
      if hi : i.val < h then (Pi.single ⟨i.val, hi⟩ 1, 0)
      else (0, Pi.single ⟨i.val - h, by omega⟩ 1))
    (hstdV_expand : ∀ v : (Fin h → ZMod 2) × (Fin t → ZMod 2),
      v = ∑ i : Fin (h + t), (Fin.append v.1 v.2 i) • stdV i)
    (hsum_inj : ∀ v1 v2 : (Fin h → ZMod 2) × (Fin t → ZMod 2), ∀ x1 x2 : F4,
      ι v1 + embE x1 = ι v2 + embE x2 → v1 = v2 ∧ x1 = x2)
    (α : K)
    (hα_disj : ∀ w1 ∈ LinearMap.range ι ⊔ LinearMap.range embE,
      ∀ w2 ∈ LinearMap.range ι ⊔ LinearMap.range embE, w1 + α * w2 = 0 → w1 = 0 ∧ w2 = 0)
    (X : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2)))
    (a : Fin h → ZMod 2) (b : Fin t → ZMod 2) (d : ℕ) :
    let Cinv : Finset K := S1Q.image (fun x => embE x) ∪
      ((Finset.univ : Finset (Fin (h + t))) ×ˢ U4).image (fun p => ι (stdV p.1) + embE p.2)
    let C : Finset K := Cinv.image Inv.inv
    let pin : Fin (h + t) × Bool → K := fun p => (ι (stdV p.1) + embE (if p.2 then uT else uF))⁻¹
    let Z := X.image (fun x => (ι x)⁻¹)
    let T := C ∪ Finset.univ.image (fun i : Fin (h + t) => pin (i, decide (Fin.append a b i ≠ 0)))
    (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧
      ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
        ∀ z ∈ (Z \ D) ∪ T,
          Q ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
              f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = 1) ↔
    (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card ≤ d := by
  intro Cinv C pin Z T
  let V := (Fin h → ZMod 2) × (Fin t → ZMod 2)
  let W : Submodule (ZMod 2) K := LinearMap.range ι ⊔ LinearMap.range embE
  let pinInv : Fin (h + t) × Bool → K := fun p => ι (stdV p.1) + embE (if p.2 then uT else uF)
  let m : Fin (h + t) → ZMod 2 := Fin.append a b
  have hdot : ∀ v : V, (∑ i : Fin (h + t), m i * Fin.append v.1 v.2 i) =
      (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) := by
    intro ⟨v1, v2⟩
    dsimp only [m]
    rw [Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp [Fin.append_left]
    · apply Finset.sum_congr rfl; intro j _; simp [Fin.append_right]
  constructor
  · rintro ⟨D, hDZ, hDcard, u, f, hQ⟩
    let Φ : K →ₗ[ZMod 2] F4 :=
      { toFun := fun w => ![f (0, 0) (w * u (0, 0)), f (0, 0) (w * u (0, 1)),
                            f (0, 1) (w * u (0, 0)), f (0, 1) (w * u (0, 1))]
        map_add' := fun w1 w2 => by
          ext j; fin_cases j <;> simp [add_mul, map_add]
        map_smul' := fun c w => by
          ext j; fin_cases j <;> simp [smul_mul_assoc, map_smul] }
    have hΦ_T : ∀ w ∈ Cinv, Q (Φ w) = 1 := by
      intro w hw
      have hzT : w⁻¹ ∈ T := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      have h := hQ w⁻¹ (Finset.mem_union_right _ hzT)
      simpa [Φ, inv_inv] using h
    have hΦ_pin : ∀ i : Fin (h + t), Q (Φ (pinInv (i, decide (m i ≠ 0)))) = 1 := by
      intro i
      have hzT : pin (i, decide (m i ≠ 0)) ∈ T :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have h := hQ _ (Finset.mem_union_right _ hzT)
      simpa [Φ, pin, pinInv, inv_inv] using h
    let M : F4 →ₗ[ZMod 2] F4 := Φ.comp embE
    have hM_S1 : ∀ x : F4, Q x = 1 → Q (M x) = 1 := by
      intro x hx
      have hmem : embE x ∈ Cinv :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      exact hΦ_T (embE x) hmem
    obtain ⟨hMbij, hMQ⟩ := linear_preserves_S1Q_bij M hM_S1
    let Minv := (Equiv.ofBijective M hMbij).symm
    have hM_Minv : ∀ y : F4, M (Minv y) = y := fun y =>
      Equiv.apply_symm_apply (Equiv.ofBijective M hMbij) y
    have hΦ_std : ∀ i : Fin (h + t), Φ (ι (stdV i)) = M (m i • v0) := by
      intro i
      let y : F4 := Minv (Φ (ι (stdV i)))
      have hy_eq : M y = Φ (ι (stdV i)) := hM_Minv _
      have hy4 : ∀ u ∈ U4, Q (y + u) = 1 := by
        intro u hu
        rw [← hMQ (y + u), map_add, hy_eq]
        have hmem : ι (stdV i) + embE u ∈ Cinv :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, u),
            Finset.mem_product.mpr ⟨Finset.mem_univ i, hu⟩, rfl⟩)
        simpa [M, map_add] using hΦ_T _ hmem
      have hyp : Q (y + if m i ≠ 0 then uT else uF) = 1 := by
        rw [← hMQ, map_add, hy_eq]
        have hpi := hΦ_pin i
        have hif : (if decide (m i ≠ 0) = true then uT else uF) = (if m i ≠ 0 then uT else uF) := by
          by_cases hmi : m i ≠ 0 <;> simp [hmi]
        simpa [pinInv, M, map_add, hif] using hpi
      have hy_val : y = m i • v0 := Q_pin_sound y (m i) hy4 hyp
      rw [← hy_val, hy_eq]
    have hΦ_V : ∀ v : V, Q (Φ (ι v)) = (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) := by
      intro v
      conv_lhs => rw [hstdV_expand v]
      rw [map_sum, map_sum]
      simp_rw [map_smul, hΦ_std]
      simp_rw [← map_smul]
      rw [← map_sum, hMQ]
      have hsm : (∑ i : Fin (h + t), Fin.append v.1 v.2 i • (m i • v0)) =
          (∑ i : Fin (h + t), m i * Fin.append v.1 v.2 i) • v0 := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul, mul_comm]
      rw [hsm, Q_smul_v0, hdot v]
    have hker_sub : (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).image
        (fun v => (ι v)⁻¹) ⊆ D := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      rcases Finset.mem_filter.mp hv with ⟨hvX, hvdot⟩
      by_contra hnotD
      have hzZ : (ι v)⁻¹ ∈ Z := Finset.mem_image.mpr ⟨v, hvX, rfl⟩
      have h1 := hQ (ι v)⁻¹ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzZ, hnotD⟩))
      have h2 : Q (Φ (ι v)) = 1 := by simpa [Φ, inv_inv] using h1
      rw [hΦ_V v, hvdot] at h2
      exact absurd h2 (by decide)
    have hcard_eq : ((X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).image
        (fun v => (ι v)⁻¹)).card =
        (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card := by
      apply Finset.card_image_of_injective
      intro v1 v2 heq
      exact hι (inv_injective heq)
    rw [← hcard_eq]
    exact le_trans (Finset.card_le_card hker_sub) hDcard
  · intro hker_le
    let D : Finset K := (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).image
      (fun v => (ι v)⁻¹)
    have hDZ : D ⊆ Z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      exact Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩
    have hDcard : D.card ≤ d := le_trans Finset.card_image_le hker_le
    let eW : (V × F4) ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofBijective
        { toFun := fun p => ⟨ι p.1 + embE p.2, Submodule.add_mem _
            (Submodule.mem_sup_left (LinearMap.mem_range_self ι p.1))
            (Submodule.mem_sup_right (LinearMap.mem_range_self embE p.2))⟩
          map_add' := fun p1 p2 => by apply Subtype.ext; simp [map_add]; ring
          map_smul' := fun c p => by apply Subtype.ext; simp [map_smul, smul_add] }
        ⟨by
          intro p1 p2 heq
          have hval := congrArg Subtype.val heq
          obtain ⟨hv, hx⟩ := hsum_inj p1.1 p2.1 p1.2 p2.2 hval
          exact Prod.ext hv hx,
         by
          rintro ⟨w, hw⟩
          rcases Submodule.mem_sup.mp hw with ⟨w1, ⟨v, rfl⟩, w2, ⟨x, rfl⟩, rfl⟩
          exact ⟨(v, x), Subtype.ext rfl⟩⟩
    let gV : ((Fin h → ZMod 2) × (Fin t → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j)
        map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
          simp only [Prod.mk_add_mk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun c ⟨a1, b1⟩ => by
          simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
            ← Finset.mul_sum, mul_add] }
    let gW : W →ₗ[ZMod 2] F4 :=
      { toFun := fun w => let p := eW.symm w; gV p.1 • v0 + p.2
        map_add' := fun w1 w2 => by
          simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]
          abel
        map_smul' := fun c w => by
          simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul,
            smul_eq_mul, RingHom.id_apply] }
    have hgW_apply : ∀ v : V, ∀ x : F4, ∀ hw : ι v + embE x ∈ W,
        gW ⟨ι v + embE x, hw⟩ = gV v • v0 + x := by
      intro v x hw
      have heq : eW (v, x) = ⟨ι v + embE x, hw⟩ := Subtype.ext rfl
      change gV (eW.symm ⟨ι v + embE x, hw⟩).1 • v0 + (eW.symm ⟨ι v + embE x, hw⟩).2 = gV v • v0 + x
      rw [← heq, LinearEquiv.symm_apply_apply]
    let αW : Submodule (ZMod 2) K := W.map (LinearMap.mulLeft (ZMod 2) α)
    let eW2 : (W × W) ≃ₗ[ZMod 2] ↥(W ⊔ αW) :=
      LinearEquiv.ofBijective
        { toFun := fun p => ⟨(p.1 : K) + α * (p.2 : K), Submodule.add_mem _
            (Submodule.mem_sup_left p.1.2)
            (Submodule.mem_sup_right (Submodule.mem_map_of_mem p.2.2))⟩
          map_add' := fun p1 p2 => by apply Subtype.ext; simp [mul_add]; ring
          map_smul' := fun c p => by apply Subtype.ext; simp [smul_add] }
        ⟨by
          intro p1 p2 heq
          have hval : (p1.1 : K) + α * (p1.2 : K) = (p2.1 : K) + α * (p2.2 : K) :=
            congrArg Subtype.val heq
          have hsum : ((p1.1 : K) + (p2.1 : K)) + α * ((p1.2 : K) + (p2.2 : K)) = 0 := by
            have : ((p1.1 : K) + (p2.1 : K)) + α * ((p1.2 : K) + (p2.2 : K)) =
                ((p1.1 : K) + α * (p1.2 : K)) + ((p2.1 : K) + α * (p2.2 : K)) := by ring
            rw [this, hval, add_self_K]
          obtain ⟨h1, h2⟩ := hα_disj _ (Submodule.add_mem W p1.1.2 p2.1.2)
            _ (Submodule.add_mem W p1.2.2 p2.2.2) hsum
          have hp1 : p1.1 = p2.1 := by
            apply Subtype.ext
            have : (p1.1 : K) + (p2.1 : K) + (p2.1 : K) = (p2.1 : K) := by rw [h1, zero_add]
            rwa [add_assoc, add_self_K, add_zero] at this
          have hp2 : p1.2 = p2.2 := by
            apply Subtype.ext
            have : (p1.2 : K) + (p2.2 : K) + (p2.2 : K) = (p2.2 : K) := by rw [h2, zero_add]
            rwa [add_assoc, add_self_K, add_zero] at this
          exact Prod.ext hp1 hp2,
         by
          rintro ⟨w, hw⟩
          rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2', hw2', rfl⟩
          rcases Submodule.mem_map.mp hw2' with ⟨w2, hw2, rfl⟩
          exact ⟨(⟨w1, hw1⟩, ⟨w2, hw2⟩), Subtype.ext rfl⟩⟩
    obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl (W ⊔ αW)
    let eWK : (↥(W ⊔ αW) × Wcomp) ≃ₗ[ZMod 2] K :=
      Submodule.prodEquivOfIsCompl (W ⊔ αW) Wcomp hWcomp
    let projW2 : K →ₗ[ZMod 2] ↥(W ⊔ αW) :=
      (LinearMap.fst (ZMod 2) ↥(W ⊔ αW) Wcomp).comp eWK.symm.toLinearMap
    have hprojW2_left : ∀ z : ↥(W ⊔ αW), projW2 (z : K) = z := by
      intro z
      have he : eWK (z, 0) = (z : K) := by
        change (z : K) + 0 = (z : K)
        exact add_zero _
      dsimp only [projW2]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he,
        LinearEquiv.symm_apply_apply, LinearMap.fst_apply]
    let f0_sub : ↥(W ⊔ αW) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z => let p := eW2.symm z; gW p.1 0 + gW p.2 1
        map_add' := fun z1 z2 => by simp [map_add]; ring
        map_smul' := fun c z => by simp [map_smul, mul_add] }
    let f1_sub : ↥(W ⊔ αW) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z => let p := eW2.symm z; gW p.1 2 + gW p.2 3
        map_add' := fun z1 z2 => by simp [map_add]; ring
        map_smul' := fun c z => by simp [map_smul, mul_add] }
    let f0 : K →ₗ[ZMod 2] ZMod 2 := f0_sub.comp projW2
    let f1 : K →ₗ[ZMod 2] ZMod 2 := f1_sub.comp projW2
    let uVec : Fin 1 × Fin 2 → K := fun p => if p.2 = 0 then 1 else α
    let fVec : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun p => if p.2 = 0 then f0 else f1
    have hval_W : ∀ (w : K) (hw : w ∈ W),
        ![fVec (0, 0) (w * uVec (0, 0)), fVec (0, 0) (w * uVec (0, 1)),
          fVec (0, 1) (w * uVec (0, 0)), fVec (0, 1) (w * uVec (0, 1))] = gW ⟨w, hw⟩ := by
      intro w hw
      have hw1 : w ∈ W ⊔ αW := Submodule.mem_sup_left hw
      have hwα : w * α ∈ W ⊔ αW := by
        rw [mul_comm]
        exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hw)
      have he1 : eW2 (⟨w, hw⟩, 0) = ⟨w, hw1⟩ := by
        apply Subtype.ext
        change w + α * 0 = w
        simp
      have he2 : eW2 (0, ⟨w, hw⟩) = ⟨w * α, hwα⟩ := by
        apply Subtype.ext
        change 0 + α * w = w * α
        simp [mul_comm]
      have hf0_1 : f0 w = gW ⟨w, hw⟩ 0 := by
        have h1 : f0 w = f0_sub ⟨w, hw1⟩ := by
          change f0_sub (projW2 (⟨w, hw1⟩ : ↥(W ⊔ αW))) = f0_sub ⟨w, hw1⟩
          rw [hprojW2_left]
        rw [h1]
        change gW (eW2.symm ⟨w, hw1⟩).1 0 + gW (eW2.symm ⟨w, hw1⟩).2 1 = gW ⟨w, hw⟩ 0
        rw [← he1, LinearEquiv.symm_apply_apply]
        simp
      have hf0_α : f0 (w * α) = gW ⟨w, hw⟩ 1 := by
        have h1 : f0 (w * α) = f0_sub ⟨w * α, hwα⟩ := by
          change f0_sub (projW2 (⟨w * α, hwα⟩ : ↥(W ⊔ αW))) = f0_sub ⟨w * α, hwα⟩
          rw [hprojW2_left]
        rw [h1]
        change gW (eW2.symm ⟨w * α, hwα⟩).1 0 + gW (eW2.symm ⟨w * α, hwα⟩).2 1 = gW ⟨w, hw⟩ 1
        rw [← he2, LinearEquiv.symm_apply_apply]
        simp
      have hf1_1 : f1 w = gW ⟨w, hw⟩ 2 := by
        have h1 : f1 w = f1_sub ⟨w, hw1⟩ := by
          change f1_sub (projW2 (⟨w, hw1⟩ : ↥(W ⊔ αW))) = f1_sub ⟨w, hw1⟩
          rw [hprojW2_left]
        rw [h1]
        change gW (eW2.symm ⟨w, hw1⟩).1 2 + gW (eW2.symm ⟨w, hw1⟩).2 3 = gW ⟨w, hw⟩ 2
        rw [← he1, LinearEquiv.symm_apply_apply]
        simp
      have hf1_α : f1 (w * α) = gW ⟨w, hw⟩ 3 := by
        have h1 : f1 (w * α) = f1_sub ⟨w * α, hwα⟩ := by
          change f1_sub (projW2 (⟨w * α, hwα⟩ : ↥(W ⊔ αW))) = f1_sub ⟨w * α, hwα⟩
          rw [hprojW2_left]
        rw [h1]
        change gW (eW2.symm ⟨w * α, hwα⟩).1 2 + gW (eW2.symm ⟨w * α, hwα⟩).2 3 = gW ⟨w, hw⟩ 3
        rw [← he2, LinearEquiv.symm_apply_apply]
        simp
      have hu0 : uVec (0, 0) = 1 := rfl
      have hu1 : uVec (0, 1) = α := rfl
      have hf0v : fVec (0, 0) = f0 := rfl
      have hf1v : fVec (0, 1) = f1 := rfl
      rw [hu0, hu1, hf0v, hf1v, mul_one, hf0_1, hf0_α, hf1_1, hf1_α]
      ext j
      fin_cases j <;> rfl
    have hgV_std : ∀ i : Fin (h + t), gV (stdV i) = m i := by
      intro i
      change (∑ j, a j * (stdV i).1 j) + (∑ j, b j * (stdV i).2 j) = Fin.append a b i
      rw [hstdV_def i]
      by_cases hi : i.val < h
      · simp only [dif_pos hi, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin h)]
        · have heq : i = Fin.castAdd t ⟨i.val, hi⟩ := Fin.ext rfl
          conv_rhs => rw [heq, Fin.append_left]
          simp
        · intro j _ hne; simp [Pi.single_apply, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp only [dif_neg hi, mul_zero, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single (⟨i.val - h, by omega⟩ : Fin t)]
        · have heq : i = Fin.natAdd h ⟨i.val - h, by omega⟩ := by
            apply Fin.ext; simp only [Fin.natAdd]; omega
          conv_rhs => rw [heq, Fin.append_right]
          simp
        · intro j _ hne; simp [Pi.single_apply, hne]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    refine ⟨D, hDZ, hDcard, uVec, fVec, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzZD | hzT
    · rcases Finset.mem_sdiff.mp hzZD with ⟨hzZ, hnotD⟩
      rcases Finset.mem_image.mp hzZ with ⟨v, hvX, rfl⟩
      rw [inv_inv]
      have hv_mem : ι v + embE 0 ∈ W := Submodule.add_mem _
        (Submodule.mem_sup_left (LinearMap.mem_range_self ι v))
        (Submodule.mem_sup_right (LinearMap.mem_range_self embE 0))
      have hv_mem' : ι v ∈ W := by simpa using hv_mem
      rw [hval_W (ι v) hv_mem']
      have heq : gW ⟨ι v, hv_mem'⟩ = gV v • v0 := by
        have := hgW_apply v 0 hv_mem
        simpa using this
      rw [heq, Q_smul_v0]
      rcases zmod2_cases (gV v) with h0 | h1
      · exfalso; exact hnotD (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvX, h0⟩, rfl⟩)
      · exact h1
    · rcases Finset.mem_union.mp hzT with hzC | hzP
      · rcases Finset.mem_image.mp hzC with ⟨w, hw, rfl⟩
        rw [inv_inv]
        rcases Finset.mem_union.mp hw with h0 | h1
        · rcases Finset.mem_image.mp h0 with ⟨x, hxS1, rfl⟩
          have hw_mem : ι 0 + embE x ∈ W := Submodule.add_mem _
            (Submodule.mem_sup_left (LinearMap.mem_range_self ι 0))
            (Submodule.mem_sup_right (LinearMap.mem_range_self embE x))
          have hw_mem' : embE x ∈ W := by simpa using hw_mem
          rw [hval_W (embE x) hw_mem']
          have heq : gW ⟨embE x, hw_mem'⟩ = x := by
            have := hgW_apply 0 x hw_mem
            simpa using this
          rw [heq]
          exact (Finset.mem_filter.mp hxS1).2
        · rcases Finset.mem_image.mp h1 with ⟨⟨i, u⟩, hiu, rfl⟩
          have hw_mem : ι (stdV i) + embE u ∈ W := Submodule.add_mem _
            (Submodule.mem_sup_left (LinearMap.mem_range_self ι (stdV i)))
            (Submodule.mem_sup_right (LinearMap.mem_range_self embE u))
          rw [hval_W _ hw_mem, hgW_apply (stdV i) u hw_mem, hgV_std i]
          exact (Q_pin_complete (m i)).1 u (Finset.mem_product.mp hiu).2
      · rcases Finset.mem_image.mp hzP with ⟨i, _, rfl⟩
        dsimp only [pin]
        rw [inv_inv]
        have hw_mem : ι (stdV i) + embE (if decide (m i ≠ 0) = true then uT else uF) ∈ W :=
          Submodule.add_mem _
            (Submodule.mem_sup_left (LinearMap.mem_range_self ι (stdV i)))
            (Submodule.mem_sup_right (LinearMap.mem_range_self embE _))
        rw [hval_W _ hw_mem, hgW_apply (stdV i) _ hw_mem, hgV_std i]
        have hif : (if decide (m i ≠ 0) = true then uT else uF) = (if m i ≠ 0 then uT else uF) := by
          by_cases hmi : m i ≠ 0 <;> simp [hmi]
        rw [hif]
        exact (Q_pin_complete (m i)).2

lemma build_gadget {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (h t : ℕ) (hdim : 2 * (h + t + 4) ≤ Module.finrank (ZMod 2) K)
    (ι : ((Fin h → ZMod 2) × (Fin t → ZMod 2)) →ₗ[ZMod 2] K) (hι : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin (h + t) × Bool → K),
      C.card = 10 + 4 * (h + t) ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ LinearMap.range ι) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ LinearMap.range ι) ∧
      ∀ (X : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))),
        (0 : (Fin h → ZMod 2) × (Fin t → ZMod 2)) ∉ X →
        ∀ (a : Fin h → ZMod 2) (b : Fin t → ZMod 2) (d : ℕ),
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin (h + t) => pin (i, decide (Fin.append a b i ≠ 0)))
          (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧
            ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
              ∀ z ∈ (Z \ D) ∪ T,
                Q ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                    f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = 1) ↔
          (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card ≤ d := by
  let V := (Fin h → ZMod 2) × (Fin t → ZMod 2)
  have hfinV : Module.finrank (ZMod 2) V = h + t := by
    simp [V, Module.finrank_prod, Module.finrank_pi]
  have hfinR : Module.finrank (ZMod 2) (LinearMap.range ι) = h + t := by
    rw [LinearMap.finrank_range_of_inj hι, hfinV]
  obtain ⟨Eall, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  have hfinEall : Module.finrank (ZMod 2) (LinearMap.range ι) + Module.finrank (ZMod 2) Eall =
      Module.finrank (ZMod 2) K := Submodule.finrank_add_eq_of_isCompl hcompl
  have hEall_ge4 : 4 ≤ Module.finrank (ZMod 2) Eall := by omega
  let bE : Module.Basis (Fin (Module.finrank (ZMod 2) Eall)) (ZMod 2) Eall :=
    Module.finBasis (ZMod 2) Eall
  let r : Fin 4 → K := fun j => (bE ⟨j.val, by omega⟩ : K)
  let embE : F4 →ₗ[ZMod 2] K :=
    { toFun := fun x => ∑ j : Fin 4, x j • r j
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  have hembE_mem : ∀ x : F4, embE x ∈ Eall := by
    intro x
    change (∑ j : Fin 4, x j • (bE ⟨j.val, by omega⟩ : K)) ∈ Eall
    exact Submodule.sum_mem Eall (fun (j : Fin 4) _ => Submodule.smul_mem Eall _ (bE ⟨j.val, by omega⟩).2)
  have hembE_inj : Function.Injective embE := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hcoe : (∑ j : Fin 4, x j • bE ⟨j.val, by omega⟩ : Eall) = 0 := by
      apply Subtype.ext
      simpa [embE, r] using hx
    ext j
    have hrep := congrArg (bE.coord ⟨j.val, by omega⟩) hcoe
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at hrep
    rw [Finset.sum_eq_single j] at hrep
    · simpa using hrep
    · intro k _ hne
      have hne' : (⟨k.val, by omega⟩ : Fin (Module.finrank (ZMod 2) Eall)) ≠ ⟨j.val, by omega⟩ := by
        intro heq
        exact hne (Fin.ext (congrArg (Fin.val : Fin (Module.finrank (ZMod 2) Eall) → ℕ) heq))
      simp [hne']
    · intro h'; exact absurd (Finset.mem_univ j) h'
  let stdV : Fin (h + t) → (Fin h → ZMod 2) × (Fin t → ZMod 2) := fun i =>
    if hi : i.val < h then (Pi.single ⟨i.val, hi⟩ 1, 0)
    else (0, Pi.single ⟨i.val - h, by omega⟩ 1)
  have hstdV_expand : ∀ v : (Fin h → ZMod 2) × (Fin t → ZMod 2),
      v = ∑ i : Fin (h + t), (Fin.append v.1 v.2 i) • stdV i := by
    intro ⟨v1, v2⟩
    apply Prod.ext
    · ext a
      rw [Prod.fst_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single (Fin.castAdd t a)]
      · have hlt : (Fin.castAdd t a).val < h := a.isLt
        dsimp only [stdV]
        rw [dif_pos hlt]
        simp [Fin.append_left, Prod.smul_fst]
      · intro i _ hne
        dsimp only [stdV]
        by_cases hi : i.val < h
        · rw [dif_pos hi]
          have hne' : a ≠ ⟨i.val, hi⟩ := by
            intro heq; exact hne (Fin.ext (by simp [Fin.castAdd, congrArg (Fin.val : Fin h → ℕ) heq]))
          simp [Prod.smul_fst, Pi.single_apply, hne']
        · rw [dif_neg hi]; simp [Prod.smul_fst]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · ext b
      rw [Prod.snd_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single (Fin.natAdd h b)]
      · have hnot : ¬ (Fin.natAdd h b).val < h := by simp [Fin.natAdd]
        dsimp only [stdV]
        rw [dif_neg hnot]
        simp [Fin.append_right, Prod.smul_snd]
      · intro i _ hne
        dsimp only [stdV]
        by_cases hi : i.val < h
        · rw [dif_pos hi]; simp [Prod.smul_snd]
        · rw [dif_neg hi]
          have hne' : b ≠ ⟨i.val - h, by omega⟩ := by
            intro heq
            exact hne (Fin.ext (by have := congrArg (Fin.val : Fin t → ℕ) heq; dsimp only [Fin.natAdd] at this ⊢; omega))
          simp [Prod.smul_snd, Pi.single_apply, hne']
      · intro h'; exact absurd (Finset.mem_univ _) h'
  have hstdV_inj : Function.Injective stdV := by
    intro i1 i2 heq
    by_cases h1 : i1.val < h <;> by_cases h2 : i2.val < h
    · have hf := congrArg Prod.fst heq
      simp only [stdV, dif_pos h1, dif_pos h2] at hf
      have hval := congrFun hf ⟨i1.val, h1⟩
      simp only [Pi.single_eq_same, Pi.single_apply] at hval
      split_ifs at hval with h12
      · exact Fin.ext (congrArg (Fin.val : Fin h → ℕ) h12)
      · exact absurd hval (by decide)
    · have hf := congrArg Prod.fst heq
      simp only [stdV, dif_pos h1, dif_neg h2] at hf
      have hval := congrFun hf ⟨i1.val, h1⟩
      simp at hval
    · have hf := congrArg Prod.fst heq
      simp only [stdV, dif_neg h1, dif_pos h2] at hf
      have hval := congrFun hf ⟨i2.val, h2⟩
      simp at hval
    · have hs := congrArg Prod.snd heq
      simp only [stdV, dif_neg h1, dif_neg h2] at hs
      have hval := congrFun hs ⟨i1.val - h, by omega⟩
      simp only [Pi.single_eq_same, Pi.single_apply] at hval
      split_ifs at hval with h12
      · apply Fin.ext; have := congrArg Fin.val h12; dsimp only at this; omega
      · exact absurd hval (by decide)
  have hstdV_ne0 : ∀ i : Fin (h + t), stdV i ≠ 0 := by
    intro i h0
    by_cases hi : i.val < h
    · have hf := congrFun (congrArg Prod.fst h0) ⟨i.val, hi⟩
      simp [stdV, hi] at hf
    · have hs := congrFun (congrArg Prod.snd h0) ⟨i.val - h, by omega⟩
      simp [stdV, hi] at hs
  have hdisj_RE : ∀ v : V, ∀ x : F4, ι v + embE x = 0 → v = 0 ∧ x = 0 := by
    intro v x hsum
    have hmem : ι v ∈ LinearMap.range ι ⊓ Eall := by
      refine ⟨LinearMap.mem_range_self ι v, ?_⟩
      have heq : ι v = embE x := by
        have h1 : ι v + embE x + embE x = embE x := by rw [hsum, zero_add]
        rwa [add_assoc, add_self_K, add_zero] at h1
      rw [heq]; exact hembE_mem x
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hv0 : v = 0 := hι (hmem.trans (map_zero ι).symm)
    subst hv0
    simp only [map_zero, zero_add] at hsum
    exact ⟨rfl, hembE_inj (hsum.trans (map_zero embE).symm)⟩
  have hnot_range : ∀ v : V, ∀ x : F4, x ≠ 0 → ι v + embE x ∉ LinearMap.range ι := by
    intro v x hx hmem
    rcases hmem with ⟨v', hv'⟩
    have hsum : ι (v + v') + embE x = 0 := by
      rw [map_add, add_comm (ι v) (ι v'), add_assoc, ← hv', add_self_K]
    exact hx (hdisj_RE (v + v') x hsum).2
  have hne_zero_sum : ∀ v : V, ∀ x : F4, x ≠ 0 → ι v + embE x ≠ 0 := by
    intro v x hx h0
    exact hx (hdisj_RE v x h0).2
  have hsum_inj : ∀ v1 v2 : V, ∀ x1 x2 : F4,
      ι v1 + embE x1 = ι v2 + embE x2 → v1 = v2 ∧ x1 = x2 := by
    intro v1 v2 x1 x2 heq
    have hsum : ι (v1 + v2) + embE (x1 + x2) = 0 := by
      rw [map_add, map_add]
      have : ι v1 + ι v2 + (embE x1 + embE x2) = (ι v1 + embE x1) + (ι v2 + embE x2) := by ring
      rw [this, heq, add_self_K]
    obtain ⟨hv, hx⟩ := hdisj_RE (v1 + v2) (x1 + x2) hsum
    constructor
    · have : v1 + v2 + v2 = v2 := by rw [hv, zero_add]
      have h2 : v2 + v2 = 0 := by
        rcases v2 with ⟨a2, b2⟩
        apply Prod.ext
        · ext i; change a2 i + a2 i = 0; exact (show ∀ c : ZMod 2, c + c = 0 by decide) (a2 i)
        · ext i; change b2 i + b2 i = 0; exact (show ∀ c : ZMod 2, c + c = 0 by decide) (b2 i)
      rwa [add_assoc, h2, add_zero] at this
    · have : x1 + x2 + x2 = x2 := by rw [hx, zero_add]
      have h2 : x2 + x2 = 0 := by ext i; simp [show ∀ c : ZMod 2, c + c = 0 by decide]
      rwa [add_assoc, h2, add_zero] at this
  let C0inv : Finset K := S1Q.image (fun x => embE x)
  let C1inv : Finset K := ((Finset.univ : Finset (Fin (h + t))) ×ˢ U4).image
    (fun p => ι (stdV p.1) + embE p.2)
  let Cinv : Finset K := C0inv ∪ C1inv
  let C : Finset K := Cinv.image Inv.inv
  let pinInv : Fin (h + t) × Bool → K := fun p => ι (stdV p.1) + embE (if p.2 then uT else uF)
  let pin : Fin (h + t) × Bool → K := fun p => (pinInv p)⁻¹
  have hC0_card : C0inv.card = 10 := by
    rw [Finset.card_image_of_injective S1Q hembE_inj, card_S1Q]
  have hC1_card : C1inv.card = 4 * (h + t) := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_U4]; ring
    · intro p1 p2 heq
      obtain ⟨hv, hx⟩ := hsum_inj _ _ _ _ heq
      exact Prod.ext (hstdV_inj hv) hx
  have hC01_disj : Disjoint C0inv C1inv := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    rcases Finset.mem_image.mp h0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨⟨i, u⟩, _, heq⟩
    have heq' : ι 0 + embE x = ι (stdV i) + embE u := by simp [heq]
    have hv := (hsum_inj 0 (stdV i) x u heq').1
    exact hstdV_ne0 i hv.symm
  have hC_card : C.card = 10 + 4 * (h + t) := by
    rw [Finset.card_image_of_injective Cinv inv_injective, Finset.card_union_of_disjoint hC01_disj,
      hC0_card, hC1_card]
  have hC_props : ∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ LinearMap.range ι := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rw [inv_inv]
    rcases Finset.mem_union.mp hw with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨x, hx, rfl⟩
      have hx0 := S1Q_ne_zero x hx
      have hw0 : embE x ≠ 0 := by simpa using hne_zero_sum 0 x hx0
      exact ⟨inv_ne_zero hw0, by simpa using hnot_range 0 x hx0⟩
    · rcases Finset.mem_image.mp h1 with ⟨⟨i, u⟩, hiu, rfl⟩
      have hu0 := u4_ne_zero u (Finset.mem_product.mp hiu).2
      exact ⟨inv_ne_zero (hne_zero_sum (stdV i) u hu0), hnot_range (stdV i) u hu0⟩
  have hpin_inj : Function.Injective pin := by
    intro p1 p2 heq
    have heq' : pinInv p1 = pinInv p2 := inv_injective heq
    obtain ⟨hv, hx⟩ := hsum_inj _ _ _ _ heq'
    have hi : p1.1 = p2.1 := hstdV_inj hv
    have hb : p1.2 = p2.2 := by
      cases hb1 : p1.2 <;> cases hb2 : p2.2 <;> simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hx
      · rfl
      · exact absurd hx uF_ne_uT
      · exact absurd hx.symm uF_ne_uT
      · rfl
    exact Prod.ext hi hb
  have hpin_props : ∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ LinearMap.range ι := by
    intro p
    have hu0 : (if p.2 then uT else uF) ≠ 0 := by cases p.2 <;> simp [uT_ne_zero, uF_ne_zero]
    have hpin0 : pinInv p ≠ 0 := hne_zero_sum (stdV p.1) _ hu0
    refine ⟨inv_ne_zero hpin0, ?_, by rw [inv_inv]; exact hnot_range (stdV p.1) _ hu0⟩
    intro hmemC
    rcases Finset.mem_image.mp hmemC with ⟨w, hw, heq⟩
    have hw_eq : w = pinInv p := inv_injective heq
    rw [hw_eq] at hw
    rcases Finset.mem_union.mp hw with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨x, _, hx⟩
      have hx' : ι 0 + embE x = ι (stdV p.1) + embE (if p.2 then uT else uF) := by simpa [pinInv] using hx
      exact hstdV_ne0 p.1 (hsum_inj _ _ _ _ hx').1.symm
    · rcases Finset.mem_image.mp h1 with ⟨⟨i, u⟩, hiu, hiu_eq⟩
      have hu := (hsum_inj _ _ _ _ hiu_eq).2
      have hu4 : u ∈ U4 := (Finset.mem_product.mp hiu).2
      cases hb : p.2 <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hu
      · exact uF_not_mem_U4 (hu ▸ hu4)
      · exact uT_not_mem_U4 (hu ▸ hu4)
  let W : Submodule (ZMod 2) K := LinearMap.range ι ⊔ LinearMap.range embE
  have hdisj_RE_sub : Disjoint (LinearMap.range ι) (LinearMap.range embE) := by
    rw [Submodule.disjoint_def]
    intro w hwR hwE
    rcases hwR with ⟨v, rfl⟩
    rcases hwE with ⟨x, hx⟩
    have hsum : ι v + embE x = 0 := by rw [hx, add_self_K]
    rw [(hdisj_RE v x hsum).1, map_zero]
  have hfinW : Module.finrank (ZMod 2) W = h + t + 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ι) (LinearMap.range embE)
    rw [Disjoint.eq_bot hdisj_RE_sub, finrank_bot, add_zero] at h1
    have hfinE : Module.finrank (ZMod 2) (LinearMap.range embE) = 4 := by
      rw [LinearMap.finrank_range_of_inj hembE_inj]; simp [F4]
    dsimp only [W]
    omega
  obtain ⟨α, hα0, hα_disj⟩ := exists_disjoint_mul W (by rw [hfinW]; exact hdim)
  refine ⟨C, pin, hC_card, hC_props, hpin_inj, hpin_props, ?_⟩
  intro X _ a b d
  exact gadget_equiv h t ι hι embE stdV (fun _ => rfl) hstdV_expand hsum_inj α hα_disj X a b d

lemma build_gadget_vec {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K]
    (r : ℕ) (hdim : 2 * (r + 4) ≤ Module.finrank (ZMod 2) K)
    (ι : (Fin r → ZMod 2) →ₗ[ZMod 2] K) (hι : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10 + 4 * r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ LinearMap.range ι) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ LinearMap.range ι) ∧
      ∀ (X : Finset (Fin r → ZMod 2)), (0 : Fin r → ZMod 2) ∉ X →
        ∀ (a : Fin r → ZMod 2) (d : ℕ),
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
          (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧
            ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
              ∀ z ∈ (Z \ D) ∪ T,
                Q ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                    f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = 1) ↔
          (X.filter (fun x => (∑ i, a i * x i) = 0)).card ≤ d := by
  let fstL : ((Fin r → ZMod 2) × (Fin 0 → ZMod 2)) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearMap.fst (ZMod 2) (Fin r → ZMod 2) (Fin 0 → ZMod 2)
  let ι' : ((Fin r → ZMod 2) × (Fin 0 → ZMod 2)) →ₗ[ZMod 2] K := ι.comp fstL
  have hι' : Function.Injective ι' := by
    intro p1 p2 heq
    have h1 : p1.1 = p2.1 := hι heq
    exact Prod.ext h1 (Subsingleton.elim _ _)
  have hrange : LinearMap.range ι' = LinearMap.range ι := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(x, 0), rfl⟩
  obtain ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, hgad⟩ :=
    build_gadget r 0 (by simpa using hdim) ι' hι'
  refine ⟨C, pin, by simpa using hCcard, ?_, hpinInj, ?_, ?_⟩
  · intro z hz; rw [← hrange]; exact hCprops z hz
  · intro p; rw [← hrange]; exact hpinProps p
  · intro X h0X a d
    let X' : Finset ((Fin r → ZMod 2) × (Fin 0 → ZMod 2)) := X.image (fun x => (x, 0))
    have h0X' : (0 : (Fin r → ZMod 2) × (Fin 0 → ZMod 2)) ∉ X' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
      have hx0 : x = 0 := congrArg Prod.fst heq
      exact h0X (hx0 ▸ hx)
    have hZeq : X'.image (fun x => (ι' x)⁻¹) = X.image (fun x => (ι x)⁻¹) := by
      ext z
      simp only [X', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨(x, 0), ⟨x, hx, rfl⟩, rfl⟩
    have hTeq : (Finset.univ.image (fun i : Fin (r + 0) => pin (i, decide (Fin.append a (0 : Fin 0 → ZMod 2) i ≠ 0)))) =
        Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0))) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        have happ : Fin.append a (0 : Fin 0 → ZMod 2) (Fin.castAdd 0 i) = a i := Fin.append_left a 0 i
        have hcast : Fin.castAdd 0 i = i := rfl
        rw [hcast] at happ
        rw [happ]
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        have happ : Fin.append a (0 : Fin 0 → ZMod 2) (Fin.castAdd 0 i) = a i := Fin.append_left a 0 i
        have hcast : Fin.castAdd 0 i = i := rfl
        rw [hcast] at happ
        rw [happ]
    have hCeq : (X'.filter (fun v => (∑ i, a i * v.1 i) + (∑ j : Fin 0, (0 : Fin 0 → ZMod 2) j * v.2 j) = 0)).card =
        (X.filter (fun x => (∑ i, a i * x i) = 0)).card := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hfilt : X'.filter (fun v => (∑ i, a i * v.1 i) = 0) =
          (X.filter (fun x => (∑ i, a i * x i) = 0)).image (fun x => (x, (0 : Fin 0 → ZMod 2))) := by
        ext ⟨x, z⟩
        simp only [X', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x', hx', heq⟩, hdot⟩
          have hx1 : x' = x := congrArg Prod.fst heq
          subst hx1
          refine ⟨x', ⟨hx', hdot⟩, Prod.ext rfl (Subsingleton.elim _ _)⟩
        · rintro ⟨x', ⟨hx', hdot⟩, heq⟩
          have hx1 : x' = x := congrArg Prod.fst heq
          subst hx1
          exact ⟨⟨x', hx', Prod.ext rfl (Subsingleton.elim _ _)⟩, hdot⟩
      rw [hfilt, Finset.card_image_of_injective]
      intro x1 x2 heq
      exact congrArg Prod.fst heq
    have hg := hgad X' h0X' a 0 d
    dsimp only at hg ⊢
    rw [hZeq, hTeq, hCeq] at hg
    exact hg

end Gadget

section PairRecovery

abbrev Vec (r : ℕ) := Fin r → ZMod 2

def dotV {r : ℕ} (a x : Vec r) : ZMod 2 := ∑ i, a i * x i

def priceV {r : ℕ} (X : Finset (Vec r)) (a : Vec r) : ℕ :=
  (X.filter (fun x => dotV a x = 0)).card

def pairV {r : ℕ} (X : Finset (Vec r)) : Prop :=
  (0 : Vec r) ∉ X ∧ X.card = 2

def axisV {r : ℕ} (i j : Fin r) : ZMod 2 := if j = i then 1 else 0

def fitsObsV {r : ℕ} (obs : Fin r → ℕ) (X : Finset (Vec r)) : Prop :=
  pairV X ∧ ∀ i, priceV X (axisV i) = obs i

lemma dotV_axisV {r : ℕ} (i : Fin r) (x : Vec r) : dotV (axisV i) x = x i := by
  dsimp only [dotV, axisV]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dotV_add {r : ℕ} (a x y : Vec r) : dotV a (x + y) = dotV a x + dotV a y := by
  simp only [dotV, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma priceV_pair_axis {r : ℕ} (x y : Vec r) (hxy : x ≠ y) (i : Fin r) :
    priceV {x, y} (axisV i) = (if x i = 0 then 1 else 0) + (if y i = 0 then 1 else 0) := by
  dsimp only [priceV]
  simp only [dotV_axisV]
  by_cases hx : x i = 0 <;> by_cases hy : y i = 0
  · have hf : ({x, y} : Finset (Vec r)).filter (fun z => z i = 0) = {x, y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · rintro (rfl | rfl) <;> simp [hx, hy]
    rw [hf, Finset.card_pair hxy]; simp [hx, hy]
  · have hf : ({x, y} : Finset (Vec r)).filter (fun z => z i = 0) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩ <;> simp_all
      · rintro rfl; simp [hx]
    rw [hf, Finset.card_singleton]; simp [hx, hy]
  · have hf : ({x, y} : Finset (Vec r)).filter (fun z => z i = 0) = {y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩ <;> simp_all
      · rintro rfl; simp [hy]
    rw [hf, Finset.card_singleton]; simp [hx, hy]
  · have hf : ({x, y} : Finset (Vec r)).filter (fun z => z i = 0) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hz⟩ <;> simp_all
    rw [hf, Finset.card_empty]; simp [hx, hy]

lemma obs_props_of_exists {r : ℕ} {obs : Fin r → ℕ} (hex : ∃ X, fitsObsV obs X) :
    (∀ i, obs i = 0 ∨ obs i = 1 ∨ obs i = 2) ∧
    (Finset.univ.filter (fun i : Fin r => obs i = 1)).Nonempty := by
  obtain ⟨X, ⟨_, hcard⟩, hobs⟩ := hex
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  constructor
  · intro i
    rw [← hobs i, priceV_pair_axis x y hxy i]
    split_ifs <;> omega
  · have hne : ∃ i : Fin r, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [← hobs i, priceV_pair_axis x y hxy i]
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy
    · exact absurd (hx.trans hy.symm) hi
    · simp [hx, hy]
    · simp [hx, hy]
    · exact absurd (hx.trans hy.symm) hi

def diffVec {r : ℕ} (obs : Fin r → ℕ) : Vec r :=
  fun i => if obs i = 1 then 1 else 0

def baseVec {r : ℕ} (obs : Fin r → ℕ) : Vec r :=
  fun i => if obs i = 0 then 1 else 0

lemma fitsObsV_iff_exists_rep {r : ℕ} {obs : Fin r → ℕ} (hex : ∃ X, fitsObsV obs X)
    (p : Fin r) (hp : obs p = 1) (X : Finset (Vec r)) :
    fitsObsV obs X ↔
      ∃ u : Vec r, (∀ i, obs i ≠ 1 → u i = baseVec obs i) ∧ u p = 0 ∧ u ≠ 0 ∧ X = {u, u + diffVec obs} := by
  have hobsVals := (obs_props_of_exists hex).1
  constructor
  · rintro ⟨⟨h0X, hcard⟩, hobs⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpxy : (if x p = 0 then 1 else 0) + (if y p = 0 then 1 else 0) = 1 := by
      rw [← priceV_pair_axis x y hxy p, hobs p, hp]
    let u := if x p = 0 then x else y
    let v := if x p = 0 then y else x
    have hXuv : ({x, y} : Finset (Vec r)) = {u, v} := by
      by_cases hxp : x p = 0
      · simp [u, v, hxp]
      · simp [u, v, hxp, Finset.pair_comm]
    have hup : u p = 0 := by
      by_cases hxp : x p = 0
      · simp [u, hxp]
      · simp only [u, if_neg hxp]
        have hy0 : y p = 0 := by
          by_contra hyn
          simp [hxp, hyn] at hpxy
        exact hy0
    have hvp : v p = 1 := by
      by_cases hxp : x p = 0
      · simp only [v, if_pos hxp]
        have hyn : y p ≠ 0 := by
          by_contra hy0
          simp [hxp, hy0] at hpxy
        rcases zmod2_cases (y p) with h0 | h1
        · exact absurd h0 hyn
        · exact h1
      · simp only [v, if_neg hxp]
        rcases zmod2_cases (x p) with h0 | h1
        · exact absurd h0 hxp
        · exact h1
    have huv_ne : u ≠ v := by intro h; rw [h, hvp] at hup; exact absurd hup (by decide)
    have hX_obs : ∀ i, (if u i = 0 then 1 else 0) + (if v i = 0 then 1 else 0) = obs i := by
      intro i
      rw [← hobs i, hXuv, priceV_pair_axis u v huv_ne i]
    have hv_eq : v = u + diffVec obs := by
      ext i
      have hi := hX_obs i
      rcases hobsVals i with h0 | h1 | h2
      · rw [h0] at hi
        have hu1 : u i = 1 := by
          rcases zmod2_cases (u i) with h | h <;> simp_all
        have hv1 : v i = 1 := by
          rcases zmod2_cases (v i) with h | h <;> simp_all
        simp [diffVec, h0, hu1, hv1]
      · rw [h1] at hi
        rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv <;>
          simp_all [diffVec] <;> decide
      · rw [h2] at hi
        rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv <;>
          simp_all [diffVec]
    have hu_base : ∀ i, obs i ≠ 1 → u i = baseVec obs i := by
      intro i hi1
      have hi := hX_obs i
      dsimp only [baseVec]
      rcases hobsVals i with h0 | h1 | h2
      · rw [h0]; simp only [↓reduceIte]
        rcases zmod2_cases (u i) with h | h <;> simp_all
      · exact absurd h1 hi1
      · rw [h2]; simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
        rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv <;> simp_all
    have hu0 : u ≠ 0 := by
      intro h0
      apply h0X
      rw [hXuv, ← h0]
      exact Finset.mem_insert_self u {v}
    exact ⟨u, hu_base, hup, hu0, by rw [hXuv, hv_eq]⟩
  · rintro ⟨u, hu_base, hup, hu0, rfl⟩
    have hdiff_p : diffVec obs p = 1 := by simp [diffVec, hp]
    have hvp : (u + diffVec obs) p = 1 := by simp [hup, hdiff_p]
    have huv_ne : u ≠ u + diffVec obs := by
      intro h
      have := congrFun h p
      rw [hup, hvp] at this
      exact absurd this (by decide)
    have hv0 : u + diffVec obs ≠ 0 := by
      intro h
      have := congrFun h p
      simp [hvp] at this
    refine ⟨⟨?_, Finset.card_pair huv_ne⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu0.symm, hv0.symm⟩
    · intro i
      rw [priceV_pair_axis u (u + diffVec obs) huv_ne i]
      rcases hobsVals i with h0 | h1 | h2
      · have hu1 : u i = 1 := by rw [hu_base i (by omega)]; simp [baseVec, h0]
        have hd0 : diffVec obs i = 0 := by simp [diffVec, h0]
        simp [h0, hu1, hd0]
      · have hd1 : diffVec obs i = 1 := by simp [diffVec, h1]
        rcases zmod2_cases (u i) with hu | hu <;> simp [h1, hu, hd1] <;> decide
      · have hu0' : u i = 0 := by rw [hu_base i (by omega)]; simp [baseVec, h2]
        have hd0 : diffVec obs i = 0 := by simp [diffVec, h2]
        simp [h2, hu0', hd0]

lemma rep_unique {r : ℕ} (obs : Fin r → ℕ) (p : Fin r) (hp : obs p = 1)
    {u1 u2 : Vec r} (hu1 : u1 p = 0) (hu2 : u2 p = 0)
    (heq : ({u1, u1 + diffVec obs} : Finset (Vec r)) = {u2, u2 + diffVec obs}) :
    u1 = u2 := by
  have hmem : u1 ∈ ({u2, u2 + diffVec obs} : Finset (Vec r)) := by rw [← heq]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with rfl | hmem2
  · rfl
  · rw [Finset.mem_singleton] at hmem2
    exfalso
    have := congrFun hmem2 p
    simp [hu1, hu2, diffVec, hp] at this

lemma card_fitsObsV {r : ℕ} {obs : Fin r → ℕ} (hex : ∃ X, fitsObsV obs X) :
    let s := (Finset.univ.filter (fun i : Fin r => obs i = 1)).card
    Nat.card {X : Finset (Vec r) // fitsObsV obs X} =
      2 ^ (s - 1) - (if (Finset.univ.filter (fun i : Fin r => obs i = 0)).card = 0 then 1 else 0) := by
  intro s
  let S1 := Finset.univ.filter (fun i : Fin r => obs i = 1)
  let S0 := Finset.univ.filter (fun i : Fin r => obs i = 0)
  have hS1_ne : S1.Nonempty := (obs_props_of_exists hex).2
  let p : Fin r := S1.min' hS1_ne
  have hpS1 : p ∈ S1 := S1.min'_mem hS1_ne
  have hp : obs p = 1 := (Finset.mem_filter.mp hpS1).2
  let P1 := S1.erase p
  have hP1_card : P1.card = s - 1 := by
    have := Finset.card_erase_add_one hpS1
    dsimp only [P1, s, S1] at this ⊢
    omega
  let mkVec : (↥P1 → Bool) → Vec r := fun b i =>
    if h : i ∈ P1 then (if b ⟨i, h⟩ then 1 else 0) else baseVec obs i
  have hmk_base : ∀ b i, obs i ≠ 1 → mkVec b i = baseVec obs i := by
    intro b i hi1
    have hnot : i ∉ P1 := fun hmem => hi1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2
    simp [mkVec, hnot]
  have hmk_p : ∀ b, mkVec b p = 0 := by
    intro b
    have hnot : p ∉ P1 := Finset.notMem_erase p S1
    simp [mkVec, hnot, baseVec, hp]
  have hmk_zero : ∀ b, mkVec b = 0 ↔ S0.card = 0 ∧ ∀ j : ↥P1, b j = false := by
    intro b
    constructor
    · intro h0
      have hS0 : S0.card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hi0_obs : obs i0 = 0 := (Finset.mem_filter.mp hi0).2
        have hval := congrFun h0 i0
        rw [hmk_base b i0 (by omega)] at hval
        simp [baseVec, hi0_obs] at hval
      refine ⟨hS0, fun ⟨j, hj⟩ => ?_⟩
      have hval := congrFun h0 j
      simp only [mkVec, dif_pos hj, Pi.zero_apply] at hval
      by_cases hbj : b ⟨j, hj⟩ = true
      · simp [hbj] at hval
      · simp_all
    · rintro ⟨hS0, hbf⟩
      ext i
      by_cases hi : i ∈ P1
      · simp [mkVec, hi, hbf ⟨i, hi⟩]
      · simp only [mkVec, dif_neg hi, baseVec, Pi.zero_apply]
        split_ifs with hobs0
        · exfalso
          have hi0 : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hobs0⟩
          rw [Finset.card_eq_zero.mp hS0] at hi0
          exact Finset.notMem_empty i hi0
        · rfl
  let SubT := {b : ↥P1 → Bool // ¬(S0.card = 0 ∧ ∀ j : ↥P1, b j = false)}
  have hequiv : {X : Finset (Vec r) // fitsObsV obs X} ≃ SubT :=
    { toFun := fun ⟨X, hX⟩ =>
        let u := Classical.choose ((fitsObsV_iff_exists_rep hex p hp X).mp hX)
        have hu := Classical.choose_spec ((fitsObsV_iff_exists_rep hex p hp X).mp hX)
        let b : ↥P1 → Bool := fun j => decide (u j.1 ≠ 0)
        ⟨b, by
          rintro ⟨hS0, hbf⟩
          apply hu.2.2.1
          ext i
          by_cases hi : i ∈ P1
          · have hbj := hbf ⟨i, hi⟩
            simp only [b, decide_eq_false_iff_not, not_not] at hbj
            exact hbj
          · have hi1 : obs i ≠ 1 ∨ i = p := by
              by_cases hip : i = p
              · right; exact hip
              · left; intro hi1; exact hi (Finset.mem_erase.mpr ⟨hip, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩⟩)
            rcases hi1 with hi1 | rfl
            · rw [hu.1 i hi1]
              dsimp only [baseVec]
              split_ifs with hobs0
              · exfalso
                have := Finset.card_eq_zero.mp hS0
                have hmem : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hobs0⟩
                rw [this] at hmem; exact Finset.notMem_empty i hmem
              · rfl
            · exact hu.2.1⟩
      invFun := fun ⟨b, hb⟩ =>
        ⟨{mkVec b, mkVec b + diffVec obs}, (fitsObsV_iff_exists_rep hex p hp _).mpr
          ⟨mkVec b, hmk_base b, hmk_p b, fun h0 => hb ((hmk_zero b).mp h0), rfl⟩⟩
      left_inv := by
        rintro ⟨X, hX⟩
        apply Subtype.ext
        let u := Classical.choose ((fitsObsV_iff_exists_rep hex p hp X).mp hX)
        have hu := Classical.choose_spec ((fitsObsV_iff_exists_rep hex p hp X).mp hX)
        have hmk_eq_u : mkVec (fun j => decide (u j.1 ≠ 0)) = u := by
          ext i
          by_cases hi : i ∈ P1
          · simp only [mkVec, dif_pos hi]
            rcases zmod2_cases (u i) with h0 | h1
            · simp [h0]
            · simp [h1]
          · have hi1 : obs i ≠ 1 ∨ i = p := by
              by_cases hip : i = p
              · right; exact hip
              · left; intro hi1; exact hi (Finset.mem_erase.mpr ⟨hip, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩⟩)
            rcases hi1 with hi1 | rfl
            · simp only [mkVec, dif_neg hi]
              exact (hu.1 i hi1).symm
            · simp only [mkVec, dif_neg hi, baseVec, hp]
              change (0 : ZMod 2) = u p
              exact hu.2.1.symm
        dsimp only
        rw [hmk_eq_u, ← hu.2.2.2]
      right_inv := by
        rintro ⟨b, hb⟩
        apply Subtype.ext
        have hX : fitsObsV obs {mkVec b, mkVec b + diffVec obs} :=
          (fitsObsV_iff_exists_rep hex p hp _).mpr
            ⟨mkVec b, hmk_base b, hmk_p b, fun h0 => hb ((hmk_zero b).mp h0), rfl⟩
        have hu := Classical.choose_spec
          ((fitsObsV_iff_exists_rep hex p hp {mkVec b, mkVec b + diffVec obs}).mp hX)
        have hueq : Classical.choose
            ((fitsObsV_iff_exists_rep hex p hp {mkVec b, mkVec b + diffVec obs}).mp hX) = mkVec b :=
          rep_unique obs p hp hu.2.1 (hmk_p b) hu.2.2.2.symm
        ext ⟨j, hj⟩
        dsimp only
        rw [hueq]
        simp only [mkVec, dif_pos hj]
        cases b ⟨j, hj⟩ <;> decide }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card]
  have hcardB : Fintype.card (↥P1 → Bool) = 2 ^ (s - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hP1_card]
  by_cases hS0 : S0.card = 0
  · rw [if_pos hS0]
    have heqSub : SubT ≃ {b : ↥P1 → Bool // b ≠ (fun _ => false)} :=
      { toFun := fun ⟨b, hb⟩ => ⟨b, fun heq => hb ⟨hS0, fun j => congrFun heq j⟩⟩
        invFun := fun ⟨b, hb⟩ => ⟨b, fun ⟨_, hbf⟩ => hb (funext hbf)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_ne : Fintype.card {b : ↥P1 → Bool // b ≠ (fun _ => false)} = 2 ^ (s - 1) - 1 := by
      rw [Fintype.card_subtype_compl, hcardB]
      have h1 : Fintype.card {b : ↥P1 → Bool // b = (fun _ => false)} = 1 := Fintype.card_unique
      rw [h1]
    rw [Fintype.card_congr heqSub, hcard_ne]
  · rw [if_neg hS0]
    have heqSub : SubT ≃ (↥P1 → Bool) :=
      { toFun := fun ⟨b, _⟩ => b
        invFun := fun b => ⟨b, fun ⟨h, _⟩ => hS0 h⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqSub, hcardB]
    omega

lemma priceV_pair_dichotomy {r : ℕ} {obs : Fin r → ℕ} (hex : ∃ X, fitsObsV obs X)
    (X : Finset (Vec r)) (hX : fitsObsV obs X) (a : Vec r) :
    (dotV a (diffVec obs) = 1 → priceV X a = 1) ∧
    (dotV a (diffVec obs) = 0 → priceV X a = 0 ∨ priceV X a = 2) := by
  have hp : obs ((obs_props_of_exists hex).2.choose) = 1 :=
    (Finset.mem_filter.mp ((obs_props_of_exists hex).2.choose_spec)).2
  obtain ⟨u, _, hup, _, rfl⟩ :=
    (fitsObsV_iff_exists_rep hex _ hp X).mp hX
  have huv_ne : u ≠ u + diffVec obs := by
    intro h
    have := congrFun h ((obs_props_of_exists hex).2.choose)
    simp [hup, diffVec, hp] at this
  constructor
  · intro hd1
    have hdot2 : dotV a (u + diffVec obs) = dotV a u + 1 := by rw [dotV_add, hd1]
    rcases zmod2_cases (dotV a u) with h0 | h1
    · have hf : ({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0) = {u} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · rfl
          · exfalso; rw [hdot2, h0] at hz; exact absurd hz (by decide)
        · rintro rfl; exact ⟨Or.inl rfl, h0⟩
      change (({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0)).card = 1
      rw [hf, Finset.card_singleton]
    · have h0' : dotV a (u + diffVec obs) = 0 := by rw [hdot2, h1]; decide
      have hf : ({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0) = {u + diffVec obs} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hz⟩
          · exfalso; rw [h1] at hz; exact absurd hz (by decide)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h0'⟩
      change (({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0)).card = 1
      rw [hf, Finset.card_singleton]
  · intro hd0
    have hdot2 : dotV a (u + diffVec obs) = dotV a u := by rw [dotV_add, hd0, add_zero]
    rcases zmod2_cases (dotV a u) with h0 | h1
    · right
      have h0' : dotV a (u + diffVec obs) = 0 := hdot2.trans h0
      have hf : ({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0) = {u, u + diffVec obs} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
      change (({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0)).card = 2
      rw [hf, Finset.card_pair huv_ne]
    · left
      have h1' : dotV a (u + diffVec obs) = 1 := hdot2.trans h1
      have hf : ({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hz⟩
        · rw [h1] at hz; exact absurd hz (by decide)
        · rw [h1'] at hz; exact absurd hz (by decide)
      change (({u, u + diffVec obs} : Finset (Vec r)).filter (fun z => dotV a z = 0)).card = 0
      rw [hf, Finset.card_empty]

lemma priceV_eq_of_decide {r : ℕ} {obs : Fin r → ℕ} (hex : ∃ X, fitsObsV obs X)
    {X Y : Finset (Vec r)} (hX : fitsObsV obs X) (hY : fitsObsV obs Y) (a : Vec r)
    (hdec : decide (priceV X a = 0) = decide (priceV Y a = 0)) :
    priceV X a = priceV Y a := by
  have dX := priceV_pair_dichotomy hex X hX a
  have dY := priceV_pair_dichotomy hex Y hY a
  rcases zmod2_cases (dotV a (diffVec obs)) with hd0 | hd1
  · rcases dX.2 hd0 with hX0 | hX2 <;> rcases dY.2 hd0 with hY0 | hY2
    · omega
    · simp [hX0, hY2] at hdec
    · simp [hX2, hY0] at hdec
    · omega
  · rw [dX.1 hd1, dY.1 hd1]

lemma recovery_equiv {r : ℕ} (obs : Fin r → ℕ) (hex : ∃ X, fitsObsV obs X) (m : ℕ) :
    let L := Nat.card {X : Finset (Vec r) // fitsObsV obs X}
    let batch :=
      ∃ G : Finset (Vec r), G.card ≤ m ∧
        (∀ a ∈ G, (Finset.univ.filter (fun i : Fin r => a i ≠ 0)).card = 2) ∧
        ∀ X Y : Finset (Vec r), fitsObsV obs X → fitsObsV obs Y →
          (∀ a ∈ G, priceV X a = priceV Y a) → X = Y
    let adaptive :=
      ∃ (next : List ℕ → Vec r) (trace : Finset (Vec r) → Fin m → ℕ),
        (∀ X : Finset (Vec r), fitsObsV obs X → ∀ i : Fin m,
          trace X i = priceV X (next ((List.ofFn (trace X)).take i.val))) ∧
        ∀ X Y : Finset (Vec r), fitsObsV obs X → fitsObsV obs Y → trace X = trace Y → X = Y
    (batch ↔ L ≤ 2 ^ m) ∧ (adaptive ↔ L ≤ 2 ^ m) := by
  intro L batch adaptive
  have hbatch_to_le : batch → L ≤ 2 ^ m := by
    rintro ⟨G, hGm, _, hsep⟩
    let enc : {X : Finset (Vec r) // fitsObsV obs X} → (↥G → Bool) :=
      fun X a => decide (priceV X.1 a.1 = 0)
    have hinj : Function.Injective enc := by
      rintro ⟨X, hX⟩ ⟨Y, hY⟩ heq
      apply Subtype.ext
      apply hsep X Y hX hY
      intro a ha
      have hdec := congrFun heq ⟨a, ha⟩
      exact priceV_eq_of_decide hex hX hY a hdec
    have hle := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
    dsimp only [L]
    rw [Nat.card_eq_fintype_card]
    exact le_trans hle (Nat.pow_le_pow_right (by omega) hGm)
  have hadapt_to_le : adaptive → L ≤ 2 ^ m := by
    rintro ⟨next, trace, hrun, hsep⟩
    let enc : {X : Finset (Vec r) // fitsObsV obs X} → (Fin m → Bool) :=
      fun X i => decide (trace X.1 i = 0)
    have hinj : Function.Injective enc := by
      rintro ⟨X, hX⟩ ⟨Y, hY⟩ heq
      apply Subtype.ext
      apply hsep X Y hX hY
      ext i
      suffices hstrong : ∀ k (hk : k < m), trace X ⟨k, hk⟩ = trace Y ⟨k, hk⟩ from hstrong i.val i.isLt
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have htake : (List.ofFn (trace X)).take k = (List.ofFn (trace Y)).take k := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_take, List.getElem_ofFn]
            have hjk : j < k := by
              simp only [List.length_take, List.length_ofFn, lt_min_iff] at hj1
              exact hj1.1
            exact ih j hjk (lt_trans hjk hk)
        rw [hrun X hX ⟨k, hk⟩, hrun Y hY ⟨k, hk⟩, htake]
        have hdec : decide (priceV X (next ((List.ofFn (trace Y)).take k)) = 0) =
            decide (priceV Y (next ((List.ofFn (trace Y)).take k)) = 0) := by
          have h1 := hrun X hX ⟨k, hk⟩
          have h2 := hrun Y hY ⟨k, hk⟩
          rw [htake] at h1
          rw [← h1, ← h2]
          exact congrFun heq ⟨k, hk⟩
        exact priceV_eq_of_decide hex hX hY _ hdec
    have hle := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    dsimp only [L]
    rw [Nat.card_eq_fintype_card]
    exact hle
  have hle_to_batch : L ≤ 2 ^ m → batch := by
    intro hLm
    by_cases hL1 : L ≤ 1
    · refine ⟨∅, by simp, by simp, fun X Y hX hY _ => ?_⟩
      have hsub : Subsingleton {X : Finset (Vec r) // fitsObsV obs X} :=
        Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])
      exact congrArg Subtype.val (Subsingleton.elim (⟨X, hX⟩ : {X : Finset (Vec r) // fitsObsV obs X}) ⟨Y, hY⟩)
    · have hLge2 : 2 ≤ L := by omega
      have hLform := card_fitsObsV hex
      dsimp only at hLform
      let S1 := Finset.univ.filter (fun i : Fin r => obs i = 1)
      let S0 := Finset.univ.filter (fun i : Fin r => obs i = 0)
      let s := S1.card
      have hs_le_m : s - 1 ≤ m := by
        have hpow_ge : 2 ≤ 2 ^ (s - 1) := by
          have h1 : L ≤ 2 ^ (s - 1) := by
            dsimp only [L]
            rw [hLform]
            exact Nat.sub_le _ _
          exact le_trans hLge2 h1
        have hs1_pos : 1 ≤ s - 1 := by
          by_contra h0
          have hs1_0 : s - 1 = 0 := by omega
          rw [hs1_0] at hpow_ge
          omega
        by_cases hs1 : s - 1 = 1
        · rw [hs1]
          by_contra hm0
          have hm : m = 0 := by omega
          rw [hm, pow_zero] at hLm
          omega
        · have hs2 : 2 ≤ s - 1 := by omega
          have hpow2 : 2 ^ (s - 2) < L := by
            dsimp only [L]
            rw [hLform]
            change 2 ^ (S1.card - 2) < 2 ^ (S1.card - 1) - (if S0.card = 0 then 1 else 0)
            have h1 : 2 ^ (S1.card - 1) = 2 * 2 ^ (S1.card - 2) := by
              rw [show S1.card - 1 = (S1.card - 2) + 1 by omega, pow_succ', mul_comm]
            have h2 : 2 ≤ 2 ^ (S1.card - 2) := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ S1.card - 2)
              simpa using this
            have h3 : (if S0.card = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
          have hltm : 2 ^ (s - 2) < 2 ^ m := lt_of_lt_of_le hpow2 hLm
          have hsm : s - 2 < m := by
            by_contra hge
            exact absurd ((Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : m ≤ s - 2))) (not_le_of_gt hltm)
          omega
      have hS1_ne : S1.Nonempty := (obs_props_of_exists hex).2
      let p : Fin r := S1.min' hS1_ne
      have hpS1 : p ∈ S1 := S1.min'_mem hS1_ne
      have hp : obs p = 1 := (Finset.mem_filter.mp hpS1).2
      let mask : Fin r → Vec r := fun q j => if j = p ∨ j = q then 1 else 0
      let G : Finset (Vec r) := (S1.erase p).image mask
      refine ⟨G, ?_, ?_, ?_⟩
      · calc G.card ≤ (S1.erase p).card := Finset.card_image_le
          _ = s - 1 := by have := Finset.card_erase_add_one hpS1; dsimp only [s]; omega
          _ ≤ m := hs_le_m
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨q, hq, rfl⟩
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hfilt : Finset.univ.filter (fun i : Fin r => mask q i ≠ 0) = {p, q} := by
          ext i; simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          split_ifs with h <;> simp [h]
        rw [hfilt, Finset.card_pair hqp.symm]
      · intro X Y hX hY hG
        obtain ⟨uX, huX_base, huXp, _, rfl⟩ := (fitsObsV_iff_exists_rep hex p hp X).mp hX
        obtain ⟨uY, huY_base, huYp, _, rfl⟩ := (fitsObsV_iff_exists_rep hex p hp Y).mp hY
        have hu_eq : uX = uY := by
          ext q
          by_cases hqp : q = p
          · subst hqp; rw [huXp, huYp]
          · by_cases hqS1 : q ∈ S1
            · have hq_er : q ∈ S1.erase p := Finset.mem_erase.mpr ⟨hqp, hqS1⟩
              have hq_obs : obs q = 1 := (Finset.mem_filter.mp hqS1).2
              have hmemG : mask q ∈ G := Finset.mem_image.mpr ⟨q, hq_er, rfl⟩
              have hpeq := hG (mask q) hmemG
              have hdot_diff : dotV (mask q) (diffVec obs) = 0 := by
                dsimp only [dotV, mask, diffVec]
                have hsupp : ∀ i : Fin r, (if i = p ∨ i = q then (1 : ZMod 2) else 0) *
                    (if obs i = 1 then 1 else 0) = if i = p ∨ i = q then 1 else 0 := by
                  intro i
                  by_cases hi : i = p ∨ i = q
                  · rcases hi with rfl | rfl <;> simp [hp, hq_obs]
                  · simp [hi]
                simp_rw [hsupp]
                rw [← Finset.sum_filter]
                have hf : (Finset.univ.filter (fun i : Fin r => i = p ∨ i = q)) = {p, q} := by
                  ext i; simp
                rw [hf, Finset.sum_pair (Ne.symm hqp)]
                decide
              have hdX := (priceV_pair_dichotomy hex _ hX (mask q)).2 hdot_diff
              have hdY := (priceV_pair_dichotomy hex _ hY (mask q)).2 hdot_diff
              have hdot_uX : dotV (mask q) uX = uX q := by
                dsimp only [dotV, mask]
                have hsupp : ∀ i : Fin r, (if i = p ∨ i = q then (1 : ZMod 2) else 0) * uX i =
                    if i = p ∨ i = q then uX i else 0 := by
                  intro i; split_ifs <;> simp
                simp_rw [hsupp, ← Finset.sum_filter]
                have hf : (Finset.univ.filter (fun i : Fin r => i = p ∨ i = q)) = {p, q} := by
                  ext i; simp
                rw [hf, Finset.sum_pair (Ne.symm hqp), huXp, zero_add]
              have hdot_uY : dotV (mask q) uY = uY q := by
                dsimp only [dotV, mask]
                have hsupp : ∀ i : Fin r, (if i = p ∨ i = q then (1 : ZMod 2) else 0) * uY i =
                    if i = p ∨ i = q then uY i else 0 := by
                  intro i; split_ifs <;> simp
                simp_rw [hsupp, ← Finset.sum_filter]
                have hf : (Finset.univ.filter (fun i : Fin r => i = p ∨ i = q)) = {p, q} := by
                  ext i; simp
                rw [hf, Finset.sum_pair (Ne.symm hqp), huYp, zero_add]
              have huX_ne : uX ≠ uX + diffVec obs := by
                intro h; have := congrFun h p; simp [huXp, diffVec, hp] at this
              have huY_ne : uY ≠ uY + diffVec obs := by
                intro h; have := congrFun h p; simp [huYp, diffVec, hp] at this
              have hpx_0 : priceV {uX, uX + diffVec obs} (mask q) = 2 ↔ uX q = 0 := by
                have hdot_eq : dotV (mask q) (uX + diffVec obs) = uX q := by
                  rw [dotV_add, hdot_diff, add_zero, hdot_uX]
                constructor
                · intro h2
                  rcases zmod2_cases (uX q) with h0 | h1
                  · exact h0
                  · exfalso
                    have hfilt : ({uX, uX + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0) = ∅ := by
                      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                      rintro ⟨rfl | rfl, hz⟩
                      · rw [hdot_uX, h1] at hz; exact absurd hz (by decide)
                      · rw [hdot_eq, h1] at hz; exact absurd hz (by decide)
                    change (({uX, uX + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0)).card = 2 at h2
                    rw [hfilt, Finset.card_empty] at h2; omega
                · intro h0
                  have hfilt : ({uX, uX + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0) =
                      {uX, uX + diffVec obs} := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro h; exact h.1
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, hdot_uX.trans h0⟩
                      · exact ⟨Or.inr rfl, hdot_eq.trans h0⟩
                  change (({uX, uX + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0)).card = 2
                  rw [hfilt, Finset.card_pair huX_ne]
              have hpy_0 : priceV {uY, uY + diffVec obs} (mask q) = 2 ↔ uY q = 0 := by
                have hdot_eq : dotV (mask q) (uY + diffVec obs) = uY q := by
                  rw [dotV_add, hdot_diff, add_zero, hdot_uY]
                constructor
                · intro h2
                  rcases zmod2_cases (uY q) with h0 | h1
                  · exact h0
                  · exfalso
                    have hfilt : ({uY, uY + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0) = ∅ := by
                      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                      rintro ⟨rfl | rfl, hz⟩
                      · rw [hdot_uY, h1] at hz; exact absurd hz (by decide)
                      · rw [hdot_eq, h1] at hz; exact absurd hz (by decide)
                    change (({uY, uY + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0)).card = 2 at h2
                    rw [hfilt, Finset.card_empty] at h2; omega
                · intro h0
                  have hfilt : ({uY, uY + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0) =
                      {uY, uY + diffVec obs} := by
                    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · intro h; exact h.1
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, hdot_uY.trans h0⟩
                      · exact ⟨Or.inr rfl, hdot_eq.trans h0⟩
                  change (({uY, uY + diffVec obs} : Finset (Vec r)).filter (fun z => dotV (mask q) z = 0)).card = 2
                  rw [hfilt, Finset.card_pair huY_ne]
              rcases zmod2_cases (uX q) with hx0 | hx1 <;> rcases zmod2_cases (uY q) with hy0 | hy1
              · rw [hx0, hy0]
              · exfalso
                have hx2 := hpx_0.mpr hx0
                rw [hx2] at hpeq
                have hy2 := hpy_0.mp hpeq.symm
                rw [hy2] at hy1; exact absurd hy1 (by decide)
              · exfalso
                have hy2 := hpy_0.mpr hy0
                rw [hy2] at hpeq
                have hx2 := hpx_0.mp hpeq
                rw [hx2] at hx1; exact absurd hx1 (by decide)
              · rw [hx1, hy1]
            · have hq1 : obs q ≠ 1 := fun h => hqS1 (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
              rw [huX_base q hq1, huY_base q hq1]
        rw [hu_eq]
  have hbatch_to_adapt : batch → adaptive := by
    rintro ⟨G, hGm, _, hsep⟩
    let gList : List (Vec r) := G.toList
    let next : List ℕ → Vec r := fun hist => gList.getD hist.length 0
    let trace : Finset (Vec r) → Fin m → ℕ := fun X i => priceV X (gList.getD i.val 0)
    refine ⟨next, trace, ?_, ?_⟩
    · intro X _ i
      have hlen : ((List.ofFn (trace X)).take i.val).length = i.val := by
        simp only [List.length_take, List.length_ofFn]
        exact min_eq_left i.isLt.le
      dsimp only [next, trace]
      rw [hlen]
    · intro X Y hX hY htr
      apply hsep X Y hX hY
      intro a ha
      have haL : a ∈ gList := Finset.mem_toList.mpr ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp haL
      have hjm : j < m := lt_of_lt_of_le hj (by simpa [gList] using hGm)
      have ht := congrFun htr ⟨j, hjm⟩
      dsimp only [trace] at ht
      rw [List.getD_eq_getElem _ _ hj] at ht
      exact ht
  exact ⟨⟨hbatch_to_le, hle_to_batch⟩, ⟨hadapt_to_le, fun h => hbatch_to_adapt (hle_to_batch h)⟩⟩

end PairRecovery

end PEqualNP.Outside.L_meta_60469_aux

theorem PEqualNP.Outside.L_meta_60469 : (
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
  k % 2 = 1 → ∀ r : ℕ, 3 ≤ r → 2*(r+4) ≤ k →
    let V := Fin r → F
    ∀ ι : V →ₗ[F] K, Function.Injective ι →
      ∃ (C : Finset K) (pin : Fin r × Bool → K),
        C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
        Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          let ask := fun (X : Finset V) (a : V) (d : ℕ) =>
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
            ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
          let dot := fun (a x : V) => ∑ i, a i * x i
          let price := fun (X : Finset V) (a : V) => (X.filter (fun x => dot a x = 0)).card
          let pair := fun (X : Finset V) => (0 : V) ∉ X ∧ X.card = 2
          (∀ (X : Finset V), pair X → ∀ (a : V) (d : ℕ), (ask X a d ↔ price X a ≤ d)) ∧
            let axis := fun (i : Fin r) (j : Fin r) => if j = i then (1 : F) else 0
            ∀ obs : Fin r → ℕ,
              let fitsObs := fun (X : Finset V) => pair X ∧ ∀ i, price X (axis i) = obs i
              (∃ X, fitsObs X) →
                let L := Nat.card {X : Finset V // fitsObs X}
                let s := (Finset.univ.filter (fun i : Fin r => obs i = 1)).card
                L = 2^(s-1) - (if (Finset.univ.filter (fun i : Fin r => obs i = 0)).card = 0 then 1 else 0) ∧
                ∀ m : ℕ,
                  let batch :=
                    ∃ G : Finset V, G.card ≤ m ∧
                      (∀ a ∈ G, (Finset.univ.filter (fun i : Fin r => a i ≠ 0)).card = 2) ∧
                      ∀ X Y : Finset V, fitsObs X → fitsObs Y →
                        (∀ a ∈ G, price X a = price Y a) → X = Y
                  let adaptive :=
                    ∃ (next : List ℕ → V) (trace : Finset V → Fin m → ℕ),
                      (∀ X : Finset V, fitsObs X → ∀ i : Fin m,
                        trace X i = price X (next ((List.ofFn (trace X)).take i.val))) ∧
                      ∀ X Y : Finset V, fitsObs X → fitsObs Y → trace X = trace Y → X = Y
                  (batch ↔ L ≤ 2^m) ∧ (adaptive ↔ L ≤ 2^m)) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd r _hr3 hdim V ι hι
  obtain ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, hgad⟩ :=
    PEqualNP.Outside.L_meta_60469_aux.build_gadget_vec r hdim ι hι
  refine ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, ?_⟩
  intro basis bit hbit ask dot price pair
  have hask_iff : ∀ (S : Finset V), pair S → ∀ (a : V) (d : ℕ),
      ask S a d ↔ price S a ≤ d := by
    intro S ⟨h0S, _⟩ a d
    have hgad' := hgad S h0S a d
    dsimp only at hgad'
    rw [← hgad']
    dsimp only [ask]
    constructor
    · rintro ⟨D, hDZ, hDcard, hserv⟩
      have h0not : (0 : K) ∉ (S.image (fun x => (ι x)⁻¹) \ D) ∪
          (C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))) := by
        intro h0mem
        rcases Finset.mem_union.mp h0mem with h1 | h2
        · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h1).1 with ⟨v, hvS, hv0⟩
          have hiv : ι v = 0 := inv_eq_zero.mp hv0
          exact h0S (hι (hiv.trans (map_zero ι).symm) ▸ hvS)
        · rcases Finset.mem_union.mp h2 with hC | hP
          · exact (hCprops 0 hC).1 rfl
          · rcases Finset.mem_image.mp hP with ⟨i, _, hi0⟩
            exact (hpinProps _).1 hi0
      have h29768 := (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 _ h0not).mp hserv
      rcases h29768 with ⟨u, f, hf⟩
      refine ⟨D, hDZ, hDcard, u, f, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60469_aux.det_sum_eq_Q _).mp (hf z hz)
    · rintro ⟨D, hDZ, hDcard, u, f, hf⟩
      have h0not : (0 : K) ∉ (S.image (fun x => (ι x)⁻¹) \ D) ∪
          (C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))) := by
        intro h0mem
        rcases Finset.mem_union.mp h0mem with h1 | h2
        · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h1).1 with ⟨v, hvS, hv0⟩
          have hiv : ι v = 0 := inv_eq_zero.mp hv0
          exact h0S (hι (hiv.trans (map_zero ι).symm) ▸ hvS)
        · rcases Finset.mem_union.mp h2 with hC | hP
          · exact (hCprops 0 hC).1 rfl
          · rcases Finset.mem_image.mp hP with ⟨i, _, hi0⟩
            exact (hpinProps _).1 hi0
      refine ⟨D, hDZ, hDcard, (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 _ h0not).mpr ?_⟩
      refine ⟨u, f, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60469_aux.det_sum_eq_Q _).mpr (hf z hz)
  refine ⟨hask_iff, ?_⟩
  intro axis obs fitsObs hex
  have hL := PEqualNP.Outside.L_meta_60469_aux.card_fitsObsV (obs := obs) hex
  refine ⟨hL, fun m => ?_⟩
  exact PEqualNP.Outside.L_meta_60469_aux.recovery_equiv obs hex m
