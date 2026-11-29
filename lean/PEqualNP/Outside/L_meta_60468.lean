import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60468_aux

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

def S1 : Finset F4 := Finset.univ.filter (fun x : F4 => Q x = 1)
def U4 : Finset F4 := {u1, u2, u3, u4}

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma card_S1 : S1.card = 10 := by decide

lemma card_U4 : U4.card = 4 := by decide

lemma u4_ne_zero : ∀ u ∈ U4, u ≠ 0 := by decide

lemma uF_ne_zero : uF ≠ 0 := by decide

lemma uT_ne_zero : uT ≠ 0 := by decide

lemma uF_ne_uT : uF ≠ uT := by decide

lemma uF_not_mem_U4 : uF ∉ U4 := by decide

lemma uT_not_mem_U4 : uT ∉ U4 := by decide

lemma S1_ne_zero : ∀ x ∈ S1, x ≠ 0 := by decide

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

lemma coset_hits_S1 (v : F4) (hv0 : v ≠ 0) (hvQ : Q v = 0) (x : F4) (hx0 : x ≠ 0) (hxv : x ≠ v) :
    Q x = 1 ∨ Q (x + v) = 1 := by
  revert v x
  decide

lemma hyperplane_S1_le_six (c : F4) (hc : c ≠ 0) :
    (Finset.univ.filter (fun y : F4 => (∑ i : Fin 4, c i * y i) = 0 ∧ Q y = 1)).card ≤ 6 := by
  revert c
  decide

lemma linear_preserves_S1_bij (M : F4 →ₗ[ZMod 2] F4)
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
        rcases coset_hits_S1 v hv0 hvQ x hne.1 hne.2 with h1 | h2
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
      rcases coset_hits_S1 v hv0 hvQ x hx0 hxv with h1 | h2
      · exact hM x h1
      · have := hM (x + v) h2
        rwa [map_add, hv, add_zero] at this
    have h0mem : (0 : F4) ∈ Finset.univ.image M := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, map_zero M⟩
    have her : ((Finset.univ.image M).erase 0).card = 7 := by
      have := Finset.card_erase_add_one h0mem
      omega
    have hle6 := hyperplane_S1_le_six c hc0
    have hle := Finset.card_le_card hsub
    omega
  have hbij : Function.Bijective M := Finite.injective_iff_bijective.mp hinj
  refine ⟨hbij, fun x => ?_⟩
  have himg_eq : S1.image M = S1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM z (Finset.mem_filter.mp hz).2⟩
    · rw [Finset.card_image_of_injective S1 hinj]
  rcases zmod2_cases (Q x) with hx0 | hx1
  · rw [hx0]
    rcases zmod2_cases (Q (M x)) with hM0 | hM1
    · exact hM0
    · exfalso
      have hmem : M x ∈ S1.image M := by rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM1⟩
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

section Walsh

def chi (c : ZMod 2) : ℤ := if c = 0 then 1 else -1

lemma chi_zero : chi 0 = 1 := by decide

lemma chi_add (c d : ZMod 2) : chi (c + d) = chi c * chi d := by
  revert c d; decide

lemma chi_mul_self (c : ZMod 2) : chi c * chi c = 1 := by
  revert c; decide

lemma zmod2_add_of_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by
  revert a b; decide

lemma sum_chi_dot_eq {h : ℕ} (u u' : Fin h → ZMod 2) :
    (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * chi (∑ i, a i * u' i)) =
      if u = u' then (2 ^ h : ℤ) else 0 := by
  by_cases heq : u = u'
  · subst heq
    rw [if_pos rfl]
    calc (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * chi (∑ i, a i * u i))
        = ∑ _a : Fin h → ZMod 2, (1 : ℤ) := by
          apply Finset.sum_congr rfl; intro a _; exact chi_mul_self _
      _ = (Fintype.card (Fin h → ZMod 2) : ℤ) := by simp
      _ = (2 ^ h : ℤ) := by simp
  · rw [if_neg heq]
    have hne : ∃ i0 : Fin h, u i0 ≠ u' i0 := by
      by_contra hall; push_neg at hall; exact heq (funext hall)
    obtain ⟨i0, hi0⟩ := hne
    have hdiff : u i0 + u' i0 = 1 := zmod2_add_of_ne (u i0) (u' i0) hi0
    let flip : (Fin h → ZMod 2) → (Fin h → ZMod 2) := fun a => a + Pi.single i0 1
    have hflip_inv : ∀ a, flip (flip a) = a := by
      intro a; ext j
      simp only [flip, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = i0
      · subst hj; simp only [↓reduceIte]; rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      · simp [hj]
    have hflip_chi : ∀ a : Fin h → ZMod 2,
        chi (∑ i, flip a i * u i) * chi (∑ i, flip a i * u' i) =
          -(chi (∑ i, a i * u i) * chi (∑ i, a i * u' i)) := by
      intro a
      rw [← chi_add, ← chi_add]
      have hsum : (∑ i, flip a i * u i) + (∑ i, flip a i * u' i) =
          ((∑ i, a i * u i) + (∑ i, a i * u' i)) + 1 := by
        have h1 : ∀ i, flip a i * u i + flip a i * u' i =
            (a i * u i + a i * u' i) + (if i = i0 then 1 else 0) := by
          intro i
          simp only [flip, Pi.add_apply, Pi.single_apply]
          by_cases hi : i = i0
          · subst hi; simp only [↓reduceIte, add_mul, one_mul]; rw [← hdiff]; ring
          · simp [hi]
        calc (∑ i, flip a i * u i) + (∑ i, flip a i * u' i)
            = ∑ i, (flip a i * u i + flip a i * u' i) := (Finset.sum_add_distrib).symm
          _ = ∑ i, ((a i * u i + a i * u' i) + (if i = i0 then 1 else 0)) :=
              Finset.sum_congr rfl (fun i _ => h1 i)
          _ = (∑ i, (a i * u i + a i * u' i)) + ∑ i : Fin h, (if i = i0 then (1 : ZMod 2) else 0) :=
              Finset.sum_add_distrib
          _ = ((∑ i, a i * u i) + (∑ i, a i * u' i)) + 1 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0]; simp
      rw [hsum, chi_add]
      have : chi 1 = -1 := by decide
      rw [this]; ring
    have hS : (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * chi (∑ i, a i * u' i)) =
        -(∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * chi (∑ i, a i * u' i)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.ofBijective flip (Function.Involutive.bijective hflip_inv))]
      simp only [Equiv.ofBijective_apply, hflip_chi, Finset.sum_neg_distrib]
    omega

lemma walsh_slice_equiv {h t : ℕ}
    (J : Finset (Fin t → ZMod 2)) (h0J : (0 : Fin t → ZMod 2) ∉ J)
    (X Y : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))) :
    (∀ (a : Fin h → ZMod 2) (b : Fin t → ZMod 2), b ∉ J →
      (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card =
      (Y.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card) ↔
    (∀ (u : Fin h → ZMod 2) (b : Fin t → ZMod 2), b ∉ J →
      (X.filter (fun v => v.1 = u ∧ (∑ j, b j * v.2 j) = 0)).card =
      (Y.filter (fun v => v.1 = u ∧ (∑ j, b j * v.2 j) = 0)).card) := by
  let W : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2)) → (Fin h → ZMod 2) → (Fin t → ZMod 2) → ℤ :=
    fun S a b => ∑ v ∈ S, chi ((∑ i, a i * v.1 i) + (∑ j, b j * v.2 j))
  let L : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2)) → (Fin h → ZMod 2) → (Fin t → ZMod 2) → ℤ :=
    fun S u b => ∑ v ∈ S.filter (fun v => v.1 = u), chi (∑ j, b j * v.2 j)
  have hW_card : ∀ (S : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))) a b,
      W S a b = 2 * ((S.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card : ℤ) -
        (S.card : ℤ) := by
    intro S a b
    dsimp only [W]
    have hsplit : ∀ v : (Fin h → ZMod 2) × (Fin t → ZMod 2),
        chi ((∑ i, a i * v.1 i) + (∑ j, b j * v.2 j)) =
        (if (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0 then (2 : ℤ) else 0) - 1 := by
      intro v; unfold chi; split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    simp [Finset.sum_ite, mul_comm]
  have hL_card : ∀ (S : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))) u b,
      L S u b = 2 * ((S.filter (fun v => v.1 = u ∧ (∑ j, b j * v.2 j) = 0)).card : ℤ) -
        ((S.filter (fun v => v.1 = u)).card : ℤ) := by
    intro S u b
    dsimp only [L]
    have hsplit : ∀ v : (Fin h → ZMod 2) × (Fin t → ZMod 2),
        chi (∑ j, b j * v.2 j) =
        (if (∑ j, b j * v.2 j) = 0 then (2 : ℤ) else 0) - 1 := by
      intro v; unfold chi; split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext v
    simp [Finset.mem_filter, and_assoc]
  have hW_eq_L : ∀ (S : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))) a b,
      W S a b = ∑ u : Fin h → ZMod 2, chi (∑ i, a i * u i) * L S u b := by
    intro S a b
    dsimp only [W, L]
    have hpart : S = (Finset.univ : Finset (Fin h → ZMod 2)).biUnion (fun u => S.filter (fun v => v.1 = u)) := by
      ext v; simp
    have hpw : ((Finset.univ : Finset (Fin h → ZMod 2)) : Set (Fin h → ZMod 2)).PairwiseDisjoint
        (fun u => S.filter (fun v => v.1 = u)) := by
      intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hvu : v.1 = u := (Finset.mem_filter.mp hv).2
    rw [hvu, chi_add]
  have hL_inv : ∀ (S : Finset ((Fin h → ZMod 2) × (Fin t → ZMod 2))) u b,
      (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * W S a b) = (2 ^ h : ℤ) * L S u b := by
    intro S u b
    simp_rw [hW_eq_L, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u' : Fin h → ZMod 2,
        (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * (chi (∑ i, a i * u' i) * L S u' b)) =
          if u = u' then (2 ^ h : ℤ) * L S u' b else 0 := by
      intro u'
      have : (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * (chi (∑ i, a i * u' i) * L S u' b)) =
          (∑ a : Fin h → ZMod 2, chi (∑ i, a i * u i) * chi (∑ i, a i * u' i)) * L S u' b := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
      rw [this, sum_chi_dot_eq]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  have h2h_ne : (2 ^ h : ℤ) ≠ 0 := by positivity
  constructor
  · intro hK u b hb
    have hcard_eq : X.card = Y.card := by
      have h00 := hK 0 0 h0J
      simpa using h00
    have hW_eq : ∀ b', b' ∉ J → ∀ a, W X a b' = W Y a b' := by
      intro b' hb' a
      rw [hW_card, hW_card, hK a b' hb', hcard_eq]
    have hL_eq : ∀ b', b' ∉ J → L X u b' = L Y u b' := by
      intro b' hb'
      have h1 : (2 ^ h : ℤ) * L X u b' = (2 ^ h : ℤ) * L Y u b' := by
        rw [← hL_inv, ← hL_inv]
        apply Finset.sum_congr rfl; intro a _; rw [hW_eq b' hb' a]
      exact mul_left_cancel₀ h2h_ne h1
    have hslice : (X.filter (fun v => v.1 = u)).card = (Y.filter (fun v => v.1 = u)).card := by
      have h0 := hL_eq 0 h0J
      rw [hL_card, hL_card] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, and_true] at h0
      omega
    have hLb := hL_eq b hb
    rw [hL_card, hL_card, hslice] at hLb
    omega
  · intro hloc a b hb
    have hslice : ∀ u, (X.filter (fun v => v.1 = u)).card = (Y.filter (fun v => v.1 = u)).card := by
      intro u
      have h0 := hloc u 0 h0J
      simpa using h0
    have hcard_eq : X.card = Y.card := by
      have hX : X.card = ∑ u : Fin h → ZMod 2, (X.filter (fun v => v.1 = u)).card := by
        have hpart : X = (Finset.univ : Finset (Fin h → ZMod 2)).biUnion (fun u => X.filter (fun v => v.1 = u)) := by
          ext v; simp
        have hpw : ((Finset.univ : Finset (Fin h → ZMod 2)) : Set (Fin h → ZMod 2)).PairwiseDisjoint
            (fun u => X.filter (fun v => v.1 = u)) := by
          intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc X.card = ((Finset.univ : Finset (Fin h → ZMod 2)).biUnion (fun u => X.filter (fun v => v.1 = u))).card := by rw [← hpart]
          _ = ∑ u : Fin h → ZMod 2, (X.filter (fun v => v.1 = u)).card := Finset.card_biUnion hpw
      have hY : Y.card = ∑ u : Fin h → ZMod 2, (Y.filter (fun v => v.1 = u)).card := by
        have hpart : Y = (Finset.univ : Finset (Fin h → ZMod 2)).biUnion (fun u => Y.filter (fun v => v.1 = u)) := by
          ext v; simp
        have hpw : ((Finset.univ : Finset (Fin h → ZMod 2)) : Set (Fin h → ZMod 2)).PairwiseDisjoint
            (fun u => Y.filter (fun v => v.1 = u)) := by
          intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro v h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc Y.card = ((Finset.univ : Finset (Fin h → ZMod 2)).biUnion (fun u => Y.filter (fun v => v.1 = u))).card := by rw [← hpart]
          _ = ∑ u : Fin h → ZMod 2, (Y.filter (fun v => v.1 = u)).card := Finset.card_biUnion hpw
      rw [hX, hY]
      exact Finset.sum_congr rfl (fun u _ => hslice u)
    have hW_eq : W X a b = W Y a b := by
      rw [hW_eq_L, hW_eq_L]
      apply Finset.sum_congr rfl
      intro u _
      rw [hL_card, hL_card, hloc u b hb, hslice u]
    rw [hW_card, hW_card, hcard_eq] at hW_eq
    omega

end Walsh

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
    let Cinv : Finset K := S1.image (fun x => embE x) ∪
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
    obtain ⟨hMbij, hMQ⟩ := linear_preserves_S1_bij M hM_S1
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
  let C0inv : Finset K := S1.image (fun x => embE x)
  let C1inv : Finset K := ((Finset.univ : Finset (Fin (h + t))) ×ˢ U4).image
    (fun p => ι (stdV p.1) + embE p.2)
  let Cinv : Finset K := C0inv ∪ C1inv
  let C : Finset K := Cinv.image Inv.inv
  let pinInv : Fin (h + t) × Bool → K := fun p => ι (stdV p.1) + embE (if p.2 then uT else uF)
  let pin : Fin (h + t) × Bool → K := fun p => (pinInv p)⁻¹
  have hC0_card : C0inv.card = 10 := by
    rw [Finset.card_image_of_injective S1 hembE_inj, card_S1]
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
      have hx0 := S1_ne_zero x hx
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

end Gadget

lemma build_gadget_r {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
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
  let ι' : ((Fin r → ZMod 2) × (Fin 0 → ZMod 2)) →ₗ[ZMod 2] K :=
    ι.comp (LinearMap.fst (ZMod 2) (Fin r → ZMod 2) (Fin 0 → ZMod 2))
  have hι' : Function.Injective ι' := by
    intro p q hpq
    exact Prod.ext (hι hpq) (Subsingleton.elim _ _)
  obtain ⟨C, pin, h1, h2, h3, h4, h5⟩ := build_gadget r 0 (by simpa using hdim) ι' hι'
  have hrange : ∀ z, z ∈ LinearMap.range ι → z ∈ LinearMap.range ι' := by
    rintro z ⟨x, rfl⟩
    exact ⟨(x, 0), rfl⟩
  refine ⟨C, pin, h1, fun z hz => ⟨(h2 z hz).1, fun hm => (h2 z hz).2 (hrange _ hm)⟩, h3,
    fun p => ⟨(h4 p).1, (h4 p).2.1, fun hm => (h4 p).2.2 (hrange _ hm)⟩, ?_⟩
  intro X h0X a d
  let emb : (Fin r → ZMod 2) ↪ ((Fin r → ZMod 2) × (Fin 0 → ZMod 2)) :=
    ⟨fun x => (x, 0), fun x y hxy => congrArg Prod.fst hxy⟩
  have h0X' : (0 : (Fin r → ZMod 2) × (Fin 0 → ZMod 2)) ∉ X.map emb := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨x, hx, hx0⟩
    have : x = 0 := congrArg Prod.fst hx0
    exact h0X (this ▸ hx)
  have key := h5 (X.map emb) h0X' a 0 d
  have hZ : (X.map emb).image (fun x => (ι' x)⁻¹) = X.image (fun x => (ι x)⁻¹) := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  have happ : ∀ i : Fin r, Fin.append a (0 : Fin 0 → ZMod 2) i = a i := fun i =>
    Fin.append_left a 0 i
  have hT : (Finset.univ.image (fun i : Fin (r + 0) => pin (i, decide (Fin.append a 0 i ≠ 0)))) =
      Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0))) := by
    refine congrArg (fun g => Finset.image g Finset.univ) ?_
    funext i
    rw [happ i]
  have hcount : ((X.map emb).filter (fun v => (∑ i, a i * v.1 i) + (∑ j, (0 : Fin 0 → ZMod 2) j * v.2 j) = 0)).card =
      (X.filter (fun x => (∑ i, a i * x i) = 0)).card := by
    rw [Finset.filter_map, Finset.card_map]
    apply congrArg
    apply Finset.filter_congr
    intro x _
    simp [emb]
  dsimp only at key ⊢
  rw [hZ, hT, hcount] at key
  exact key

end PEqualNP.Outside.L_meta_60468_aux

namespace PEqualNP.Outside.L_meta_60468

def dt {r : ℕ} (a x : Fin r → ZMod 2) : ZMod 2 := ∑ i, a i * x i

lemma dt_add_right {r : ℕ} (a x y : Fin r → ZMod 2) : dt a (x + y) = dt a x + dt a y := by
  simp [dt, mul_add, Finset.sum_add_distrib]

lemma dt_add_left {r : ℕ} (a b x : Fin r → ZMod 2) : dt (a + b) x = dt a x + dt b x := by
  simp [dt, add_mul, Finset.sum_add_distrib]

lemma dt_single {r : ℕ} (i : Fin r) (u : Fin r → ZMod 2) : dt (Pi.single i 1) u = u i := by
  simp [dt, Pi.single_apply]

lemma z2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma vadd_eq_zero {r : ℕ} (u v : Fin r → ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    revert this
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize u i = p
    generalize v i = q
    revert p q
    decide
  · rintro rfl
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize u i = p
    revert p
    decide

lemma card_V (r : ℕ) : (Finset.univ : Finset (Fin r → ZMod 2)).card = 2 ^ r := by
  simp [Finset.card_univ, ZMod.card]

lemma exists_not_mem' {r : ℕ} (s : Finset (Fin r → ZMod 2)) (hs : s.card < 2 ^ r) : ∃ x, x ∉ s := by
  by_contra h
  push_neg at h
  have : s = Finset.univ := Finset.eq_univ_of_forall h
  rw [this, card_V] at hs
  exact lt_irrefl _ hs

lemma price_pair {r : ℕ} (a x y : Fin r → ZMod 2) (hxy : x ≠ y) :
    (({x, y} : Finset (Fin r → ZMod 2)).filter (fun z => dt a z = 0)).card =
      (if dt a x = 0 then 1 else 0) + (if dt a y = 0 then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_pair hxy]

lemma bits0 (p x y : ZMod 2) :
    (if p = 0 then 1 else 0) + (if p + (x + y) = 0 then 1 else 0) ≠
      (if p + x = 0 then 1 else 0) + (if p + y = 0 then (1 : ℕ) else 0) → x = 1 ∧ y = 1 := by
  revert p x y; decide

lemma bits1 (p1 p2 q1 q2 : ZMod 2) (h : p1 + p2 + (q1 + q2) = 1) :
    (if p1 = 0 then 1 else 0) + (if p2 = 0 then 1 else 0) ≠
      (if q1 = 0 then 1 else 0) + (if q2 = 0 then (1 : ℕ) else 0) := by
  revert p1 p2 q1 q2; decide

lemma bits2 (p1 p2 q1 q2 : ZMod 2) (hs : p1 + p2 = q1 + q2) (hu : p1 + q1 = 1) (hv : p2 + q1 = 1) :
    (if p1 = 0 then 1 else 0) + (if p2 = 0 then 1 else 0) ≠
      (if q1 = 0 then 1 else 0) + (if q2 = 0 then (1 : ℕ) else 0) := by
  revert p1 p2 q1 q2; decide

lemma robust_iff {r : ℕ} (hr : 3 ≤ r) (G : Finset (Fin r → ZMod 2)) (e : ℕ) :
    (∀ X Y : Finset (Fin r → ZMod 2), ((0 : Fin r → ZMod 2) ∉ X ∧ X.card = 2) →
      ((0 : Fin r → ZMod 2) ∉ Y ∧ Y.card = 2) → X ≠ Y →
      e < (G.filter (fun a => (X.filter (fun x => dt a x = 0)).card ≠
        (Y.filter (fun x => dt a x = 0)).card)).card) ↔
    ∀ u v : Fin r → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      e < (G.filter (fun a => dt a u = 1 ∧ dt a v = 1)).card := by
  have h8 : 4 < 2 ^ r := by
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  constructor
  · intro hrob u v hu hv huv
    obtain ⟨x, hx⟩ := exists_not_mem' ({0, u + v, u, v} : Finset (Fin r → ZMod 2))
      (lt_of_le_of_lt Finset.card_le_four h8)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨hx0, hxs, hxu, hxv⟩ := hx
    have hs : u + v ≠ 0 := fun h => huv ((vadd_eq_zero u v).mp h)
    have hne1 : x ≠ x + (u + v) := by
      intro h
      apply hs
      have h' : x + 0 = x + (u + v) := by rw [add_zero]; exact h
      exact (add_left_cancel h').symm
    have hx0' : x + (u + v) ≠ 0 := fun h => hxs ((vadd_eq_zero _ _).mp h)
    have hxu0 : x + u ≠ 0 := fun h => hxu ((vadd_eq_zero _ _).mp h)
    have hxv0 : x + v ≠ 0 := fun h => hxv ((vadd_eq_zero _ _).mp h)
    have hne2 : x + u ≠ x + v := fun h => huv (add_left_cancel h)
    have hXY : ({x, x + (u + v)} : Finset (Fin r → ZMod 2)) ≠ {x + u, x + v} := by
      intro h
      have hm : x ∈ ({x + u, x + v} : Finset (Fin r → ZMod 2)) := by
        rw [← h]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1
      · apply hu
        have h' : x + 0 = x + u := by rw [add_zero]; exact h1
        exact (add_left_cancel h').symm
      · apply hv
        have h' : x + 0 = x + v := by rw [add_zero]; exact h1
        exact (add_left_cancel h').symm
    have hX : (0 : Fin r → ZMod 2) ∉ ({x, x + (u + v)} : Finset (Fin r → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hx0, Ne.symm hx0'⟩
    have hY : (0 : Fin r → ZMod 2) ∉ ({x + u, x + v} : Finset (Fin r → ZMod 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxu0, Ne.symm hxv0⟩
    have hlt := hrob _ _ ⟨hX, Finset.card_pair hne1⟩ ⟨hY, Finset.card_pair hne2⟩ hXY
    refine lt_of_lt_of_le hlt (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have h2 := ha.2
    rw [price_pair a _ _ hne1, price_pair a _ _ hne2] at h2
    simp only [dt_add_right] at h2
    exact bits0 _ _ _ h2
  · intro hP X Y hX hY hXY
    obtain ⟨x1, x2, h12, rfl⟩ := Finset.card_eq_two.mp hX.2
    obtain ⟨y1, y2, hy12, rfl⟩ := Finset.card_eq_two.mp hY.2
    by_cases hs : x1 + x2 = y1 + y2
    · have hy1x1 : y1 ≠ x1 := by
        rintro rfl
        apply hXY
        have : x2 = y2 := add_left_cancel hs
        rw [this]
      have hy1x2 : y1 ≠ x2 := by
        rintro rfl
        apply hXY
        have hs' : y1 + x1 = y1 + y2 := by rw [add_comm]; exact hs
        have : x1 = y2 := add_left_cancel hs'
        rw [this, Finset.pair_comm]
      have hu : x1 + y1 ≠ 0 := fun h => hy1x1 ((vadd_eq_zero _ _).mp h).symm
      have hv : x2 + y1 ≠ 0 := fun h => hy1x2 ((vadd_eq_zero _ _).mp h).symm
      have huv : x1 + y1 ≠ x2 + y1 := fun h => h12 (add_right_cancel h)
      refine lt_of_lt_of_le (hP _ _ hu hv huv) (Finset.card_le_card ?_)
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      rw [price_pair a _ _ h12, price_pair a _ _ hy12]
      have hsd : dt a x1 + dt a x2 = dt a y1 + dt a y2 := by
        rw [← dt_add_right, ← dt_add_right, hs]
      have h1 := ha.2.1
      have h2 := ha.2.2
      rw [dt_add_right] at h1 h2
      exact bits2 _ _ _ _ hsd h1 h2
    · have hu : x1 + x2 + (y1 + y2) ≠ 0 := fun h => hs ((vadd_eq_zero _ _).mp h)
      obtain ⟨v, hv⟩ := exists_not_mem' ({0, x1 + x2 + (y1 + y2)} : Finset (Fin r → ZMod 2))
        (lt_of_le_of_lt Finset.card_le_two (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      obtain ⟨hv0, hvu⟩ := hv
      refine lt_of_lt_of_le (hP _ v hu hv0 (Ne.symm hvu)) (Finset.card_le_card ?_)
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      rw [price_pair a _ _ h12, price_pair a _ _ hy12]
      have h1 := ha.2.1
      simp only [dt_add_right] at h1
      exact bits1 _ _ _ _ h1

def kerS {r : ℕ} (T : Finset (Fin r → ZMod 2)) : Finset (Fin r → ZMod 2) :=
  Finset.univ.filter (fun v => ∀ a ∈ T, dt a v = 0)

lemma half {r : ℕ} (S : Finset (Fin r → ZMod 2)) (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (a : Fin r → ZMod 2) : S.card ≤ 2 * (S.filter (fun v => dt a v = 0)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => dt a v = 0)
  have hle : (S.filter (fun v => ¬ dt a v = 0)).card ≤ (S.filter (fun v => dt a v = 0)).card := by
    by_cases hne : (S.filter (fun v => ¬ dt a v = 0)).Nonempty
    · obtain ⟨v0, hv0⟩ := hne
      rw [Finset.mem_filter] at hv0
      apply Finset.card_le_card_of_injOn (fun x => x + v0)
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter] at hx ⊢
        refine ⟨hS _ hx.1 _ hv0.1, ?_⟩
        rw [dt_add_right]
        rcases z2 (dt a x) with h | h
        · exact absurd h hx.2
        · rcases z2 (dt a v0) with h' | h'
          · exact absurd h' hv0.2
          · rw [h, h']; decide
      · intro x _ y _ hxy
        exact add_right_cancel hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  omega

lemma kerS_bound {r : ℕ} (T : Finset (Fin r → ZMod 2)) : 2 ^ r ≤ 2 ^ T.card * (kerS T).card := by
  induction T using Finset.induction_on with
  | empty =>
    have : kerS (∅ : Finset (Fin r → ZMod 2)) = Finset.univ := by
      ext v; simp [kerS]
    rw [this, card_V]
    simp
  | insert a T haT ih =>
    have hk : kerS (insert a T) = (kerS T).filter (fun v => dt a v = 0) := by
      ext v
      simp only [kerS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp]
      tauto
    have hcl : ∀ x ∈ kerS T, ∀ y ∈ kerS T, x + y ∈ kerS T := by
      intro x hx y hy
      simp only [kerS, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      intro b hb
      rw [dt_add_right, hx b hb, hy b hb, add_zero]
    have hh := half (kerS T) hcl a
    rw [Finset.card_insert_of_notMem haT, hk, pow_succ]
    calc 2 ^ r ≤ 2 ^ T.card * (kerS T).card := ih
      _ ≤ 2 ^ T.card * (2 * ((kerS T).filter (fun v => dt a v = 0)).card) :=
          Nat.mul_le_mul_left _ hh
      _ = 2 ^ T.card * 2 * ((kerS T).filter (fun v => dt a v = 0)).card := by ring

lemma ker_two {r : ℕ} (T : Finset (Fin r → ZMod 2)) (hT : T.card + 1 ≤ r) :
    ∃ v : Fin r → ZMod 2, v ≠ 0 ∧ ∀ a ∈ T, dt a v = 0 := by
  have hb := kerS_bound T
  have h2 : 2 ≤ (kerS T).card := by
    by_contra hlt
    push_neg at hlt
    have hc : (kerS T).card ≤ 1 := by omega
    have h1 : 2 ^ r ≤ 2 ^ T.card := by
      calc 2 ^ r ≤ 2 ^ T.card * (kerS T).card := hb
        _ ≤ 2 ^ T.card * 1 := Nat.mul_le_mul_left _ hc
        _ = 2 ^ T.card := mul_one _
    have h3 : 2 ^ T.card < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨v, hv, hv0⟩ := Finset.exists_mem_ne h2 0
  simp only [kerS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact ⟨v, hv0, hv⟩

lemma ker_four {r : ℕ} (T : Finset (Fin r → ZMod 2)) (hT : T.card + 2 ≤ r) (w : Fin r → ZMod 2) :
    ∃ v : Fin r → ZMod 2, v ≠ 0 ∧ v ≠ w ∧ ∀ a ∈ T, dt a v = 0 := by
  have hb := kerS_bound T
  have h4 : 4 ≤ (kerS T).card := by
    by_contra hlt
    push_neg at hlt
    have hc : (kerS T).card ≤ 3 := by omega
    have h1 : 2 ^ r ≤ 2 ^ T.card * 3 := by
      calc 2 ^ r ≤ 2 ^ T.card * (kerS T).card := hb
        _ ≤ 2 ^ T.card * 3 := Nat.mul_le_mul_left _ hc
    have h3 : 2 ^ (T.card + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hT
    rw [pow_add] at h3
    have hf : 0 < 2 ^ T.card := by positivity
    omega
  obtain ⟨v, hv⟩ : (kerS T \ {0, w}).Nonempty := by
    rw [← Finset.card_pos]
    have h5 := Finset.le_card_sdiff ({0, w} : Finset (Fin r → ZMod 2)) (kerS T)
    have h6 : ({0, w} : Finset (Fin r → ZMod 2)).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.mem_sdiff] at hv
  simp only [kerS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hv
  exact ⟨v, hv.2.1, hv.2.2, hv.1⟩

lemma lower {r : ℕ} (hr : 2 ≤ r) (G : Finset (Fin r → ZMod 2))
    (hP : ∀ u v : Fin r → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v → ∃ a ∈ G, dt a u = 1 ∧ dt a v = 1) :
    3 * (r - 1) ≤ G.card := by
  classical
  have hspan : ∀ w : Fin r → ZMod 2, w ≠ 0 → r - 1 ≤ (G.filter (fun a => dt a w = 0)).card := by
    intro w hw
    by_contra hlt
    push_neg at hlt
    obtain ⟨v, hv0, hvw, hvT⟩ := ker_four (G.filter (fun a => dt a w = 0)) (by omega) w
    have hvw0 : v + w ≠ 0 := fun h => hvw ((vadd_eq_zero _ _).mp h)
    have hne : v ≠ v + w := by
      intro h
      apply hw
      have h' : v + 0 = v + w := by rw [add_zero]; exact h
      exact (add_left_cancel h').symm
    obtain ⟨a, haG, ha1, ha2⟩ := hP v (v + w) hv0 hvw0 hne
    rw [dt_add_right, ha1] at ha2
    have haw : dt a w = 0 := by
      rcases z2 (dt a w) with h | h
      · exact h
      · rw [h] at ha2; exact absurd ha2 (by decide)
    have := hvT a (Finset.mem_filter.mpr ⟨haG, haw⟩)
    rw [ha1] at this
    exact absurd this (by decide)
  obtain ⟨h0v, h0v0, -⟩ := ker_two (∅ : Finset (Fin r → ZMod 2)) (by simp; omega)
  obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun h : Fin r → ZMod 2 => h ≠ 0))
    (fun h => (G.filter (fun a => dt a h = 0)).card) ⟨h0v, by simp [h0v0]⟩
  have h0 : h ≠ 0 := by simpa using hh
  let B := G.filter (fun a => dt a h = 1)
  let blk := fun (B' : Finset (Fin r → ZMod 2)) =>
    ∀ v : Fin r → ZMod 2, v ≠ 0 → v ≠ h → ∃ a ∈ B', dt a v = 1
  have hB : blk B := by
    intro v hv hvh
    obtain ⟨a, haG, ha1, ha2⟩ := hP h v h0 hv (Ne.symm hvh)
    exact ⟨a, Finset.mem_filter.mpr ⟨haG, ha1⟩, ha2⟩
  obtain ⟨B', hB'mem, hB'min⟩ := Finset.exists_min_image (B.powerset.filter blk) Finset.card
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hB⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB'mem
  obtain ⟨hB'B, hB'blk⟩ := hB'mem
  have hcard : r ≤ B'.card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨v, hv0, hvT⟩ := ker_two B' (by omega)
    by_cases hvh : v = h
    · obtain ⟨v', hv'0, hv'h, -⟩ := ker_four (∅ : Finset (Fin r → ZMod 2)) (by simp; omega) h
      obtain ⟨a, haB', -⟩ := hB'blk v' hv'0 hv'h
      have h1 := (Finset.mem_filter.mp (hB'B haB')).2
      have h2 := hvT a haB'
      rw [hvh, h1] at h2
      exact absurd h2 (by decide)
    · obtain ⟨a, haB', ha⟩ := hB'blk v hv0 hvh
      rw [hvT a haB'] at ha
      exact absurd ha (by decide)
  obtain ⟨P, hP'⟩ : B'.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hnotblk : ¬ blk (B'.erase P) := by
    intro hb
    have h1 := hB'min (B'.erase P) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset _ _).trans hB'B, hb⟩)
    have h2 := Finset.card_erase_lt_of_mem hP'
    omega
  simp only [blk] at hnotblk
  push_neg at hnotblk
  obtain ⟨v, hv0, hvh, hvB⟩ := hnotblk
  have hX2 : r - 1 ≤ (G.filter (fun a => ¬ dt a h = 0 ∧ dt a v = 0)).card := by
    calc r - 1 ≤ (B'.erase P).card := by rw [Finset.card_erase_of_mem hP']; omega
      _ ≤ _ := by
        apply Finset.card_le_card
        intro a ha
        have haB := hB'B (Finset.mem_of_mem_erase ha)
        rw [Finset.mem_filter] at haB ⊢
        refine ⟨haB.1, ?_, ?_⟩
        · rw [haB.2]; decide
        · rcases z2 (dt a v) with h' | h'
          · exact h'
          · exact absurd h' (hvB a ha)
  have hvmem : v ∈ Finset.univ.filter (fun h : Fin r → ZMod 2 => h ≠ 0) := by simp [hv0]
  have hmx := hmax v hvmem
  have hX1 : (G.filter (fun a => ¬ dt a h = 0 ∧ dt a v = 0)).card ≤
      (G.filter (fun a => dt a h = 0 ∧ ¬ dt a v = 0)).card := by
    have e : (G.filter (fun a => dt a v = 0)).card + (G.filter (fun a => dt a h = 0 ∧ ¬ dt a v = 0)).card =
        (G.filter (fun a => dt a h = 0)).card + (G.filter (fun a => ¬ dt a h = 0 ∧ dt a v = 0)).card := by
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rcases z2 (dt a h) with h1 | h1 <;> rcases z2 (dt a v) with h2 | h2 <;> rw [h1, h2] <;> decide
    omega
  have hX3 := hspan (h + v) (fun e => hvh ((vadd_eq_zero h v).mp e).symm)
  have htot : (G.filter (fun a => dt a h = 0 ∧ ¬ dt a v = 0)).card +
      (G.filter (fun a => ¬ dt a h = 0 ∧ dt a v = 0)).card +
      (G.filter (fun a => dt a (h + v) = 0)).card ≤ G.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ a ∈ G, 1 := Finset.sum_le_sum (fun a _ => by
          rw [dt_add_right]
          rcases z2 (dt a h) with h1 | h1 <;> rcases z2 (dt a v) with h2 | h2 <;> rw [h1, h2] <;> decide)
      _ = G.card := by simp
  omega

lemma sep {r : ℕ} (u v : Fin r → ZMod 2) (hu : u ≠ 0) (huv : u ≠ v) :
    ∃ x : Fin r → ZMod 2, dt x u = 1 ∧ dt x v = 0 := by
  by_cases hc : ∃ i, u i = 1 ∧ v i = 0
  · obtain ⟨i, h1, h2⟩ := hc
    exact ⟨Pi.single i 1, by rw [dt_single, h1], by rw [dt_single, h2]⟩
  · push_neg at hc
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (funext h)
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
      by_contra h
      push_neg at h
      exact huv (funext h)
    have hi1 : u i = 1 := (z2 _).resolve_left hi
    have hvi : v i = 1 := (z2 _).resolve_left (hc i hi1)
    have huj : u j = 0 := by
      rcases z2 (u j) with h | h
      · exact h
      · exfalso
        exact hj (by rw [h, (z2 (v j)).resolve_left (hc j h)])
    have hvj : v j = 1 := by
      rcases z2 (v j) with h | h
      · rw [huj, h] at hj; exact absurd rfl hj
      · exact h
    refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
    · rw [dt_add_left, dt_single, dt_single, hi1, huj]; decide
    · rw [dt_add_left, dt_single, dt_single, hvi, hvj]; decide

lemma quarter {r : ℕ} (u v : Fin r → ZMod 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    2 ^ r ≤ 4 * ((Finset.univ : Finset (Fin r → ZMod 2)).filter
      (fun a => dt a u = 1 ∧ dt a v = 1)).card := by
  obtain ⟨x, hx1, hx2⟩ := sep u v hu huv
  obtain ⟨y, hy1, hy2⟩ := sep v u hv (Ne.symm huv)
  let S := fun (α β : ZMod 2) => (Finset.univ : Finset (Fin r → ZMod 2)).filter
    (fun a => dt a u = α ∧ dt a v = β)
  have tr : ∀ (α β : ZMod 2) (z : Fin r → ZMod 2), α + dt z u = 1 → β + dt z v = 1 →
      (S α β).card ≤ (S 1 1).card := by
    intro α β z hz1 hz2
    apply Finset.card_le_card_of_injOn (fun a => a + z)
    · intro a ha
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
      rw [dt_add_left, dt_add_left, ha.1, ha.2]
      exact ⟨hz1, hz2⟩
    · intro a _ b _ hab
      exact add_right_cancel hab
  have h01 := tr 0 1 x (by rw [hx1]; decide) (by rw [hx2]; decide)
  have h10 := tr 1 0 y (by rw [hy2]; decide) (by rw [hy1]; decide)
  have h00 := tr 0 0 (x + y) (by rw [dt_add_left, hx1, hy2]; decide)
    (by rw [dt_add_left, hx2, hy1]; decide)
  have hsum : 2 ^ r = (S 0 0).card + (S 0 1).card + (S 1 0).card + (S 1 1).card := by
    rw [← card_V r, Finset.card_eq_sum_ones]
    simp only [S, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases z2 (dt a u) with h1 | h1 <;> rcases z2 (dt a v) with h2 | h2 <;> rw [h1, h2] <;> decide
  have : (S 1 1) = (Finset.univ : Finset (Fin r → ZMod 2)).filter
      (fun a => dt a u = 1 ∧ dt a v = 1) := rfl
  rw [← this]
  omega

lemma exists_small {r : ℕ} (hr : 1 ≤ r) :
    ∃ G : Finset (Fin r → ZMod 2), G.card ≤ 5 * r ∧
      ∀ u v : Fin r → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v → ∃ a ∈ G, dt a u = 1 ∧ dt a v = 1 := by
  let n := 5 * r
  let pairs := (Finset.univ : Finset ((Fin r → ZMod 2) × (Fin r → ZMod 2))).filter
    (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)
  let cc := fun (p : (Fin r → ZMod 2) × (Fin r → ZMod 2)) =>
    (Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => ¬ (dt a p.1 = 1 ∧ dt a p.2 = 1))
  let bad := pairs.biUnion (fun p => Fintype.piFinset (fun _ : Fin n => cc p))
  have hcc : ∀ p ∈ pairs, 4 * (cc p).card ≤ 3 * 2 ^ r := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hq := quarter p.1 p.2 hp.1 hp.2.1 hp.2.2
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → ZMod 2)))
      (fun a => dt a p.1 = 1 ∧ dt a p.2 = 1)
    rw [card_V] at hs
    simp only [cc]
    omega
  have h1 : bad.card ≤ ∑ p ∈ pairs, (Fintype.piFinset (fun _ : Fin n => cc p)).card :=
    Finset.card_biUnion_le
  have h2 : ∀ p ∈ pairs, (Fintype.piFinset (fun _ : Fin n => cc p)).card * 4 ^ n ≤ (3 * 2 ^ r) ^ n := by
    intro p hp
    rw [Fintype.card_piFinset_const, ← mul_pow, mul_comm]
    exact Nat.pow_le_pow_left (hcc p hp) n
  have h3 : pairs.card ≤ 2 ^ r * 2 ^ r := by
    calc pairs.card ≤ (Finset.univ : Finset ((Fin r → ZMod 2) × (Fin r → ZMod 2))).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ r * 2 ^ r := by simp [Finset.card_univ, ZMod.card]
  have huniv : (Finset.univ : Finset (Fin n → (Fin r → ZMod 2))).card = (2 ^ r) ^ n := by
    simp [Finset.card_univ, ZMod.card]
  have h4 : bad.card * 4 ^ n ≤ pairs.card * (3 * 2 ^ r) ^ n := by
    calc bad.card * 4 ^ n ≤ (∑ p ∈ pairs, (Fintype.piFinset (fun _ : Fin n => cc p)).card) * 4 ^ n :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ pairs, (Fintype.piFinset (fun _ : Fin n => cc p)).card * 4 ^ n := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ pairs, (3 * 2 ^ r) ^ n := Finset.sum_le_sum h2
      _ = pairs.card * (3 * 2 ^ r) ^ n := by rw [Finset.sum_const, smul_eq_mul]
  have h5 : (2 ^ r * 2 ^ r) * 3 ^ n < 4 ^ n := by
    have e1 : (2 : ℕ) ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
    have e2 : (3 : ℕ) ^ n = 243 ^ r := by
      show (3 : ℕ) ^ (5 * r) = 243 ^ r
      rw [pow_mul]; norm_num
    have e3 : (4 : ℕ) ^ n = 1024 ^ r := by
      show (4 : ℕ) ^ (5 * r) = 1024 ^ r
      rw [pow_mul]; norm_num
    rw [e1, e2, e3, ← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h6 : pairs.card * (3 * 2 ^ r) ^ n < (2 ^ r) ^ n * 4 ^ n := by
    rw [mul_pow]
    calc pairs.card * (3 ^ n * (2 ^ r) ^ n) ≤ (2 ^ r * 2 ^ r) * (3 ^ n * (2 ^ r) ^ n) :=
          Nat.mul_le_mul_right _ h3
      _ = ((2 ^ r * 2 ^ r) * 3 ^ n) * (2 ^ r) ^ n := by ring
      _ < 4 ^ n * (2 ^ r) ^ n := Nat.mul_lt_mul_of_pos_right h5 (by positivity)
      _ = (2 ^ r) ^ n * 4 ^ n := mul_comm _ _
  have hbad : bad.card < (Finset.univ : Finset (Fin n → (Fin r → ZMod 2))).card := by
    rw [huniv]
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h4 h6)
  obtain ⟨s, hs⟩ : ∃ s : Fin n → (Fin r → ZMod 2), s ∉ bad := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (Fin n → (Fin r → ZMod 2))) ⊆ bad := fun s _ => h s
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hbad)
  refine ⟨Finset.univ.image s, ?_, ?_⟩
  · calc (Finset.univ.image s).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = 5 * r := by simp [n]
  · intro u v hu hv huv
    have hp : (u, v) ∈ pairs := by simp [pairs, hu, hv, huv]
    have hns : s ∉ Fintype.piFinset (fun _ : Fin n => cc (u, v)) := fun hm =>
      hs (Finset.mem_biUnion.mpr ⟨_, hp, hm⟩)
    rw [Fintype.mem_piFinset] at hns
    push_neg at hns
    obtain ⟨i, hi⟩ := hns
    simp only [cc, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i), hi⟩

end PEqualNP.Outside.L_meta_60468

theorem PEqualNP.Outside.L_meta_60468 : (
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
            let robust := fun (G : Finset V) (e : ℕ) =>
              ∀ X Y : Finset V, pair X → pair Y → X ≠ Y →
                e < (G.filter (fun a => price X a ≠ price Y a)).card
            (∀ (G : Finset V) (e : ℕ),
              (robust G e ↔ ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v →
                e < (G.filter (fun a => dot a u = 1 ∧ dot a v = 1)).card)) ∧
            (∀ G : Finset V, robust G 0 → 3*(r-1) ≤ G.card) ∧
            ∃ G : Finset V, G.card ≤ 5*r ∧ robust G 0
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd r hr3 hdim V ι hι
  obtain ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, hgad⟩ :=
    PEqualNP.Outside.L_meta_60468_aux.build_gadget_r r hdim ι hι
  refine ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, ?_⟩
  intro basis bit hbit ask dot price pair
  have hask_iff : ∀ (S : Finset V), (0 : V) ∉ S → ∀ (a : V) (d : ℕ),
      ask S a d ↔ (S.filter (fun x => (∑ i, a i * x i) = 0)).card ≤ d := by
    intro S h0S a d
    have hgad' := hgad S h0S a d
    dsimp only at hgad'
    rw [← hgad']
    dsimp only [ask]
    have h0not : (0 : K) ∉ (S.image (fun x => (ι x)⁻¹)) ∪
        (C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))) := by
      intro h0mem
      rcases Finset.mem_union.mp h0mem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hvS, hv0⟩
        have hiv : ι v = 0 := inv_eq_zero.mp hv0
        exact h0S (hι (hiv.trans (map_zero ι).symm) ▸ hvS)
      · rcases Finset.mem_union.mp h2 with hC | hP
        · exact (hCprops 0 hC).1 rfl
        · rcases Finset.mem_image.mp hP with ⟨i, _, hi0⟩
          exact (hpinProps _).1 hi0
    have h0not' : ∀ D : Finset K, (0 : K) ∉ (S.image (fun x => (ι x)⁻¹) \ D) ∪
        (C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))) := by
      intro D h0mem
      apply h0not
      rcases Finset.mem_union.mp h0mem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
      · exact Finset.mem_union_right _ h2
    constructor
    · rintro ⟨D, hDZ, hDcard, hserv⟩
      have h29768 := (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 _ (h0not' D)).mp hserv
      rcases h29768 with ⟨u, f, hf⟩
      refine ⟨D, hDZ, hDcard, u, f, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60468_aux.det_sum_eq_Q _).mp (hf z hz)
    · rintro ⟨D, hDZ, hDcard, u, f, hf⟩
      refine ⟨D, hDZ, hDcard, (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hodd 1 _ (h0not' D)).mpr ?_⟩
      refine ⟨u, f, fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60468_aux.det_sum_eq_Q _).mpr (hf z hz)
  refine ⟨fun X hX a d => hask_iff X hX.1 a d, ?_⟩
  intro robust
  have hR : ∀ (G : Finset V) (e : ℕ), robust G e ↔ ∀ u v : V, u ≠ 0 → v ≠ 0 → u ≠ v →
      e < (G.filter (fun a => dot a u = 1 ∧ dot a v = 1)).card :=
    fun G e => PEqualNP.Outside.L_meta_60468.robust_iff hr3 G e
  refine ⟨hR, ?_, ?_⟩
  · intro G hG
    have h1 := (hR G 0).mp hG
    apply PEqualNP.Outside.L_meta_60468.lower (by omega) G
    intro u v hu hv huv
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (h1 u v hu hv huv)
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  · obtain ⟨G, hG, hP⟩ := PEqualNP.Outside.L_meta_60468.exists_small (by omega : 1 ≤ r)
    refine ⟨G, hG, (hR G 0).mpr ?_⟩
    intro u v hu hv huv
    obtain ⟨a, haG, ha⟩ := hP u v hu hv huv
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haG, ha⟩⟩
