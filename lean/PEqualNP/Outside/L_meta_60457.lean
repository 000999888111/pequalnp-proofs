import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60457_aux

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

end PEqualNP.Outside.L_meta_60457_aux

theorem PEqualNP.Outside.L_meta_60457 : (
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
  k % 2 = 1 → ∀ h t : ℕ, 2*(h+t+4) ≤ k →
    let A := Fin h → F
    let B := Fin t → F
    let V := A × B
    ∀ ι : V →ₗ[F] K, Function.Injective ι →
      ∃ (C : Finset K) (pin : Fin (h+t) × Bool → K),
        C.card = 10+4*(h+t) ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
        Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          let ask := fun (X : Finset V) (a : A) (b : B) (d : ℕ) =>
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin (h+t) => pin (i, decide (Fin.append a b i ≠ 0)))
            ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
          let localCount := fun (X : Finset V) (u : A) (b : B) =>
            (X.filter (fun v => v.1 = u ∧ (∑ i, b i * v.2 i) = 0)).card
          ∀ J : Finset B, (0 : B) ∉ J → ∀ X Y : Finset V, (0 : V) ∉ X → (0 : V) ∉ Y →
            ((∀ (a : A) (b : B), b ∉ J → ∀ d : ℕ, (ask X a b d ↔ ask Y a b d)) ↔
              ∀ (u : A) (b : B), b ∉ J → localCount X u b = localCount Y u b)
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hodd h t hdim A B V ι hι
  obtain ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, hgad⟩ :=
    PEqualNP.Outside.L_meta_60457_aux.build_gadget h t hdim ι hι
  refine ⟨C, pin, hCcard, hCprops, hpinInj, hpinProps, ?_⟩
  intro basis bit hbit ask localCount J h0J X Y h0X h0Y
  have hask_iff : ∀ (S : Finset V), (0 : V) ∉ S → ∀ (a : A) (b : B) (d : ℕ),
      ask S a b d ↔ (S.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card ≤ d := by
    intro S h0S a b d
    have hgad' := hgad S h0S a b d
    dsimp only at hgad'
    rw [← hgad']
    dsimp only [ask]
    constructor
    · rintro ⟨D, hDZ, hDcard, hserv⟩
      have h0not : (0 : K) ∉ (S.image (fun x => (ι x)⁻¹) \ D) ∪
          (C ∪ Finset.univ.image (fun i : Fin (h + t) => pin (i, decide (Fin.append a b i ≠ 0)))) := by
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
      exact (PEqualNP.Outside.L_meta_60457_aux.det_sum_eq_Q _).mp (hf z hz)
    · rintro ⟨D, hDZ, hDcard, u, f, hf⟩
      have h0not : (0 : K) ∉ (S.image (fun x => (ι x)⁻¹) \ D) ∪
          (C ∪ Finset.univ.image (fun i : Fin (h + t) => pin (i, decide (Fin.append a b i ≠ 0)))) := by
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
      exact (PEqualNP.Outside.L_meta_60457_aux.det_sum_eq_Q _).mpr (hf z hz)
  have hker_iff : (∀ (a : A) (b : B), b ∉ J → ∀ d : ℕ, (ask X a b d ↔ ask Y a b d)) ↔
      (∀ (a : A) (b : B), b ∉ J →
        (X.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card =
        (Y.filter (fun v => (∑ i, a i * v.1 i) + (∑ j, b j * v.2 j) = 0)).card) := by
    constructor
    · intro hA a b hb
      have h1 := (hask_iff X h0X a b _).mp ((hA a b hb _).mpr ((hask_iff Y h0Y a b _).mpr (le_refl _)))
      have h2 := (hask_iff Y h0Y a b _).mp ((hA a b hb _).mp ((hask_iff X h0X a b _).mpr (le_refl _)))
      omega
    · intro hK a b hb d
      rw [hask_iff X h0X a b d, hask_iff Y h0Y a b d, hK a b hb]
  rw [hker_iff]
  exact PEqualNP.Outside.L_meta_60457_aux.walsh_slice_equiv J h0J X Y
