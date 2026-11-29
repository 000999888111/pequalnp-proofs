import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2983_aux

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def bF (z : V → Bool) (v : V) : ZMod 3 := if z v then 1 else 0

def bsupp (z : V → Bool) : Finset V := Finset.univ.filter (fun v => z v = true)

lemma mem_bsupp {z : V → Bool} {v : V} : v ∈ bsupp z ↔ z v = true := by
  simp [bsupp]

lemma bsupp_chi (W : Finset V) : bsupp (fun v => decide (v ∈ W)) = W := by
  ext v
  simp [mem_bsupp]

lemma bF_eq_ind (z : V → Bool) (v : V) :
    bF z v = if v ∈ bsupp z then (1 : ZMod 3) else 0 := by
  unfold bF bsupp
  by_cases h : z v = true <;> simp [h]

lemma prod_indicator (S W : Finset V) :
    (∏ v ∈ S, (if v ∈ W then (1 : ZMod 3) else 0)) = if S ⊆ W then 1 else 0 := by
  by_cases h : S ⊆ W
  · rw [if_pos h]
    exact Finset.prod_eq_one fun v hv => if_pos (h hv)
  · rw [if_neg h]
    obtain ⟨v, hvS, hvW⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hvS (if_neg hvW)

lemma prod_bF (z : V → Bool) (S : Finset V) :
    (∏ v ∈ S, bF z v) = if S ⊆ bsupp z then (1 : ZMod 3) else 0 := by
  rw [show (∏ v ∈ S, bF z v) = ∏ v ∈ S, (if v ∈ bsupp z then (1 : ZMod 3) else 0) from
    Finset.prod_congr rfl fun v _ => bF_eq_ind z v]
  exact prod_indicator S (bsupp z)

lemma alt_sum (X : Finset V) :
    (∑ U ∈ X.powerset, ((-1 : ZMod 3) ^ U.card)) = if X = ∅ then 1 else 0 := by
  have h : (∑ U ∈ X.powerset, ((-1 : ZMod 3) ^ U.card)) = ∏ i ∈ X, (1 + (-1 : ZMod 3)) := by
    rw [Finset.prod_one_add (s := X) (f := fun _ : V => (-1 : ZMod 3))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_const]
  rw [h]
  by_cases hX : X = ∅
  · rw [hX]
    simp
  · rw [if_neg hX]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hX
    exact Finset.prod_eq_zero hi (by ring)

lemma sum_alt_filter (T W : Finset V) :
    (∑ U ∈ T.powerset.filter (fun U => W ⊆ T \ U), ((-1 : ZMod 3) ^ U.card)) =
      if W = T then 1 else 0 := by
  by_cases hW : W ⊆ T
  · have hset : T.powerset.filter (fun U => W ⊆ T \ U) = (T \ W).powerset := by
      ext U
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_sdiff,
        Finset.subset_sdiff]
      constructor
      · rintro ⟨hUT, hWT, hdisj⟩
        exact ⟨hUT, hdisj.symm⟩
      · rintro ⟨hUT, hdisj⟩
        exact ⟨hUT, hW, hdisj.symm⟩
    rw [hset, alt_sum]
    have he : T \ W = ∅ ↔ W = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hW h, fun h => by rw [h]⟩
    by_cases h : W = T <;> simp [he, h]
  · have hWT : W ≠ T := fun h => hW (by rw [h])
    rw [if_neg hWT]
    have hempty : T.powerset.filter (fun U => W ⊆ T \ U) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U _
      rw [Finset.subset_sdiff]
      rintro ⟨h, -⟩
      exact hW h
    rw [hempty]
    simp

noncomputable def coefV (g : (V → Bool) → ZMod 3) (T : Finset V) : ZMod 3 :=
  ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) * g (fun v => decide (v ∈ T \ U))

lemma coefV_mono (W T : Finset V) :
    coefV (fun z => ∏ v ∈ W, bF z v) T = if W = T then 1 else 0 := by
  unfold coefV
  have hstep : ∀ U ∈ T.powerset,
      ((∏ v ∈ W, bF (fun v => decide (v ∈ T \ U)) v) = if W ⊆ T \ U then (1 : ZMod 3) else 0) := by
    intro U _
    have hb : (∏ v ∈ W, bF (fun v => decide (v ∈ T \ U)) v) =
        ∏ v ∈ W, (if v ∈ T \ U then (1 : ZMod 3) else 0) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [bF_eq_ind, bsupp_chi]
    rw [hb, prod_indicator]
  calc ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) * (∏ v ∈ W, bF (fun v => decide (v ∈ T \ U)) v)
      = ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
          (if W ⊆ T \ U then (1 : ZMod 3) else 0) := by
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [hstep U hU]
    _ = ∑ U ∈ T.powerset, (if W ⊆ T \ U then ((-1 : ZMod 3) ^ U.card) else 0) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        split <;> simp
    _ = ∑ U ∈ T.powerset.filter (fun U => W ⊆ T \ U), ((-1 : ZMod 3) ^ U.card) := by
        rw [Finset.sum_filter]
    _ = if W = T then 1 else 0 := sum_alt_filter T W

lemma coefV_of_rep (g : (V → Bool) → ZMod 3) (d : Finset V → ZMod 3)
    (hrep : ∀ z, g z = ∑ T, d T * ∏ v ∈ T, bF z v) (T : Finset V) : coefV g T = d T := by
  classical
  have key : ∀ T' : Finset V,
      (∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
        (∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v)) = if T' = T then 1 else 0 := by
    intro T'
    have hstep : ∀ U ∈ T.powerset,
        ((∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v) =
          if T' ⊆ T \ U then (1 : ZMod 3) else 0) := by
      intro U _
      have hb : (∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v) =
          ∏ v ∈ T', (if v ∈ T \ U then (1 : ZMod 3) else 0) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [bF_eq_ind, bsupp_chi]
      rw [hb, prod_indicator]
    calc ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
          (∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v)
        = ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
            (if T' ⊆ T \ U then (1 : ZMod 3) else 0) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [hstep U hU]
      _ = ∑ U ∈ T.powerset, (if T' ⊆ T \ U then ((-1 : ZMod 3) ^ U.card) else 0) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          split <;> simp
      _ = ∑ U ∈ T.powerset.filter (fun U => T' ⊆ T \ U), ((-1 : ZMod 3) ^ U.card) := by
          rw [Finset.sum_filter]
      _ = if T' = T then 1 else 0 := sum_alt_filter T T'
  calc coefV g T = ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
        (∑ T', d T' * ∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v) := by
        unfold coefV
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [hrep]
    _ = ∑ U ∈ T.powerset, ∑ T', ((-1 : ZMod 3) ^ U.card) *
        (d T' * ∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ T', ∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
        (d T' * ∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v) := by
        rw [Finset.sum_comm]
    _ = ∑ T', d T' * (∑ U ∈ T.powerset, ((-1 : ZMod 3) ^ U.card) *
        (∏ v ∈ T', bF (fun v => decide (v ∈ T \ U)) v)) := by
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        ring
    _ = ∑ T', d T' * (if T' = T then (1 : ZMod 3) else 0) := by
        simp only [key]
    _ = d T := by
        have hmul : (∑ T', d T' * (if T' = T then (1 : ZMod 3) else 0)) =
            ∑ T', (if T' = T then d T' else 0) :=
          Finset.sum_congr rfl fun T' _ => by split <;> simp
        rw [hmul]
        rw [← Finset.sum_filter]
        have hfil : (Finset.univ : Finset (Finset V)).filter (fun T' => T' = T) = {T} := by
          ext x
          simp [eq_comm]
        rw [hfil, Finset.sum_singleton]

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Cho {A : ι → Finset V} : Type _ := ∀ i, Option ↥(A i)

def pC {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3) (i : ι)
    (p : Option ↥(A i)) : ZMod 3 := p.elim (cf i) fun v => lam i v.val

def pV {A : ι → Finset V} (z : V → Bool) (i : ι) (p : Option ↥(A i)) : ZMod 3 :=
  p.elim 1 fun v => bF z v.val

def pS {A : ι → Finset V} (i : ι) (p : Option ↥(A i)) : Finset V :=
  p.elim ∅ fun v => {v.val}

def chCoeff {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3)
    (τ : Cho (A := A)) : ZMod 3 := ∏ i, pC cf lam i (τ i)

def chSupp {A : ι → Finset V} (τ : Cho (A := A)) : Finset V :=
  Finset.univ.biUnion fun i => pS i (τ i)

lemma sum_piece {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3)
    (z : V → Bool) (i : ι) :
    (∑ p : Option ↥(A i), pC cf lam i p * pV z i p) =
      cf i + ∑ v ∈ A i, lam i v * bF z v := by
  rw [Fintype.sum_option]
  have hsub : (∑ v : ↥(A i), lam i v.val * bF z v.val) = ∑ v ∈ A i, lam i v * bF z v := by
    rw [← Finset.sum_attach (A i) (fun v => lam i v * bF z v)]
    rfl
  simp only [pC, pV, Option.elim]
  rw [hsub]
  ring

lemma prod_pV {A : ι → Finset V} (z : V → Bool) (τ : Cho (A := A)) :
    (∏ i, pV z i (τ i)) = if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0 := by
  by_cases h : chSupp τ ⊆ bsupp z
  · rw [if_pos h]
    refine Finset.prod_eq_one fun i _ => ?_
    cases hi : τ i with
    | none => simp [pV, hi]
    | some w =>
        have hw : w.val ∈ chSupp τ := by
          rw [chSupp, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ i, by rw [hi]; simp [pS]⟩
        have hz : z w.val = true := mem_bsupp.mp (h hw)
        show bF z w.val = 1
        rw [bF_eq_ind, if_pos (mem_bsupp.mpr hz)]
  · rw [if_neg h]
    obtain ⟨v, hv, hvz⟩ := Finset.not_subset.mp h
    rw [chSupp, Finset.mem_biUnion] at hv
    obtain ⟨i, -, hpi⟩ := hv
    cases hi : τ i with
    | none => rw [hi] at hpi; simp [pS] at hpi
    | some w =>
        have hvw : v = w.val := by
          simpa [pS, hi] using hpi
        subst hvw
        have hz0 : bF z w.val = 0 := by
          rw [bF_eq_ind, if_neg]
          exact hvz
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [pV, hi]; exact hz0)

lemma expansion {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3) (z : V → Bool) :
    (∏ i, (cf i + ∑ v ∈ A i, lam i v * bF z v)) =
      ∑ τ : Cho (A := A), chCoeff cf lam τ *
        (if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0) := by
  have h1 : ∀ i, (cf i + ∑ v ∈ A i, lam i v * bF z v) =
      ∑ p : Option ↥(A i), pC cf lam i p * pV z i p :=
    fun i => (sum_piece cf lam z i).symm
  calc (∏ i, (cf i + ∑ v ∈ A i, lam i v * bF z v))
      = ∏ i, ∑ p : Option ↥(A i), pC cf lam i p * pV z i p := by
        refine Finset.prod_congr rfl fun i _ => h1 i
    _ = ∑ τ ∈ Fintype.piFinset (fun i : ι => (Finset.univ : Finset (Option ↥(A i)))),
          ∏ i, pC cf lam i (τ i) * pV z i (τ i) := Finset.prod_univ_sum _ _
    _ = ∑ τ : Cho (A := A), ∏ i, pC cf lam i (τ i) * pV z i (τ i) := by
        rw [Fintype.piFinset_univ]
    _ = ∑ τ : Cho (A := A), chCoeff cf lam τ * (∏ i, pV z i (τ i)) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [chCoeff, Finset.prod_mul_distrib]
    _ = ∑ τ : Cho (A := A), chCoeff cf lam τ *
          (if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [prod_pV]

noncomputable def dRep {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3)
    (T : Finset V) : ZMod 3 :=
  ∑ τ : Cho (A := A), if chSupp τ = T then chCoeff cf lam τ else 0

lemma rep {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3) (z : V → Bool) :
    (∏ i, (cf i + ∑ v ∈ A i, lam i v * bF z v)) =
      ∑ T, dRep (A := A) cf lam T * ∏ v ∈ T, bF z v := by
  rw [expansion]
  have hR : (∑ T, dRep (A := A) cf lam T * ∏ v ∈ T, bF z v) =
      ∑ τ : Cho (A := A), chCoeff cf lam τ *
        (if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0) := by
    have hstep : (∑ T, dRep (A := A) cf lam T * ∏ v ∈ T, bF z v) =
        ∑ T, dRep (A := A) cf lam T * (if T ⊆ bsupp z then (1 : ZMod 3) else 0) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [prod_bF]
    rw [hstep]
    have hstep2 : ∀ T, dRep (A := A) cf lam T * (if T ⊆ bsupp z then (1 : ZMod 3) else 0) =
        ∑ τ : Cho (A := A), (if chSupp τ = T then chCoeff cf lam τ else 0) *
          (if T ⊆ bsupp z then (1 : ZMod 3) else 0) := by
      intro T
      rw [dRep, Finset.sum_mul]
    calc (∑ T, dRep (A := A) cf lam T * (if T ⊆ bsupp z then (1 : ZMod 3) else 0))
        = ∑ T, ∑ τ : Cho (A := A), (if chSupp τ = T then chCoeff cf lam τ else 0) *
            (if T ⊆ bsupp z then (1 : ZMod 3) else 0) := by
          refine Finset.sum_congr rfl fun T _ => hstep2 T
      _ = ∑ τ : Cho (A := A), ∑ T, (if chSupp τ = T then chCoeff cf lam τ else 0) *
            (if T ⊆ bsupp z then (1 : ZMod 3) else 0) := Finset.sum_comm
      _ = ∑ τ : Cho (A := A), chCoeff cf lam τ *
            (if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hf : ∀ T, (if chSupp τ = T then chCoeff cf lam τ else 0) *
              (if T ⊆ bsupp z then (1 : ZMod 3) else 0) =
              (if T = chSupp τ then chCoeff cf lam τ * (if T ⊆ bsupp z then (1 : ZMod 3) else 0) else 0) := by
            intro T
            by_cases hT : T = chSupp τ
            · subst hT; simp
            · simp [hT, Ne.symm hT]
          calc (∑ T, (if chSupp τ = T then chCoeff cf lam τ else 0) *
                (if T ⊆ bsupp z then (1 : ZMod 3) else 0))
              = ∑ T, (if T = chSupp τ then
                  chCoeff cf lam τ * (if T ⊆ bsupp z then (1 : ZMod 3) else 0) else 0) := by
                refine Finset.sum_congr rfl fun T _ => hf T
            _ = ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => T = chSupp τ),
                  chCoeff cf lam τ * (if T ⊆ bsupp z then (1 : ZMod 3) else 0) := by
                rw [Finset.sum_filter]
            _ = chCoeff cf lam τ * (if chSupp τ ⊆ bsupp z then (1 : ZMod 3) else 0) := by
                have hfil : (Finset.univ : Finset (Finset V)).filter
                    (fun T => T = chSupp τ) = {chSupp τ} := by
                  ext x
                  simp [eq_comm]
                rw [hfil, Finset.sum_singleton]
  rw [hR]

lemma coef_restrict (d : Finset V → ZMod 3) (T0 : Finset V)
    (hmax : ∀ T, T0 ⊆ T → T ≠ T0 → d T = 0) (x : V → Bool) :
    coefV (fun χ => ∑ T, d T * ∏ v ∈ T,
      bF (fun v => if v ∈ T0 then χ v else x v) v) T0 = d T0 := by
  unfold coefV
  have hsplit : ∀ U ∈ T0.powerset, ∀ T : Finset V,
      (∏ v ∈ T, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v) =
        (∏ v ∈ T \ T0, bF x v) *
          (if T ∩ T0 ⊆ T0 \ U then (1 : ZMod 3) else 0) := by
    intro U _ T
    rw [← Finset.prod_sdiff (s₁ := T ∩ T0) (s₂ := T) (Finset.inter_subset_left),
      show T \ (T ∩ T0) = T \ T0 from by ext v; simp]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hv2 : v ∉ T0 := (Finset.mem_sdiff.mp hv).2
      simp [bF, hv2]
    · have hcc : (∏ v ∈ T ∩ T0, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v) =
          ∏ v ∈ T ∩ T0, bF (fun v => decide (v ∈ T0 \ U)) v := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hv0 : v ∈ T0 := (Finset.mem_inter.mp hv).2
        simp [bF, hv0]
      rw [hcc]
      rw [show (∏ v ∈ T ∩ T0, bF (fun v => decide (v ∈ T0 \ U)) v) =
          ∏ v ∈ T ∩ T0, (if v ∈ T0 \ U then (1 : ZMod 3) else 0) from
        Finset.prod_congr rfl fun v _ => by rw [bF_eq_ind, bsupp_chi]]
      rw [prod_indicator]
  have hinner : ∀ T : Finset V,
      (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) * (if T ∩ T0 ⊆ T0 \ U then 1 else 0)) =
        if T0 ⊆ T then 1 else 0 := by
    intro T
    rw [show (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
          (if T ∩ T0 ⊆ T0 \ U then 1 else 0)) =
        ∑ U ∈ T0.powerset.filter (fun U => T ∩ T0 ⊆ T0 \ U), ((-1 : ZMod 3) ^ U.card) from by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      split <;> simp]
    rw [sum_alt_filter]
    by_cases hsub : T0 ⊆ T
    · rw [if_pos hsub]
      have : T ∩ T0 = T0 := Finset.inter_eq_right.mpr hsub
      rw [if_pos this]
    · rw [if_neg hsub]
      have : T ∩ T0 ≠ T0 := fun h => hsub (Finset.inter_eq_right.mp h)
      rw [if_neg this]
  have hstep : (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
        (∑ T, d T * ∏ v ∈ T, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v)) =
      ∑ U ∈ T0.powerset, ∑ T, ((-1 : ZMod 3) ^ U.card) *
        (d T * ∏ v ∈ T, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v) := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_sum]
  rw [hstep]
  rw [Finset.sum_comm]
  have hstep2 : ∀ T : Finset V,
      (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
        (d T * ∏ v ∈ T, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v)) =
      d T * (∏ v ∈ T \ T0, bF x v) *
        (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
          (if T ∩ T0 ⊆ T0 \ U then 1 else 0)) := by
    intro T
    calc (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
          (d T * ∏ v ∈ T, bF (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) v))
        = ∑ U ∈ T0.powerset, d T * (∏ v ∈ T \ T0, bF x v) *
            (((-1 : ZMod 3) ^ U.card) * (if T ∩ T0 ⊆ T0 \ U then 1 else 0)) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [hsplit U hU T]
          ring
      _ = d T * (∏ v ∈ T \ T0, bF x v) *
            (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) *
              (if T ∩ T0 ⊆ T0 \ U then 1 else 0)) := by
          rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun T _ => hstep2 T]
  have hfin : ∀ T : Finset V, T ≠ T0 →
      d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0) = 0 := by
    intro T hT
    by_cases hsub : T0 ⊆ T
    · rw [if_pos hsub, mul_one, hmax T hsub hT]
      simp
    · rw [if_neg hsub, mul_zero]
  have hstep3 : (∑ T, d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0)) =
      ∑ T, (if T = T0 then
        d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0) else 0) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T = T0
    · rw [if_pos hT]
    · rw [if_neg hT, hfin T hT]
  have hinner2 : ∀ T : Finset V, d T * (∏ v ∈ T \ T0, bF x v) *
      (∑ U ∈ T0.powerset, ((-1 : ZMod 3) ^ U.card) * (if T ∩ T0 ⊆ T0 \ U then 1 else 0))
      = d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0) := by
    intro T
    rw [hinner T]
  rw [Finset.sum_congr rfl fun T _ => hinner2 T]
  have hfin2 : (∑ T, d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0)) = d T0 := by
    have hstep4 : (∑ T, d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0)) =
        ∑ T, (if T = T0 then
          d T * (∏ v ∈ T \ T0, bF x v) * (if T0 ⊆ T then (1 : ZMod 3) else 0) else 0) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = T0
      · rw [if_pos hT]
      · rw [if_neg hT, hfin T hT]
    rw [hstep4, ← Finset.sum_filter]
    have hfil : (Finset.univ : Finset (Finset V)).filter (fun T => T = T0) = {T0} := by
      ext x
      simp [eq_comm]
    rw [hfil, Finset.sum_singleton]
    simp
  exact hfin2

theorem key {A : ι → Finset V} (cf : ι → ZMod 3) (lam : ι → V → ZMod 3)
    (hsol : ∃ z : V → Bool, ∀ i, cf i + ∑ v ∈ A i, lam i v * bF z v ≠ 0) :
    ∃ (T : Finset V) (pick : V → Option ι),
      (∀ v ∈ T, ∃ i, pick v = some i ∧ v ∈ A i) ∧
      (∀ u ∈ T, ∀ v ∈ T, pick u = pick v → u = v) ∧
      ∀ x : V → Bool, ∃ y : V → Bool, (∀ v, v ∉ T → y v = x v) ∧
        ∀ i, cf i + ∑ v ∈ A i, lam i v * bF y v ≠ 0 := by
  classical
  let g : (V → Bool) → ZMod 3 := fun z => ∏ i, (cf i + ∑ v ∈ A i, lam i v * bF z v)
  have hrep0 : ∀ z, g z = ∑ T, dRep (A := A) cf lam T * ∏ v ∈ T, bF z v := by
    intro z
    exact rep cf lam z
  let d : Finset V → ZMod 3 := fun T => coefV g T
  have hd : ∀ T, d T = dRep (A := A) cf lam T := by
    intro T
    exact coefV_of_rep g (dRep (A := A) cf lam) hrep0 T
  have hrep : ∀ z, g z = ∑ T, d T * ∏ v ∈ T, bF z v := by
    intro z
    rw [hrep0 z]
    exact Finset.sum_congr rfl fun T _ => by rw [hd T]
  obtain ⟨z0, hz0⟩ := hsol
  have hgz0 : g z0 ≠ 0 := by
    show (∏ i, (cf i + ∑ v ∈ A i, lam i v * bF z0 v)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hz0 i
  have hex : ∃ T, d T ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : g z0 = 0 := by
      rw [hrep z0]
      exact Finset.sum_eq_zero fun T _ => by rw [h T]; simp
    exact hgz0 hzero
  obtain ⟨T0, hT0mem, hT0max⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset V)).filter (fun T => d T ≠ 0)) (fun T => T.card)
    (by obtain ⟨T, hT⟩ := hex; exact ⟨T, by simp [hT]⟩)
  have hT0ne : d T0 ≠ 0 := (Finset.mem_filter.mp hT0mem).2
  have hmax : ∀ T, T0 ⊆ T → T ≠ T0 → d T = 0 := by
    intro T hsub hne0
    by_contra hne
    have hmem : T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => d T ≠ 0) := by simp [hne]
    have hle : T.card ≤ T0.card := hT0max T hmem
    have heq : T0 = T := Finset.eq_of_subset_of_card_le hsub hle
    exact hne0 heq.symm
  have hsupp : ∃ τ : Cho (A := A), chSupp (A := A) τ = T0 ∧ chCoeff cf lam τ ≠ 0 := by
    have hdT0 : d T0 = ∑ τ : Cho (A := A),
        (if chSupp (A := A) τ = T0 then chCoeff cf lam τ else 0) := by
      rw [hd T0]
      rfl
    rw [hdT0] at hT0ne
    by_contra hc
    push Not at hc
    exact hT0ne (Finset.sum_eq_zero fun τ _ => by
      by_cases hτ : chSupp (A := A) τ = T0
      · rw [if_pos hτ]
        exact hc τ hτ
      · rw [if_neg hτ])
  obtain ⟨τ0, hτ0supp, hτ0ne⟩ := hsupp
  have hmem : ∀ v ∈ T0, ∃ i : ι, ∃ hv : v ∈ A i, τ0 i = some ⟨v, hv⟩ := by
    intro v hv
    have hv' : v ∈ chSupp (A := A) τ0 := by rw [hτ0supp]; exact hv
    rw [chSupp, Finset.mem_biUnion] at hv'
    obtain ⟨i, -, hpi⟩ := hv'
    cases hi : τ0 i with
    | none => rw [hi] at hpi; simp [pS] at hpi
    | some w =>
        have hvw : v = w.val := by simpa [pS, hi] using hpi
        subst hvw
        exact ⟨i, w.2, by rw [hi]⟩
  let pick : V → Option ι := fun v =>
    if hv : v ∈ T0 then some (Classical.choose (hmem v hv)) else none
  have hpick : ∀ (v : V) (hv : v ∈ T0),
      pick v = some (Classical.choose (hmem v hv)) := by
    intro v hv
    simp [pick, hv]
  refine ⟨T0, pick, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨Classical.choose (hmem v hv), hpick v hv, ?_⟩
    exact (Classical.choose_spec (hmem v hv)).choose
  · intro u hu v hv heq
    have hsome : (some (Classical.choose (hmem u hu)) : Option ι) =
        some (Classical.choose (hmem v hv)) := by
      rw [← hpick u hu, ← hpick v hv]
      exact heq
    have hi : Classical.choose (hmem u hu) = Classical.choose (hmem v hv) := by simpa using hsome
    have e1 : τ0 (Classical.choose (hmem u hu)) =
        some ⟨u, (Classical.choose_spec (hmem u hu)).choose⟩ :=
      (Classical.choose_spec (hmem u hu)).choose_spec
    have e2 : τ0 (Classical.choose (hmem v hv)) =
        some ⟨v, (Classical.choose_spec (hmem v hv)).choose⟩ :=
      (Classical.choose_spec (hmem v hv)).choose_spec
    have rho_u : (τ0 (Classical.choose (hmem u hu))).map Subtype.val = some u := by
      rw [e1]
      rfl
    have rho_v : (τ0 (Classical.choose (hmem v hv))).map Subtype.val = some v := by
      rw [e2]
      rfl
    rw [← hi] at rho_v
    rw [rho_u] at rho_v
    exact Option.some.inj rho_v
  · intro x
    have hcoef : coefV (fun (χ : V → Bool) =>
        g (fun v => if v ∈ T0 then χ v else x v)) T0 = d T0 := by
      have hfun : (fun (χ : V → Bool) => g (fun v => if v ∈ T0 then χ v else x v)) =
          (fun χ => ∑ T, d T * ∏ v ∈ T,
            bF (fun v => if v ∈ T0 then χ v else x v) v) := by
        funext χ
        exact hrep _
      rw [hfun]
      exact coef_restrict d T0 hmax x
    have hnotzero : ∃ χ : V → Bool, g (fun v => if v ∈ T0 then χ v else x v) ≠ 0 := by
      by_contra h
      push Not at h
      have hzero : coefV (fun (χ : V → Bool) =>
          g (fun v => if v ∈ T0 then χ v else x v)) T0 = 0 := by
        unfold coefV
        exact Finset.sum_eq_zero fun U _ => by
          have h' : g (fun v => if v ∈ T0 then decide (v ∈ T0 \ U) else x v) = 0 := by
            have h2 := h (fun v => decide (v ∈ T0 \ U))
            simpa using h2
          have hred : ((fun (χ : V → Bool) => g (fun v => if v ∈ T0 then χ v else x v))
              (fun v => decide (v ∈ T0 \ U))) = 0 := h'
          rw [hred]
          simp
      rw [hzero] at hcoef
      exact hT0ne hcoef.symm
    obtain ⟨χ, hχ⟩ := hnotzero
    refine ⟨fun v : V => if v ∈ T0 then χ v else x v, ?_, ?_⟩
    · intro v hv
      simp [hv]
    · intro i
      have hp : (∏ j, (cf j + ∑ v ∈ A j,
          lam j v * bF (fun v => if v ∈ T0 then χ v else x v) v)) ≠ 0 := hχ
      exact (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)


end Generic

section Inst

def f3Z (c : Fin 3) : ZMod 3 := (c.val : ZMod 3)

lemma f3Z_inj : Function.Injective f3Z := by
  intro x y h
  have h1 := congrArg ZMod.val h
  simp only [f3Z] at h1
  rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at h1
  exact Fin.ext h1

lemma f3Z_add (x y : Fin 3) : f3Z (x + y) = f3Z x + f3Z y := by
  fin_cases x <;> fin_cases y <;> decide

lemma f3Z_one : f3Z (1 : Fin 3) = 1 := by decide

lemma f3Z_two : f3Z (2 : Fin 3) = 2 := by decide

lemma f3Z_ite (c : Bool) : f3Z (if c then (1 : Fin 3) else 2) = (if c then (1 : ZMod 3) else 2) := by
  cases c <;> decide

lemma f3Z_ne_sub (x y : Fin 3) (h : x ≠ y) : (f3Z x - f3Z y) ≠ 0 := by
  intro h0
  exact h (f3Z_inj (sub_eq_zero.mp h0))

variable {k m : Nat}

noncomputable def Eset (N : Fin m → Finset (Fin k)) (p : Fin m → Fin k) :
    Finset (Fin m × Fin k) :=
  @Finset.filter (Fin m × Fin k) (fun e => e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)
    (fun e => Classical.propDecidable (e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)) Finset.univ

noncomputable def termF (a b : Fin k → Fin 3) (w : Sum (Fin k) (Fin m) → Bool)
    (i : Fin k) : Fin 3 :=
  @ite (Fin 3) (w (Sum.inl i) = true) (Classical.propDecidable _) (b i) (a i)

noncomputable def centerF (a b : Fin k → Fin 3) (p : Fin m → Fin k)
    (w : Sum (Fin k) (Fin m) → Bool) (j : Fin m) : Fin 3 :=
  termF a b w (p j) +
    @ite (Fin 3) (w (Sum.inr j) = true) (Classical.propDecidable _) (1 : Fin 3) 2

lemma mem_Eset {N : Fin m → Finset (Fin k)} {p : Fin m → Fin k} {e : Fin m × Fin k} :
    e ∈ Eset N p ↔ e.2 ∈ N e.1 ∧ e.2 ≠ p e.1 := by
  unfold Eset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def okF (a b : Fin k → Fin 3) (N : Fin m → Finset (Fin k)) (p : Fin m → Fin k)
    (w : Sum (Fin k) (Fin m) → Bool) : Prop :=
  ∀ e ∈ Eset N p, termF a b w e.2 ≠ centerF a b p w e.1

variable (w : Sum (Fin k) (Fin m) → Bool) (S : Finset (Sum (Fin k) (Fin m)))

def yfull (yS : ↥S → Bool) (v : Sum (Fin k) (Fin m)) : Bool :=
  if h : v ∈ S then yS ⟨v, h⟩ else w v

def bitv (yS : ↥S → Bool) (v : Sum (Fin k) (Fin m)) : ZMod 3 := bF (yfull w S yS) v

lemma bitv_mem {yS : ↥S → Bool} {v : Sum (Fin k) (Fin m)} (h : v ∈ S) :
    bitv w S yS v = bF yS ⟨v, h⟩ := by
  simp only [bitv, bF]
  rw [show yfull w S yS v = yS ⟨v, h⟩ from by unfold yfull; rw [dif_pos h]]

lemma bitv_notMem {yS : ↥S → Bool} {v : Sum (Fin k) (Fin m)} (h : v ∉ S) :
    bitv w S yS v = (if w v then (1 : ZMod 3) else 0) := by
  simp only [bitv, bF]
  rw [show yfull w S yS v = w v from by unfold yfull; rw [dif_neg h]]

def Afac (N : Fin m → Finset (Fin k)) (p : Fin m → Fin k) (e : ↥(Eset N p)) : Finset ↥S :=
  ((if h1 : Sum.inl (e.val).2 ∈ S then
      ({⟨Sum.inl (e.val).2, h1⟩} : Finset ↥S) else ∅) ∪
    (if h2 : Sum.inl (p (e.val).1) ∈ S then
      ({⟨Sum.inl (p (e.val).1), h2⟩} : Finset ↥S) else ∅)) ∪
  (if h3 : Sum.inr (e.val).1 ∈ S then
    ({⟨Sum.inr (e.val).1, h3⟩} : Finset ↥S) else ∅)

def cfac (a b : Fin k → Fin 3) (N : Fin m → Finset (Fin k)) (p : Fin m → Fin k)
    (w : Sum (Fin k) (Fin m) → Bool) (e : ↥(Eset N p)) : ZMod 3 :=
  (f3Z (a (e.val).2) + (f3Z (b (e.val).2) - f3Z (a (e.val).2)) *
      (if h1 : Sum.inl (e.val).2 ∈ S then 0 else (if w (Sum.inl (e.val).2) then 1 else 0)))
  - (f3Z (a (p (e.val).1)) + (f3Z (b (p (e.val).1)) - f3Z (a (p (e.val).1))) *
      (if h2 : Sum.inl (p (e.val).1) ∈ S then 0 else (if w (Sum.inl (p (e.val).1)) then 1 else 0)))
  + (-2 + (if h3 : Sum.inr (e.val).1 ∈ S then 0 else (if w (Sum.inr (e.val).1) then 1 else 0)))

def lamfac (a b : Fin k → Fin 3) (N : Fin m → Finset (Fin k)) (p : Fin m → Fin k)
    (e : ↥(Eset N p)) (v : ↥S) : ZMod 3 :=
  if v.val = Sum.inl (e.val).2 then f3Z (b (e.val).2) - f3Z (a (e.val).2)
  else if v.val = Sum.inl (p (e.val).1) then
    -(f3Z (b (p (e.val).1)) - f3Z (a (p (e.val).1)))
  else if v.val = Sum.inr (e.val).1 then 1 else 0

variable {a b : Fin k → Fin 3} {N : Fin m → Finset (Fin k)} {p : Fin m → Fin k}

lemma term_z (yS : ↥S → Bool) (i : Fin k) :
    f3Z (termF a b (yfull w S yS) i) =
      f3Z (a i) + (f3Z (b i) - f3Z (a i)) * bitv w S yS (Sum.inl i) := by
  unfold termF
  by_cases h : yfull w S yS (Sum.inl i)
  · rw [if_pos h]
    have hb : bitv w S yS (Sum.inl i) = 1 := by
      rw [bitv]
      simp [bF, h]
    rw [hb]
    ring
  · rw [if_neg h]
    have hb : bitv w S yS (Sum.inl i) = 0 := by
      rw [bitv]
      simp [bF, h]
    rw [hb]
    ring

lemma center_z (yS : ↥S → Bool) (j : Fin m) :
    f3Z (centerF a b p (yfull w S yS) j) =
      f3Z (termF a b (yfull w S yS) (p j)) + (2 - bitv w S yS (Sum.inr j)) := by
  unfold centerF
  rw [f3Z_add]
  congr 1
  by_cases h : yfull w S yS (Sum.inr j)
  · rw [if_pos h, f3Z_one]
    have hb : bitv w S yS (Sum.inr j) = 1 := by rw [bitv]; simp [bF, h]
    rw [hb]
    norm_num
  · rw [if_neg h, f3Z_two]
    have hb : bitv w S yS (Sum.inr j) = 0 := by rw [bitv]; simp [bF, h]
    rw [hb]
    norm_num

lemma sum_Afac (F : ↥S → ZMod 3) (e : ↥(Eset N p)) :
    (∑ v ∈ Afac (S := S) N p e, F v) =
      (if h1 : Sum.inl (e.val).2 ∈ S then F ⟨Sum.inl (e.val).2, h1⟩ else 0) +
      (if h2 : Sum.inl (p (e.val).1) ∈ S then F ⟨Sum.inl (p (e.val).1), h2⟩ else 0) +
      (if h3 : Sum.inr (e.val).1 ∈ S then F ⟨Sum.inr (e.val).1, h3⟩ else 0) := by
  have hne : (e.val).2 ≠ p (e.val).1 := (mem_Eset.mp e.property).2
  unfold Afac
  have h12 : (Sum.inl (e.val).2 : Sum (Fin k) (Fin m)) ≠ Sum.inl (p (e.val).1) :=
    fun hh => hne (Sum.inl.inj hh)
  have hinl : ∀ x : Fin k, (Sum.inl x : Sum (Fin k) (Fin m)) ≠ Sum.inr (e.val).1 :=
    fun x => Sum.inl_ne_inr
  by_cases h1 : Sum.inl (e.val).2 ∈ S <;>
    by_cases h2 : Sum.inl (p (e.val).1) ∈ S <;>
    by_cases h3 : Sum.inr (e.val).1 ∈ S <;>
    simp [h1, h2, h3, h12, hinl] <;> ring

lemma mem_Afac {e : ↥(Eset N p)} {v : ↥S} :
    v ∈ Afac (S := S) N p e ↔
      v.val = Sum.inl (e.val).2 ∨ v.val = Sum.inl (p (e.val).1) ∨
        v.val = Sum.inr (e.val).1 := by
  have hvS : v.val ∈ S := v.property
  have hn : ∀ x : Fin k ⊕ Fin m, x ∉ S → v.val ≠ x := fun x hx hh => hx (hh ▸ hvS)
  unfold Afac
  by_cases h1 : Sum.inl (e.val).2 ∈ S
  · rw [dif_pos h1]
    by_cases h2 : Sum.inl (p (e.val).1) ∈ S
    · rw [dif_pos h2]
      by_cases h3 : Sum.inr (e.val).1 ∈ S
      · rw [dif_pos h3]
        simp [Subtype.ext_iff]
      · rw [dif_neg h3]
        simp [Subtype.ext_iff, hn _ h3]
    · rw [dif_neg h2]
      by_cases h3 : Sum.inr (e.val).1 ∈ S
      · rw [dif_pos h3]
        simp [Subtype.ext_iff, hn _ h2]
      · rw [dif_neg h3]
        simp [Subtype.ext_iff, hn _ h2, hn _ h3]
  · rw [dif_neg h1]
    by_cases h2 : Sum.inl (p (e.val).1) ∈ S
    · rw [dif_pos h2]
      by_cases h3 : Sum.inr (e.val).1 ∈ S
      · rw [dif_pos h3]
        simp [Subtype.ext_iff, hn _ h1]
      · rw [dif_neg h3]
        simp [Subtype.ext_iff, hn _ h1, hn _ h3]
    · rw [dif_neg h2]
      by_cases h3 : Sum.inr (e.val).1 ∈ S
      · rw [dif_pos h3]
        simp [Subtype.ext_iff, hn _ h1, hn _ h2]
      · rw [dif_neg h3]
        simp [Subtype.ext_iff, hn _ h1, hn _ h2, hn _ h3]

lemma factor_eq (yS : ↥S → Bool) (e : ↥(Eset N p)) :
    f3Z (termF a b (yfull w S yS) e.val.2) -
        f3Z (centerF a b p (yfull w S yS) e.val.1) =
      cfac (S := S) a b N p w e +
        ∑ v ∈ Afac (S := S) N p e, lamfac (S := S) a b N p e v * bF yS v := by
  have bv1 : bitv w S yS (Sum.inl (e.val).2) =
      if h1 : Sum.inl (e.val).2 ∈ S then bF yS ⟨Sum.inl (e.val).2, h1⟩
      else (if w (Sum.inl (e.val).2) then (1 : ZMod 3) else 0) := by
    by_cases h1 : Sum.inl (e.val).2 ∈ S
    · rw [dif_pos h1, bitv_mem (w := w) (S := S) h1]
    · rw [dif_neg h1, bitv_notMem (w := w) (S := S) h1]
  have bv2 : bitv w S yS (Sum.inl (p (e.val).1)) =
      if h2 : Sum.inl (p (e.val).1) ∈ S then bF yS ⟨Sum.inl (p (e.val).1), h2⟩
      else (if w (Sum.inl (p (e.val).1)) then (1 : ZMod 3) else 0) := by
    by_cases h2 : Sum.inl (p (e.val).1) ∈ S
    · rw [dif_pos h2, bitv_mem (w := w) (S := S) h2]
    · rw [dif_neg h2, bitv_notMem (w := w) (S := S) h2]
  have bv3 : bitv w S yS (Sum.inr (e.val).1) =
      if h3 : Sum.inr (e.val).1 ∈ S then bF yS ⟨Sum.inr (e.val).1, h3⟩
      else (if w (Sum.inr (e.val).1) then (1 : ZMod 3) else 0) := by
    by_cases h3 : Sum.inr (e.val).1 ∈ S
    · rw [dif_pos h3, bitv_mem (w := w) (S := S) h3]
    · rw [dif_neg h3, bitv_notMem (w := w) (S := S) h3]
  rw [center_z, term_z, term_z, bv1, bv2, bv3]
  rw [sum_Afac (S := S) (N := N) (p := p) (F := fun v => lamfac (S := S) a b N p e v * bF yS v) e]
  have hne : (e.val).2 ≠ p (e.val).1 := (mem_Eset.mp e.property).2
  have hne' : p (e.val).1 ≠ (e.val).2 := hne.symm
  by_cases h1 : Sum.inl (e.val).2 ∈ S <;>
    by_cases h2 : Sum.inl (p (e.val).1) ∈ S <;>
    by_cases h3 : Sum.inr (e.val).1 ∈ S <;>
    simp [h1, h2, h3, cfac, lamfac, hne, hne'] <;> ring

end Inst

end PEqualNP.Outside.L_lib_2983_aux

open PEqualNP.Outside.L_lib_2983_aux

theorem PEqualNP.Outside.L_lib_2983 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m : Nat),
  let I := Fin k
  let J := Fin m
  let C := Fin 3
  let B := Sum I J
  ∀ (a b : I → C) (N : J → Finset I) (p : J → I), (∀ j, p j ∈ N j) →
    let term := fun (w : B → Bool) (i : I) => if w (.inl i) then b i else a i
    let center := fun (w : B → Bool) (j : J) =>
      term w (p j) + (if w (.inr j) then (1 : C) else 2)
    let E := (Finset.univ : Finset (J × I)).filter (fun e => e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)
    let ok := fun (w : B → Bool) => ∀ e ∈ E, term w e.2 ≠ center w e.1
    ∀ (w : B → Bool), ok w → ∀ (S : Finset B), (∀ i, Sum.inl i ∈ S → a i ≠ b i) →
      ∃ (F : Finset B) (pick : B → Option (J × I)), F ⊆ S ∧
        (∀ v ∈ S \ F, ∃ e ∈ E, pick v = some e ∧
          (v = Sum.inl e.2 ∨ v = Sum.inl (p e.1) ∨ v = Sum.inr e.1)) ∧
        (∀ u ∈ S \ F, ∀ v ∈ S \ F, pick u = pick v → u = v) ∧
        ∀ x : B → Bool, ∃ y : B → Bool, ok y ∧
          (∀ v, v ∉ S → y v = w v) ∧ (∀ v ∈ F, y v = x v)) := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k m
  dsimp only
  intro a b N p hp
  intro w hw S hS
  have hw' : ∀ e ∈ Eset N p, termF a b w e.2 ≠ centerF a b p w e.1 := hw
  have hS' : ∀ i : Fin k, Sum.inl i ∈ S → a i ≠ b i := hS
  have hsol : ∃ yS : ↥S → Bool, ∀ e : ↥(Eset N p),
      cfac (S := S) a b N p w e +
        ∑ v ∈ Afac (S := S) N p e, lamfac (S := S) a b N p e v * bF yS v ≠ 0 := by
    refine ⟨fun v => w v.val, ?_⟩
    intro e
    have hfe := factor_eq (S := S) (N := N) (p := p) (a := a) (b := b) (w := w)
      (yS := fun v => w v.val) e
    rw [← hfe]
    have hy : yfull w S (fun v => w v.val) = w := by
      funext v
      unfold yfull
      by_cases h : v ∈ S <;> simp [h]
    rw [hy]
    exact f3Z_ne_sub _ _ (hw' _ e.property)
  obtain ⟨T, pickS, hTA, hTinj, hText⟩ :=
    key (V := ↥S) (A := fun e : ↥(Eset N p) => Afac (S := S) N p e)
      (cf := fun e => cfac (S := S) a b N p w e)
      (lam := fun e v => lamfac (S := S) a b N p e v) hsol
  let F : Finset (Fin k ⊕ Fin m) := S.filter (fun v => ∀ h : v ∈ S, (⟨v, h⟩ : ↥S) ∉ T)
  have hFsub : F ⊆ S := Finset.filter_subset _ _
  have hFmem : ∀ v : Fin k ⊕ Fin m, v ∈ F ↔
      v ∈ S ∧ (∀ h : v ∈ S, (⟨v, h⟩ : ↥S) ∉ T) := by
    intro v
    simp only [F, Finset.mem_filter]
  let pickB : Fin k ⊕ Fin m → Option (Fin m × Fin k) := fun v =>
    if h : v ∈ S then (pickS ⟨v, h⟩).map Subtype.val else none
  have hpickB : ∀ (v : Fin k ⊕ Fin m) (hv : v ∈ S),
      pickB v = (pickS ⟨v, hv⟩).map Subtype.val := by
    intro v hv
    simp only [pickB, dif_pos hv]
  have hTF : ∀ (v : Fin k ⊕ Fin m) (hvS : v ∈ S), v ∉ F → (⟨v, hvS⟩ : ↥S) ∈ T := by
    intro v hvS hvF
    by_contra hcon
    exact hvF ((hFmem v).mpr ⟨hvS, fun h => by
      have hh : (⟨v, h⟩ : ↥S) = ⟨v, hvS⟩ := Subtype.ext rfl
      rw [hh]
      exact hcon⟩)
  refine ⟨F, pickB, hFsub, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨hvS, hvF⟩ := hv
    have hvT : (⟨v, hvS⟩ : ↥S) ∈ T := hTF v hvS hvF
    obtain ⟨i, hi, hvA⟩ := hTA ⟨v, hvS⟩ hvT
    refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_Eset.mp i.property⟩, ?_, ?_⟩
    · rw [hpickB v hvS, hi]
      rfl
    · exact (mem_Afac (S := S) (N := N) (p := p) (e := i)).mp hvA
  · intro u hu v hv heq
    rw [Finset.mem_sdiff] at hu hv
    obtain ⟨huS, huF⟩ := hu
    obtain ⟨hvS, hvF⟩ := hv
    have huT : (⟨u, huS⟩ : ↥S) ∈ T := hTF u huS huF
    have hvT : (⟨v, hvS⟩ : ↥S) ∈ T := hTF v hvS hvF
    obtain ⟨iu, hiu, -⟩ := hTA ⟨u, huS⟩ huT
    obtain ⟨iv, hiv, -⟩ := hTA ⟨v, hvS⟩ hvT
    have hmap : (pickS ⟨u, huS⟩).map Subtype.val = (pickS ⟨v, hvS⟩).map Subtype.val := by
      rw [← hpickB u huS, ← hpickB v hvS]
      exact heq
    rw [hiu, hiv] at hmap
    have hval : iu.val = iv.val := by simpa using hmap
    have hij : iu = iv := Subtype.ext hval
    have hpeq : pickS ⟨u, huS⟩ = pickS ⟨v, hvS⟩ := by rw [hiu, hiv, hij]
    have hsub := hTinj ⟨u, huS⟩ huT ⟨v, hvS⟩ hvT hpeq
    exact Subtype.ext_iff.mp hsub
  · intro x
    obtain ⟨yS, hySoff, hySok⟩ := hText (fun v : ↥S => x v.val)
    refine ⟨fun v => if h : v ∈ S then yS ⟨v, h⟩ else w v, ?_, ?_, ?_⟩
    · intro e he
      have he' : e ∈ Eset N p := mem_Eset.mpr (Finset.mem_filter.mp he).2
      have hfac := hySok ⟨e, he'⟩
      have hfe := factor_eq (S := S) (N := N) (p := p) (a := a) (b := b) (w := w)
        (yS := yS) ⟨e, he'⟩
      rw [← hfe] at hfac
      have hy : (fun v => if h : v ∈ S then yS ⟨v, h⟩ else w v) = yfull w S yS := by
        funext v
        unfold yfull
        by_cases h : v ∈ S <;> simp [h]
      rw [hy]
      intro hcon
      have hTF : termF a b (yfull w S yS) e.2 = centerF a b p (yfull w S yS) e.1 := hcon
      exact hfac (by rw [hTF]; simp)
    · intro v hv
      show (if h : v ∈ S then yS ⟨v, h⟩ else w v) = w v
      rw [dif_neg hv]
    · intro v hvF
      have hvS : v ∈ S := hFsub hvF
      have hvT : (⟨v, hvS⟩ : ↥S) ∉ T := (hFmem v).mp hvF |>.2 hvS
      show (if h : v ∈ S then yS ⟨v, h⟩ else w v) = x v
      rw [dif_pos hvS]
      exact hySoff ⟨v, hvS⟩ hvT

