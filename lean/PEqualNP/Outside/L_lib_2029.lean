import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2029

private def isFull {n : ℕ} (allow : Fin n → Fin 3 → Bool) (v : Fin n) : Bool :=
  allow v 0 && allow v 1 && allow v 2

private lemma isFull_iff {n : ℕ} (allow : Fin n → Fin 3 → Bool) (v : Fin n) :
    isFull allow v = true ↔ ∀ c : Fin 3, allow v c = true := by
  simp only [isFull, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2⟩ c
    fin_cases c <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩

private lemma exists_two_colors (p : Fin 3 → Bool)
    (ht : ∃ c : Fin 3, p c = true) (hf : ∃ c : Fin 3, p c = false) :
    ∃ c0 c1 : Fin 3, ∀ c : Fin 3, p c = true ↔ c = c0 ∨ c = c1 := by
  rcases h0 : p 0 with _ | _ <;> rcases h1 : p 1 with _ | _ <;> rcases h2 : p 2 with _ | _
  · exfalso; rcases ht with ⟨c, hc⟩; fin_cases c <;> simp_all
  · refine ⟨2, 2, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · refine ⟨1, 1, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · refine ⟨1, 2, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · refine ⟨0, 0, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · refine ⟨0, 2, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · refine ⟨0, 1, fun c => ?_⟩; fin_cases c <;> simp [h0, h1, h2]
  · exfalso; rcases hf with ⟨c, hc⟩; fin_cases c <;> simp_all

private def litSat {B : Type} (b : B → Bool) (ℓ : B × Bool) : Prop :=
  b ℓ.1 = ℓ.2

private def negLit {B : Type} (ℓ : B × Bool) : B × Bool :=
  (ℓ.1, !ℓ.2)

private lemma negLit_negLit {B : Type} (ℓ : B × Bool) : negLit (negLit ℓ) = ℓ := by
  rcases ℓ with ⟨v, p⟩
  simp [negLit]

private lemma litSat_negLit {B : Type} (b : B → Bool) (ℓ : B × Bool) :
    litSat b (negLit ℓ) ↔ ¬ litSat b ℓ := by
  rcases ℓ with ⟨v, p⟩
  cases hb : b v <;> cases p <;> simp [litSat, negLit, hb]

private lemma reach_contrapositive {B : Type} (E2 : (B × Bool) → (B × Bool) → Prop)
    (hsym : ∀ a c, E2 a c → E2 c a) :
    ∀ a c, Relation.ReflTransGen (fun x y => E2 x (negLit y)) a c →
      Relation.ReflTransGen (fun x y => E2 x (negLit y)) (negLit c) (negLit a) := by
  intro a c h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rw [negLit_negLit]
    exact hsym _ _ hab

private lemma reach_sound {B : Type} (E2 : (B × Bool) → (B × Bool) → Prop)
    (b : B → Bool) (hb : ∀ a c, E2 a c → ¬ (litSat b a ∧ litSat b c)) :
    ∀ a c, Relation.ReflTransGen (fun x y => E2 x (negLit y)) a c → litSat b a → litSat b c := by
  intro a c h ha
  induction h with
  | refl => exact ha
  | tail _ hstep ih =>
    by_contra hnc
    exact hb _ _ hstep ⟨ih, (litSat_negLit b _).mpr hnc⟩

private lemma two_sat_iff {B : Type} (E2 : (B × Bool) → (B × Bool) → Prop)
    (hsym : ∀ a c, E2 a c → E2 c a)
    (b0 : B → Bool) (hb0 : ∀ a c, E2 a c → ¬ (litSat b0 a ∧ litSat b0 c))
    (U : (B × Bool) → Prop) :
    (∃ b : B → Bool, (∀ a c, E2 a c → ¬ (litSat b a ∧ litSat b c)) ∧ ∀ u, U u → litSat b u) ↔
    (∀ u1 u2, U u1 → U u2 → ¬ Relation.ReflTransGen (fun x y => E2 x (negLit y)) u1 (negLit u2)) := by
  classical
  let Imp : (B × Bool) → (B × Bool) → Prop := fun x y => E2 x (negLit y)
  constructor
  · rintro ⟨b, hb, hU⟩ u1 u2 hu1 hu2 hreach
    have hsat2 := reach_sound E2 b hb u1 (negLit u2) hreach (hU u1 hu1)
    exact (litSat_negLit b u2).mp hsat2 (hU u2 hu2)
  · intro hno
    let Forced : (B × Bool) → Prop := fun ℓ => ∃ u, U u ∧ Relation.ReflTransGen Imp u ℓ
    have hcons : ∀ ℓ, ¬ (Forced ℓ ∧ Forced (negLit ℓ)) := by
      rintro ℓ ⟨⟨u1, hu1, hr1⟩, ⟨u2, hu2, hr2⟩⟩
      have hr2' := reach_contrapositive E2 hsym u2 (negLit ℓ) hr2
      rw [negLit_negLit] at hr2'
      exact hno u1 u2 hu1 hu2 (Relation.ReflTransGen.trans hr1 hr2')
    have hclosed : ∀ a c, Forced a → Imp a c → Forced c := by
      rintro a c ⟨u, hu, hr⟩ hac
      exact ⟨u, hu, Relation.ReflTransGen.tail hr hac⟩
    let b : B → Bool := fun v =>
      if Forced (v, true) then true
      else if Forced (v, false) then false
      else b0 v
    have hForced_sat : ∀ ℓ, Forced ℓ → litSat b ℓ := by
      rintro ⟨v, p⟩ hF
      cases p
      · have hnt : ¬ Forced (v, true) := fun ht => hcons (v, true) ⟨ht, hF⟩
        simp [litSat, b, hnt, hF]
      · simp [litSat, b, hF]
    have hb_eq : ∀ ℓ, ¬ Forced ℓ → ¬ Forced (negLit ℓ) → (litSat b ℓ ↔ litSat b0 ℓ) := by
      rintro ⟨v, p⟩ h1 h2
      cases p
      · simp only [negLit, Bool.not_false] at h2
        simp [litSat, b, h1, h2]
      · simp only [negLit, Bool.not_true] at h2
        simp [litSat, b, h1, h2]
    refine ⟨b, ?_, fun u hu => hForced_sat u ⟨u, hu, Relation.ReflTransGen.refl⟩⟩
    rintro a c hac ⟨ha, hc⟩
    by_cases hFa : Forced a
    · have hFnc : Forced (negLit c) := hclosed a (negLit c) hFa (by dsimp only [Imp]; rwa [negLit_negLit])
      exact (litSat_negLit b c).mp (hForced_sat (negLit c) hFnc) hc
    · by_cases hFna : Forced (negLit a)
      · exact (litSat_negLit b a).mp (hForced_sat (negLit a) hFna) ha
      · by_cases hFc : Forced c
        · have hFna' : Forced (negLit a) :=
            hclosed c (negLit a) hFc (by dsimp only [Imp]; rw [negLit_negLit]; exact hsym a c hac)
          exact hFna hFna'
        · by_cases hFnc : Forced (negLit c)
          · exact (litSat_negLit b c).mp (hForced_sat (negLit c) hFnc) hc
          · exact hb0 a c hac ⟨(hb_eq a hFa hFna).mp ha, (hb_eq c hFc hFnc).mp hc⟩

private noncomputable def evalForbid (k S : ℕ) (hkS : k ≤ S)
    (forbid : (Fin S × Fin 3) → (Fin S × Fin 3) → Bool) : Finset (Fin k → Fin 3) := by
  classical
  exact Finset.univ.filter (fun x : Fin k → Fin 3 =>
    ∃ w : Fin S → Fin 3,
      (∀ i : Fin k, w ⟨i.1, lt_of_lt_of_le i.2 hkS⟩ = x i) ∧
      ∀ i1 i2 : Fin S, forbid (i1, w i1) (i2, w i2) = false)

private lemma realize_by_forbid (k S n m : ℕ) (hkS : k ≤ S) (hSpos : 0 < S)
    (src dst : Fin m → Sum (Fin k) (Fin n)) (allow : Fin n → Fin 3 → Bool)
    (R : Finset (Fin k → Fin 3))
    (hr : k + ((Finset.univ : Finset (Fin n)).filter (fun v => isFull allow v = true)).card ≤ S)
    (hrel : ∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
      ∀ e : Fin m, Sum.elim x f (src e) ≠ Sum.elim x f (dst e)) :
    ∃ forbid : (Fin S × Fin 3) → (Fin S × Fin 3) → Bool, evalForbid k S hkS forbid = R := by
  classical
  by_cases hEmpty : R = ∅
  · refine ⟨fun _ _ => true, ?_⟩
    rw [hEmpty]
    ext x
    simp only [evalForbid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_exists]
    rintro w ⟨_, hforb⟩
    have h0 := hforb ⟨0, hSpos⟩ ⟨0, hSpos⟩
    simp at h0
  · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    obtain ⟨f0, hf0_allow, hf0_edge⟩ := (hrel x0).mp hx0
    let U : Finset (Fin n) := Finset.univ.filter (fun v => isFull allow v = true)
    let r := U.card
    have hkr : k + r ≤ S := hr
    let eU : {v : Fin n // v ∈ U} ≃ Fin r :=
      (Fintype.equivFin {v : Fin n // v ∈ U}).trans (finCongr (Fintype.card_coe U))
    let B := {v : Fin n // v ∉ U}
    have hB_colors : ∀ v : B, ∃ c0 c1 : Fin 3, ∀ c : Fin 3, allow v.1 c = true ↔ c = c0 ∨ c = c1 := by
      intro v
      have ht : ∃ c : Fin 3, allow v.1 c = true := ⟨f0 v.1, hf0_allow v.1⟩
      have hf : ∃ c : Fin 3, allow v.1 c = false := by
        have hnotU : ¬ isFull allow v.1 = true := by
          intro hU
          exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
        rw [isFull_iff] at hnotU
        push Not at hnotU
        rcases hnotU with ⟨c, hc⟩
        exact ⟨c, Bool.eq_false_iff.mpr hc⟩
      exact exists_two_colors (allow v.1) ht hf
    let c0 : B → Fin 3 := fun v => Classical.choose (hB_colors v)
    let c1 : B → Fin 3 := fun v => Classical.choose (Classical.choose_spec (hB_colors v))
    have hc_spec : ∀ (v : B) (c : Fin 3), allow v.1 c = true ↔ c = c0 v ∨ c = c1 v :=
      fun v => Classical.choose_spec (Classical.choose_spec (hB_colors v))
    let valB : B → Bool → Fin 3 := fun v p => if p then c1 v else c0 v
    have hvalB_allow : ∀ (v : B) (p : Bool), allow v.1 (valB v p) = true := by
      intro v p
      rw [hc_spec]
      cases p
      · left; rfl
      · right; rfl
    have hallow_ex_bool : ∀ (v : B) (c : Fin 3), allow v.1 c = true → ∃ p : Bool, valB v p = c := by
      intro v c hc
      rw [hc_spec] at hc
      rcases hc with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    let cls : Sum (Fin k) (Fin n) → Sum (Fin S) B := fun u =>
      match u with
      | Sum.inl i => Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hkS⟩
      | Sum.inr v =>
        if hv : v ∈ U then
          Sum.inl ⟨k + (eU ⟨v, hv⟩).1, by have := (eU ⟨v, hv⟩).2; omega⟩
        else
          Sum.inr ⟨v, hv⟩
    let hasEdge (a b : Sum (Fin S) B) : Prop :=
      ∃ e : Fin m, (cls (src e) = a ∧ cls (dst e) = b) ∨ (cls (src e) = b ∧ cls (dst e) = a)
    let E2 : (B × Bool) → (B × Bool) → Prop := fun ℓ1 ℓ2 =>
      hasEdge (Sum.inr ℓ1.1) (Sum.inr ℓ2.1) ∧ valB ℓ1.1 ℓ1.2 = valB ℓ2.1 ℓ2.2
    have hE2_sym : ∀ ℓ1 ℓ2, E2 ℓ1 ℓ2 → E2 ℓ2 ℓ1 := by
      rintro ℓ1 ℓ2 ⟨⟨e, he⟩, hval⟩
      refine ⟨⟨e, he.symm⟩, hval.symm⟩
    let b0 : B → Bool := fun v => Classical.choose (hallow_ex_bool v (f0 v.1) (hf0_allow v.1))
    have hb0_val : ∀ v : B, valB v (b0 v) = f0 v.1 :=
      fun v => Classical.choose_spec (hallow_ex_bool v (f0 v.1) (hf0_allow v.1))
    have hcls_inr : ∀ (u : Sum (Fin k) (Fin n)) (v : B), cls u = Sum.inr v → u = Sum.inr v.1 := by
      intro u v hu
      cases u with
      | inl i => simp [cls] at hu
      | inr v' =>
        simp only [cls] at hu
        by_cases hv' : v' ∈ U
        · simp [hv'] at hu
        · simp only [hv', ↓reduceDIte, Sum.inr.injEq] at hu
          rw [← hu]
    have hb0_sat : ∀ ℓ1 ℓ2, E2 ℓ1 ℓ2 → ¬ (litSat b0 ℓ1 ∧ litSat b0 ℓ2) := by
      rintro ⟨v1, p1⟩ ⟨v2, p2⟩ ⟨⟨e, he⟩, hval⟩ ⟨hs1, hs2⟩
      simp only [litSat] at hs1 hs2
      have hv1 : f0 v1.1 = valB v1 p1 := by rw [← hb0_val v1, hs1]
      have hv2 : f0 v2.1 = valB v2 p2 := by rw [← hb0_val v2, hs2]
      rcases he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
      · have hs := hcls_inr _ _ hsrc
        have hd := hcls_inr _ _ hdst
        have hne := hf0_edge e
        rw [hs, hd] at hne
        simp only [Sum.elim_inr] at hne
        exact hne (by rw [hv1, hv2, hval])
      · have hs := hcls_inr _ _ hsrc
        have hd := hcls_inr _ _ hdst
        have hne := hf0_edge e
        rw [hs, hd] at hne
        simp only [Sum.elim_inr] at hne
        exact hne (by rw [hv1, hv2, hval])
    let forcedBy (i : Fin S) (c : Fin 3) (u : B × Bool) : Prop :=
      hasEdge (Sum.inl i) (Sum.inr u.1) ∧ valB u.1 (!u.2) = c
    let forbid : (Fin S × Fin 3) → (Fin S × Fin 3) → Bool := fun p1 p2 =>
      decide ((hasEdge (Sum.inl p1.1) (Sum.inl p2.1) ∧ p1.2 = p2.2) ∨
        ∃ u1 u2 : B × Bool, forcedBy p1.1 p1.2 u1 ∧ forcedBy p2.1 p2.2 u2 ∧
          Relation.ReflTransGen (fun a c => E2 a (negLit c)) u1 (negLit u2))
    refine ⟨forbid, ?_⟩
    ext x
    rw [hrel x]
    simp only [evalForbid, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hwx, hforb⟩
      let Uset (u : B × Bool) : Prop := ∃ i : Fin S, forcedBy i (w i) u
      have hno : ∀ u1 u2, Uset u1 → Uset u2 →
          ¬ Relation.ReflTransGen (fun a c => E2 a (negLit c)) u1 (negLit u2) := by
        rintro u1 u2 ⟨i1, hu1⟩ ⟨i2, hu2⟩ hreach
        have hf := hforb i1 i2
        simp only [forbid, decide_eq_false_iff_not, not_or] at hf
        exact hf.2 ⟨u1, u2, hu1, hu2, hreach⟩
      obtain ⟨b, hb_E2, hb_U⟩ := (two_sat_iff E2 hE2_sym b0 hb0_sat Uset).mpr hno
      let f : Fin n → Fin 3 := fun v =>
        if hv : v ∈ U then w ⟨k + (eU ⟨v, hv⟩).1, by have := (eU ⟨v, hv⟩).2; omega⟩
        else valB ⟨v, hv⟩ (b ⟨v, hv⟩)
      have hcol_cls : ∀ u : Sum (Fin k) (Fin n),
          Sum.elim x f u = Sum.elim w (fun v : B => valB v (b v)) (cls u) := by
        intro u
        cases u with
        | inl i =>
          simp only [Sum.elim_inl, cls]
          exact (hwx i).symm
        | inr v =>
          simp only [Sum.elim_inr, cls, f]
          split_ifs with hv <;> rfl
      refine ⟨f, ?_, ?_⟩
      · intro v
        dsimp only [f]
        split_ifs with hv
        · exact (isFull_iff allow v).mp (Finset.mem_filter.mp hv).2 _
        · exact hvalB_allow ⟨v, hv⟩ (b ⟨v, hv⟩)
      · intro e
        rw [hcol_cls (src e), hcol_cls (dst e)]
        cases hs : cls (src e) with
        | inl i1 =>
          cases hd : cls (dst e) with
          | inl i2 =>
            simp only [Sum.elim_inl]
            intro heq
            have hf := hforb i1 i2
            simp only [forbid, decide_eq_false_iff_not, not_or] at hf
            exact hf.1 ⟨⟨e, Or.inl ⟨hs, hd⟩⟩, heq⟩
          | inr v2 =>
            simp only [Sum.elim_inl, Sum.elim_inr]
            intro heq
            have hfu : Uset (v2, !(b v2)) := by
              refine ⟨i1, ⟨e, Or.inl ⟨hs, hd⟩⟩, ?_⟩
              simp [heq]
            have hsat := hb_U (v2, !(b v2)) hfu
            simp [litSat] at hsat
        | inr v1 =>
          cases hd : cls (dst e) with
          | inl i2 =>
            simp only [Sum.elim_inr, Sum.elim_inl]
            intro heq
            have hfu : Uset (v1, !(b v1)) := by
              refine ⟨i2, ⟨e, Or.inr ⟨hs, hd⟩⟩, ?_⟩
              simp [heq]
            have hsat := hb_U (v1, !(b v1)) hfu
            simp [litSat] at hsat
          | inr v2 =>
            simp only [Sum.elim_inr]
            intro heq
            exact hb_E2 (v1, b v1) (v2, b v2) ⟨⟨e, Or.inl ⟨hs, hd⟩⟩, heq⟩ ⟨rfl, rfl⟩
    · rintro ⟨f, hf_allow, hf_edge⟩
      let w : Fin S → Fin 3 := fun i =>
        if hi : i.1 < k then x ⟨i.1, hi⟩
        else if hj : i.1 < k + r then f (eU.symm ⟨i.1 - k, by omega⟩).1
        else 0
      have hwx : ∀ i : Fin k, w ⟨i.1, lt_of_lt_of_le i.2 hkS⟩ = x i := by
        intro i
        simp [w, i.2]
      let b : B → Bool := fun v => Classical.choose (hallow_ex_bool v (f v.1) (hf_allow v.1))
      have hb_val : ∀ v : B, valB v (b v) = f v.1 :=
        fun v => Classical.choose_spec (hallow_ex_bool v (f v.1) (hf_allow v.1))
      have hcol_cls : ∀ u : Sum (Fin k) (Fin n),
          Sum.elim w (fun v : B => valB v (b v)) (cls u) = Sum.elim x f u := by
        intro u
        cases u with
        | inl i =>
          simp only [cls, Sum.elim_inl]
          exact hwx i
        | inr v =>
          simp only [cls, Sum.elim_inr]
          split_ifs with hv
          · simp only [Sum.elim_inl, w]
            have h1 : ¬ (k + (eU ⟨v, hv⟩).1 < k) := by omega
            have h2 : k + (eU ⟨v, hv⟩).1 < k + r := by have := (eU ⟨v, hv⟩).2; omega
            simp only [h1, h2, ↓reduceDIte]
            have hsub : (⟨k + (eU ⟨v, hv⟩).1 - k, by omega⟩ : Fin r) = eU ⟨v, hv⟩ := by
              ext; simp
            rw [hsub, Equiv.symm_apply_apply]
          · simp only [Sum.elim_inr]
            exact hb_val ⟨v, hv⟩
      have hb_E2 : ∀ ℓ1 ℓ2, E2 ℓ1 ℓ2 → ¬ (litSat b ℓ1 ∧ litSat b ℓ2) := by
        rintro ⟨v1, p1⟩ ⟨v2, p2⟩ ⟨⟨e, he⟩, hval⟩ ⟨hs1, hs2⟩
        simp only [litSat] at hs1 hs2
        have hne := hf_edge e
        rw [← hcol_cls (src e), ← hcol_cls (dst e)] at hne
        rcases he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · rw [hsrc, hdst] at hne
          simp only [Sum.elim_inr] at hne
          rw [hs1, hs2] at hne
          exact hne hval
        · rw [hsrc, hdst] at hne
          simp only [Sum.elim_inr] at hne
          rw [hs1, hs2] at hne
          exact hne hval.symm
      let Uset (u : B × Bool) : Prop := ∃ i : Fin S, forcedBy i (w i) u
      have hb_U : ∀ u, Uset u → litSat b u := by
        rintro ⟨v, p⟩ ⟨i, ⟨e, he⟩, hval⟩
        simp only [litSat]
        by_contra hbp
        have hbnot : b v = !p := by cases hb : b v <;> cases p <;> simp_all
        have hne := hf_edge e
        rw [← hcol_cls (src e), ← hcol_cls (dst e)] at hne
        rcases he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · rw [hsrc, hdst] at hne
          simp only [Sum.elim_inl, Sum.elim_inr] at hne
          rw [hbnot] at hne
          exact hne hval.symm
        · rw [hsrc, hdst] at hne
          simp only [Sum.elim_inl, Sum.elim_inr] at hne
          rw [hbnot] at hne
          exact hne hval
      have hno := (two_sat_iff E2 hE2_sym b0 hb0_sat Uset).mp ⟨b, hb_E2, hb_U⟩
      refine ⟨w, hwx, fun i1 i2 => ?_⟩
      simp only [forbid, decide_eq_false_iff_not, not_or]
      constructor
      · rintro ⟨⟨e, he⟩, hweq⟩
        have hne := hf_edge e
        rw [← hcol_cls (src e), ← hcol_cls (dst e)] at hne
        rcases he with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · rw [hsrc, hdst] at hne; exact hne hweq
        · rw [hsrc, hdst] at hne; exact hne hweq.symm
      · rintro ⟨u1, u2, hu1, hu2, hreach⟩
        exact hno u1 u2 ⟨i1, hu1⟩ ⟨i2, hu2⟩ hreach

private abbrev Enc2 (k B : ℕ) :=
  (Fin B → Fin 3 → Bool) × (Fin B → Bool) ×
    (Fin B → Sum (Fin k) (Fin B)) × (Fin B → Sum (Fin k) (Fin B))

private noncomputable def evalEnc2 (k B : ℕ) (e : Enc2 k B) : Finset (Fin k → Fin 3) := by
  classical
  exact Finset.univ.filter (fun x : Fin k → Fin 3 =>
    ∃ f : Fin B → Fin 3,
      (∀ v : Fin B, e.1 v (f v) = true) ∧
      ∀ idx : Fin B, e.2.1 idx = true →
        Sum.elim x f (e.2.2.1 idx) ≠ Sum.elim x f (e.2.2.2 idx))

private lemma realize_by_enc2 (k B n m : ℕ) (hBpos : 0 < B) (hnB : n ≤ B) (hmB : m ≤ B)
    (src dst : Fin m → Sum (Fin k) (Fin n)) (allow : Fin n → Fin 3 → Bool)
    (R : Finset (Fin k → Fin 3))
    (hrel : ∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
      ∀ e : Fin m, Sum.elim x f (src e) ≠ Sum.elim x f (dst e)) :
    ∃ enc : Enc2 k B, evalEnc2 k B enc = R := by
  classical
  let allow' : Fin B → Fin 3 → Bool := fun v c =>
    if h : v.1 < n then allow ⟨v.1, h⟩ c else true
  let active' : Fin B → Bool := fun e => decide (e.1 < m)
  let liftV : Sum (Fin k) (Fin n) → Sum (Fin k) (Fin B) := fun u =>
    match u with
    | Sum.inl i => Sum.inl i
    | Sum.inr v => Sum.inr ⟨v.1, lt_of_lt_of_le v.2 hnB⟩
  let src' : Fin B → Sum (Fin k) (Fin B) := fun e =>
    if h : e.1 < m then liftV (src ⟨e.1, h⟩) else Sum.inr ⟨0, hBpos⟩
  let dst' : Fin B → Sum (Fin k) (Fin B) := fun e =>
    if h : e.1 < m then liftV (dst ⟨e.1, h⟩) else Sum.inr ⟨0, hBpos⟩
  refine ⟨⟨allow', active', src', dst'⟩, ?_⟩
  ext x
  rw [hrel x]
  simp only [evalEnc2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f', hf'_allow, hf'_edge⟩
    let f : Fin n → Fin 3 := fun v => f' ⟨v.1, lt_of_lt_of_le v.2 hnB⟩
    have hlift : ∀ u : Sum (Fin k) (Fin n), Sum.elim x f' (liftV u) = Sum.elim x f u := by
      intro u; cases u <;> rfl
    refine ⟨f, ?_, ?_⟩
    · intro v
      have h := hf'_allow ⟨v.1, lt_of_lt_of_le v.2 hnB⟩
      simpa [allow', v.2, f] using h
    · intro e
      have hact : active' ⟨e.1, lt_of_lt_of_le e.2 hmB⟩ = true := by
        simp [active', e.2]
      have hne := hf'_edge ⟨e.1, lt_of_lt_of_le e.2 hmB⟩ hact
      simpa [src', dst', e.2, hlift] using hne
  · rintro ⟨f, hf_allow, hf_edge⟩
    let f' : Fin B → Fin 3 := fun v =>
      if h : v.1 < n then f ⟨v.1, h⟩ else 0
    have hlift : ∀ u : Sum (Fin k) (Fin n), Sum.elim x f' (liftV u) = Sum.elim x f u := by
      intro u
      cases u with
      | inl i => rfl
      | inr v => simp [liftV, f', v.2]
    refine ⟨f', ?_, ?_⟩
    · intro v
      dsimp only [allow', f']
      split_ifs with hv
      · exact hf_allow ⟨v.1, hv⟩
      · rfl
    · intro e hact
      have he : e.1 < m := by simpa [active'] using hact
      simpa [src', dst', he, hlift] using hf_edge ⟨e.1, he⟩

private lemma main_aux (k : ℕ) :
    ∃ R : Finset (Fin k → Fin 3), ∀ n m : ℕ,
      let V := Sum (Fin k) (Fin n)
      ∀ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
        let r := ((Finset.univ : Finset (Fin n)).filter (fun v => isFull allow v = true)).card
        (∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
          (∀ v, allow v (f v) = true) ∧
            let col : V → Fin 3 := Sum.elim x f
            ∀ e, col (src e) ≠ col (dst e)) →
        3 ^ k ≤ 128 * (k + r + 1) ^ 2 ∧ 3 ^ k ≤ 128 * (k + 1) * (n + m + 1) := by
  classical
  set H : ℕ := 3 ^ k
  by_cases hH : H ≤ 128
  · refine ⟨∅, fun n m src dst allow _ => ?_⟩
    constructor
    · have h1 : 1 ≤ (k + ((Finset.univ : Finset (Fin n)).filter (fun v => isFull allow v = true)).card + 1) ^ 2 :=
        Nat.one_le_pow 2 _ (by omega)
      nlinarith
    · have h2 : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
      nlinarith
  · push Not at hH
    let S : ℕ := Nat.sqrt (H / 128)
    let Bad1 : Finset (Finset (Fin k → Fin 3)) :=
      if hkS : k ≤ S then Finset.univ.image (evalForbid k S hkS) else ∅
    have hBad1_card : Bad1.card ≤ 2 ^ (H - 2) := by
      dsimp only [Bad1]
      split_ifs with hkS
      · have hcard_img : (Finset.univ.image (evalForbid k S hkS)).card ≤
            Fintype.card ((Fin S × Fin 3) → (Fin S × Fin 3) → Bool) := by
          simpa using Finset.card_image_le (s := Finset.univ) (f := evalForbid k S hkS)
        have hcard_f : Fintype.card ((Fin S × Fin 3) → (Fin S × Fin 3) → Bool) = 2 ^ (9 * S ^ 2) := by
          simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          ring_nf
        have hSsq : 128 * S ^ 2 ≤ H := by
          have h1 : S * S ≤ H / 128 := Nat.sqrt_le (H / 128)
          have h2 : 128 * (H / 128) ≤ H := Nat.mul_div_le H 128
          nlinarith
        have hexp : 9 * S ^ 2 ≤ H - 2 := by omega
        calc (Finset.univ.image (evalForbid k S hkS)).card
            ≤ 2 ^ (9 * S ^ 2) := by rwa [← hcard_f]
          _ ≤ 2 ^ (H - 2) := Nat.pow_le_pow_right (by omega) hexp
      · simp
    let B : ℕ := H / (128 * (k + 1))
    let Bad2 : Finset (Finset (Fin k → Fin 3)) :=
      if hB : 0 < B then Finset.univ.image (evalEnc2 k B) else ∅
    have hBad2_card : Bad2.card ≤ 2 ^ (H - 2) := by
      dsimp only [Bad2]
      split_ifs with hB
      · have hcard_img : (Finset.univ.image (evalEnc2 k B)).card ≤ Fintype.card (Enc2 k B) := by
          simpa using Finset.card_image_le (s := Finset.univ) (f := evalEnc2 k B)
        have hcard_e : Fintype.card (Enc2 k B) = 2 ^ (4 * B) * (k + B) ^ (2 * B) := by
          simp only [Enc2, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool]
          have h8 : (2 ^ 3) ^ B = 2 ^ (3 * B) := by rw [← pow_mul]
          rw [h8]
          have hmul : 2 ^ (3 * B) * 2 ^ B = 2 ^ (4 * B) := by
            rw [← pow_add]; congr 1; omega
          have hkb : (k + B) ^ B * (k + B) ^ B = (k + B) ^ (2 * B) := by
            rw [← pow_add]; congr 1; omega
          calc 2 ^ (3 * B) * (2 ^ B * ((k + B) ^ B * (k + B) ^ B))
              = (2 ^ (3 * B) * 2 ^ B) * ((k + B) ^ B * (k + B) ^ B) := by ring
            _ = 2 ^ (4 * B) * (k + B) ^ (2 * B) := by rw [hmul, hkb]
        have h128B : 128 * (k + 1) * B ≤ H := by
          have h1 := Nat.mul_div_le H (128 * (k + 1))
          simpa [B, mul_assoc] using h1
        have hkB_le : k + B ≤ 2 ^ (2 * k) := by
          have h1 : k + B ≤ (k + 1) * B := by nlinarith
          have h2 : (k + 1) * B ≤ H := by nlinarith
          have h3 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
          have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
          omega
        have hexp_le : 4 * (k + 1) * B ≤ H - 2 := by
          have h1 : 1 ≤ (k + 1) * B := by nlinarith
          have h2 : 4 * (k + 1) * B + 2 ≤ H := by nlinarith
          omega
        calc (Finset.univ.image (evalEnc2 k B)).card
            ≤ 2 ^ (4 * B) * (k + B) ^ (2 * B) := by rwa [← hcard_e]
          _ ≤ 2 ^ (4 * B) * (2 ^ (2 * k)) ^ (2 * B) := by
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkB_le (2 * B))
          _ = 2 ^ (4 * (k + 1) * B) := by
              rw [← pow_mul, ← pow_add]
              congr 1; ring
          _ ≤ 2 ^ (H - 2) := Nat.pow_le_pow_right (by omega) hexp_le
      · simp
    have hlt_univ : (Bad1 ∪ Bad2).card < (Finset.univ : Finset (Finset (Fin k → Fin 3))).card := by
      have huniv : (Finset.univ : Finset (Finset (Fin k → Fin 3))).card = 2 ^ H := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [huniv]
      have hpow_split : 2 ^ (H - 2) + 2 ^ (H - 2) < 2 ^ H := by
        have h1 : 2 ^ (H - 2) + 2 ^ (H - 2) = 2 ^ (H - 1) := by
          have hge : H - 1 = (H - 2) + 1 := by omega
          rw [hge, pow_succ]; ring
        rw [h1]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      have hu := Finset.card_union_le Bad1 Bad2
      omega
    obtain ⟨R, _, hRnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    rw [Finset.mem_union, not_or] at hRnot
    refine ⟨R, fun n m src dst allow hrel => ?_⟩
    set r := ((Finset.univ : Finset (Fin n)).filter (fun v => isFull allow v = true)).card
    constructor
    · by_contra hlt
      push Not at hlt
      have hsq : (k + r + 1) ^ 2 ≤ H / 128 := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 128)]
        omega
      have hkr1 : k + r + 1 ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
      have hkS : k ≤ S := by omega
      have hSpos : 0 < S := by omega
      obtain ⟨forbid, hforb⟩ := realize_by_forbid k S n m hkS hSpos src dst allow R (by omega) hrel
      apply hRnot.1
      simp only [Bad1, hkS, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨forbid, hforb⟩
    · by_contra hlt
      push Not at hlt
      have hnm1 : n + m + 1 ≤ B := by
        dsimp only [B]
        rw [Nat.le_div_iff_mul_le (by positivity : 0 < 128 * (k + 1))]
        nlinarith
      have hBpos : 0 < B := by omega
      obtain ⟨enc, henc⟩ := realize_by_enc2 k B n m hBpos (by omega) (by omega) src dst allow R hrel
      apply hRnot.2
      simp only [Bad2, hBpos, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨enc, henc⟩

end PEqualNP.Outside.L_lib_2029

theorem PEqualNP.Outside.L_lib_2029 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat, ∃ R : Finset (Fin k → Fin 3), ∀ n m : Nat,
  let V := Sum (Fin k) (Fin n)
  ∀ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
    let r := ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card
    (∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
        let col : V → Fin 3 := Sum.elim x f
        ∀ e, col (src e) ≠ col (dst e)) →
    3^k ≤ 128*(k+r+1)^2 ∧ 3^k ≤ 128*(k+1)*(n+m+1)) := by
  intro k
  obtain ⟨R, hR⟩ := PEqualNP.Outside.L_lib_2029.main_aux k
  refine ⟨R, fun n m src dst allow hrel => ?_⟩
  have hcard :
      (@Finset.filter (Fin n) (fun v => ∀ c, allow v c = true) (fun _ => Classical.propDecidable _) Finset.univ).card =
      ((Finset.univ : Finset (Fin n)).filter (fun v => PEqualNP.Outside.L_lib_2029.isFull allow v = true)).card := by
    congr 1
    ext v
    simp [PEqualNP.Outside.L_lib_2029.isFull_iff]
  change 3 ^ k ≤ 128 * (k + (@Finset.filter (Fin n) (fun v => ∀ c, allow v c = true)
    (fun _ => Classical.propDecidable _) Finset.univ).card + 1) ^ 2 ∧
    3 ^ k ≤ 128 * (k + 1) * (n + m + 1)
  rw [hcard]
  exact hR n m src dst allow hrel
