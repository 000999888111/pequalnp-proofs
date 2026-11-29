import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3028_aux

open Finset

-- Basic arithmetic and Boolean sign helpers

private lemma choose_mul_fac_sq (m : ℕ) :
    (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub, mul_assoc] at h
  exact h

private lemma two_mul_prod_le (m a : ℕ) (ha : a ≤ 2 * (m + 1)) :
    2 * (a * (2 * (m + 1) - a)) ≤ 2 * ((m + 1) * (m + 1)) := by
  have h1 : (a : ℤ) * (2 * ((m : ℤ) + 1) - a) ≤ ((m : ℤ) + 1) * ((m : ℤ) + 1) := by
    have hsq : 0 ≤ (((m : ℤ) + 1) - (a : ℤ)) ^ 2 := sq_nonneg _
    linarith
  have hcast : ((a * (2 * (m + 1) - a) : ℕ) : ℤ) ≤ (((m + 1) * (m + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub ha]
    push_cast
    exact h1
  have h2 : a * (2 * (m + 1) - a) ≤ (m + 1) * (m + 1) := Int.ofNat_le.mp hcast
  omega

private def paritySign (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 else -1

private lemma paritySign_add (a b : ℕ) :
    paritySign (a + b) = paritySign a * paritySign b := by
  unfold paritySign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

private lemma paritySign_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    paritySign (∑ i ∈ s, f i) = ∏ i ∈ s, paritySign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, paritySign_add, ih]

private lemma prod_abs_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have h2 : |∏ i ∈ s, f i| ≤ 1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h3 : 0 ≤ |∏ i ∈ s, f i| := abs_nonneg _
    nlinarith

private noncomputable def deltaBool (a00 a01 a10 a11 : Bool) : ℝ :=
  ((if xor a00 a11 then (-1 : ℝ) else 1) - (if xor a01 a10 then (-1 : ℝ) else 1)) / 2

private def sgnBool (p0 p1 : Bool) : ℝ :=
  if p0 = p1 then 0 else if p0 then 1 else -1

private lemma abs_deltaBool_le_one (a00 a01 a10 a11 : Bool) :
    |deltaBool a00 a01 a10 a11| ≤ 1 := by
  cases a00 <;> cases a01 <;> cases a10 <;> cases a11 <;> norm_num [deltaBool]

private lemma deltaBool_ne_zero_imp (a00 a01 a10 a11 : Bool)
    (h : deltaBool a00 a01 a10 a11 ≠ 0) :
    xor a00 a10 ≠ xor a01 a11 := by
  cases a00 <;> cases a01 <;> cases a10 <;> cases a11 <;> simp [deltaBool] at h ⊢

private lemma deltaBool_rect (p0 p1 q0 q1 : Bool) :
    deltaBool (p0 && q0) (p0 && q1) (p1 && q0) (p1 && q1) =
      - sgnBool p0 p1 * sgnBool q0 q1 := by
  cases p0 <;> cases p1 <;> cases q0 <;> cases q1 <;> norm_num [deltaBool, sgnBool]

private lemma sgnBool_sq (p0 p1 : Bool) :
    sgnBool p0 p1 * sgnBool p0 p1 = if p0 ≠ p1 then 1 else 0 := by
  cases p0 <;> cases p1 <;> norm_num [sgnBool]

private lemma sgnBool_mul_eq_orient (a b c d : Bool) (h1 : a ≠ b) (h2 : c ≠ d) :
    sgnBool a b * sgnBool c d = if a = c then 1 else -1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sgnBool]

private lemma card_pair_inter_parity {α : Type*} [DecidableEq α]
    (x y : α) (hxy : x ≠ y) (M : Finset α) :
    paritySign (({x, y} ∩ M).card) =
      if xor (decide (x ∈ M)) (decide (y ∈ M)) then (-1 : ℝ) else 1 := by
  by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
  · have h : ({x, y} ∩ M : Finset α) = {x, y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl) <;> simp [hx, hy]
    rw [h, Finset.card_pair hxy]
    simp [paritySign, hx, hy]
  · have h : ({x, y} ∩ M : Finset α) = {x} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact (hy hz).elim
      · rintro rfl; exact ⟨Or.inl rfl, hx⟩
    rw [h, Finset.card_singleton]
    simp [paritySign, hx, hy]
  · have h : ({x, y} ∩ M : Finset α) = {y} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact (hx hz).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hy⟩
    rw [h, Finset.card_singleton]
    simp [paritySign, hx, hy]
  · have h : ({x, y} ∩ M : Finset α) = ∅ := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [h, Finset.card_empty]
    simp [paritySign, hx, hy]

-- Product pairing identities over Fin (2 * m + 1)

private lemma prod_div2_succ :
    ∀ (m : ℕ) (h : Fin (m + 1) → ℝ),
      (∏ g : Fin (2 * m + 1), h ⟨(g.val + 1) / 2, by omega⟩) =
        h 0 * ∏ k : Fin m, (h k.succ * h k.succ)
  | 0, h => by simp
  | m + 1, h => by
    let h' : Fin (m + 1) → ℝ := fun k => h k.castSucc
    have ih := prod_div2_succ m h'
    let F : ℕ → ℝ := fun i => if hi : i < 2 * (m + 1) + 1 then h ⟨(i + 1) / 2, by omega⟩ else 1
    have hL : (∏ g : Fin (2 * (m + 1) + 1), h ⟨(g.val + 1) / 2, by omega⟩) =
        ∏ i ∈ Finset.range ((2 * m + 1) + 2), F i := by
      rw [show (2 * m + 1) + 2 = 2 * (m + 1) + 1 by omega, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      simp only [F, g.isLt, ↓reduceDIte]
    rw [hL, Finset.prod_range_succ, Finset.prod_range_succ]
    have hpre : (∏ i ∈ Finset.range (2 * m + 1), F i) =
        ∏ g : Fin (2 * m + 1), h' ⟨(g.val + 1) / 2, by omega⟩ := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      have hg : g.val < 2 * (m + 1) + 1 := by omega
      simp only [F, hg, ↓reduceDIte, h']
      congr 1
    have hf1 : F (2 * m + 1) = h (Fin.last (m + 1)) := by
      have hlt : 2 * m + 1 < 2 * (m + 1) + 1 := by omega
      simp only [F, hlt, ↓reduceDIte]
      congr 1; ext; simp; omega
    have hf2 : F (2 * m + 1 + 1) = h (Fin.last (m + 1)) := by
      have hlt : 2 * m + 1 + 1 < 2 * (m + 1) + 1 := by omega
      simp only [F, hlt, ↓reduceDIte]
      congr 1; ext; simp; omega
    rw [hpre, ih, hf1, hf2, Fin.prod_univ_castSucc]
    have hzero : h' 0 = h 0 := by simp [h']
    have htail : (∏ k : Fin m, (h' k.succ * h' k.succ)) =
        ∏ k : Fin m, (h k.castSucc.succ * h k.castSucc.succ) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      simp [h']
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hzero, htail, hlast_succ]
    ring

private lemma prod_div2 :
    ∀ (m : ℕ) (h : Fin (m + 1) → ℝ),
      (∏ g : Fin (2 * m + 1), h ⟨g.val / 2, by omega⟩) =
        h (Fin.last m) * ∏ k : Fin m, (h k.castSucc * h k.castSucc)
  | 0, h => by simp
  | m + 1, h => by
    let h' : Fin (m + 1) → ℝ := fun k => h k.succ
    have ih := prod_div2 m h'
    let F : ℕ → ℝ := fun i => if hi : i < 2 * (m + 1) + 1 then h ⟨i / 2, by omega⟩ else 1
    have hL : (∏ g : Fin (2 * (m + 1) + 1), h ⟨g.val / 2, by omega⟩) =
        ∏ i ∈ Finset.range ((2 * m + 1) + 2), F i := by
      rw [show (2 * m + 1) + 2 = 2 * (m + 1) + 1 by omega, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      simp only [F, g.isLt, ↓reduceDIte]
    rw [hL, Finset.prod_range_succ', Finset.prod_range_succ']
    have htail : (∏ i ∈ Finset.range (2 * m + 1), F (i + 1 + 1)) =
        ∏ g : Fin (2 * m + 1), h' ⟨g.val / 2, by omega⟩ := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun g _ => ?_)
      have hg : g.val + 1 + 1 < 2 * (m + 1) + 1 := by omega
      simp only [F, hg, ↓reduceDIte, h']
      congr 1; ext; simp; omega
    have hf0 : F 0 = h 0 := by
      have hlt : 0 < 2 * (m + 1) + 1 := by omega
      simp only [F, hlt, ↓reduceDIte]
      rfl
    have hf1 : F 1 = h 0 := by
      have hlt : 1 < 2 * (m + 1) + 1 := by omega
      simp only [F, hlt, ↓reduceDIte]
      rfl
    rw [htail, ih, hf0, hf1, Fin.prod_univ_succ]
    have hlast : h' (Fin.last m) = h (Fin.last (m + 1)) := by
      simp only [h']; rfl
    have hprod : (∏ k : Fin m, (h' k.castSucc * h' k.castSucc)) =
        ∏ k : Fin m, (h k.succ.castSucc * h k.succ.castSucc) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      simp [h']
    have h0cast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := by ext; simp
    rw [hlast, hprod, h0cast]
    ring

-- Bijection splitting count lemmas (general upper bound and exact constant count)

private def splitTailEquiv {m : ℕ} {U : Type*} [DecidableEq U]
    (P : Fin (m + 1) → U → Bool) :
    {e : (Fin (m + 1) × Fin 2) ≃ U // ∀ k, P k (e (k, 0)) ≠ P k (e (k, 1))} ≃
    (p : {p : U × U // P 0 p.1 ≠ P 0 p.2}) ×
      {e' : (Fin m × Fin 2) ≃ {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} //
        ∀ k, P k.succ (e' (k, 0)).val ≠ P k.succ (e' (k, 1)).val} where
  toFun := fun ⟨e, he⟩ =>
    let p : {p : U × U // P 0 p.1 ≠ P 0 p.2} := ⟨(e (0, 0), e (0, 1)), he 0⟩
    have hne_pair : ∀ (k : Fin m) (b : Fin 2),
        e (k.succ, b) ≠ e (0, 0) ∧ e (k.succ, b) ≠ e (0, 1) := by
      intro k b
      constructor <;> intro h <;> have h' := congrArg Prod.fst (e.injective h) <;>
        exact Fin.succ_ne_zero k h'
    let toSub : Fin m × Fin 2 → {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} :=
      fun kb => ⟨e (kb.1.succ, kb.2), hne_pair kb.1 kb.2⟩
    have hsymm_nz : ∀ u : {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2}, (e.symm u.val).1 ≠ 0 := by
      intro u h0
      have hb : (e.symm u.val).2 = 0 ∨ (e.symm u.val).2 = 1 := by
        generalize hbv : (e.symm u.val).2 = b
        fin_cases b <;> simp
      rcases hb with hb | hb
      · have hpair : e.symm u.val = (0, 0) := Prod.ext h0 hb
        have hu : u.val = e (0, 0) := by
          have := congrArg e hpair; simpa using this
        exact u.property.1 hu
      · have hpair : e.symm u.val = (0, 1) := Prod.ext h0 hb
        have hu : u.val = e (0, 1) := by
          have := congrArg e hpair; simpa using this
        exact u.property.2 hu
    let fromSub : {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} → Fin m × Fin 2 :=
      fun u => ((e.symm u.val).1.pred (hsymm_nz u), (e.symm u.val).2)
    let e' : (Fin m × Fin 2) ≃ {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} :=
      { toFun := toSub
        invFun := fromSub
        left_inv := fun ⟨k, b⟩ => by
          simp [toSub, fromSub]
        right_inv := fun u => by
          apply Subtype.ext
          simp only [toSub, fromSub, Fin.succ_pred]
          exact e.apply_symm_apply u.val }
    ⟨p, ⟨e', fun k => he k.succ⟩⟩
  invFun := fun ⟨p, ⟨e', he'⟩⟩ =>
    have hpne : p.val.1 ≠ p.val.2 := fun h => p.property (by rw [h])
    let toU : Fin (m + 1) × Fin 2 → U := fun ⟨k, b⟩ =>
      if hk : k = 0 then (if b = 0 then p.val.1 else p.val.2)
      else (e' (k.pred hk, b)).val
    let fromU : U → Fin (m + 1) × Fin 2 := fun u =>
      if h1 : u = p.val.1 then (0, 0)
      else if h2 : u = p.val.2 then (0, 1)
      else let kb := e'.symm ⟨u, h1, h2⟩; (kb.1.succ, kb.2)
    let e : (Fin (m + 1) × Fin 2) ≃ U :=
      { toFun := toU
        invFun := fromU
        left_inv := fun ⟨k, b⟩ => by
          by_cases hk : k = 0
          · subst hk
            fin_cases b
            · simp [toU, fromU]
            · simp [toU, fromU, hpne.symm]
          · have hu := (e' (k.pred hk, b)).property
            simp only [toU, hk, ↓reduceDIte, fromU, hu.1, hu.2]
            have hinv : e'.symm (e' (k.pred hk, b)) = (k.pred hk, b) :=
              e'.symm_apply_apply _
            ext
            · simp [hinv, Fin.succ_pred]
            · simp [hinv]
        right_inv := fun u => by
          by_cases h1 : u = p.val.1
          · subst h1; simp [toU, fromU]
          · by_cases h2 : u = p.val.2
            · subst h2; simp [toU, fromU, hpne.symm]
            · simp only [fromU, h1, h2, ↓reduceDIte, toU, Fin.succ_ne_zero, Fin.pred_succ]
              exact congrArg Subtype.val (e'.apply_symm_apply ⟨u, h1, h2⟩) }
    ⟨e, fun k => by
      by_cases hk : k = 0
      · subst hk
        simpa [e, toU] using p.property
      · simpa [e, toU, hk] using he' (k.pred hk)⟩
  left_inv := fun ⟨e, he⟩ => by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨k, b⟩
    by_cases hk : k = 0
    · subst hk
      fin_cases b <;> simp
    · simp [hk]
  right_inv := fun ⟨p, ⟨e', he'⟩⟩ => by
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      ext <;> simp
    · apply heq_of_eq
      apply Subtype.ext
      apply Equiv.ext
      rintro ⟨k, b⟩
      apply Subtype.ext
      rfl

private lemma card_split_pairs {U : Type*} [Fintype U] [DecidableEq U] (q : U → Bool) :
    Fintype.card {p : U × U // q p.1 ≠ q p.2} =
      2 * (Finset.univ.filter (fun u => q u = true)).card *
          (Finset.univ.filter (fun u => q u = false)).card := by
  let T := (Finset.univ : Finset U).filter (fun u => q u = true)
  let Fset := (Finset.univ : Finset U).filter (fun u => q u = false)
  rw [Fintype.card_subtype]
  have heq : (Finset.univ : Finset (U × U)).filter (fun p => q p.1 ≠ q p.2) =
      (T ×ˢ Fset) ∪ (Fset ×ˢ T) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, T, Fset]
    cases h1 : q u <;> cases h2 : q v <;> simp
  have hdisj : Disjoint (T ×ˢ Fset) (Fset ×ˢ T) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    have ht : q u = true := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hf : q u = false := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    rw [ht] at hf
    exact Bool.noConfusion hf
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  ring

private lemma card_sub_pair {U : Type*} [Fintype U] [DecidableEq U]
    {a b : U} (hab : a ≠ b) :
    Fintype.card {u : U // u ≠ a ∧ u ≠ b} = Fintype.card U - 2 := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ : Finset U).filter (fun u => u ≠ a ∧ u ≠ b) =
      (Finset.univ : Finset U) \ {a, b} := by
    ext u
    simp [not_or]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Finset.card_pair hab]

private lemma card_equiv_fin0 {U : Type*} [Fintype U] [DecidableEq U] (hU : Fintype.card U = 0) :
    Fintype.card ((Fin 0 × Fin 2) ≃ U) = 1 := by
  have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU
  have : Unique ((Fin 0 × Fin 2) ≃ U) :=
    ⟨⟨Equiv.equivOfIsEmpty _ _⟩, fun e => Equiv.ext (fun ⟨k, _⟩ => Fin.elim0 k)⟩
  exact Fintype.card_unique

private lemma card_split_bijs_le :
    ∀ (m : ℕ) {U : Type*} [Fintype U] [DecidableEq U],
      Fintype.card U = 2 * m →
      ∀ (P : Fin m → U → Bool),
        (Finset.univ.filter (fun e : (Fin m × Fin 2) ≃ U =>
          ∀ k, P k (e (k, 0)) ≠ P k (e (k, 1)))).card ≤
          2 ^ m * (m.factorial * m.factorial)
  | 0, U, _, _, hU, P => by
    have hcard1 : Fintype.card ((Fin 0 × Fin 2) ≃ U) = 1 := card_equiv_fin0 hU
    calc (Finset.univ.filter (fun e : (Fin 0 × Fin 2) ≃ U =>
            ∀ k, P k (e (k, 0)) ≠ P k (e (k, 1)))).card
        ≤ (Finset.univ : Finset ((Fin 0 × Fin 2) ≃ U)).card := Finset.card_filter_le _ _
      _ = 1 := by rw [Finset.card_univ, hcard1]
      _ = 2 ^ 0 * (Nat.factorial 0 * Nat.factorial 0) := by norm_num
  | m + 1, U, _, _, hU, P => by
    have hsub : (Finset.univ.filter (fun e : (Fin (m + 1) × Fin 2) ≃ U =>
        ∀ k, P k (e (k, 0)) ≠ P k (e (k, 1)))).card =
        Fintype.card {e : (Fin (m + 1) × Fin 2) ≃ U //
          ∀ k, P k (e (k, 0)) ≠ P k (e (k, 1))} := (Fintype.card_subtype _).symm
    rw [hsub, Fintype.card_congr (splitTailEquiv P), Fintype.card_sigma]
    have hfiber : ∀ p : {p : U × U // P 0 p.1 ≠ P 0 p.2},
        Fintype.card {e' : (Fin m × Fin 2) ≃ {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} //
          ∀ k, P k.succ (e' (k, 0)).val ≠ P k.succ (e' (k, 1)).val} ≤
          2 ^ m * (m.factorial * m.factorial) := by
      intro p
      have hpne : p.val.1 ≠ p.val.2 := fun h => p.property (by rw [h])
      have hUp : Fintype.card {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} = 2 * m := by
        rw [card_sub_pair hpne, hU]; omega
      rw [Fintype.card_subtype]
      exact card_split_bijs_le m hUp (fun k u => P k.succ u.val)
    have hsum_le : ∑ p : {p : U × U // P 0 p.1 ≠ P 0 p.2},
        Fintype.card {e' : (Fin m × Fin 2) ≃ {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} //
          ∀ k, P k.succ (e' (k, 0)).val ≠ P k.succ (e' (k, 1)).val} ≤
        Fintype.card {p : U × U // P 0 p.1 ≠ P 0 p.2} * (2 ^ m * (m.factorial * m.factorial)) := by
      calc _ ≤ ∑ _p : {p : U × U // P 0 p.1 ≠ P 0 p.2}, (2 ^ m * (m.factorial * m.factorial)) :=
            Finset.sum_le_sum (fun p _ => hfiber p)
        _ = _ := by simp
    have hpair_le : Fintype.card {p : U × U // P 0 p.1 ≠ P 0 p.2} ≤ 2 * ((m + 1) * (m + 1)) := by
      rw [card_split_pairs (P 0)]
      let T := (Finset.univ : Finset U).filter (fun u => P 0 u = true)
      let Fset := (Finset.univ : Finset U).filter (fun u => P 0 u = false)
      have hsumTF : T.card + Fset.card = 2 * (m + 1) := by
        have hdisj : Disjoint T Fset := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact Bool.noConfusion e2
        have hunion : T ∪ Fset = Finset.univ := by
          ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true, T, Fset,
            Finset.mem_filter, true_and]
          cases P 0 u <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hU]
      have hFset : Fset.card = 2 * (m + 1) - T.card := by omega
      have hTle : T.card ≤ 2 * (m + 1) := by omega
      rw [hFset, mul_assoc]
      exact two_mul_prod_le m T.card hTle
    calc _ ≤ Fintype.card {p : U × U // P 0 p.1 ≠ P 0 p.2} * (2 ^ m * (m.factorial * m.factorial)) :=
          hsum_le
      _ ≤ (2 * ((m + 1) * (m + 1))) * (2 ^ m * (m.factorial * m.factorial)) :=
          Nat.mul_le_mul_right _ hpair_le
      _ = 2 ^ (m + 1) * ((m + 1).factorial * (m + 1).factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring

private lemma card_const_split_bijs :
    ∀ (m : ℕ) {U : Type*} [Fintype U] [DecidableEq U],
      Fintype.card U = 2 * m →
      ∀ (q : U → Bool),
        (Finset.univ.filter (fun e : (Fin m × Fin 2) ≃ U =>
          ∀ k, q (e (k, 0)) ≠ q (e (k, 1)))).card =
          if (Finset.univ.filter (fun u => q u = true)).card = m
          then 2 ^ m * (m.factorial * m.factorial) else 0
  | 0, U, _, _, hU, q => by
    haveI : IsEmpty U := Fintype.card_eq_zero_iff.mp hU
    have hT0 : ((Finset.univ : Finset U).filter (fun u => q u = true)).card = 0 := by simp
    have hcard1 : Fintype.card ((Fin 0 × Fin 2) ≃ U) = 1 := card_equiv_fin0 hU
    have hall : (Finset.univ.filter (fun e : (Fin 0 × Fin 2) ≃ U =>
        ∀ k, q (e (k, 0)) ≠ q (e (k, 1)))) = Finset.univ := by
      ext e; simp
    rw [hall, Finset.card_univ, hcard1, hT0]
    norm_num
  | m + 1, U, _, _, hU, q => by
    have hsub : (Finset.univ.filter (fun e : (Fin (m + 1) × Fin 2) ≃ U =>
        ∀ k, q (e (k, 0)) ≠ q (e (k, 1)))).card =
        Fintype.card {e : (Fin (m + 1) × Fin 2) ≃ U //
          ∀ k, q (e (k, 0)) ≠ q (e (k, 1))} := (Fintype.card_subtype _).symm
    rw [hsub, Fintype.card_congr (splitTailEquiv (fun _ => q)), Fintype.card_sigma]
    let T := (Finset.univ : Finset U).filter (fun u => q u = true)
    let Fset := (Finset.univ : Finset U).filter (fun u => q u = false)
    have hsumTF : T.card + Fset.card = 2 * (m + 1) := by
      have hdisj : Disjoint T Fset := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; exact Bool.noConfusion e2
      have hunion : T ∪ Fset = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true, T, Fset,
          Finset.mem_filter, true_and]
        cases q u <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hU]
    have hTsub : ∀ p : {p : U × U // q p.1 ≠ q p.2},
        ((Finset.univ : Finset {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2}).filter
          (fun u => q u.val = true)).card = T.card - 1 := by
      intro p
      have himg : ((Finset.univ : Finset {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2}).filter
          (fun u => q u.val = true)).image Subtype.val =
          T \ {p.val.1, p.val.2} := by
        ext u
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, T, not_or]
        constructor
        · rintro ⟨⟨v, hv1, hv2⟩, hqv, rfl⟩
          exact ⟨hqv, hv1, hv2⟩
        · rintro ⟨hqu, h1, h2⟩
          exact ⟨⟨u, h1, h2⟩, hqu, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
      have hp12 : (p.val.1 ∈ T ∧ p.val.2 ∉ T) ∨ (p.val.1 ∉ T ∧ p.val.2 ∈ T) := by
        have hq := p.property
        cases h1 : q p.val.1 <;> cases h2 : q p.val.2 <;> simp_all [T]
      rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hint : {p.val.1, p.val.2} ∩ T = {p.val.1} := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hu⟩
            · rfl
            · exact (h2 hu).elim
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [Finset.card_sdiff, hint, Finset.card_singleton]
      · have hint : {p.val.1, p.val.2} ∩ T = {p.val.2} := by
          ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hu⟩
            · exact (h1 hu).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        rw [Finset.card_sdiff, hint, Finset.card_singleton]
    have hfiber : ∀ p : {p : U × U // q p.1 ≠ q p.2},
        Fintype.card {e' : (Fin m × Fin 2) ≃ {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} //
          ∀ k, q (e' (k, 0)).val ≠ q (e' (k, 1)).val} =
          if T.card - 1 = m then 2 ^ m * (m.factorial * m.factorial) else 0 := by
      intro p
      have hpne : p.val.1 ≠ p.val.2 := fun h => p.property (by rw [h])
      have hUp : Fintype.card {u : U // u ≠ p.val.1 ∧ u ≠ p.val.2} = 2 * m := by
        rw [card_sub_pair hpne, hU]; omega
      rw [Fintype.card_subtype, card_const_split_bijs m hUp (fun u => q u.val), hTsub p]
    simp_rw [hfiber]
    by_cases hTm : T.card = m + 1
    · have hsub1 : T.card - 1 = m := by omega
      have hFm : Fset.card = m + 1 := by omega
      rw [if_pos hsub1, if_pos hTm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          card_split_pairs q]
      change 2 * T.card * Fset.card * (2 ^ m * (m.factorial * m.factorial)) = _
      rw [hTm, hFm, pow_succ, Nat.factorial_succ]
      ring
    · rw [if_neg hTm]
      by_cases hT0 : T.card = 0
      · have hempty : Fintype.card {p : U × U // q p.1 ≠ q p.2} = 0 := by
          rw [card_split_pairs q]
          change 2 * T.card * Fset.card = 0
          rw [hT0]; simp
        haveI : IsEmpty {p : U × U // q p.1 ≠ q p.2} := Fintype.card_eq_zero_iff.mp hempty
        simp
      · have hsub_ne : T.card - 1 ≠ m := by omega
        rw [if_neg hsub_ne]
        simp

-- Concrete parameterization of spanning path pairs and gap matchings

private abbrev Vm (m : ℕ) := Fin (2 * m + 2)
private abbrev Em (m : ℕ) := Vm m × Vm m
private abbrev LInt (m : ℕ) (s l : Vm m) := {v : Vm m // v ≠ s ∧ v ≠ l}
private abbrev RInt (m : ℕ) (t r : Vm m) := {v : Vm m // v ≠ t ∧ v ≠ r}
private abbrev Alpha (m : ℕ) (s l : Vm m) := (Fin m × Fin 2) ≃ LInt m s l
private abbrev Beta (m : ℕ) (t r : Vm m) := (Fin m × Fin 2) ≃ RInt m t r
private abbrev Bits (m : ℕ) := Fin (2 * m + 1) → Bool
private abbrev Omega (m : ℕ) (s l t r : Vm m) := Alpha m s l × Beta m t r × Bits m

private def bFin (b : Bool) : Fin 2 := if b then 1 else 0

private lemma bFin_add_self (x : Fin 2) (b : Bool) : x + bFin b + bFin b = x := by
  fin_cases x <;> cases b <;> rfl

private lemma fin2_add_self (x y : Fin 2) : x + y + y = x := by
  fin_cases x <;> fin_cases y <;> rfl

private def uOf {m : ℕ} {s l : Vm m} (α : Alpha m s l) (k : Fin (m + 1)) (j : Fin 2) : Vm m :=
  if hk : k = 0 then (if j = 0 then s else l)
  else (α (k.pred hk, j)).val

private def vOf {m : ℕ} {t r : Vm m} (β : Beta m t r) (k : Fin (m + 1)) (j : Fin 2) : Vm m :=
  if hk : k.val < m then (β (⟨k.val, hk⟩, j)).val
  else (if j = 0 then t else r)

private lemma uOf_inj {m : ℕ} {s l : Vm m} (hsl : s ≠ l) (α : Alpha m s l)
    {k1 k2 : Fin (m + 1)} {j1 j2 : Fin 2} (heq : uOf α k1 j1 = uOf α k2 j2) :
    k1 = k2 ∧ j1 = j2 := by
  by_cases h1 : k1 = 0 <;> by_cases h2 : k2 = 0
  · subst h1; subst h2
    fin_cases j1 <;> fin_cases j2 <;> simp [uOf] at heq ⊢
    · exact (hsl heq).elim
    · exact (hsl heq.symm).elim
  · subst h1
    simp only [uOf, ↓reduceDIte, h2] at heq
    have hprop := (α (k2.pred h2, j2)).property
    fin_cases j1
    · exact (hprop.1 heq.symm).elim
    · exact (hprop.2 heq.symm).elim
  · subst h2
    simp only [uOf, ↓reduceDIte, h1] at heq
    have hprop := (α (k1.pred h1, j1)).property
    fin_cases j2
    · exact (hprop.1 heq).elim
    · exact (hprop.2 heq).elim
  · simp only [uOf, h1, h2, ↓reduceDIte] at heq
    have hinj := α.injective (Subtype.ext heq)
    rcases Prod.mk.inj hinj with ⟨hk, rfl⟩
    have hk' : k1 = k2 := by
      have := congrArg Fin.succ hk
      simpa [Fin.succ_pred] using this
    exact ⟨hk', rfl⟩

private lemma vOf_inj {m : ℕ} {t r : Vm m} (htr : t ≠ r) (β : Beta m t r)
    {k1 k2 : Fin (m + 1)} {j1 j2 : Fin 2} (heq : vOf β k1 j1 = vOf β k2 j2) :
    k1 = k2 ∧ j1 = j2 := by
  by_cases h1 : k1.val < m <;> by_cases h2 : k2.val < m
  · simp only [vOf, h1, h2, ↓reduceDIte] at heq
    have hinj := β.injective (Subtype.ext heq)
    rcases Prod.mk.inj hinj with ⟨hk, rfl⟩
    have hv : k1.val = k2.val := congrArg (fun x : Fin m => x.val) hk
    exact ⟨Fin.ext hv, rfl⟩
  · simp only [vOf, h1, h2, ↓reduceDIte] at heq
    have hprop := (β (⟨k1.val, h1⟩, j1)).property
    fin_cases j2
    · exact (hprop.1 heq).elim
    · exact (hprop.2 heq).elim
  · simp only [vOf, h1, h2, ↓reduceDIte] at heq
    have hprop := (β (⟨k2.val, h2⟩, j2)).property
    fin_cases j1
    · exact (hprop.1 heq.symm).elim
    · exact (hprop.2 heq.symm).elim
  · have hk1 : k1.val = m := by omega
    have hk2 : k2.val = m := by omega
    have hkeq : k1 = k2 := Fin.ext (hk1.trans hk2.symm)
    subst hkeq
    simp only [vOf, h1, ↓reduceDIte] at heq
    fin_cases j1 <;> fin_cases j2 <;> simp at heq ⊢
    · exact (htr heq).elim
    · exact (htr heq.symm).elim

private def gapLeft {m : ℕ} {s l : Vm m} (α : Alpha m s l) (g : Fin (2 * m + 1)) : Fin 2 → Vm m :=
  fun j => uOf α ⟨(g.val + 1) / 2, by omega⟩ j

private def gapRight {m : ℕ} {t r : Vm m} (β : Beta m t r) (g : Fin (2 * m + 1)) : Fin 2 → Vm m :=
  fun j => vOf β ⟨g.val / 2, by omega⟩ j

private def gapEdge {m : ℕ} {s l t r : Vm m} (α : Alpha m s l) (β : Beta m t r)
    (g : Fin (2 * m + 1)) (b : Bool) (j : Fin 2) : Em m :=
  (gapLeft α g j, gapRight β g (j + bFin b))

private def gapFinset {m : ℕ} {s l t r : Vm m} (α : Alpha m s l) (β : Beta m t r)
    (g : Fin (2 * m + 1)) (b : Bool) : Finset (Em m) :=
  {gapEdge α β g b 0, gapEdge α β g b 1}

private def edgesOf {m : ℕ} {s l t r : Vm m} (ω : Omega m s l t r) : Finset (Em m) :=
  (Finset.univ : Finset (Fin (2 * m + 1))).biUnion (fun g => gapFinset ω.1 ω.2.1 g (ω.2.2 g))

private lemma gapEdge_ne {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (α : Alpha m s l)
    (β : Beta m t r) (g : Fin (2 * m + 1)) (b : Bool) :
    gapEdge α β g b 0 ≠ gapEdge α β g b 1 := by
  intro h
  have h1 : uOf α ⟨(g.val + 1) / 2, by omega⟩ 0 = uOf α ⟨(g.val + 1) / 2, by omega⟩ 1 :=
    congrArg Prod.fst h
  exact absurd (uOf_inj hsl α h1).2 (by decide)

private lemma gapFinset_disjoint {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (α : Alpha m s l) (β : Beta m t r) (ε : Bits m) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 * m + 1))) : Set (Fin (2 * m + 1)))
      (fun g => gapFinset α β g (ε g)) := by
  intro g1 _ g2 _ hne
  change Disjoint (gapFinset α β g1 (ε g1)) (gapFinset α β g2 (ε g2))
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [gapFinset, Finset.mem_insert, Finset.mem_singleton] at he1 he2
  have hex1 : ∃ j1 : Fin 2, e = gapEdge α β g1 (ε g1) j1 := by
    rcases he1 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hex2 : ∃ j2 : Fin 2, e = gapEdge α β g2 (ε g2) j2 := by
    rcases he2 with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rcases hex1 with ⟨j1, rfl⟩
  rcases hex2 with ⟨j2, heq⟩
  have hL := uOf_inj hsl α (congrArg Prod.fst heq)
  have hR := vOf_inj htr β (congrArg Prod.snd heq)
  have hkL : (g1.val + 1) / 2 = (g2.val + 1) / 2 := congrArg Fin.val hL.1
  have hkR : g1.val / 2 = g2.val / 2 := congrArg Fin.val hR.1
  exact hne (Fin.ext (by omega))

private lemma edgesOf_card {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) : (edgesOf ω).card = 2 * (2 * m + 1) := by
  unfold edgesOf
  rw [Finset.card_biUnion (gapFinset_disjoint hsl htr ω.1 ω.2.1 ω.2.2)]
  have h2 : ∀ g : Fin (2 * m + 1), (gapFinset ω.1 ω.2.1 g (ω.2.2 g)).card = 2 := by
    intro g
    exact Finset.card_pair (gapEdge_ne hsl ω.1 ω.2.1 g (ω.2.2 g))
  simp [h2, mul_comm]

private def trackVal {m : ℕ} (ε : Bits m) : Fin (2 * m + 2) → Fin 2 :=
  fun i => Fin.ofNat 2 (Finset.univ.filter (fun g : Fin (2 * m + 1) => g.val < i.val ∧ ε g = true)).card

private lemma trackVal_zero {m : ℕ} (ε : Bits m) : trackVal ε 0 = 0 := by
  simp [trackVal]

private lemma trackVal_succ {m : ℕ} (ε : Bits m) (i : Fin (2 * m + 1)) :
    trackVal ε i.succ = trackVal ε i.castSucc + bFin (ε i) := by
  unfold trackVal
  let A := Finset.univ.filter (fun g : Fin (2 * m + 1) => g.val < i.val ∧ ε g = true)
  let B := Finset.univ.filter (fun g : Fin (2 * m + 1) => g.val < i.val + 1 ∧ ε g = true)
  by_cases hi : ε i = true
  · have hB : B = insert i A := by
      ext g
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hg⟩
        by_cases hgi : g = i
        · exact Or.inl hgi
        · exact Or.inr ⟨by have : g.val ≠ i.val := fun h => hgi (Fin.ext h); omega, hg⟩
      · rintro (rfl | ⟨hlt, hg⟩)
        · exact ⟨by omega, hi⟩
        · exact ⟨by omega, hg⟩
    have hnot : i ∉ A := by simp [A]
    have hcard : B.card = A.card + 1 := by rw [hB, Finset.card_insert_of_notMem hnot]
    change Fin.ofNat 2 B.card = Fin.ofNat 2 A.card + bFin (ε i)
    rw [hcard, hi]
    ext
    simp only [bFin, ↓reduceIte, Fin.ofNat, Fin.val_add, Fin.val_one]
    omega
  · have hB : B = A := by
      ext g
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hg⟩
        have hgi : g ≠ i := fun h => hi (h ▸ hg)
        have hval : g.val ≠ i.val := fun h => hgi (Fin.ext h)
        exact ⟨by omega, hg⟩
      · rintro ⟨hlt, hg⟩
        exact ⟨by omega, hg⟩
    change Fin.ofNat 2 B.card = Fin.ofNat 2 A.card + bFin (ε i)
    rw [hB, Bool.eq_false_iff.mpr hi]
    simp [bFin]

private def fFun {m : ℕ} {s l t r : Vm m} (ω : Omega m s l t r) :
    Fin 2 × Fin (2 * m + 2) → Vm m ⊕ Vm m := fun ⟨j, i⟩ =>
  if hi : i.val % 2 = 0 then
    Sum.inl (uOf ω.1 ⟨i.val / 2, by omega⟩ (j + trackVal ω.2.2 i))
  else
    Sum.inr (vOf ω.2.1 ⟨i.val / 2, by omega⟩ (j + trackVal ω.2.2 i))

private lemma fFun_injective {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) : Function.Injective (fFun ω) := by
  rintro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
  unfold fFun at heq
  by_cases h1 : i1.val % 2 = 0 <;> by_cases h2 : i2.val % 2 = 0
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hu := uOf_inj hsl ω.1 (Sum.inl.inj heq)
    have hk : i1.val / 2 = i2.val / 2 := congrArg Fin.val hu.1
    have hi : i1 = i2 := Fin.ext (by omega)
    subst hi
    have hj := hu.2
    have hj' : j1 = j2 := by
      generalize htv : trackVal ω.2.2 i1 = tv
      rw [htv] at hj
      fin_cases j1 <;> fin_cases j2 <;> fin_cases tv <;> simp_all
    subst hj'; rfl
  · simp only [h1, h2, ↓reduceDIte] at heq
    cases heq
  · simp only [h1, h2, ↓reduceDIte] at heq
    cases heq
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv := vOf_inj htr ω.2.1 (Sum.inr.inj heq)
    have hk : i1.val / 2 = i2.val / 2 := congrArg Fin.val hv.1
    have hi : i1 = i2 := Fin.ext (by omega)
    subst hi
    have hj := hv.2
    have hj' : j1 = j2 := by
      generalize htv : trackVal ω.2.2 i1 = tv
      rw [htv] at hj
      fin_cases j1 <;> fin_cases j2 <;> fin_cases tv <;> simp_all
    subst hj'; rfl

private noncomputable def fOf {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m) :=
  Equiv.ofBijective (fFun ω) ((Fintype.bijective_iff_injective_and_card (fFun ω)).mpr
    ⟨fFun_injective hsl htr ω, by
      simp [Fintype.card_prod, Fintype.card_sum]; omega⟩)

private def IsPathWitness {m : ℕ} (s l t r : Vm m) (D : Finset (Em m))
    (f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)) : Prop :=
  f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
    (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
    (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

private lemma fOf_witness {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) : IsPathWitness s l t r (edgesOf ω) (fOf hsl htr ω) := by
  dsimp only [IsPathWitness, fOf, Equiv.ofBijective_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fFun, trackVal_zero, uOf]
  · simp [fFun, trackVal_zero, uOf]
  · have hltm : ¬ (2 * m + 1) / 2 < m := by omega
    generalize htv : trackVal ω.2.2 (Fin.last (2 * m + 1)) = tv
    fin_cases tv
    · left
      simp [fFun, vOf, hltm, htv]
    · right
      simp [fFun, vOf, hltm, htv]
  · intro j i
    by_cases hi : i.val % 2 = 0
    · have hi1 : ¬ i.succ.val % 2 = 0 := by simp; omega
      let j' := j + trackVal ω.2.2 i.castSucc
      have hj' : j' = 0 ∨ j' = 1 := by
        generalize hx : j' = x; fin_cases x <;> simp
      refine ⟨gapEdge ω.1 ω.2.1 i (ω.2.2 i) j', ?_, Or.inl ⟨?_, ?_⟩⟩
      · unfold edgesOf
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rcases hj' with h | h <;> simp [gapFinset, h]
      · simp only [fFun, Fin.val_castSucc, hi, ↓reduceDIte, gapEdge, gapLeft]
        congr 2
        ext; simp; omega
      · simp only [fFun, hi1, ↓reduceDIte, gapEdge, gapRight, trackVal_succ, j', add_assoc]
        congr 2
        ext; simp; omega
    · have hi1 : i.succ.val % 2 = 0 := by simp; omega
      let j' := j + trackVal ω.2.2 i.succ
      have hj' : j' = 0 ∨ j' = 1 := by
        generalize hx : j' = x; fin_cases x <;> simp
      refine ⟨gapEdge ω.1 ω.2.1 i (ω.2.2 i) j', ?_, Or.inr ⟨?_, ?_⟩⟩
      · unfold edgesOf
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rcases hj' with h | h <;> simp [gapFinset, h]
      · simp only [fFun, Fin.val_castSucc, hi, ↓reduceDIte, gapEdge, gapRight, j',
          trackVal_succ]
        congr 2
        rw [← add_assoc j, bFin_add_self]
      · simp only [fFun, hi1, ↓reduceDIte, gapEdge, gapLeft, j']
        congr 2

private lemma witness_side {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    ∀ (j : Fin 2) (i : Fin (2 * m + 2)),
      (i.val % 2 = 0 → ∃ u, f (j, i) = Sum.inl u) ∧
      (i.val % 2 = 1 → ∃ v, f (j, i) = Sum.inr v) := by
  intro j i
  induction i using Fin.induction with
  | zero =>
    constructor
    · intro _
      fin_cases j
      · exact ⟨s, hf.1⟩
      · exact ⟨l, hf.2.1⟩
    · intro h; simp at h
  | succ k ih =>
    rcases hf.2.2.2 j k with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hk0 : k.val % 2 = 0 := by
        by_contra hne
        have hk1 : k.val % 2 = 1 := by omega
        rcases ih.2 hk1 with ⟨v, hv⟩
        rw [h1] at hv; cases hv
      constructor
      · intro h; simp at h; omega
      · intro _; exact ⟨e.2, h2⟩
    · have hk1 : k.val % 2 = 1 := by
        by_contra hne
        have hk0 : k.val % 2 = 0 := by omega
        rcases ih.1 hk0 with ⟨u, hu⟩
        rw [h1] at hu; cases hu
      constructor
      · intro _; exact ⟨e.1, h2⟩
      · intro h; simp at h; omega

private noncomputable def pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) : Em m :=
  Classical.choose (hf.2.2.2 ji.1 ji.2)

private lemma pathEdgeOf_spec {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    (ji : Fin 2 × Fin (2 * m + 1)) :
    pathEdgeOf hf ji ∈ D ∧
    ((f (ji.1, ji.2.castSucc) = Sum.inl (pathEdgeOf hf ji).1 ∧
      f (ji.1, ji.2.succ) = Sum.inr (pathEdgeOf hf ji).2) ∨
     (f (ji.1, ji.2.castSucc) = Sum.inr (pathEdgeOf hf ji).2 ∧
      f (ji.1, ji.2.succ) = Sum.inl (pathEdgeOf hf ji).1)) :=
  Classical.choose_spec (hf.2.2.2 ji.1 ji.2)

private lemma pathEdgeOf_injective {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Function.Injective (pathEdgeOf hf) := by
  rintro ⟨j1, i1⟩ ⟨j2, i2⟩ heq
  have h1 := (pathEdgeOf_spec hf (j1, i1)).2
  have h2 := (pathEdgeOf_spec hf (j2, i2)).2
  rw [heq] at h1
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))
  · have ha := f.injective (a1.trans b2.symm)
    have hb := f.injective (b1.trans a2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have ha := f.injective (b1.trans a2.symm)
    have hb := f.injective (a1.trans b2.symm)
    have h1v := congrArg (fun p => p.2.val) ha
    have h2v := congrArg (fun p => p.2.val) hb
    simp at h1v h2v; omega
  · have h := f.injective (a1.trans a2.symm)
    rcases Prod.mk.inj h with ⟨rfl, hi⟩
    exact Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hi))

private lemma edges_eq_image_pathEdgeOf {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    D = (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) := by
  have hsub : (Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf) ⊆ D := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨ji, _, rfl⟩
    exact (pathEdgeOf_spec hf ji).1
  have hcard_img : ((Finset.univ : Finset (Fin 2 × Fin (2 * m + 1))).image (pathEdgeOf hf)).card =
      2 * (2 * m + 1) := by
    rw [Finset.card_image_of_injective _ (pathEdgeOf_injective hf), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_img])).symm

private lemma witness_neighbor {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f)
    {j : Fin 2} {i : Fin (2 * m + 2)} {y : Vm m ⊕ Vm m}
    (hadj : ∃ e ∈ D, (f (j, i) = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
                     (f (j, i) = Sum.inr e.2 ∧ y = Sum.inl e.1)) :
    (∃ k : Fin (2 * m + 1), k.castSucc = i ∧ y = f (j, k.succ)) ∨
    (∃ k : Fin (2 * m + 1), k.succ = i ∧ y = f (j, k.castSucc)) := by
  rcases hadj with ⟨e, heD, he⟩
  rw [edges_eq_image_pathEdgeOf hcard hf] at heD
  rcases Finset.mem_image.mp heD with ⟨⟨j', k⟩, _, rfl⟩
  have hspec := (pathEdgeOf_spec hf (j', k)).2
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hspec with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have hEq := f.injective (ha.trans hc.symm)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact Or.inl ⟨k, rfl, hb.trans hd.symm⟩
  · have hEq := f.injective (ha.trans hd.symm)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact Or.inr ⟨k, rfl, hb.trans hc.symm⟩
  · have hEq := f.injective (ha.trans hd.symm)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact Or.inr ⟨k, rfl, hb.trans hc.symm⟩
  · have hEq := f.injective (ha.trans hc.symm)
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact Or.inl ⟨k, rfl, hb.trans hd.symm⟩

private lemma witness_unique {m : ℕ} {s l t r : Vm m} {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f1 f2 : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)}
    (hf1 : IsPathWitness s l t r D f1) (hf2 : IsPathWitness s l t r D f2) :
    f1 = f2 := by
  have hstrong : ∀ (j : Fin 2) (t : ℕ) (ht : t < 2 * m + 2),
      f1 (j, ⟨t, ht⟩) = f2 (j, ⟨t, ht⟩) := by
    intro j t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      cases t with
      | zero =>
        fin_cases j
        · exact hf1.1.trans hf2.1.symm
        · exact hf1.2.1.trans hf2.2.1.symm
      | succ k =>
        let kf : Fin (2 * m + 1) := ⟨k, by omega⟩
        have hprev : f1 (j, kf.castSucc) = f2 (j, kf.castSucc) :=
          ih k (Nat.lt_succ_self k) (by omega)
        have hadj : ∃ e ∈ D,
            (f2 (j, kf.castSucc) = Sum.inl e.1 ∧ f1 (j, kf.succ) = Sum.inr e.2) ∨
            (f2 (j, kf.castSucc) = Sum.inr e.2 ∧ f1 (j, kf.succ) = Sum.inl e.1) := by
          rw [← hprev]
          exact hf1.2.2.2 j kf
        rcases witness_neighbor hcard hf2 hadj with ⟨k', hk', hy⟩ | ⟨k', hk', hy⟩
        · have hk_eq : k' = kf := Fin.ext (by simpa using congrArg Fin.val hk')
          subst hk_eq
          exact hy
        · have hk'_lt : k'.val < k + 1 := by
            have := congrArg Fin.val hk'; simp [kf] at this; omega
          have hback : f1 (j, k'.castSucc) = f2 (j, k'.castSucc) :=
            ih k'.val hk'_lt (by omega)
          have hcol : f1 (j, kf.succ) = f1 (j, k'.castSucc) := hy.trans hback.symm
          have hinj := congrArg (fun p => p.2.val) (f1.injective hcol)
          simp [kf] at hinj
          omega
  apply Equiv.ext
  rintro ⟨j, ⟨t, ht⟩⟩
  exact hstrong j t ht

private lemma edges_eq_of_same_witness {m : ℕ} {s l t r : Vm m} {D1 D2 : Finset (Em m)}
    (hc1 : D1.card = 2 * (2 * m + 1)) (hc2 : D2.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)}
    (hf1 : IsPathWitness s l t r D1 f) (hf2 : IsPathWitness s l t r D2 f) :
    D1 = D2 := by
  have hsub : D1 ⊆ D2 := by
    intro e he1
    rw [edges_eq_image_pathEdgeOf hc1 hf1] at he1
    rcases Finset.mem_image.mp he1 with ⟨⟨j, i⟩, _, rfl⟩
    have h1 := (pathEdgeOf_spec hf1 (j, i)).2
    have h2 := (pathEdgeOf_spec hf2 (j, i)).2
    have heq : pathEdgeOf hf1 (j, i) = pathEdgeOf hf2 (j, i) := by
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact Prod.ext (Sum.inl.inj (a1.symm.trans a2)) (Sum.inr.inj (b1.symm.trans b2))
      · cases (a1.symm.trans a2)
      · cases (a1.symm.trans a2)
      · exact Prod.ext (Sum.inl.inj (b1.symm.trans b2)) (Sum.inr.inj (a1.symm.trans a2))
    rw [heq]
    exact (pathEdgeOf_spec hf2 (j, i)).1
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])

-- Exact characterization of good coloring predicate

private def Good {m : ℕ} (s t : Vm m) (D : Finset (Em m)) : Prop :=
  ∃ (c p : Fin 3) (left right : Vm m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

private lemma good_iff_crossed {m : ℕ} {s l t r : Vm m} (htr : t ≠ r) {D : Finset (Em m)}
    (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    Good s t D ↔ f (0, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hedge⟩
    let col : Vm m ⊕ Vm m → Fin 3 := Sum.elim left right
    have hcol_nc : ∀ x, col x ≠ c := by
      rintro (u | v)
      · exact (hnc u).1
      · exact (hnc v).2
    have hcol_adj : ∀ (i : Fin (2 * m + 1)), col (f (0, i.castSucc)) ≠ col (f (0, i.succ)) := by
      intro i
      rcases hf.2.2.2 0 i with ⟨e, heD, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [h1, h2]; exact hedge e heD
      · rw [h1, h2]; exact (hedge e heD).symm
    have halt : ∀ (i : Fin (2 * m + 2)), col (f (0, i)) = p ↔ i.val % 2 = 1 := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hf.1]
        simpa [col] using hls
      | succ k ih =>
        have hneq := hcol_adj k
        have hnc1 := hcol_nc (f (0, k.castSucc))
        have hnc2 := hcol_nc (f (0, k.succ))
        have hflip : col (f (0, k.succ)) = p ↔ col (f (0, k.castSucc)) ≠ p := by
          generalize ha : col (f (0, k.castSucc)) = a
          generalize hb : col (f (0, k.succ)) = b
          fin_cases c <;> fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all
        rw [hflip]
        simp only [ne_eq, ih, Fin.val_castSucc, Fin.val_succ]
        omega
    have hlast : col (f (0, Fin.last (2 * m + 1))) = p := by
      rw [halt]
      simp
    rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨hr0, _⟩
    · rw [ht0] at hlast
      exact (hrt hlast).elim
    · exact hr0
  · intro hr0
    have ht1 : f (1, Fin.last (2 * m + 1)) = Sum.inr t := by
      rcases hf.2.2.1 with ⟨ht0, _⟩ | ⟨_, ht1⟩
      · rw [hr0] at ht0
        exact (htr (Sum.inr.inj ht0).symm).elim
      · exact ht1
    let col : Vm m ⊕ Vm m → Fin 3 := fun x =>
      let ji := f.symm x
      if (ji.1.val + ji.2.val) % 2 = 0 then 2 else 1
    refine ⟨0, 1, fun u => col (Sum.inl u), fun v => col (Sum.inr v),
      by decide, ?_, ?_, ?_, ?_⟩
    · have h0 : f.symm (Sum.inl s) = (0, 0) := by
        rw [← hf.1]; exact f.symm_apply_apply _
      simp [col, h0]
    · have h1 : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by
        rw [← ht1]; exact f.symm_apply_apply _
      have hev : (1 + (2 * m + 1)) % 2 = 0 := by omega
      simp [col, h1, hev]
    · intro i
      constructor <;> (dsimp only [col]; split_ifs <;> decide)
    · intro e heD
      rw [edges_eq_image_pathEdgeOf hcard hf] at heD
      rcases Finset.mem_image.mp heD with ⟨⟨j, i⟩, _, rfl⟩
      have hspec := (pathEdgeOf_spec hf (j, i)).2
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega
      · have hs1 : f.symm (Sum.inl (pathEdgeOf hf (j, i)).1) = (j, i.succ) := by
          rw [← h2]; exact f.symm_apply_apply _
        have hs2 : f.symm (Sum.inr (pathEdgeOf hf (j, i)).2) = (j, i.castSucc) := by
          rw [← h1]; exact f.symm_apply_apply _
        simp only [col, hs1, hs2, Fin.val_castSucc, Fin.val_succ]
        split_ifs with ha hb
        · omega
        · decide
        · decide
        · omega

private lemma good_edgesOf_iff {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) :
    Good s t (edgesOf ω) ↔ trackVal ω.2.2 (Fin.last (2 * m + 1)) = 1 := by
  rw [good_iff_crossed htr (edgesOf_card hsl htr ω) (fOf_witness hsl htr ω)]
  dsimp only [fOf, Equiv.ofBijective_apply, fFun]
  have hodd : ¬ (Fin.last (2 * m + 1)).val % 2 = 0 := by simp
  have hltm : ¬ (⟨(Fin.last (2 * m + 1)).val / 2, by omega⟩ : Fin (m + 1)).val < m := by
    simp; omega
  simp only [hodd, ↓reduceDIte, vOf, hltm, zero_add]
  generalize htv : trackVal ω.2.2 (Fin.last (2 * m + 1)) = tv
  fin_cases tv
  · simp [htr]
  · simp

private lemma prod_bits_eq_neg_good {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (ω : Omega m s l t r) [Decidable (Good s t (edgesOf ω))] :
    (if Good s t (edgesOf ω) then (1 : ℝ) else -1) =
      - ∏ g : Fin (2 * m + 1), (if ω.2.2 g then (-1 : ℝ) else 1) := by
  let S := (Finset.univ : Finset (Fin (2 * m + 1))).filter (fun g => ω.2.2 g = true)
  have hprod : ∏ g : Fin (2 * m + 1), (if ω.2.2 g then (-1 : ℝ) else 1) = (-1 : ℝ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g => ω.2.2 g = true)]
    have h1 : ∏ g ∈ S, (if ω.2.2 g then (-1 : ℝ) else 1) = (-1 : ℝ) ^ S.card := by
      have : ∀ g ∈ S, (if ω.2.2 g then (-1 : ℝ) else 1) = (-1 : ℝ) := by
        intro g hg; simp [(Finset.mem_filter.mp hg).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const]
    have h2 : ∏ g ∈ Finset.univ.filter (fun g => ¬ ω.2.2 g = true),
        (if ω.2.2 g then (-1 : ℝ) else 1) = 1 := by
      have : ∀ g ∈ Finset.univ.filter (fun g => ¬ ω.2.2 g = true),
          (if ω.2.2 g then (-1 : ℝ) else 1) = 1 := by
        intro g hg; simp [(Finset.mem_filter.mp hg).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const_one]
    rw [h1, h2, mul_one]
  have htv : trackVal ω.2.2 (Fin.last (2 * m + 1)) = Fin.ofNat 2 S.card := by
    unfold trackVal
    congr 2
    ext g
    have hg : g.val < 2 * m + 1 := g.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, S, hg]
  rw [hprod]
  have hgood_iff : Good s t (edgesOf ω) ↔ S.card % 2 = 1 := by
    rw [good_edgesOf_iff hsl htr ω, htv]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simpa [Fin.ofNat] using hv
    · intro h
      ext; simpa [Fin.ofNat] using h
  by_cases hg : Good s t (edgesOf ω)
  · have hodd : S.card % 2 = 1 := hgood_iff.mp hg
    have hpow : (-1 : ℝ) ^ S.card = -1 := by
      rw [show S.card = 2 * (S.card / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    simp [hg, hpow]
  · have heven : S.card % 2 = 0 := by
      have hne : S.card % 2 ≠ 1 := fun h => hg (hgood_iff.mpr h)
      omega
    have hpow : (-1 : ℝ) ^ S.card = 1 := by
      rw [show S.card = 2 * (S.card / 2) by omega, pow_mul]
      norm_num
    simp [hg, hpow]

-- Exact 4^m fiber cardinality over every D in F

private lemma fiber_card_eq {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    {D : Finset (Em m)} (hcard : D.card = 2 * (2 * m + 1))
    {f : (Fin 2 × Fin (2 * m + 2)) ≃ (Vm m ⊕ Vm m)} (hf : IsPathWitness s l t r D f) :
    (Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D)).card = 4 ^ m := by
  classical
  let uF : Fin 2 → Fin (m + 1) → Vm m := fun j k =>
    Classical.choose ((witness_side hf j ⟨2 * k.val, by omega⟩).1 (by simp))
  have huF : ∀ j k, f (j, ⟨2 * k.val, by omega⟩) = Sum.inl (uF j k) := fun j k =>
    Classical.choose_spec ((witness_side hf j ⟨2 * k.val, by omega⟩).1 (by simp))
  let vF : Fin 2 → Fin (m + 1) → Vm m := fun j k =>
    Classical.choose ((witness_side hf j ⟨2 * k.val + 1, by omega⟩).2 (by simp))
  have hvF : ∀ j k, f (j, ⟨2 * k.val + 1, by omega⟩) = Sum.inr (vF j k) := fun j k =>
    Classical.choose_spec ((witness_side hf j ⟨2 * k.val + 1, by omega⟩).2 (by simp))
  have huF_int : ∀ (k : Fin m) (j : Fin 2), uF j k.succ ≠ s ∧ uF j k.succ ≠ l := by
    intro k j
    constructor
    · intro h
      have hEq : f (j, ⟨2 * k.succ.val, by omega⟩) = f (0, 0) := by rw [huF, h, hf.1]
      have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
      simp at h2
    · intro h
      have hEq : f (j, ⟨2 * k.succ.val, by omega⟩) = f (1, 0) := by rw [huF, h, hf.2.1]
      have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
      simp at h2
  have hvF_int : ∀ (k : Fin m) (j : Fin 2), vF j k.castSucc ≠ t ∧ vF j k.castSucc ≠ r := by
    intro k j
    rcases hf.2.2.1 with ⟨ht0, hr1⟩ | ⟨hr0, ht1⟩
    · constructor
      · intro h
        have hEq : f (j, ⟨2 * k.castSucc.val + 1, by omega⟩) = f (0, Fin.last (2 * m + 1)) := by
          rw [hvF, h, ht0]
        have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
        simp at h2; omega
      · intro h
        have hEq : f (j, ⟨2 * k.castSucc.val + 1, by omega⟩) = f (1, Fin.last (2 * m + 1)) := by
          rw [hvF, h, hr1]
        have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
        simp at h2; omega
    · constructor
      · intro h
        have hEq : f (j, ⟨2 * k.castSucc.val + 1, by omega⟩) = f (1, Fin.last (2 * m + 1)) := by
          rw [hvF, h, ht1]
        have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
        simp at h2; omega
      · intro h
        have hEq : f (j, ⟨2 * k.castSucc.val + 1, by omega⟩) = f (0, Fin.last (2 * m + 1)) := by
          rw [hvF, h, hr0]
        have h2 := congrArg (fun p => p.2.val) (f.injective hEq)
        simp at h2; omega
  have hLcard : Fintype.card (LInt m s l) = 2 * m := by
    rw [card_sub_pair hsl, Fintype.card_fin]; omega
  have hRcard : Fintype.card (RInt m t r) = 2 * m := by
    rw [card_sub_pair htr, Fintype.card_fin]; omega
  let alphaBaseFun : Fin m × Fin 2 → LInt m s l :=
    fun kj => ⟨uF kj.2 kj.1.succ, huF_int kj.1 kj.2⟩
  have halphaBase_inj : Function.Injective alphaBaseFun := by
    rintro ⟨k1, j1⟩ ⟨k2, j2⟩ h
    have hval : uF j1 k1.succ = uF j2 k2.succ := congrArg Subtype.val h
    have hfEq : f (j1, ⟨2 * k1.succ.val, by omega⟩) = f (j2, ⟨2 * k2.succ.val, by omega⟩) := by
      rw [huF, huF, hval]
    have hinj := f.injective hfEq
    rcases Prod.mk.inj hinj with ⟨rfl, hi⟩
    have hv := congrArg Fin.val hi
    simp at hv
    exact Prod.ext (Fin.ext (by omega)) rfl
  let alphaBase : Alpha m s l :=
    Equiv.ofBijective alphaBaseFun
      ((Fintype.bijective_iff_injective_and_card alphaBaseFun).mpr
        ⟨halphaBase_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hLcard]; ring⟩)
  let betaBaseFun : Fin m × Fin 2 → RInt m t r :=
    fun kj => ⟨vF kj.2 kj.1.castSucc, hvF_int kj.1 kj.2⟩
  have hbetaBase_inj : Function.Injective betaBaseFun := by
    rintro ⟨k1, j1⟩ ⟨k2, j2⟩ h
    have hval : vF j1 k1.castSucc = vF j2 k2.castSucc := congrArg Subtype.val h
    have hfEq : f (j1, ⟨2 * k1.castSucc.val + 1, by omega⟩) =
        f (j2, ⟨2 * k2.castSucc.val + 1, by omega⟩) := by
      rw [hvF, hvF, hval]
    have hinj := f.injective hfEq
    rcases Prod.mk.inj hinj with ⟨rfl, hi⟩
    have hv := congrArg Fin.val hi
    simp at hv
    exact Prod.ext (Fin.ext (by omega)) rfl
  let betaBase : Beta m t r :=
    Equiv.ofBijective betaBaseFun
      ((Fintype.bijective_iff_injective_and_card betaBaseFun).mpr
        ⟨hbetaBase_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hRcard]; ring⟩)
  let endBit : Fin 2 := if f (0, Fin.last (2 * m + 1)) = Sum.inr t then 0 else 1
  let toTv : (Fin m → Fin 2) × (Fin m → Fin 2) → Fin (2 * m + 2) → Fin 2 :=
    fun ⟨fL, fR⟩ i =>
      if h0 : i.val = 0 then 0
      else if hlast : i.val = 2 * m + 1 then endBit
      else if hev : i.val % 2 = 0 then fL ⟨i.val / 2 - 1, by omega⟩
      else fR ⟨i.val / 2, by omega⟩
  let toEps : (Fin m → Fin 2) × (Fin m → Fin 2) → Bits m :=
    fun flr g => decide (toTv flr g.castSucc ≠ toTv flr g.succ)
  have htrack_toEps : ∀ flr (i : Fin (2 * m + 2)), trackVal (toEps flr) i = toTv flr i := by
    intro flr i
    induction i using Fin.induction with
    | zero => simp [trackVal_zero, toTv]
    | succ g ih =>
      rw [trackVal_succ, ih]
      simp only [toEps]
      generalize ha : toTv flr g.castSucc = a
      generalize hb : toTv flr g.succ = b
      fin_cases a <;> fin_cases b <;> rfl
  let flipPerm (fl : Fin m → Fin 2) : (Fin m × Fin 2) ≃ (Fin m × Fin 2) :=
    { toFun := fun kb => (kb.1, kb.2 + fl kb.1)
      invFun := fun kb => (kb.1, kb.2 + fl kb.1)
      left_inv := fun ⟨k, b⟩ => Prod.ext rfl (fin2_add_self b (fl k))
      right_inv := fun ⟨k, b⟩ => Prod.ext rfl (fin2_add_self b (fl k)) }
  let toOmega : (Fin m → Fin 2) × (Fin m → Fin 2) → Omega m s l t r :=
    fun flr => ((flipPerm flr.1).trans alphaBase, (flipPerm flr.2).trans betaBase, toEps flr)
  have hfOf_toOmega : ∀ flr, fOf hsl htr (toOmega flr) = f := by
    intro flr
    apply Equiv.ext
    rintro ⟨j, i⟩
    dsimp only [fOf, Equiv.ofBijective_apply, fFun, toOmega]
    rw [htrack_toEps flr i]
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      simp only [Fin.val_zero, Nat.zero_mod, ↓reduceDIte, toTv, add_zero]
      have hk0 : (⟨0 / 2, by omega⟩ : Fin (m + 1)) = 0 := by ext; simp
      rw [hk0]
      fin_cases j
      · simp [uOf, hf.1]
      · simp [uOf, hf.2.1]
    · have hi_ne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
      by_cases hlast : i.val = 2 * m + 1
      · have hil : i = Fin.last (2 * m + 1) := Fin.ext hlast
        subst hil
        have hodd : ¬ (Fin.last (2 * m + 1)).val % 2 = 0 := by simp
        have hltm : ¬ (⟨(Fin.last (2 * m + 1)).val / 2, by omega⟩ : Fin (m + 1)).val < m := by
          simp; omega
        have htv : toTv flr (Fin.last (2 * m + 1)) = endBit := by simp [toTv]
        simp only [hodd, ↓reduceDIte, htv, vOf, hltm]
        rcases hf.2.2.1 with ⟨ht0, hr1⟩ | ⟨hr0, ht1⟩
        · have heb : endBit = 0 := by simp [endBit, ht0]
          rw [heb]
          fin_cases j
          · simp [ht0]
          · simp [hr1]
        · have heb : endBit = 1 := by
            have hne : f (0, Fin.last (2 * m + 1)) ≠ Sum.inr t := by
              rw [hr0]; intro h; exact htr (Sum.inr.inj h).symm
            simp [endBit, hne]
          rw [heb]
          fin_cases j
          · simp [hr0]
          · simp [ht1]
      · by_cases hev : i.val % 2 = 0
        · have htv : toTv flr i = flr.1 ⟨i.val / 2 - 1, by omega⟩ := by
            simp [toTv, hi_ne0, hlast, hev]
          have hknz : (⟨i.val / 2, by omega⟩ : Fin (m + 1)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [hev, ↓reduceDIte, htv, uOf, hknz]
          change Sum.inl (uF (j + flr.1 ⟨i.val / 2 - 1, by omega⟩ +
              flr.1 ((⟨i.val / 2, by omega⟩ : Fin (m + 1)).pred hknz))
              ((⟨i.val / 2, by omega⟩ : Fin (m + 1)).pred hknz).succ) = f (j, i)
          have hpred_eq : (⟨i.val / 2, by omega⟩ : Fin (m + 1)).pred hknz =
              ⟨i.val / 2 - 1, by omega⟩ := by ext; simp
          rw [hpred_eq, fin2_add_self]
          have hi_eq : (⟨2 * ((⟨i.val / 2 - 1, by omega⟩ : Fin m).succ).val, by omega⟩ :
              Fin (2 * m + 2)) = i := by ext; simp; omega
          rw [← huF j ((⟨i.val / 2 - 1, by omega⟩ : Fin m).succ), hi_eq]
        · have htv : toTv flr i = flr.2 ⟨i.val / 2, by omega⟩ := by
            simp [toTv, hi_ne0, hlast, hev]
          have hklt : (⟨i.val / 2, by omega⟩ : Fin (m + 1)).val < m := by simp; omega
          simp only [hev, ↓reduceDIte, htv, vOf, hklt]
          change Sum.inr (vF (j + flr.2 ⟨i.val / 2, by omega⟩ +
              flr.2 ⟨i.val / 2, by omega⟩) (⟨i.val / 2, by omega⟩ : Fin m).castSucc) = f (j, i)
          rw [fin2_add_self]
          have hi_eq : (⟨2 * (⟨i.val / 2, by omega⟩ : Fin m).castSucc.val + 1, by omega⟩ :
              Fin (2 * m + 2)) = i := by ext; simp; omega
          rw [← hvF j (⟨i.val / 2, by omega⟩ : Fin m).castSucc, hi_eq]
  have hedges_toOmega : ∀ flr, edgesOf (toOmega flr) = D := by
    intro flr
    have hw := fOf_witness hsl htr (toOmega flr)
    rw [hfOf_toOmega flr] at hw
    exact edges_eq_of_same_witness (edgesOf_card hsl htr (toOmega flr)) hcard hw hf
  let fromOmega : Omega m s l t r → (Fin m → Fin 2) × (Fin m → Fin 2) :=
    fun ω => (fun k => trackVal ω.2.2 ⟨2 * k.val + 2, by omega⟩,
              fun k => trackVal ω.2.2 ⟨2 * k.val + 1, by omega⟩)
  have hleft : ∀ flr, fromOmega (toOmega flr) = flr := by
    intro ⟨fL, fR⟩
    apply Prod.ext
    · funext k
      change trackVal (toEps (fL, fR)) ⟨2 * k.val + 2, by omega⟩ = fL k
      rw [htrack_toEps (fL, fR)]
      have h1 : 2 * k.val + 2 ≠ 0 := by omega
      have h2 : 2 * k.val + 2 ≠ 2 * m + 1 := by omega
      have h3 : (2 * k.val + 2) % 2 = 0 := by omega
      simp only [toTv, h1, h2, h3, ↓reduceDIte]
      congr 1; ext; simp
    · funext k
      change trackVal (toEps (fL, fR)) ⟨2 * k.val + 1, by omega⟩ = fR k
      rw [htrack_toEps (fL, fR)]
      have h1 : 2 * k.val + 1 ≠ 0 := by omega
      have h2 : 2 * k.val + 1 ≠ 2 * m + 1 := by omega
      have h3 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      simp only [toTv, h1, h2, h3, ↓reduceDIte]
      congr 1; ext; simp; omega
  have hright : ∀ ω : Omega m s l t r, edgesOf ω = D → toOmega (fromOmega ω) = ω := by
    intro ω hωD
    have hfEq : fOf hsl htr ω = f := by
      have hw := fOf_witness hsl htr ω
      rw [hωD] at hw
      exact witness_unique hcard hw hf
    have htv_eq : ∀ i : Fin (2 * m + 2), toTv (fromOmega ω) i = trackVal ω.2.2 i := by
      intro i
      by_cases h0 : i.val = 0
      · have hi0 : i = 0 := Fin.ext h0; subst hi0
        simp [toTv, trackVal_zero]
      · by_cases hlast : i.val = 2 * m + 1
        · have hil : i = Fin.last (2 * m + 1) := Fin.ext hlast; subst hil
          simp only [toTv, Fin.val_last, show 2 * m + 1 ≠ 0 by omega, ↓reduceDIte]
          have hval := congrArg (fun e => e (0, Fin.last (2 * m + 1))) hfEq
          dsimp only [fOf, Equiv.ofBijective_apply, fFun] at hval
          have hodd : ¬ (Fin.last (2 * m + 1)).val % 2 = 0 := by simp
          have hltm : ¬ (⟨(Fin.last (2 * m + 1)).val / 2, by omega⟩ : Fin (m + 1)).val < m := by
            simp; omega
          simp only [hodd, ↓reduceDIte, vOf, hltm, zero_add] at hval
          generalize htv : trackVal ω.2.2 (Fin.last (2 * m + 1)) = tv
          rw [htv] at hval
          fin_cases tv
          · simp at hval
            simp [endBit, ← hval]
          · simp at hval
            have hne : f (0, Fin.last (2 * m + 1)) ≠ Sum.inr t := by
              rw [← hval]; intro h; exact htr (Sum.inr.inj h).symm
            simp [endBit, hne]
        · by_cases hev : i.val % 2 = 0
          · simp only [toTv, h0, hlast, hev, ↓reduceDIte, fromOmega]
            congr 1; ext; simp; omega
          · simp only [toTv, h0, hlast, hev, ↓reduceDIte, fromOmega]
            congr 1; ext; simp; omega
    have heps_eq : toEps (fromOmega ω) = ω.2.2 := by
      funext g
      simp only [toEps, htv_eq, trackVal_succ]
      generalize ha : trackVal ω.2.2 g.castSucc = a
      cases ω.2.2 g <;> fin_cases a <;> rfl
    have halpha_eq : (flipPerm (fromOmega ω).1).trans alphaBase = ω.1 := by
      apply Equiv.ext
      rintro ⟨k, b⟩
      apply Subtype.ext
      let fl := trackVal ω.2.2 ⟨2 * k.val + 2, by omega⟩
      have hval := congrArg (fun e => e (b + fl, ⟨2 * k.val + 2, by omega⟩)) hfEq
      dsimp only [fOf, Equiv.ofBijective_apply, fFun] at hval
      have hev : (2 * k.val + 2) % 2 = 0 := by omega
      have hknz : (⟨(2 * k.val + 2) / 2, by omega⟩ : Fin (m + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [hev, ↓reduceDIte, uOf, hknz] at hval
      have hpred : (⟨(2 * k.val + 2) / 2, by omega⟩ : Fin (m + 1)).pred hknz = k := by
        ext; simp
      have hadd : b + fl + fl = b := fin2_add_self b fl
      rw [hpred] at hval
      have hval2 : (Sum.inl (ω.1 (k, b)).val : Vm m ⊕ Vm m) = Sum.inl (uF (b + fl) k.succ) := by
        have hfl_def : trackVal ω.2.2 ⟨2 * k.val + 2, by omega⟩ = fl := rfl
        rw [hfl_def, hadd] at hval
        have hi_eq : (⟨2 * k.val + 2, by omega⟩ : Fin (2 * m + 2)) =
            ⟨2 * k.succ.val, by omega⟩ := by ext; simp; omega
        rw [hi_eq, huF] at hval
        exact hval
      exact (Sum.inl.inj hval2).symm
    have hbeta_eq : (flipPerm (fromOmega ω).2).trans betaBase = ω.2.1 := by
      apply Equiv.ext
      rintro ⟨k, b⟩
      apply Subtype.ext
      let fr := trackVal ω.2.2 ⟨2 * k.val + 1, by omega⟩
      have hval := congrArg (fun e => e (b + fr, ⟨2 * k.val + 1, by omega⟩)) hfEq
      dsimp only [fOf, Equiv.ofBijective_apply, fFun] at hval
      have hodd : ¬ (2 * k.val + 1) % 2 = 0 := by omega
      have hklt : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (m + 1)).val < m := by simp; omega
      simp only [hodd, ↓reduceDIte, vOf, hklt] at hval
      have hadd : b + fr + fr = b := fin2_add_self b fr
      have hval2 : (Sum.inr (ω.2.1 (k, b)).val : Vm m ⊕ Vm m) = Sum.inr (vF (b + fr) k.castSucc) := by
        have hfr_def : trackVal ω.2.2 ⟨2 * k.val + 1, by omega⟩ = fr := rfl
        rw [hfr_def, hadd] at hval
        have hdiv' : (⟨(⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (m + 1)).val, hklt⟩ : Fin m) = k := by
          ext; simp; omega
        rw [hdiv'] at hval
        have hi_eq : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m + 2)) =
            ⟨2 * k.castSucc.val + 1, by omega⟩ := by ext; simp
        rw [hi_eq, hvF] at hval
        exact hval
      exact (Sum.inr.inj hval2).symm
    exact Prod.ext halpha_eq (Prod.ext hbeta_eq heps_eq)
  have hbij : (Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D)).card =
      ((Finset.univ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))).card := by
    symm
    refine Finset.card_bij (fun flr _ => toOmega flr) ?_ ?_ ?_
    · intro flr _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hedges_toOmega flr
    · intro a _ b _ h
      have := congrArg fromOmega h
      rwa [hleft a, hleft b] at this
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact ⟨fromOmega ω, Finset.mem_univ _, hright ω hω⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← mul_pow]
  norm_num

-- Gap factorization for fixed (alpha, beta)

private noncomputable def gapDelta {m : ℕ} {s l t r : Vm m} (M : Finset (Em m))
    (α : Alpha m s l) (β : Beta m t r) (g : Fin (2 * m + 1)) : ℝ :=
  deltaBool
    (decide ((gapLeft α g 0, gapRight β g 0) ∈ M))
    (decide ((gapLeft α g 0, gapRight β g 1) ∈ M))
    (decide ((gapLeft α g 1, gapRight β g 0) ∈ M))
    (decide ((gapLeft α g 1, gapRight β g 1) ∈ M))

private lemma sum_bits_factor {m : ℕ} {s l t r : Vm m} (hsl : s ≠ l) (htr : t ≠ r)
    (M : Finset (Em m)) (α : Alpha m s l) (β : Beta m t r)
    [∀ D, Decidable (Good s t D)] :
    (∑ ε : Bits m,
      (if Good s t (edgesOf (α, β, ε)) then (1 : ℝ) else -1) *
      paritySign ((edgesOf (α, β, ε) ∩ M).card)) =
    - (2 : ℝ) ^ (2 * m + 1) * ∏ g : Fin (2 * m + 1), gapDelta M α β g := by
  have hterm : ∀ ε : Bits m,
      (if Good s t (edgesOf (α, β, ε)) then (1 : ℝ) else -1) *
      paritySign ((edgesOf (α, β, ε) ∩ M).card) =
      - ∏ g : Fin (2 * m + 1),
        ((if ε g then (-1 : ℝ) else 1) *
          paritySign ((gapFinset α β g (ε g) ∩ M).card)) := by
    intro ε
    rw [prod_bits_eq_neg_good hsl htr (α, β, ε)]
    have hdisj := gapFinset_disjoint hsl htr α β ε
    have hinter : edgesOf (α, β, ε) ∩ M =
        (Finset.univ : Finset (Fin (2 * m + 1))).biUnion (fun g => gapFinset α β g (ε g) ∩ M) := by
      unfold edgesOf
      ext e
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨g, hg⟩, hM⟩; exact ⟨g, hg, hM⟩
      · rintro ⟨g, hg, hM⟩; exact ⟨⟨g, hg⟩, hM⟩
    have hdisjM : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin (2 * m + 1))) : Set (Fin (2 * m + 1)))
        (fun g => gapFinset α β g (ε g) ∩ M) := by
      intro g1 h1 g2 h2 hne
      change Disjoint (gapFinset α β g1 (ε g1) ∩ M) (gapFinset α β g2 (ε g2) ∩ M)
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj h1 h2 hne)
    rw [hinter, Finset.card_biUnion hdisjM, paritySign_sum, neg_mul, ← Finset.prod_mul_distrib]
  simp_rw [hterm, Finset.sum_neg_distrib]
  have hps : (∑ x : Bits m, ∏ g : Fin (2 * m + 1),
      ((if x g then (-1 : ℝ) else 1) * paritySign ((gapFinset α β g (x g) ∩ M).card))) =
      ∏ g : Fin (2 * m + 1), ∑ b : Bool,
        ((if b then (-1 : ℝ) else 1) * paritySign ((gapFinset α β g b ∩ M).card)) :=
    (Fintype.prod_sum (fun g b =>
      (if b then (-1 : ℝ) else 1) * paritySign ((gapFinset α β g b ∩ M).card))).symm
  rw [hps]
  have hfactor : ∀ g : Fin (2 * m + 1),
      (∑ b : Bool, (if b then (-1 : ℝ) else 1) * paritySign ((gapFinset α β g b ∩ M).card)) =
      2 * gapDelta M α β g := by
    intro g
    rw [Fintype.sum_bool]
    have hne0 := gapEdge_ne hsl α β g false
    have hne1 := gapEdge_ne hsl α β g true
    simp only [gapFinset, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
    rw [card_pair_inter_parity _ _ hne0 M, card_pair_inter_parity _ _ hne1 M]
    have he00 : gapEdge α β g false 0 = (gapLeft α g 0, gapRight β g 0) := by
      simp [gapEdge, bFin]
    have he01 : gapEdge α β g false 1 = (gapLeft α g 1, gapRight β g 1) := by
      simp [gapEdge, bFin]
    have he10 : gapEdge α β g true 0 = (gapLeft α g 0, gapRight β g 1) := by
      simp [gapEdge, bFin]
    have he11 : gapEdge α β g true 1 = (gapLeft α g 1, gapRight β g 0) := by
      simp [gapEdge, bFin]
    rw [he00, he01, he10, he11]
    unfold gapDelta deltaBool
    ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

-- Main structural lemmas outside letI (split for fast checking)

private def stdInterEm {m : ℕ} (D M : Finset (Em m)) : Finset (Em m) := D ∩ M

private lemma mem_stdInterEm {m : ℕ} {D M : Finset (Em m)} {e : Em m} :
    e ∈ stdInterEm D M ↔ e ∈ D ∧ e ∈ M := Finset.mem_inter

private lemma fcard_and_score (m : ℕ) (s l t r : Vm m) (hsl : s ≠ l) (htr : t ≠ r)
    (F : Finset (Finset (Em m)))
    (hFdef : ∀ D : Finset (Em m),
      D ∈ F ↔ D.card = 2 * (2 * m + 1) ∧ ∃ f, IsPathWitness s l t r D f)
    (Y : Finset (Em m) → ℝ)
    (hYdef : ∀ D, (Good s t D → Y D = 1) ∧ (¬ Good s t D → Y D = -1))
    (X : Finset (Em m) → Finset (Em m) → ℝ)
    (hXdef : ∀ D M, X D M = paritySign ((stdInterEm D M).card)) :
    F.card = 2 * ((2 * m).factorial * (2 * m).factorial) ∧
    ∀ M : Finset (Em m),
      (∑ D ∈ F, Y D * X D M) =
      - 2 * ∑ α : Alpha m s l, ∑ β : Beta m t r,
        ∏ g : Fin (2 * m + 1), gapDelta M α β g := by
  classical
  have hedges_mem_F : ∀ ω : Omega m s l t r, edgesOf ω ∈ F := by
    intro ω
    rw [hFdef]
    exact ⟨edgesOf_card hsl htr ω, fOf hsl htr ω, fOf_witness hsl htr ω⟩
  have hfiber_all : ∀ D ∈ F,
      (Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D)).card = 4 ^ m := by
    intro D hDF
    rcases (hFdef D).mp hDF with ⟨hcard, f, hf⟩
    exact fiber_card_eq hsl htr hcard hf
  have hLcard : Fintype.card (LInt m s l) = 2 * m := by
    rw [card_sub_pair hsl, Fintype.card_fin]; omega
  have hRcard : Fintype.card (RInt m t r) = 2 * m := by
    rw [card_sub_pair htr, Fintype.card_fin]; omega
  have hAlpha_card : Fintype.card (Alpha m s l) = (2 * m).factorial := by
    have hcard_dom : Fintype.card (Fin m × Fin 2) = 2 * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have eL : (Fin m × Fin 2) ≃ LInt m s l := Fintype.equivOfCardEq (hcard_dom.trans hLcard.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eL.symm),
        Fintype.card_perm, hcard_dom]
  have hBeta_card : Fintype.card (Beta m t r) = (2 * m).factorial := by
    have hcard_dom : Fintype.card (Fin m × Fin 2) = 2 * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have eR : (Fin m × Fin 2) ≃ RInt m t r := Fintype.equivOfCardEq (hcard_dom.trans hRcard.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eR.symm),
        Fintype.card_perm, hcard_dom]
  have hOmega_card : Fintype.card (Omega m s l t r) =
      (2 * m).factorial * (2 * m).factorial * 2 ^ (2 * m + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, hAlpha_card, hBeta_card,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring
  have hFcard_mul : F.card * 4 ^ m = Fintype.card (Omega m s l t r) := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := edgesOf (m := m) (s := s) (l := l) (t := t) (r := r))
      (s := Finset.univ) (t := F) (fun ω _ => hedges_mem_F ω)
    rw [Finset.card_univ] at h1
    rw [h1]
    have h2 : ∑ D ∈ F, (Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D)).card =
        ∑ _D ∈ F, 4 ^ m := Finset.sum_congr rfl (fun D hD => hfiber_all D hD)
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hFcard_eq : F.card = 2 * ((2 * m).factorial * (2 * m).factorial) := by
    have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have hpos4 : 0 < 4 ^ m := pow_pos (by norm_num) m
    have hEq : F.card * 4 ^ m = (2 * ((2 * m).factorial * (2 * m).factorial)) * 4 ^ m := by
      rw [hFcard_mul, hOmega_card, hpow]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos4 hEq
  refine ⟨hFcard_eq, ?_⟩
  intro M
  have hsum_fiber :
      (∑ ω : Omega m s l t r, Y (edgesOf ω) * X (edgesOf ω) M) =
      (4 : ℝ) ^ m * (∑ D ∈ F, Y D * X D M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := edgesOf (m := m) (s := s) (l := l) (t := t) (r := r))
      (s := Finset.univ) (t := F) (fun ω _ => hedges_mem_F ω)]
    have hterm : ∀ D ∈ F,
        (∑ ω ∈ Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D),
          Y (edgesOf ω) * X (edgesOf ω) M) = (4 : ℝ) ^ m * (Y D * X D M) := by
      intro D hDF
      have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : Omega m s l t r => edgesOf ω = D),
          Y (edgesOf ω) * X (edgesOf ω) M = Y D * X D M := by
        intro ω hω
        rw [(Finset.mem_filter.mp hω).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_all D hDF, nsmul_eq_mul]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_prod :
      (∑ ω : Omega m s l t r, Y (edgesOf ω) * X (edgesOf ω) M) =
      ∑ α : Alpha m s l, ∑ β : Beta m t r, ∑ ε : Bits m,
        Y (edgesOf (α, β, ε)) * X (edgesOf (α, β, ε)) M := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun α _ => Fintype.sum_prod_type _)]
  have hinner : ∀ (α : Alpha m s l) (β : Beta m t r),
      (∑ ε : Bits m, Y (edgesOf (α, β, ε)) * X (edgesOf (α, β, ε)) M) =
      - (2 : ℝ) ^ (2 * m + 1) * ∏ g : Fin (2 * m + 1), gapDelta M α β g := by
    intro α β
    have h1 := sum_bits_factor hsl htr M α β
    have hcongr : (∑ ε : Bits m, Y (edgesOf (α, β, ε)) * X (edgesOf (α, β, ε)) M) =
        ∑ ε : Bits m, (if Good s t (edgesOf (α, β, ε)) then (1 : ℝ) else -1) *
          paritySign ((edgesOf (α, β, ε) ∩ M).card) := by
      refine Finset.sum_congr rfl (fun ε _ => ?_)
      rw [hXdef]
      have hinter : stdInterEm (edgesOf (α, β, ε)) M = edgesOf (α, β, ε) ∩ M := by
        ext e; rw [mem_stdInterEm, Finset.mem_inter]
      rw [hinter]
      congr 1
      by_cases hg : Good s t (edgesOf (α, β, ε))
      · rw [if_pos hg, (hYdef _).1 hg]
      · rw [if_neg hg, (hYdef _).2 hg]
    rw [hcongr, h1]
  have h4mul : (4 : ℝ) ^ m * (∑ D ∈ F, Y D * X D M) =
      (4 : ℝ) ^ m * (- 2 * ∑ α : Alpha m s l, ∑ β : Beta m t r,
        ∏ g : Fin (2 * m + 1), gapDelta M α β g) := by
    rw [← hsum_fiber, hsum_prod]
    simp_rw [hinner, ← Finset.mul_sum]
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [hpow]
    ring
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (4 : ℝ) ≠ 0)) h4mul

private lemma general_parity_bound (m : ℕ) (s l t r : Vm m) (hsl : s ≠ l) (htr : t ≠ r)
    (M : Finset (Em m)) :
    (((2 * m).choose m : ℕ) : ℝ) *
      |- 2 * ∑ α : Alpha m s l, ∑ β : Beta m t r, ∏ g : Fin (2 * m + 1), gapDelta M α β g| ≤
    (2 : ℝ) ^ m * ((2 * ((2 * m).factorial * (2 * m).factorial) : ℕ) : ℝ) := by
  classical
  have hLcard : Fintype.card (LInt m s l) = 2 * m := by
    rw [card_sub_pair hsl, Fintype.card_fin]; omega
  have hRcard : Fintype.card (RInt m t r) = 2 * m := by
    rw [card_sub_pair htr, Fintype.card_fin]; omega
  have hAlpha_card : Fintype.card (Alpha m s l) = (2 * m).factorial := by
    have hcard_dom : Fintype.card (Fin m × Fin 2) = 2 * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
    have eL : (Fin m × Fin 2) ≃ LInt m s l := Fintype.equivOfCardEq (hcard_dom.trans hLcard.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eL.symm),
        Fintype.card_perm, hcard_dom]
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hper_alpha : ∀ α : Alpha m s l,
      |∑ β : Beta m t r, ∏ g : Fin (2 * m + 1), gapDelta M α β g| ≤
      ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ) := by
    intro α
    let P : Fin m → RInt m t r → Bool := fun k v =>
      xor (decide (((α (k, 0)).val, v.val) ∈ M)) (decide (((α (k, 1)).val, v.val) ∈ M))
    let GoodB := (Finset.univ : Finset (Beta m t r)).filter
      (fun β => ∀ k : Fin m, P k (β (k, 0)) ≠ P k (β (k, 1)))
    have hterm_le : ∀ β : Beta m t r,
        |∏ g : Fin (2 * m + 1), gapDelta M α β g| ≤ if β ∈ GoodB then (1 : ℝ) else 0 := by
      intro β
      have habs_le1 : |∏ g : Fin (2 * m + 1), gapDelta M α β g| ≤ 1 :=
        prod_abs_le_one Finset.univ _ (fun g _ => abs_deltaBool_le_one _ _ _ _)
      by_cases hβ : β ∈ GoodB
      · simpa [hβ] using habs_le1
      · simp only [hβ, ↓reduceIte]
        have hzero : ∏ g : Fin (2 * m + 1), gapDelta M α β g = 0 := by
          by_contra hne
          apply hβ
          simp only [GoodB, Finset.mem_filter, Finset.mem_univ, true_and]
          intro k
          let g : Fin (2 * m + 1) := ⟨2 * k.val + 1, by omega⟩
          have hgnz : gapDelta M α β g ≠ 0 := by
            intro hg0
            exact hne (Finset.prod_eq_zero (Finset.mem_univ g) hg0)
          have hpred_k : ∀ hnz : (⟨(g.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ 0,
              (⟨(g.val + 1) / 2, by omega⟩ : Fin (m + 1)).pred hnz = k := by
            intro hnz; ext; simp [g]; omega
          have hdiv_k : ∀ hlt : (⟨g.val / 2, by omega⟩ : Fin (m + 1)).val < m,
              (⟨(⟨g.val / 2, by omega⟩ : Fin (m + 1)).val, hlt⟩ : Fin m) = k := by
            intro hlt; ext; simp [g]; omega
          have hL0 : gapLeft α g 0 = (α (k, 0)).val := by
            unfold gapLeft uOf
            have hnz : (⟨(g.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp [g] at this
            simp only [hnz, ↓reduceDIte, hpred_k hnz]
          have hL1 : gapLeft α g 1 = (α (k, 1)).val := by
            unfold gapLeft uOf
            have hnz : (⟨(g.val + 1) / 2, by omega⟩ : Fin (m + 1)) ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp [g] at this
            simp only [hnz, ↓reduceDIte, hpred_k hnz]
          have hR0 : gapRight β g 0 = (β (k, 0)).val := by
            unfold gapRight vOf
            have hlt : (⟨g.val / 2, by omega⟩ : Fin (m + 1)).val < m := by simp [g]; omega
            simp only [hlt, ↓reduceDIte, hdiv_k hlt]
          have hR1 : gapRight β g 1 = (β (k, 1)).val := by
            unfold gapRight vOf
            have hlt : (⟨g.val / 2, by omega⟩ : Fin (m + 1)).val < m := by simp [g]; omega
            simp only [hlt, ↓reduceDIte, hdiv_k hlt]
          unfold gapDelta at hgnz
          rw [hL0, hL1, hR0, hR1] at hgnz
          exact deltaBool_ne_zero_imp _ _ _ _ hgnz
        rw [hzero, abs_zero]
    calc |∑ β : Beta m t r, ∏ g : Fin (2 * m + 1), gapDelta M α β g|
        ≤ ∑ β : Beta m t r, |∏ g : Fin (2 * m + 1), gapDelta M α β g| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β : Beta m t r, (if β ∈ GoodB then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun β _ => hterm_le β)
      _ = (GoodB.card : ℝ) := by simp
      _ ≤ ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_split_bijs_le m hRcard P)
  have hsum_le : |∑ α : Alpha m s l, ∑ β : Beta m t r,
      ∏ g : Fin (2 * m + 1), gapDelta M α β g| ≤
      ((2 * m).factorial : ℝ) * ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ) := by
    calc _ ≤ ∑ α : Alpha m s l, |∑ β : Beta m t r,
              ∏ g : Fin (2 * m + 1), gapDelta M α β g| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : Alpha m s l, ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun α _ => hper_alpha α)
      _ = ((2 * m).factorial : ℝ) * ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, hAlpha_card, nsmul_eq_mul]
  let c : ℝ := ((2 * m).choose m : ℕ)
  have hc_nonneg : 0 ≤ c := Nat.cast_nonneg _
  have hstep1 : c * (2 * |∑ α : Alpha m s l, ∑ β : Beta m t r,
      ∏ g : Fin (2 * m + 1), gapDelta M α β g|) ≤
      c * (2 * (((2 * m).factorial : ℝ) * ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hc_nonneg
  have hfac := choose_mul_fac_sq m
  have hfacR : c * ((m.factorial : ℝ) * (m.factorial : ℝ)) = ((2 * m).factorial : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hfac
    simpa [c, Nat.cast_mul] using h
  have hrhs_eq :
      c * (2 * (((2 * m).factorial : ℝ) * ((2 ^ m * (m.factorial * m.factorial) : ℕ) : ℝ))) =
      (2 : ℝ) ^ m * ((2 * ((2 * m).factorial * (2 * m).factorial) : ℕ) : ℝ) := by
    push_cast
    calc c * (2 * (((2 * m).factorial : ℝ) * (2 ^ m * ((m.factorial : ℝ) * (m.factorial : ℝ)))))
        = 2 ^ m * (2 * (((2 * m).factorial : ℝ) * (c * ((m.factorial : ℝ) * (m.factorial : ℝ))))) := by
          ring
      _ = 2 ^ m * (2 * (((2 * m).factorial : ℝ) * ((2 * m).factorial : ℝ))) := by
          rw [hfacR]
  linarith

private lemma rect_exact_eval (m : ℕ) (s l t r : Vm m) (hsl : s ≠ l) (htr : t ≠ r)
    (A B : Finset (Vm m)) :
    let val := (((2 * m).choose m : ℕ) : ℝ) ^ 2 *
      (- 2 * ∑ α : Alpha m s l, ∑ β : Beta m t r, ∏ g : Fin (2 * m + 1), gapDelta (A ×ˢ B) α β g)
    let bal := A.card = m + 1 ∧ B.card = m + 1 ∧ (s ∈ A ↔ l ∉ A) ∧ (t ∈ B ↔ r ∉ B)
    let fcard : ℝ := ((2 * ((2 * m).factorial * (2 * m).factorial) : ℕ) : ℝ)
    (bal → (s ∈ A ↔ t ∈ B) → val = (4 : ℝ) ^ m * fcard) ∧
    (bal → ¬ (s ∈ A ↔ t ∈ B) → val = - (4 : ℝ) ^ m * fcard) ∧
    (¬ bal → val = 0) := by
  classical
  intro val bal fcard
  have hLcard : Fintype.card (LInt m s l) = 2 * m := by
    rw [card_sub_pair hsl, Fintype.card_fin]; omega
  have hRcard : Fintype.card (RInt m t r) = 2 * m := by
    rw [card_sub_pair htr, Fintype.card_fin]; omega
  let sgnA : Fin (m + 1) → Alpha m s l → ℝ := fun k α =>
    sgnBool (decide (uOf α k 0 ∈ A)) (decide (uOf α k 1 ∈ A))
  let sgnB : Fin (m + 1) → Beta m t r → ℝ := fun k β =>
    sgnBool (decide (vOf β k 0 ∈ B)) (decide (vOf β k 1 ∈ B))
  let qA : LInt m s l → Bool := fun u => decide (u.val ∈ A)
  let qB : RInt m t r → Bool := fun v => decide (v.val ∈ B)
  let goodA := (Finset.univ : Finset (Alpha m s l)).filter
    (fun α => ∀ k : Fin m, qA (α (k, 0)) ≠ qA (α (k, 1)))
  let goodB := (Finset.univ : Finset (Beta m t r)).filter
    (fun β => ∀ k : Fin m, qB (β (k, 0)) ≠ qB (β (k, 1)))
  have hprod_rect : ∀ (α : Alpha m s l) (β : Beta m t r),
      (∏ g : Fin (2 * m + 1), gapDelta (A ×ˢ B) α β g) =
      - (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
         sgnBool (decide (t ∈ B)) (decide (r ∈ B)) *
         (if α ∈ goodA then (1 : ℝ) else 0) *
         (if β ∈ goodB then (1 : ℝ) else 0)) := by
    intro α β
    have hterm : ∀ g : Fin (2 * m + 1),
        gapDelta (A ×ˢ B) α β g =
        (-1 : ℝ) * sgnA ⟨(g.val + 1) / 2, by omega⟩ α * sgnB ⟨g.val / 2, by omega⟩ β := by
      intro g
      unfold gapDelta gapLeft gapRight sgnA sgnB
      have hmem : ∀ u v, decide ((u, v) ∈ A ×ˢ B) = (decide (u ∈ A) && decide (v ∈ B)) := by
        intro u v; by_cases hu : u ∈ A <;> by_cases hv : v ∈ B <;> simp [hu, hv]
      rw [hmem, hmem, hmem, hmem, deltaBool_rect]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hm1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hm1, prod_div2_succ m (fun k => sgnA k α), prod_div2 m (fun k => sgnB k β)]
    have hs0 : sgnA 0 α = sgnBool (decide (s ∈ A)) (decide (l ∈ A)) := by
      simp [sgnA, uOf]
    have ht0 : sgnB (Fin.last m) β = sgnBool (decide (t ∈ B)) (decide (r ∈ B)) := by
      simp [sgnB, vOf]
    have hsqA : (∏ k : Fin m, (sgnA k.succ α * sgnA k.succ α)) =
        if α ∈ goodA then (1 : ℝ) else 0 := by
      have h1 : (∏ k : Fin m, (sgnA k.succ α * sgnA k.succ α)) =
          ∏ k : Fin m, (if qA (α (k, 0)) ≠ qA (α (k, 1)) then (1 : ℝ) else 0) := by
        refine Finset.prod_congr rfl (fun k _ => ?_)
        simp only [sgnA, sgnBool_sq, uOf, Fin.succ_ne_zero, ↓reduceDIte, Fin.pred_succ, qA]
      rw [h1]
      by_cases hα : α ∈ goodA
      · have hall : ∀ k : Fin m, qA (α (k, 0)) ≠ qA (α (k, 1)) := (Finset.mem_filter.mp hα).2
        simp [hα, hall]
      · rw [if_neg hα]
        have hex : ∃ k : Fin m, ¬ (qA (α (k, 0)) ≠ qA (α (k, 1))) := by
          by_contra hall
          push Not at hall
          exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    have hsqB : (∏ k : Fin m, (sgnB k.castSucc β * sgnB k.castSucc β)) =
        if β ∈ goodB then (1 : ℝ) else 0 := by
      have h1 : (∏ k : Fin m, (sgnB k.castSucc β * sgnB k.castSucc β)) =
          ∏ k : Fin m, (if qB (β (k, 0)) ≠ qB (β (k, 1)) then (1 : ℝ) else 0) := by
        refine Finset.prod_congr rfl (fun k _ => ?_)
        simp only [sgnB, sgnBool_sq, vOf, Fin.val_castSucc, k.isLt, ↓reduceDIte, qB]
      rw [h1]
      by_cases hβ : β ∈ goodB
      · have hall : ∀ k : Fin m, qB (β (k, 0)) ≠ qB (β (k, 1)) := (Finset.mem_filter.mp hβ).2
        simp [hβ, hall]
      · rw [if_neg hβ]
        have hex : ∃ k : Fin m, ¬ (qB (β (k, 0)) ≠ qB (β (k, 1))) := by
          by_contra hall
          push Not at hall
          exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hex with ⟨k, hk⟩
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    rw [hs0, ht0, hsqA, hsqB]
    ring
  have hval_eq : val = (((2 * m).choose m : ℕ) : ℝ) ^ 2 *
      (2 * (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
            sgnBool (decide (t ∈ B)) (decide (r ∈ B))) *
           (goodA.card : ℝ) * (goodB.card : ℝ)) := by
    dsimp only [val]
    congr 1
    simp_rw [hprod_rect, Finset.sum_neg_distrib]
    have hsumB : ∀ α : Alpha m s l,
        (∑ β : Beta m t r,
          sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
          sgnBool (decide (t ∈ B)) (decide (r ∈ B)) *
          (if α ∈ goodA then (1 : ℝ) else 0) *
          (if β ∈ goodB then (1 : ℝ) else 0)) =
        (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
         sgnBool (decide (t ∈ B)) (decide (r ∈ B)) *
         (goodB.card : ℝ)) *
        (if α ∈ goodA then (1 : ℝ) else 0) := by
      intro α
      rw [← Finset.mul_sum]
      have hb : (∑ β : Beta m t r, if β ∈ goodB then (1 : ℝ) else 0) = (goodB.card : ℝ) := by
        simp
      rw [hb]; ring
    simp_rw [hsumB]
    rw [← Finset.mul_sum]
    have ha : (∑ α : Alpha m s l, if α ∈ goodA then (1 : ℝ) else 0) = (goodA.card : ℝ) := by
      simp
    rw [ha]; ring
  have hcardA := card_const_split_bijs m hLcard qA
  have hcardB := card_const_split_bijs m hRcard qB
  have hA_int_card :
      ((Finset.univ : Finset (LInt m s l)).filter (fun u => qA u = true)).card =
      (A \ {s, l}).card := by
    have himg : ((Finset.univ : Finset (LInt m s l)).filter (fun u => qA u = true)).image
        Subtype.val = A \ {s, l} := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, qA, decide_eq_true_eq, not_or]
      constructor
      · rintro ⟨⟨v, h1, h2⟩, hv, rfl⟩; exact ⟨hv, h1, h2⟩
      · rintro ⟨hu, h1, h2⟩; exact ⟨⟨u, h1, h2⟩, hu, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hB_int_card :
      ((Finset.univ : Finset (RInt m t r)).filter (fun v => qB v = true)).card =
      (B \ {t, r}).card := by
    have himg : ((Finset.univ : Finset (RInt m t r)).filter (fun v => qB v = true)).image
        Subtype.val = B \ {t, r} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, qB, decide_eq_true_eq, not_or]
      constructor
      · rintro ⟨⟨w, h1, h2⟩, hw, rfl⟩; exact ⟨hw, h1, h2⟩
      · rintro ⟨hv, h1, h2⟩; exact ⟨⟨v, h1, h2⟩, hv, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hA_diff : (s ∈ A ↔ l ∉ A) → (A \ {s, l}).card = A.card - 1 := by
    intro h
    by_cases hs : s ∈ A
    · have hl : l ∉ A := h.mp hs
      have hint : {s, l} ∩ A = {s} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · rfl
          · exact (hl hu).elim
        · rintro rfl; exact ⟨Or.inl rfl, hs⟩
      rw [Finset.card_sdiff, hint, Finset.card_singleton]
    · have hl : l ∈ A := by by_contra hnl; exact hs (h.mpr hnl)
      have hint : {s, l} ∩ A = {l} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hu⟩
          · exact (hs hu).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hl⟩
      rw [Finset.card_sdiff, hint, Finset.card_singleton]
  have hB_diff : (t ∈ B ↔ r ∉ B) → (B \ {t, r}).card = B.card - 1 := by
    intro h
    by_cases ht : t ∈ B
    · have hr : r ∉ B := h.mp ht
      have hint : {t, r} ∩ B = {t} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · rfl
          · exact (hr hv).elim
        · rintro rfl; exact ⟨Or.inl rfl, ht⟩
      rw [Finset.card_sdiff, hint, Finset.card_singleton]
    · have hr : r ∈ B := by by_contra hnr; exact ht (h.mpr hnr)
      have hint : {t, r} ∩ B = {r} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hv⟩
          · exact (ht hv).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hr⟩
      rw [Finset.card_sdiff, hint, Finset.card_singleton]
  have hbal_core : bal →
      val = (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
             sgnBool (decide (t ∈ B)) (decide (r ∈ B))) * (4 : ℝ) ^ m * fcard := by
    rintro ⟨hAc, hBc, hAsl, hBtr⟩
    have hAm : (A \ {s, l}).card = m := by rw [hA_diff hAsl, hAc]; omega
    have hBm : (B \ {t, r}).card = m := by rw [hB_diff hBtr, hBc]; omega
    have hgA : goodA.card = 2 ^ m * (m.factorial * m.factorial) := by
      have h := hcardA; rw [hA_int_card, hAm] at h; simpa [goodA] using h
    have hgB : goodB.card = 2 ^ m * (m.factorial * m.factorial) := by
      have h := hcardB; rw [hB_int_card, hBm] at h; simpa [goodB] using h
    have hfacR : (((2 * m).choose m : ℕ) : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ)) =
        ((2 * m).factorial : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) (choose_mul_fac_sq m)
      simpa [Nat.cast_mul] using h
    have hpow4 : ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m) = (4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [hval_eq, hgA, hgB]
    dsimp only [fcard]
    push_cast
    calc (((2 * m).choose m : ℕ) : ℝ) ^ 2 *
          (2 * (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
                sgnBool (decide (t ∈ B)) (decide (r ∈ B))) *
           (2 ^ m * ((m.factorial : ℝ) * (m.factorial : ℝ))) *
           (2 ^ m * ((m.factorial : ℝ) * (m.factorial : ℝ))))
        = (sgnBool (decide (s ∈ A)) (decide (l ∈ A)) *
           sgnBool (decide (t ∈ B)) (decide (r ∈ B))) *
          ((2 : ℝ) ^ m * (2 ^ m)) *
          (2 * (((((2 * m).choose m : ℕ) : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ))) *
                ((((2 * m).choose m : ℕ) : ℝ) * ((m.factorial : ℝ) * (m.factorial : ℝ))))) := by
          ring
      _ = _ := by rw [hpow4, hfacR]
  refine ⟨?_, ?_, ?_⟩
  · intro hbal hst
    rw [hbal_core hbal]
    have hAsl : s ∈ A ↔ l ∉ A := hbal.2.2.1
    have hBtr : t ∈ B ↔ r ∉ B := hbal.2.2.2
    have hdsl : decide (s ∈ A) ≠ decide (l ∈ A) := by
      by_cases hs : s ∈ A
      · have hl : l ∉ A := hAsl.mp hs; simp [hs, hl]
      · have hl : l ∈ A := by by_contra hnl; exact hs (hAsl.mpr hnl)
        simp [hs, hl]
    have hdtr : decide (t ∈ B) ≠ decide (r ∈ B) := by
      by_cases ht : t ∈ B
      · have hr : r ∉ B := hBtr.mp ht; simp [ht, hr]
      · have hr : r ∈ B := by by_contra hnr; exact ht (hBtr.mpr hnr)
        simp [ht, hr]
    have hdeq : decide (s ∈ A) = decide (t ∈ B) := by
      by_cases hs : s ∈ A
      · have ht : t ∈ B := hst.mp hs; simp [hs, ht]
      · have ht : t ∉ B := fun h => hs (hst.mpr h); simp [hs, ht]
    rw [sgnBool_mul_eq_orient _ _ _ _ hdsl hdtr, if_pos hdeq, one_mul]
  · intro hbal hst
    rw [hbal_core hbal]
    have hAsl : s ∈ A ↔ l ∉ A := hbal.2.2.1
    have hBtr : t ∈ B ↔ r ∉ B := hbal.2.2.2
    have hdsl : decide (s ∈ A) ≠ decide (l ∈ A) := by
      by_cases hs : s ∈ A
      · have hl : l ∉ A := hAsl.mp hs; simp [hs, hl]
      · have hl : l ∈ A := by by_contra hnl; exact hs (hAsl.mpr hnl)
        simp [hs, hl]
    have hdtr : decide (t ∈ B) ≠ decide (r ∈ B) := by
      by_cases ht : t ∈ B
      · have hr : r ∉ B := hBtr.mp ht; simp [ht, hr]
      · have hr : r ∈ B := by by_contra hnr; exact ht (hBtr.mpr hnr)
        simp [ht, hr]
    have hdne : decide (s ∈ A) ≠ decide (t ∈ B) := by
      by_cases hs : s ∈ A <;> by_cases ht : t ∈ B
      · exact (hst ⟨fun _ => ht, fun _ => hs⟩).elim
      · simp [hs, ht]
      · simp [hs, ht]
      · exact (hst ⟨fun h => (hs h).elim, fun h => (ht h).elim⟩).elim
    rw [sgnBool_mul_eq_orient _ _ _ _ hdsl hdtr, if_neg hdne]
    ring
  · intro hnbal
    rw [hval_eq]
    by_cases hAsl : (s ∈ A ↔ l ∉ A)
    · by_cases hBtr : (t ∈ B ↔ r ∉ B)
      · by_cases hAc : A.card = m + 1
        · have hBc_ne : B.card ≠ m + 1 := fun hBc => hnbal ⟨hAc, hBc, hAsl, hBtr⟩
          have hBpos : 1 ≤ B.card := by
            by_cases ht : t ∈ B
            · exact Finset.one_le_card.mpr ⟨t, ht⟩
            · have hr : r ∈ B := by by_contra hnr; exact ht (hBtr.mpr hnr)
              exact Finset.one_le_card.mpr ⟨r, hr⟩
          have hBm_ne : (B \ {t, r}).card ≠ m := by rw [hB_diff hBtr]; omega
          have hgB0 : goodB.card = 0 := by
            have h := hcardB; rw [hB_int_card, if_neg hBm_ne] at h
            exact h
          rw [hgB0]; norm_num
        · have hApos : 1 ≤ A.card := by
            by_cases hs : s ∈ A
            · exact Finset.one_le_card.mpr ⟨s, hs⟩
            · have hl : l ∈ A := by by_contra hnl; exact hs (hAsl.mpr hnl)
              exact Finset.one_le_card.mpr ⟨l, hl⟩
          have hAm_ne : (A \ {s, l}).card ≠ m := by rw [hA_diff hAsl]; omega
          have hgA0 : goodA.card = 0 := by
            have h := hcardA; rw [hA_int_card, if_neg hAm_ne] at h
            exact h
          rw [hgA0]; norm_num
      · have htr_eq : decide (t ∈ B) = decide (r ∈ B) := by
          by_cases ht : t ∈ B <;> by_cases hr : r ∈ B
          · simp [ht, hr]
          · exact (hBtr ⟨fun _ => hr, fun _ => ht⟩).elim
          · exact (hBtr ⟨fun h => (ht h).elim, fun h => (h hr).elim⟩).elim
          · simp [ht, hr]
        have hs0 : sgnBool (decide (t ∈ B)) (decide (r ∈ B)) = 0 := by
          unfold sgnBool; rw [htr_eq]; simp
        rw [hs0]; ring
    · have hsl_eq : decide (s ∈ A) = decide (l ∈ A) := by
        by_cases hs : s ∈ A <;> by_cases hl : l ∈ A
        · simp [hs, hl]
        · exact (hAsl ⟨fun _ => hl, fun _ => hs⟩).elim
        · exact (hAsl ⟨fun h => (hs h).elim, fun h => (h hl).elim⟩).elim
        · simp [hs, hl]
      have hs0 : sgnBool (decide (s ∈ A)) (decide (l ∈ A)) = 0 := by
        unfold sgnBool; rw [hsl_eq]; simp
      rw [hs0]; ring

-- Combine the three lemmas completely outside letI so no Fintype instance crosses letI

private lemma main_combined (m : ℕ) (s l t r : Vm m) (hsl : s ≠ l) (htr : t ≠ r)
    (F : Finset (Finset (Em m)))
    (hFdef : ∀ D : Finset (Em m),
      D ∈ F ↔ D.card = 2 * (2 * m + 1) ∧ ∃ f, IsPathWitness s l t r D f)
    (Y : Finset (Em m) → ℝ)
    (hYdef : ∀ D, (Good s t D → Y D = 1) ∧ (¬ Good s t D → Y D = -1))
    (X : Finset (Em m) → Finset (Em m) → ℝ)
    (hXdef : ∀ D M, X D M = paritySign ((stdInterEm D M).card)) :
    0 < F.card ∧
    (∀ M : Finset (Em m),
      (((2 * m).choose m : ℕ) : ℝ) * |∑ D ∈ F, Y D * X D M| ≤ (2 : ℝ) ^ m * (F.card : ℝ)) ∧
    (∀ A B : Finset (Vm m),
      let bal := A.card = m + 1 ∧ B.card = m + 1 ∧ (s ∈ A ↔ l ∉ A) ∧ (t ∈ B ↔ r ∉ B)
      (bal → (s ∈ A ↔ t ∈ B) →
        (((2 * m).choose m : ℕ) : ℝ) ^ 2 * (∑ D ∈ F, Y D * X D (A ×ˢ B)) = (4 : ℝ) ^ m * (F.card : ℝ)) ∧
      (bal → ¬ (s ∈ A ↔ t ∈ B) →
        (((2 * m).choose m : ℕ) : ℝ) ^ 2 * (∑ D ∈ F, Y D * X D (A ×ˢ B)) = - (4 : ℝ) ^ m * (F.card : ℝ)) ∧
      (¬ bal →
        (((2 * m).choose m : ℕ) : ℝ) ^ 2 * (∑ D ∈ F, Y D * X D (A ×ˢ B)) = 0)) := by
  have hfs := fcard_and_score m s l t r hsl htr F hFdef Y hYdef X hXdef
  have hFcard := hfs.1
  have hscore := hfs.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hFcard]
    exact Nat.mul_pos (Nat.succ_pos 1) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  · intro M
    rw [hscore M, hFcard]
    exact general_parity_bound m s l t r hsl htr M
  · intro A B
    have hrect := rect_exact_eval m s l t r hsl htr A B
    dsimp only at hrect ⊢
    rw [hscore (A ×ˢ B), hFcard]
    exact hrect

-- Glue to the exact posted statement under letI

private lemma main_aux :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∀ m : ℕ,
      let len := 2*m+1
      let n := len+1
      let V := Fin n
      let E := V × V
      ∀ s l t r : V, s ≠ l → t ≠ r →
      let F := Finset.univ.filter (fun D : Finset E =>
        D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
          f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
          ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
           (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
          ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
            (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
            (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
      let good := fun D : Finset E =>
        ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
          (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
      let Y := fun D : Finset E => if good D then (1 : ℝ) else -1
      let X := fun (D M : Finset E) => if (D ∩ M).card % 2 = 0 then (1 : ℝ) else -1
      let Rct := Finset V × Finset V
      let bal := fun (z : Rct) => z.1.card = m+1 ∧ z.2.card = m+1 ∧
        (s ∈ z.1 ↔ l ∉ z.1) ∧ (t ∈ z.2 ↔ r ∉ z.2)
      let orient := fun (z : Rct) => if (s ∈ z.1 ↔ t ∈ z.2) then (1 : ℝ) else -1
      let c : ℝ := ((2*m).choose m : ℕ)
      let score := fun M : Finset E => ∑ D ∈ F, Y D * X D M
      0 < F.card ∧ (∀ M : Finset E, c*|score M| ≤ 2^m*(F.card : ℝ)) ∧
        ∀ z : Rct, c^2*score (z.1 ×ˢ z.2) =
          if bal z then orient z * 4^m*(F.card : ℝ) else 0 := by
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  intro m len n V E s l t r hsl htr F good Y X Rct bal orient c score
  have hFdef : ∀ D : Finset (Em m),
      D ∈ F ↔ D.card = 2 * (2 * m + 1) ∧ ∃ f, IsPathWitness s l t r D f := by
    intro D
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, IsPathWitness, len]
    exact Iff.rfl
  have hYdef : ∀ D : Finset (Em m), (Good s t D → Y D = 1) ∧ (¬ Good s t D → Y D = -1) := by
    intro D
    constructor
    · intro h; dsimp only [Y]; exact if_pos h
    · intro h; dsimp only [Y]; exact if_neg h
  have hXdef : ∀ D M : Finset (Em m), X D M = paritySign ((stdInterEm D M).card) := by
    intro D M
    have hinter : D ∩ M = stdInterEm D M := by
      ext e; rw [Finset.mem_inter, mem_stdInterEm]
    dsimp only [X]; unfold paritySign
    rw [hinter]
    by_cases h : (stdInterEm D M).card % 2 = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hmc := main_combined m s l t r hsl htr F hFdef Y hYdef X hXdef
  refine ⟨hmc.1, hmc.2.1, ?_⟩
  rintro ⟨A, B⟩
  have hrect := hmc.2.2 A B
  dsimp only at hrect
  by_cases hb : bal (A, B)
  · rw [if_pos hb]
    by_cases ho : (s ∈ A ↔ t ∈ B)
    · dsimp only [orient]
      rw [if_pos ho, one_mul]
      exact hrect.1 hb ho
    · dsimp only [orient]
      rw [if_neg ho, neg_one_mul]
      exact hrect.2.1 hb ho
  · rw [if_neg hb]
    exact hrect.2.2 hb

end PEqualNP.Outside.L_lib_3028_aux

theorem PEqualNP.Outside.L_lib_3028 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  let Y := fun D : Finset E => if good D then (1 : ℝ) else -1
  let X := fun (D M : Finset E) => if (D ∩ M).card % 2 = 0 then (1 : ℝ) else -1
  let Rct := Finset V × Finset V
  let bal := fun (z : Rct) => z.1.card = m+1 ∧ z.2.card = m+1 ∧
    (s ∈ z.1 ↔ l ∉ z.1) ∧ (t ∈ z.2 ↔ r ∉ z.2)
  let orient := fun (z : Rct) => if (s ∈ z.1 ↔ t ∈ z.2) then (1 : ℝ) else -1
  let c : ℝ := ((2*m).choose m : ℕ)
  let score := fun M : Finset E => ∑ D ∈ F, Y D * X D M
  0 < F.card ∧ (∀ M : Finset E, c*|score M| ≤ 2^m*(F.card : ℝ)) ∧
    ∀ z : Rct, c^2*score (z.1 ×ˢ z.2) =
      if bal z then orient z * 4^m*(F.card : ℝ) else 0 :=
  PEqualNP.Outside.L_lib_3028_aux.main_aux
