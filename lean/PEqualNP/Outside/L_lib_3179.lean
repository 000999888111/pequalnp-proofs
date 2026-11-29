import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3179

open Polynomial

section PolyPart

lemma coeff_one_add_X_pow {R : Type} [CommSemiring R] (n k : Nat) :
    ((1 + (X : R[X])) ^ n).coeff k = (n.choose k : R) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add]
    cases k with
    | zero => simp [coeff_mul_X_zero, ih 0]
    | succ k =>
      simp only [coeff_mul_X, Nat.choose_succ_succ, Nat.cast_add, ih (k + 1), ih k, add_comm]

lemma one_add_X_pow_prime_pow (p : Nat) [Fact p.Prime] (e : Nat) :
    (1 + (X : (ZMod p)[X])) ^ (p ^ e) = 1 + (X : (ZMod p)[X]) ^ (p ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul]

lemma coeff_one_add_X_pow_Q_pow {R : Type} [CommSemiring R] (Q : Nat) (hQ : 0 < Q) (q : Nat) :
    ((1 + (X : R[X]) ^ Q) ^ q).coeff 0 = 1 ∧
    ∀ j : Nat, 0 < j → j < Q → ((1 + (X : R[X]) ^ Q) ^ q).coeff j = 0 := by
  induction q with
  | zero =>
    refine ⟨by simp, fun j hj _ => by rw [pow_zero, coeff_one, if_neg (Nat.ne_of_gt hj)]⟩
  | succ q ih =>
    rw [pow_succ, mul_add, mul_one]
    constructor
    · rw [coeff_add, ih.1, coeff_mul_X_pow', if_neg (by omega), add_zero]
    · intro j hj1 hj2
      rw [coeff_add, ih.2 j hj1 hj2, coeff_mul_X_pow', if_neg (by omega), add_zero]

lemma choose_mod_prime_pow (p : Nat) [Fact p.Prime] (e : Nat) (N k : Nat) (hk : k < p ^ e) :
    ((N % (p ^ e)).choose k : ZMod p) = (N.choose k : ZMod p) := by
  set Q := p ^ e
  have hQ : 0 < Q := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  have hdiv : N = N % Q + Q * (N / Q) := by
    have := Nat.mod_add_div N Q; omega
  rw [← coeff_one_add_X_pow (R := ZMod p) (N % Q) k, ← coeff_one_add_X_pow (R := ZMod p) N k]
  conv_rhs => rw [hdiv, pow_add, pow_mul, one_add_X_pow_prime_pow]
  rw [coeff_mul]
  have h0 := coeff_one_add_X_pow_Q_pow (R := ZMod p) Q hQ (N / Q)
  rw [Finset.sum_eq_single (k, 0)]
  · rw [h0.1, mul_one]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = k := Finset.mem_antidiagonal.mp hab
    have hb_pos : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      have : a = k := by omega
      exact hne (Prod.ext ‹a = k› ‹b = 0›)
    rw [h0.2 b hb_pos (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero k)) hnot

lemma X_dvd_one_add_X_pow_sub_one {R : Type} [CommRing R] (w : Nat) :
    (X : R[X]) ∣ (1 + (X : R[X])) ^ w - 1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(1 + X) * q + 1, ?_⟩
    calc (1 + (X : R[X])) ^ (w + 1) - 1
        = (1 + X) * ((1 + X) ^ w - 1) + X := by rw [pow_succ]; ring
      _ = (1 + X) * (X * q) + X := by rw [hq]
      _ = X * ((1 + X) * q + 1) := by ring

lemma prod_X_dvd_coeff_zero {R : Type} [CommRing R] {α : Type} (s : Finset α)
    (w : α → Nat) (k : Nat) (hk : k < s.card) :
    (∏ j ∈ s, ((1 + (X : R[X])) ^ (w j) - 1)).coeff k = 0 := by
  have hdvd : (X : R[X]) ^ s.card ∣ ∏ j ∈ s, ((1 + (X : R[X])) ^ (w j) - 1) := by
    have heach : ∀ j ∈ s, (X : R[X]) ∣ (1 + (X : R[X])) ^ (w j) - 1 :=
      fun j _ => X_dvd_one_add_X_pow_sub_one (w j)
    have hprod := Finset.prod_dvd_prod_of_dvd (fun _ => (X : R[X])) (fun j => (1 + (X : R[X])) ^ (w j) - 1) heach
    simpa [Finset.prod_const] using hprod
  rcases hdvd with ⟨g, hg⟩
  rw [hg, mul_comm, coeff_mul_X_pow', if_neg (by omega)]

lemma choose_sum_filter_expand (p : Nat) [Fact p.Prime] {m : Nat}
    (L R : Fin m → Prop) [DecidablePred L] [DecidablePred R] (w : Fin m → Nat) (k : Nat) :
    (((Finset.univ.filter (fun j : Fin m => L j ∧ R j)).sum w).choose k : ZMod p) =
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ k),
      (∏ j ∈ S, (if L j then (1 : ZMod p) else 0)) *
      (∏ j ∈ S, (if R j then (1 : ZMod p) else 0)) *
      (∏ j ∈ S, ((1 + (X : (ZMod p)[X])) ^ (w j) - 1)).coeff k := by
  rw [← coeff_one_add_X_pow (R := ZMod p)]
  let a : Fin m → ZMod p := fun j => if L j then 1 else 0
  let b : Fin m → ZMod p := fun j => if R j then 1 else 0
  have hpoly : (1 + (X : (ZMod p)[X])) ^ ((Finset.univ.filter (fun j : Fin m => L j ∧ R j)).sum w) =
      ∏ j : Fin m, (C (a j * b j) * ((1 + (X : (ZMod p)[X])) ^ (w j) - 1) + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m)) (fun j => L j ∧ R j)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin m => L j ∧ R j),
        (C (a j * b j) * ((1 + (X : (ZMod p)[X])) ^ (w j) - 1) + 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => L j ∧ R j), (1 + (X : (ZMod p)[X])) ^ (w j) := by
      apply Finset.prod_congr rfl; intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hL, hR⟩
      simp [a, b, hL, hR]
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (L j ∧ R j)),
        (C (a j * b j) * ((1 + (X : (ZMod p)[X])) ^ (w j) - 1) + 1) = 1 := by
      apply Finset.prod_eq_one; intro j hj
      have hnot := (Finset.mem_filter.mp hj).2
      have hab : a j * b j = 0 := by
        dsimp [a, b]
        by_cases hL : L j
        · have hR : ¬ R j := fun hR => hnot ⟨hL, hR⟩
          simp [hL, hR]
        · simp [hL]
      rw [hab, map_zero, zero_mul, zero_add]
    rw [h1, h2, mul_one]
  rw [hpoly, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  have hcoeff_sum : ∀ (t : Finset (Finset (Fin m))) (g : Finset (Fin m) → (ZMod p)[X]),
      (∑ S ∈ t, g S).coeff k = ∑ S ∈ t, (g S).coeff k := fun t g =>
    map_sum (Polynomial.lcoeff (ZMod p) k) g t
  rw [hcoeff_sum]
  have hpows : (Finset.univ : Finset (Fin m)).powerset = (Finset.univ : Finset (Finset (Fin m))) := by
    ext S; simp
  rw [hpows]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin m))) (fun S => S.card ≤ k)]
  have hzero : ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => ¬ S.card ≤ k),
      (∏ j ∈ S, (C (a j * b j) * ((1 + (X : (ZMod p)[X])) ^ (w j) - 1))).coeff k = 0 := by
    apply Finset.sum_eq_zero; intro S hS
    have hlt : k < S.card := Nat.lt_of_not_le (Finset.mem_filter.mp hS).2
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, prod_X_dvd_coeff_zero S w k hlt, mul_zero]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro S _
  rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, Finset.prod_mul_distrib]

lemma triangular_basis (p : Nat) [Fact p.Prime] (Q : Nat) (g : Fin Q → ZMod p) :
    ∃ c : Fin Q → ZMod p, ∀ r : Fin Q, g r = ∑ k : Fin Q, c k * (r.1.choose k.1 : ZMod p) := by
  have hind : ∀ t : Nat, t ≤ Q →
      ∃ c : Fin Q → ZMod p, ∀ r : Fin Q, r.1 < t →
        g r = ∑ k : Fin Q, if k.1 < t then c k * (r.1.choose k.1 : ZMod p) else 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => 0, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨c, hc⟩ := ih (by omega)
      let tF : Fin Q := ⟨t, by omega⟩
      let val : ZMod p := g tF - ∑ k : Fin Q, if k.1 < t then c k * (t.choose k.1 : ZMod p) else 0
      let c' : Fin Q → ZMod p := fun k => if k.1 = t then val else c k
      refine ⟨c', fun r hr => ?_⟩
      by_cases hrt : r.1 < t
      · rw [hc r hrt]
        apply Finset.sum_congr rfl; intro k _
        by_cases hkt : k.1 < t
        · have hkt1 : k.1 < t + 1 := by omega
          have hkne : k.1 ≠ t := by omega
          simp [c', hkt, hkt1, hkne]
        · by_cases hkeq : k.1 = t
          · have hkt1 : k.1 < t + 1 := by omega
            have hch0 : r.1.choose k.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hkt, hkt1, hch0]
          · have hnot1 : ¬ k.1 < t + 1 := by omega
            simp [hkt, hnot1]
      · have hreq : r.1 = t := by omega
        have hrF : r = tF := Fin.ext hreq
        rw [hrF]
        have hsplit : ∑ k : Fin Q, (if k.1 < t + 1 then c' k * (tF.1.choose k.1 : ZMod p) else 0) =
            (∑ k : Fin Q, if k.1 < t then c k * (t.choose k.1 : ZMod p) else 0) + val := by
          have h1 : ∀ k : Fin Q,
              (if k.1 < t + 1 then c' k * (tF.1.choose k.1 : ZMod p) else 0) =
              (if k.1 < t then c k * (t.choose k.1 : ZMod p) else 0) + (if k = tF then val else 0) := by
            intro k
            by_cases hkt : k.1 < t
            · have hkt1 : k.1 < t + 1 := by omega
              have hkne : k.1 ≠ t := by omega
              have hkneF : k ≠ tF := fun h => hkne (congrArg Fin.val h)
              simp [c', hkt, hkt1, hkne, hkneF, tF]
            · by_cases hkeq : k.1 = t
              · have hkt1 : k.1 < t + 1 := by omega
                have hkeqF : k = tF := Fin.ext hkeq
                simp [c', hkt, hkt1, hkeq, hkeqF, tF]
              · have hnot1 : ¬ k.1 < t + 1 := by omega
                have hkneF : k ≠ tF := fun h => hkeq (congrArg Fin.val h)
                simp [hkt, hnot1, hkneF]
          rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ tF)]
        rw [hsplit]; dsimp [val]; ring
  obtain ⟨c, hc⟩ := hind Q le_rfl
  refine ⟨c, fun r => ?_⟩
  rw [hc r r.2]
  apply Finset.sum_congr rfl; intro k _
  rw [if_pos k.2]

end PolyPart

section RankMatching

lemma disjoint_matrix_injective (p : Nat) [Fact p.Prime] (d : Nat) :
    let U := Finset (Fin d)
    let D : U → U → ZMod p := fun X Y => if (X ∩ Y).Nonempty then 0 else 1
    ∀ c : U → ZMod p, (∀ Y : U, ∑ X : U, c X * D X Y = 0) → ∀ X : U, c X = 0 := by
  intro U D c hc
  have hind : ∀ s : Nat, ∀ X : U, X.card = s → c X = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro X hXcard
      have hY := hc Xᶜ
      have hterm : ∀ X' : U, c X' * D X' Xᶜ = if X' = X then c X else 0 := by
        intro X'
        by_cases hsub : X' ⊆ X
        · have hdisj : ¬ (X' ∩ Xᶜ).Nonempty := by
            rintro ⟨a, ha⟩
            rw [Finset.mem_inter, Finset.mem_compl] at ha
            exact ha.2 (hsub ha.1)
          have hD1 : D X' Xᶜ = 1 := by dsimp [D]; rw [if_neg hdisj]
          by_cases heq : X' = X
          · subst heq; rw [if_pos rfl, hD1, mul_one]
          · rw [if_neg heq, hD1, mul_one]
            have hlt : X'.card < s := by
              rw [← hXcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
            exact ih X'.card hlt X' rfl
        · have hne : X' ≠ X := fun h => hsub (h ▸ Finset.Subset.rfl)
          have hne_inter : (X' ∩ Xᶜ).Nonempty := by
            obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hsub
            exact ⟨a, Finset.mem_inter.mpr ⟨ha1, Finset.mem_compl.mpr ha2⟩⟩
          have hD0 : D X' Xᶜ = 0 := by dsimp [D]; rw [if_pos hne_inter]
          rw [if_neg hne, hD0, mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos rfl] at hY
      exact hY
  intro X; exact hind X.card X rfl

lemma matching_of_factored_diff (p : Nat) [Fact p.Prime] (d : Nat) {I : Type} [Fintype I]
    (A : Finset (Fin d) → I → ZMod p) (B : I → Finset (Fin d) → ZMod p) :
    let U := Finset (Fin d)
    let D : U → U → ZMod p := fun X Y => if (X ∩ Y).Nonempty then 0 else 1
    let E : U → U → ZMod p := fun X Y => (∑ α : I, A X α * B α Y) - D X Y
    ∃ X Y : Fin (2 ^ d - Fintype.card I) ↪ U, ∀ t, E (X t) (Y t) ≠ 0 := by
  classical
  let U := Finset (Fin d)
  let D : U → U → ZMod p := fun X Y => if (X ∩ Y).Nonempty then 0 else 1
  let E : U → U → ZMod p := fun X Y => (∑ α : I, A X α * B α Y) - D X Y
  let r := 2 ^ d - Fintype.card I
  by_cases hr0 : r = 0
  · refine ⟨⟨fun t => absurd t.2 (by omega), fun t1 => absurd t1.2 (by omega)⟩,
      ⟨fun t => absurd t.2 (by omega), fun t1 => absurd t1.2 (by omega)⟩,
      fun t => absurd t.2 (by omega)⟩
  · let T_A : (U → ZMod p) →ₗ[ZMod p] (I → ZMod p) :=
      { toFun := fun c α => ∑ X : U, c X * A X α
        map_add' := fun c1 c2 => by funext α; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k c => by funext α; simp [mul_assoc, Finset.mul_sum] }
    let T_E : (U → ZMod p) →ₗ[ZMod p] (U → ZMod p) :=
      { toFun := fun c Y => ∑ X : U, c X * E X Y
        map_add' := fun c1 c2 => by funext Y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k c => by funext Y; simp [mul_assoc, Finset.mul_sum] }
    have hcardU : Fintype.card U = 2 ^ d := by
      dsimp [U]; rw [Fintype.card_finset, Fintype.card_fin]
    have hker_dim : r ≤ Module.finrank (ZMod p) (LinearMap.ker T_A) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker T_A
      rw [Module.finrank_pi, hcardU] at hrn
      have hrng : Module.finrank (ZMod p) (LinearMap.range T_A) ≤ Fintype.card I := by
        calc Module.finrank (ZMod p) (LinearMap.range T_A)
            ≤ Module.finrank (ZMod p) (I → ZMod p) := Submodule.finrank_le _
          _ = Fintype.card I := Module.finrank_pi (ZMod p)
      dsimp [r]; omega
    have hinj_on_ker : ∀ c ∈ LinearMap.ker T_A, T_E c = 0 → c = 0 := by
      intro c hc hEc
      funext X
      apply disjoint_matrix_injective p d c
      intro Y
      have hEY : ∑ X' : U, c X' * E X' Y = 0 := congrFun hEc Y
      have hMY : ∑ X' : U, c X' * (∑ α : I, A X' α * B α Y) = 0 := by
        calc ∑ X' : U, c X' * (∑ α : I, A X' α * B α Y)
            = ∑ α : I, (∑ X' : U, c X' * A X' α) * B α Y := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                congr 1; funext α; congr 1; funext X'; ring
          _ = ∑ α : I, 0 * B α Y := by
                congr 1; funext α
                have hα : T_A c α = 0 := congrFun (LinearMap.mem_ker.mp hc) α
                dsimp [T_A] at hα
                rw [hα]
          _ = 0 := by simp
      have hdiff : ∑ X' : U, c X' * E X' Y =
          (∑ X' : U, c X' * (∑ α : I, A X' α * B α Y)) - ∑ X' : U, c X' * D X' Y := by
        dsimp [E]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hdiff, hMY, zero_sub] at hEY
      exact neg_eq_zero.mp hEY
    have hrange_dim : r ≤ Module.finrank (ZMod p) (LinearMap.range T_E) := by
      have hker_inter : LinearMap.ker (T_E.domRestrict (LinearMap.ker T_A)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro ⟨c, hc⟩ hmem
        exact Subtype.ext (hinj_on_ker c hc (LinearMap.mem_ker.mp hmem))
      have hrn := LinearMap.finrank_range_add_finrank_ker (T_E.domRestrict (LinearMap.ker T_A))
      rw [hker_inter, finrank_bot, add_zero] at hrn
      have hsub : LinearMap.range (T_E.domRestrict (LinearMap.ker T_A)) ≤ LinearMap.range T_E := by
        rintro _ ⟨⟨c, _⟩, rfl⟩; exact ⟨c, rfl⟩
      calc r ≤ Module.finrank (ZMod p) (LinearMap.ker T_A) := hker_dim
        _ = Module.finrank (ZMod p) (LinearMap.range (T_E.domRestrict (LinearMap.ker T_A))) := hrn.symm
        _ ≤ Module.finrank (ZMod p) (LinearMap.range T_E) := Submodule.finrank_mono hsub
    have hspan_rows : LinearMap.range T_E = Submodule.span (ZMod p) (Set.range E) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have heq : T_E c = ∑ X : U, c X • E X := by
          funext Y; simp [T_E]
        rw [heq]
        exact Submodule.sum_mem _ fun X _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨X, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨X, rfl⟩
        refine ⟨fun X' => if X' = X then 1 else 0, ?_⟩
        funext Y; simp [T_E]
    obtain ⟨Srow, hSrow_sub, hSrow_span, hSrow_li⟩ :=
      exists_linearIndependent (ZMod p) (Set.range E)
    have hSrow_card : r ≤ Srow.toFinset.card := by
      have hfr : Module.finrank (ZMod p) (Submodule.span (ZMod p) Srow) = Srow.toFinset.card := by
        rw [finrank_span_set_eq_card hSrow_li, Set.toFinset_card]
      rw [hSrow_span, ← hspan_rows] at hfr
      omega
    obtain ⟨Ssub, hSsub_sub, hSsub_card⟩ := Finset.exists_subset_card_eq hSrow_card
    let eRow : Fin r ≃ ↥Ssub := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSsub_card])).symm
    have hexX : ∀ t : Fin r, ∃ x : U, E x = (eRow t).1 := fun t => hSrow_sub (Set.mem_toFinset.mp (hSsub_sub (eRow t).2))
    let Xfun : Fin r → U := fun t => Classical.choose (hexX t)
    have hXfun_eq : ∀ t : Fin r, E (Xfun t) = (eRow t).1 := fun t => Classical.choose_spec (hexX t)
    have hXfun_inj : Function.Injective Xfun := by
      intro t1 t2 heq
      have h1 : (eRow t1).1 = (eRow t2).1 := by rw [← hXfun_eq t1, ← hXfun_eq t2, heq]
      exact eRow.injective (Subtype.ext h1)
    have hX_li : LinearIndependent (ZMod p) (fun t : Fin r => E (Xfun t)) := by
      have hli_sub : LinearIndependent (ZMod p) (fun x : ↥Ssub => (x : U → ZMod p)) :=
        hSrow_li.comp (fun x : ↥Ssub => ⟨x.1, Set.mem_toFinset.mp (hSsub_sub x.2)⟩)
          (fun a b h => Subtype.ext (congrArg (fun z : ↥Srow => z.1) h))
      have hcomp := hli_sub.comp eRow eRow.injective
      convert hcomp using 1
      funext t; exact hXfun_eq t
    let Mrow : (Fin r → ZMod p) →ₗ[ZMod p] (U → ZMod p) :=
      { toFun := fun v Y => ∑ t : Fin r, v t * E (Xfun t) Y
        map_add' := fun v1 v2 => by funext Y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k v => by funext Y; simp [mul_assoc, Finset.mul_sum] }
    have hMrow_inj : Function.Injective Mrow := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hsum0 : ∑ t : Fin r, v t • E (Xfun t) = 0 := by
        funext Y; simpa [Mrow] using congrFun (LinearMap.mem_ker.mp hv) Y
      funext t
      exact Fintype.linearIndependent_iff.mp hX_li v hsum0 t
    let Mcol : (U → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
      { toFun := fun w t => ∑ Y : U, w Y * E (Xfun t) Y
        map_add' := fun w1 w2 => by funext t; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k w => by funext t; simp [mul_assoc, Finset.mul_sum] }
    have hMcol_surj : LinearMap.range Mcol = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi, Fintype.card_fin]
      by_contra hne
      have hlt : Module.finrank (ZMod p) (LinearMap.range Mcol) < r :=
        lt_of_le_of_ne (by
          calc Module.finrank (ZMod p) (LinearMap.range Mcol)
              ≤ Module.finrank (ZMod p) (Fin r → ZMod p) := Submodule.finrank_le _
            _ = r := by rw [Module.finrank_pi, Fintype.card_fin]) hne
      let dualMap : (Fin r → ZMod p) →ₗ[ZMod p] (LinearMap.range Mcol →ₗ[ZMod p] ZMod p) :=
        { toFun := fun v =>
            { toFun := fun u => ∑ t : Fin r, v t * u.1 t
              map_add' := fun u1 u2 => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun k u => by simp [Finset.mul_sum, mul_left_comm] }
          map_add' := fun v1 v2 => by ext u; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun k v => by ext u; simp [Finset.mul_sum, mul_assoc] }
      have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker dualMap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker dualMap
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        have hrng : Module.finrank (ZMod p) (LinearMap.range dualMap) ≤
            Module.finrank (ZMod p) (LinearMap.range Mcol) := by
          calc Module.finrank (ZMod p) (LinearMap.range dualMap)
              ≤ Module.finrank (ZMod p) (LinearMap.range Mcol →ₗ[ZMod p] ZMod p) := Submodule.finrank_le _
            _ = Module.finrank (ZMod p) (LinearMap.range Mcol) := Subspace.dual_finrank_eq
        omega
      have hker_ne : LinearMap.ker dualMap ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hMrow0 : Mrow v = 0 := by
        funext Y
        have hcolY : (fun t => E (Xfun t) Y) ∈ LinearMap.range Mcol := by
          refine ⟨fun Y' => if Y' = Y then 1 else 0, ?_⟩
          funext t; simp [Mcol]
        have hzero := congrArg (fun f => f ⟨fun t => E (Xfun t) Y, hcolY⟩) (LinearMap.mem_ker.mp hv_mem)
        simpa [dualMap, Mrow] using hzero
      exact hv_ne (hMrow_inj (by rw [hMrow0, map_zero]))
    have hspan_cols : Submodule.span (ZMod p) (Set.range (fun Y : U => fun t : Fin r => E (Xfun t) Y)) = ⊤ := by
      rw [← hMcol_surj]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨Y, rfl⟩
        refine ⟨fun Y' => if Y' = Y then 1 else 0, ?_⟩
        funext t; simp [Mcol]
      · rintro _ ⟨w, rfl⟩
        have heq : Mcol w = ∑ Y : U, w Y • (fun t : Fin r => E (Xfun t) Y) := by
          funext t; simp [Mcol]
        rw [heq]
        exact Submodule.sum_mem _ fun Y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, rfl⟩)
    obtain ⟨Scol, hScol_sub, hScol_span, hScol_li⟩ :=
      exists_linearIndependent (ZMod p) (Set.range (fun Y : U => fun t : Fin r => E (Xfun t) Y))
    have hScol_card : Scol.toFinset.card = r := by
      have hfr : Module.finrank (ZMod p) (Submodule.span (ZMod p) Scol) = Scol.toFinset.card := by
        rw [finrank_span_set_eq_card hScol_li, Set.toFinset_card]
      rw [hScol_span, hspan_cols, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfr
      exact hfr.symm
    let eCol : Fin r ≃ ↥Scol.toFinset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScol_card])).symm
    have hexY : ∀ j : Fin r, ∃ y : U, (fun t : Fin r => E (Xfun t) y) = (eCol j).1 :=
      fun j => hScol_sub (Set.mem_toFinset.mp (eCol j).2)
    let Yfun : Fin r → U := fun j => Classical.choose (hexY j)
    have hYfun_eq : ∀ j : Fin r, (fun t : Fin r => E (Xfun t) (Yfun j)) = (eCol j).1 :=
      fun j => Classical.choose_spec (hexY j)
    have hYfun_inj : Function.Injective Yfun := by
      intro j1 j2 heq
      have h1 : (eCol j1).1 = (eCol j2).1 := by rw [← hYfun_eq j1, ← hYfun_eq j2, heq]
      exact eCol.injective (Subtype.ext h1)
    let Pmat : Matrix (Fin r) (Fin r) (ZMod p) := fun i j => E (Xfun i) (Yfun j)
    have hPmat_li : LinearIndependent (ZMod p) (fun j : Fin r => fun i : Fin r => Pmat i j) := by
      have hli_sub : LinearIndependent (ZMod p) (fun x : ↥Scol.toFinset => (x : Fin r → ZMod p)) :=
        hScol_li.comp (fun x : ↥Scol.toFinset => ⟨x.1, Set.mem_toFinset.mp x.2⟩)
          (fun a b h => Subtype.ext (congrArg (fun z : ↥Scol => z.1) h))
      have hcomp := hli_sub.comp eCol eCol.injective
      convert hcomp using 1
      funext j; exact hYfun_eq j
    have hdet_ne : Pmat.det ≠ 0 := by
      intro hdet0
      have hlin := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      obtain ⟨v, hv_ne, hv0⟩ := hlin
      have hsum0 : ∑ j : Fin r, v j • (fun i : Fin r => Pmat i j) = 0 := by
        funext i
        rw [Finset.sum_apply, Pi.zero_apply]
        have hi := congrFun hv0 i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        rw [← hi]
        apply Finset.sum_congr rfl; intro j _
        rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      apply hv_ne
      funext j
      exact Fintype.linearIndependent_iff.mp hPmat_li v hsum0 j
    rw [Matrix.det_apply] at hdet_ne
    have hex_perm : ∃ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ) • (∏ j : Fin r, Pmat (σ j) j) ≠ 0 := by
      by_contra hall
      apply hdet_ne
      apply Finset.sum_eq_zero
      intro σ _
      by_contra hne
      exact hall ⟨σ, hne⟩
    obtain ⟨σ, hσ⟩ := hex_perm
    have hprod_ne : ∏ j : Fin r, Pmat (σ j) j ≠ 0 := fun h0 => hσ (by rw [h0, smul_zero])
    have heach_ne : ∀ j : Fin r, E (Xfun (σ j)) (Yfun j) ≠ 0 := by
      intro j h0
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    refine ⟨⟨fun t => Xfun (σ t), hXfun_inj.comp σ.injective⟩, ⟨Yfun, hYfun_inj⟩, heach_ne⟩

end RankMatching

section UpperBound

lemma incl_excl_zmod (Q : Nat) (hQ : 2 ≤ Q) {α : Type} [DecidableEq α] (A : Finset α) :
    (((∑ T ∈ A.powerset.filter (fun T => T.Nonempty),
        (if T.card % 2 = 1 then 1 else Q - 1 : Nat)) : Nat) : ZMod Q) =
    if A.Nonempty then 1 else 0 := by
  haveI : NeZero Q := ⟨by omega⟩
  have hterm : ∀ T : Finset α,
      ((if T.card % 2 = 1 then 1 else Q - 1 : Nat) : ZMod Q) = -((-1 : ZMod Q) ^ T.card) := by
    intro T
    by_cases hodd : T.card % 2 = 1
    · rw [if_pos hodd, Nat.cast_one]
      have : (-1 : ZMod Q) ^ T.card = -1 := by
        rw [← Nat.div_add_mod T.card 2, hodd, pow_add, pow_mul]
        simp
      rw [this, neg_neg]
    · rw [if_neg hodd]
      have hev : T.card % 2 = 0 := by omega
      have h1 : (-1 : ZMod Q) ^ T.card = 1 := by
        rw [← Nat.div_add_mod T.card 2, hev, pow_add, pow_mul]
        simp
      rw [h1]
      have hsub : ((Q - 1 : Nat) : ZMod Q) = -1 := by
        have hadd : (Q - 1) + 1 = Q := by omega
        have hcast : ((Q - 1 : Nat) : ZMod Q) + 1 = 0 := by
          have := congrArg (fun n : Nat => (n : ZMod Q)) hadd
          simpa using this
        exact eq_neg_of_add_eq_zero_left hcast
      exact hsub
  rw [Nat.cast_sum]
  simp_rw [hterm, Finset.sum_neg_distrib]
  by_cases hA : A.Nonempty
  · rw [if_pos hA]
    have hsplit : ∑ T ∈ A.powerset, (-1 : ZMod Q) ^ T.card =
        (-1 : ZMod Q) ^ (∅ : Finset α).card +
        ∑ T ∈ A.powerset.filter (fun T => T.Nonempty), (-1 : ZMod Q) ^ T.card := by
      have h1 := Finset.sum_filter_add_sum_filter_not A.powerset (fun T => T.Nonempty)
        (fun T => (-1 : ZMod Q) ^ T.card)
      have hemp : A.powerset.filter (fun T => ¬ T.Nonempty) = {∅} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.not_nonempty_iff_eq_empty]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
      rw [hemp, Finset.sum_singleton] at h1
      rw [← h1, add_comm]
    have hbinom : ∑ T ∈ A.powerset, (-1 : ZMod Q) ^ T.card = 0 := by
      have hprod : ∏ _a ∈ A, ((-1 : ZMod Q) + (1 : ZMod Q)) =
          ∑ T ∈ A.powerset, (∏ _a ∈ T, (-1 : ZMod Q)) * (∏ _a ∈ A \ T, (1 : ZMod Q)) :=
        Finset.prod_add (fun _ => (-1 : ZMod Q)) (fun _ => (1 : ZMod Q)) A
      simp only [neg_add_cancel, Finset.prod_const_one, mul_one, Finset.prod_const] at hprod
      rw [zero_pow (Finset.card_pos.mpr hA).ne'] at hprod
      exact hprod.symm
    rw [hbinom, Finset.card_empty, pow_zero] at hsplit
    have hneg1 : ∑ T ∈ A.powerset.filter (fun T => T.Nonempty), (-1 : ZMod Q) ^ T.card = -1 :=
      eq_neg_of_add_eq_zero_right hsplit.symm
    rw [hneg1, neg_neg]
  · rw [if_neg hA]
    have hAemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAemp
    have hf : (∅ : Finset α).powerset.filter (fun T => T.Nonempty) = ∅ := by
      ext T; simp
    rw [hf, Finset.sum_empty, neg_zero]

end UpperBound

lemma main_part1 (p h d : Nat) (e : Fin h → Nat) (hp : p.Prime) (he : ∀ i, 0 < e i)
    (m : Fin h → Nat) (f : Finset (Fin d) → Finset (Fin d) → Bool)
    (hmod : ∃ (L R : ∀ i, Fin (m i) → Finset (Fin d) → Prop) (w : ∀ i, Fin (m i) → Nat)
      (decode : (Fin h → Nat) → Bool),
      ∀ X Y, f X Y = decode (fun i =>
        (by classical exact (Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % (p ^ e i))) :
    let B := Finset.univ.prod (fun i => (Finset.range (p ^ e i)).sum (fun j => (m i).choose j))
    ∃ X Y : Fin (2 ^ d - B) ↪ Finset (Fin d),
      ∀ t, f (X t) (Y t) ≠ (by classical exact decide ((X t ∩ Y t).Nonempty)) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  rcases hmod with ⟨L, R, w, decode, hdec⟩
  let Q : Fin h → Nat := fun i => p ^ e i
  have hQpos : ∀ i, 0 < Q i := fun i => Nat.one_le_pow (e i) p hp.pos
  let SubI : Fin h → Type := fun i => {S : Finset (Fin (m i)) // S.card < Q i}
  let I : Type := ∀ i : Fin h, SubI i
  have hcard_SubI : ∀ i : Fin h, Fintype.card (SubI i) = (Finset.range (Q i)).sum (fun j => (m i).choose j) := by
    intro i
    have h1 : Fintype.card (SubI i) = ((Finset.univ : Finset (Finset (Fin (m i)))).filter (fun S => S.card < Q i)).card :=
      Fintype.card_subtype _
    rw [h1]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Finset.card)
      (s := (Finset.univ : Finset (Finset (Fin (m i)))).filter (fun S => S.card < Q i))
      (t := Finset.range (Q i))
      (fun S hS => Finset.mem_range.mpr (Finset.mem_filter.mp hS).2)
    rw [hpart]
    apply Finset.sum_congr rfl; intro j hj
    have hjlt : j < Q i := Finset.mem_range.mp hj
    have hfeq : ((Finset.univ : Finset (Finset (Fin (m i)))).filter (fun S => S.card < Q i)).filter
        (fun S => S.card = j) = (Finset.univ : Finset (Fin (m i))).powersetCard j := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hjlt, h⟩⟩
    rw [hfeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcardI : Fintype.card I = Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j)) := by
    dsimp [I]; rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => hcard_SubI i
  have hcoord : ∀ (i : Fin h) (r0 : Fin (Q i)),
      ∃ coeff : SubI i → ZMod p,
        ∀ X Y : Finset (Fin d),
          (if ((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i = r0.1 then (1 : ZMod p) else 0) =
          ∑ S : SubI i, coeff S *
            (∏ j ∈ S.1, if L i j X then (1 : ZMod p) else 0) *
            (∏ j ∈ S.1, if R i j Y then (1 : ZMod p) else 0) := by
    intro i r0
    obtain ⟨c, hc⟩ := triangular_basis p (Q i) (fun r : Fin (Q i) => if r = r0 then 1 else 0)
    let coeff : SubI i → ZMod p := fun S =>
      ∑ k : Fin (Q i), if S.1.card ≤ k.1 then
        c k * (∏ j ∈ S.1, ((1 + (Polynomial.X : (ZMod p)[X])) ^ (w i j) - 1)).coeff k.1
      else 0
    refine ⟨coeff, fun X Y => ?_⟩
    let N := (Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)
    let r : Fin (Q i) := ⟨N % Q i, Nat.mod_lt N (hQpos i)⟩
    have hr_eq : (if N % Q i = r0.1 then (1 : ZMod p) else 0) = (if r = r0 then (1 : ZMod p) else 0) := by
      by_cases h1 : N % Q i = r0.1
      · rw [if_pos h1, if_pos (Fin.ext h1)]
      · rw [if_neg h1, if_neg (fun heq => h1 (congrArg Fin.val heq))]
    rw [hr_eq, hc r]
    have hch : ∀ k : Fin (Q i),
        (r.1.choose k.1 : ZMod p) =
        ∑ S : SubI i, (if S.1.card ≤ k.1 then
          (∏ j ∈ S.1, if L i j X then (1 : ZMod p) else 0) *
          (∏ j ∈ S.1, if R i j Y then (1 : ZMod p) else 0) *
          (∏ j ∈ S.1, ((1 + (Polynomial.X : (ZMod p)[X])) ^ (w i j) - 1)).coeff k.1
        else 0) := by
      intro k
      dsimp [r]
      rw [choose_mod_prime_pow p (e i) N k.1 k.2]
      rw [choose_sum_filter_expand p (fun j => L i j X) (fun j => R i j Y) (w i) k.1]
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_nbij (fun S : SubI i => S.1)
      · intro S hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
      · intro S1 _ S2 _ heq; exact Subtype.ext heq
      · intro S hS
        have hle : S.card ≤ k.1 := (Finset.mem_filter.mp hS).2
        exact ⟨⟨S, lt_of_le_of_lt hle k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
      · intro _ _; rfl
    simp_rw [hch, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; funext S
    dsimp [coeff]; rw [Finset.sum_mul, Finset.sum_mul]
    congr 1; funext k
    by_cases hle : S.1.card ≤ k.1
    · rw [if_pos hle, if_pos hle]; ring
    · rw [if_neg hle, if_neg hle]; ring
  let dcoeff : (i : Fin h) → Fin (Q i) → SubI i → ZMod p :=
    fun i r0 => Classical.choose (hcoord i r0)
  have hdcoeff : ∀ (i : Fin h) (r0 : Fin (Q i)) (X Y : Finset (Fin d)),
      (if ((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i = r0.1 then (1 : ZMod p) else 0) =
      ∑ S : SubI i, dcoeff i r0 S *
        (∏ j ∈ S.1, if L i j X then (1 : ZMod p) else 0) *
        (∏ j ∈ S.1, if R i j Y then (1 : ZMod p) else 0) :=
    fun i r0 => Classical.choose_spec (hcoord i r0)
  let A : Finset (Fin d) → I → ZMod p := fun X α =>
    (∑ r0 : (∀ i : Fin h, Fin (Q i)),
      (if decode (fun i => (r0 i).1) = false then (1 : ZMod p) else 0) *
      ∏ i : Fin h, dcoeff i (r0 i) (α i)) *
    ∏ i : Fin h, ∏ j ∈ (α i).1, if L i j X then (1 : ZMod p) else 0
  let Bmat : I → Finset (Fin d) → ZMod p := fun α Y =>
    ∏ i : Fin h, ∏ j ∈ (α i).1, if R i j Y then (1 : ZMod p) else 0
  have hMf : ∀ X Y : Finset (Fin d),
      (if f X Y = false then (1 : ZMod p) else 0) = ∑ α : I, A X α * Bmat α Y := by
    intro X Y
    let rv : ∀ i : Fin h, Fin (Q i) := fun i =>
      ⟨((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i,
       Nat.mod_lt _ (hQpos i)⟩
    have hf_eq : (if f X Y = false then (1 : ZMod p) else 0) =
        ∑ r0 : (∀ i : Fin h, Fin (Q i)),
          (if decode (fun i => (r0 i).1) = false then (1 : ZMod p) else 0) *
          ∏ i : Fin h, (if (rv i).1 = (r0 i).1 then (1 : ZMod p) else 0) := by
      rw [Finset.sum_eq_single rv]
      · have hprod1 : ∏ i : Fin h, (if (rv i).1 = (rv i).1 then (1 : ZMod p) else 0) = 1 := by simp
        rw [hprod1, mul_one, hdec X Y]
      · intro r0 _ hne
        have hex : ∃ i : Fin h, (rv i).1 ≠ (r0 i).1 := by
          by_contra hall
          apply hne; funext i
          by_contra hi; exact hall ⟨i, fun h1 => hi (Fin.ext h1.symm)⟩
        obtain ⟨i, hi⟩ := hex
        have hprod0 : ∏ i' : Fin h, (if (rv i').1 = (r0 i').1 then (1 : ZMod p) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        rw [hprod0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ rv) hnot
    rw [hf_eq]
    have hexp : ∀ r0 : (∀ i : Fin h, Fin (Q i)),
        ∏ i : Fin h, (if (rv i).1 = (r0 i).1 then (1 : ZMod p) else 0) =
        ∑ α : I, (∏ i : Fin h, dcoeff i (r0 i) (α i)) *
          (∏ i : Fin h, ∏ j ∈ (α i).1, if L i j X then (1 : ZMod p) else 0) *
          (∏ i : Fin h, ∏ j ∈ (α i).1, if R i j Y then (1 : ZMod p) else 0) := by
      intro r0
      have h1 : ∀ i : Fin h,
          (if (rv i).1 = (r0 i).1 then (1 : ZMod p) else 0) =
          ∑ S : SubI i, dcoeff i (r0 i) S *
            (∏ j ∈ S.1, if L i j X then (1 : ZMod p) else 0) *
            (∏ j ∈ S.1, if R i j Y then (1 : ZMod p) else 0) := fun i => hdcoeff i (r0 i) X Y
      simp_rw [h1]
      rw [Fintype.prod_sum]
      congr 1; funext α
      simp_rw [Finset.prod_mul_distrib]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; funext α
    dsimp [A, Bmat]
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1; funext r0; ring
  obtain ⟨Xemb, Yemb, hEne⟩ := matching_of_factored_diff p d A Bmat
  let eFin : Fin (2 ^ d - Finset.univ.prod (fun i => (Finset.range (p ^ e i)).sum (fun j => (m i).choose j))) ≃
      Fin (2 ^ d - Fintype.card I) :=
    (Fin.castOrderIso (by rw [hcardI])).toEquiv
  refine ⟨eFin.toEmbedding.trans Xemb, eFin.toEmbedding.trans Yemb, fun t heq => ?_⟩
  apply hEne (eFin t)
  dsimp only
  rw [← hMf (Xemb (eFin t)) (Yemb (eFin t))]
  change (if f ((eFin.toEmbedding.trans Xemb) t) ((eFin.toEmbedding.trans Yemb) t) = false then (1 : ZMod p) else 0) - _ = 0
  rw [heq]
  change (if decide (Xemb (eFin t) ∩ Yemb (eFin t)).Nonempty = false then (1 : ZMod p) else 0) -
      (if (Xemb (eFin t) ∩ Yemb (eFin t)).Nonempty then 0 else 1) = 0
  by_cases hne : (Xemb (eFin t) ∩ Yemb (eFin t)).Nonempty
  · rw [if_pos hne, decide_eq_true hne]; simp
  · rw [if_neg hne, decide_eq_false hne]; simp

lemma main_part2 (p h d : Nat) (e : Fin h → Nat) (hp : p.Prime) (he : ∀ i, 0 < e i)
    (b : Nat) (hb : d ≤ b * Finset.univ.sum (fun i : Fin h => p ^ e i - 1)) :
    let Q : Fin h → Nat := fun i => p ^ e i
    let U := Finset (Fin d)
    ∃ (L R : ∀ i, Fin ((Q i - 1) * (2 ^ b - 1)) → U → Prop)
      (w : ∀ i, Fin ((Q i - 1) * (2 ^ b - 1)) → Nat)
      (decode : (Fin h → Nat) → Bool),
      ∀ X Y : U, (by classical exact decide (X ∩ Y).Nonempty) = decode (fun i =>
        (by classical exact (Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i) := by
  classical
  let Q : Fin h → Nat := fun i => p ^ e i
  have hQ2 : ∀ i, 2 ≤ Q i := fun i => by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 := Nat.pow_le_pow_left hp2 (e i)
    have h2 : 2 ^ 1 ≤ 2 ^ e i := Nat.pow_le_pow_right (by omega) (he i)
    dsimp [Q]; omega
  let K : Nat := Finset.univ.sum (fun i : Fin h => Q i - 1)
  let eBlk : ((i : Fin h) × Fin (Q i - 1)) ≃ Fin K :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [K])
  let blkSet : (i : Fin h) → Fin (Q i - 1) → Finset (Fin d) := fun i r =>
    let idx := (eBlk ⟨i, r⟩).1
    Finset.univ.filter (fun x : Fin d => idx * b ≤ x.1 ∧ x.1 < (idx + 1) * b)
  let nonEmptySub := {T : Finset (Fin b) // T.Nonempty}
  have hcard_sub : Fintype.card nonEmptySub = 2 ^ b - 1 := by
    have h1 : Fintype.card nonEmptySub =
        ((Finset.univ : Finset (Finset (Fin b))).filter (fun T => T.Nonempty)).card :=
      Fintype.card_subtype _
    rw [h1]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin b))))
      (p := fun T => T.Nonempty)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsum
    have hemp : (Finset.univ : Finset (Finset (Fin b))).filter (fun T => ¬ T.Nonempty) = {∅} := by
      ext T; simp [Finset.nonempty_iff_ne_empty]
    rw [hemp, Finset.card_singleton] at hsum
    omega
  let eSub : Fin (2 ^ b - 1) ≃ nonEmptySub := (Fintype.equivFinOfCardEq hcard_sub).symm
  let eIdx : ∀ i : Fin h, Fin ((Q i - 1) * (2 ^ b - 1)) ≃ Fin (Q i - 1) × Fin (2 ^ b - 1) :=
    fun i => finProdFinEquiv.symm
  let liftSet : (i : Fin h) → Fin (Q i - 1) → Finset (Fin b) → Option (Finset (Fin d)) := fun i r T =>
    let idx := (eBlk ⟨i, r⟩).1
    if hok : ∀ t ∈ T, idx * b + t.1 < d then
      some (T.attach.image (fun t => ⟨idx * b + t.1.1, hok t.1 t.2⟩))
    else none
  let L : ∀ i, Fin ((Q i - 1) * (2 ^ b - 1)) → Finset (Fin d) → Prop := fun i j X =>
    let p := eIdx i j
    match liftSet i p.1 (eSub p.2).1 with
    | some S => S ⊆ X
    | none => False
  let R : ∀ i, Fin ((Q i - 1) * (2 ^ b - 1)) → Finset (Fin d) → Prop := fun i j Y =>
    let p := eIdx i j
    match liftSet i p.1 (eSub p.2).1 with
    | some S => S ⊆ Y
    | none => False
  let w : ∀ i, Fin ((Q i - 1) * (2 ^ b - 1)) → Nat := fun i j =>
    let T := (eSub (eIdx i j).2).1
    if T.card % 2 = 1 then 1 else Q i - 1
  let decode : (Fin h → Nat) → Bool := fun res => decide (∃ i : Fin h, res i ≠ 0)
  refine ⟨L, R, w, decode, fun X Y => ?_⟩
  have hsum_mod : ∀ i : Fin h,
      ((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i =
      ((Finset.univ : Finset (Fin (Q i - 1))).filter (fun r => (X ∩ Y ∩ blkSet i r).Nonempty)).card := by
    intro i
    let hits := ((Finset.univ : Finset (Fin (Q i - 1))).filter (fun r => (X ∩ Y ∩ blkSet i r).Nonempty)).card
    have hhits_lt : hits < Q i := by
      have hle : hits ≤ Q i - 1 := by
        calc hits ≤ (Finset.univ : Finset (Fin (Q i - 1))).card := Finset.card_filter_le _ _
          _ = Q i - 1 := by rw [Finset.card_univ, Fintype.card_fin]
      have := hQ2 i; omega
    have hzmod : (((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i) : Nat) : ZMod (Q i)) =
        (hits : ZMod (Q i)) := by
      have hbij : (Finset.univ.filter (fun j : Fin ((Q i - 1) * (2 ^ b - 1)) => L i j X ∧ R i j Y)).sum (w i) =
          ∑ r : Fin (Q i - 1),
            ((Finset.univ : Finset (Fin (2 ^ b - 1))).filter (fun s =>
              match liftSet i r (eSub s).1 with
              | some S => S ⊆ X ∧ S ⊆ Y
              | none => False)).sum (fun s => if (eSub s).1.card % 2 = 1 then 1 else Q i - 1) := by
        rw [Finset.sum_filter]
        have hcomp := Equiv.sum_comp (eIdx i).symm
          (fun j : Fin ((Q i - 1) * (2 ^ b - 1)) => if L i j X ∧ R i j Y then w i j else 0)
        rw [← hcomp, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro s _
        simp only [L, R, w, Equiv.apply_symm_apply]
        cases liftSet i r (eSub s).1 <;> simp
      rw [hbij, Nat.cast_sum]
      have hper_r : ∀ r : Fin (Q i - 1),
          ((((Finset.univ : Finset (Fin (2 ^ b - 1))).filter (fun s =>
            match liftSet i r (eSub s).1 with
            | some S => S ⊆ X ∧ S ⊆ Y
            | none => False)).sum (fun s => if (eSub s).1.card % 2 = 1 then 1 else Q i - 1) : Nat) : ZMod (Q i)) =
          if (X ∩ Y ∩ blkSet i r).Nonempty then 1 else 0 := by
        intro r
        let idx := (eBlk ⟨i, r⟩).1
        let A : Finset (Fin b) := Finset.univ.filter (fun t : Fin b =>
          ∃ hlt : idx * b + t.1 < d, (⟨idx * b + t.1, hlt⟩ : Fin d) ∈ X ∩ Y)
        have hAne : A.Nonempty ↔ (X ∩ Y ∩ blkSet i r).Nonempty := by
          constructor
          · rintro ⟨t, ht⟩
            obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.mp ht).2
            refine ⟨⟨idx * b + t.1, hlt⟩, Finset.mem_inter.mpr ⟨hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩⟩
            · dsimp [blkSet, idx]; omega
            · have := t.2; have : (idx + 1) * b = idx * b + b := by rw [Nat.add_mul, Nat.one_mul]
              dsimp [blkSet, idx] at *; omega
          · rintro ⟨x, hx⟩
            rw [Finset.mem_inter] at hx
            rcases Finset.mem_filter.mp hx.2 with ⟨_, hge, hlt⟩
            have hge' : idx * b ≤ x.1 := hge
            have hlt' : x.1 < (idx + 1) * b := hlt
            have hsub_lt : x.1 - idx * b < b := by
              have : (idx + 1) * b = idx * b + b := by rw [Nat.add_mul, Nat.one_mul]
              omega
            refine ⟨⟨x.1 - idx * b, hsub_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hadd : idx * b + (x.1 - idx * b) = x.1 := by omega
            refine ⟨by rw [hadd]; exact x.2, ?_⟩
            have hfin : (⟨idx * b + (x.1 - idx * b), by rw [hadd]; exact x.2⟩ : Fin d) = x := Fin.ext hadd
            rw [hfin]; exact hx.1
        have hsum_eq : ((Finset.univ : Finset (Fin (2 ^ b - 1))).filter (fun s =>
            match liftSet i r (eSub s).1 with
            | some S => S ⊆ X ∧ S ⊆ Y
            | none => False)).sum (fun s => if (eSub s).1.card % 2 = 1 then 1 else Q i - 1) =
            ∑ T ∈ A.powerset.filter (fun T => T.Nonempty),
              if T.card % 2 = 1 then 1 else Q i - 1 := by
          apply Finset.sum_nbij (fun s : Fin (2 ^ b - 1) => (eSub s).1)
          · intro s hs
            have hcond := (Finset.mem_filter.mp hs).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (eSub s).2⟩
            intro t ht
            dsimp [liftSet] at hcond
            by_cases hok : ∀ t' ∈ (eSub s).1, idx * b + t'.1 < d
            · rw [dif_pos hok] at hcond
              rcases hcond with ⟨hX, hY⟩
              have hmemS : (⟨idx * b + t.1, hok t ht⟩ : Fin d) ∈
                  (eSub s).1.attach.image (fun t' => ⟨idx * b + t'.1.1, hok t'.1 t'.2⟩) :=
                Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok t ht, Finset.mem_inter.mpr ⟨hX hmemS, hY hmemS⟩⟩
            · rw [dif_neg hok] at hcond; exact False.elim hcond
          · intro s1 _ s2 _ heq; exact eSub.injective (Subtype.ext heq)
          · intro T hT
            rcases Finset.mem_filter.mp hT with ⟨hsub, hTne⟩
            have hTsub : T ⊆ A := Finset.mem_powerset.mp hsub
            let s : Fin (2 ^ b - 1) := eSub.symm ⟨T, hTne⟩
            refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [s]⟩
            have hs_eq : (eSub s).1 = T := by simp [s]
            rw [hs_eq]
            have hok : ∀ t ∈ T, idx * b + t.1 < d := fun t ht =>
              (Finset.mem_filter.mp (hTsub ht)).2.1
            dsimp [liftSet]; rw [dif_pos hok]
            constructor <;> intro x hx <;> obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hx
            · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (hTsub ht)).2.2).1
            · exact (Finset.mem_inter.mp (Finset.mem_filter.mp (hTsub ht)).2.2).2
          · intro _ _; rfl
        rw [hsum_eq, incl_excl_zmod (Q i) (hQ2 i) A]
        by_cases h1 : A.Nonempty
        · rw [if_pos h1, if_pos (hAne.mp h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 (hAne.mpr h2))]
      have hsum_r : ∑ r : Fin (Q i - 1),
          ((((Finset.univ : Finset (Fin (2 ^ b - 1))).filter (fun s =>
            match liftSet i r (eSub s).1 with
            | some S => S ⊆ X ∧ S ⊆ Y
            | none => False)).sum (fun s => if (eSub s).1.card % 2 = 1 then 1 else Q i - 1) : Nat) : ZMod (Q i)) =
          ∑ r : Fin (Q i - 1), (if (X ∩ Y ∩ blkSet i r).Nonempty then (1 : ZMod (Q i)) else 0) :=
        Finset.sum_congr rfl fun r _ => hper_r r
      rw [hsum_r, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    haveI : NeZero (Q i) := ⟨by have := hQ2 i; omega⟩
    have hval := congrArg ZMod.val hzmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hhits_lt] at hval
    exact hval
  have hfn_eq : (fun i : Fin h =>
      ((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i) =
      (fun i : Fin h => ((Finset.univ : Finset (Fin (Q i - 1))).filter (fun r => (X ∩ Y ∩ blkSet i r).Nonempty)).card) :=
    funext hsum_mod
  rw [hfn_eq]
  dsimp [decode]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hb_pos : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      rw [this, Nat.zero_mul] at hb
      have := x.2; omega
    have hdiv_lt : x.1 / b < K := by
      have hKb : d ≤ K * b := by rw [Nat.mul_comm]; exact hb
      have hmul : x.1 < K * b := lt_of_lt_of_le x.2 hKb
      exact (Nat.div_lt_iff_lt_mul hb_pos).mpr hmul
    let ir := eBlk.symm ⟨x.1 / b, hdiv_lt⟩
    refine ⟨ir.1, ?_⟩
    have hcard_pos : 0 < ((Finset.univ : Finset (Fin (Q ir.1 - 1))).filter
        (fun r => (X ∩ Y ∩ blkSet ir.1 r).Nonempty)).card := by
      refine Finset.card_pos.mpr ⟨ir.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hidx : (eBlk ⟨ir.1, ir.2⟩).1 = x.1 / b := by
          have : eBlk ⟨ir.1, ir.2⟩ = ⟨x.1 / b, hdiv_lt⟩ := Equiv.apply_symm_apply eBlk _
          exact congrArg Fin.val this
        rw [hidx]
        have := Nat.div_add_mod x.1 b
        rw [Nat.mul_comm]; omega
      · have hidx : (eBlk ⟨ir.1, ir.2⟩).1 = x.1 / b := by
          have : eBlk ⟨ir.1, ir.2⟩ = ⟨x.1 / b, hdiv_lt⟩ := Equiv.apply_symm_apply eBlk _
          exact congrArg Fin.val this
        rw [hidx, Nat.add_mul, Nat.one_mul]
        have hmod := Nat.mod_lt x.1 hb_pos
        have := Nat.div_add_mod x.1 b
        rw [Nat.mul_comm]; omega
    omega
  · rintro ⟨i, hi⟩
    have hpos : 0 < ((Finset.univ : Finset (Fin (Q i - 1))).filter
        (fun r => (X ∩ Y ∩ blkSet i r).Nonempty)).card := Nat.pos_of_ne_zero hi
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨x, (Finset.mem_inter.mp hx).1⟩

lemma filter_sum_eq_of_dec {m : Nat} (p : Fin m → Prop) (w : Fin m → Nat) (d1 d2 : DecidablePred p) :
    (@Finset.filter (Fin m) p d1 Finset.univ).sum w =
    (@Finset.filter (Fin m) p d2 Finset.univ).sum w := by
  congr 1; ext j; simp

lemma decide_eq_of_iff {P Q : Prop} (h : P ↔ Q) (d1 : Decidable P) (d2 : Decidable Q) :
    @decide P d1 = @decide Q d2 := by
  by_cases hp : P
  · rw [@decide_eq_true P d1 hp, @decide_eq_true Q d2 (h.mp hp)]
  · rw [@decide_eq_false P d1 hp, @decide_eq_false Q d2 (fun hq => hp (h.mpr hq))]

end PEqualNP.Outside.L_lib_3179

theorem PEqualNP.Outside.L_lib_3179 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p h d : Nat) (e : Fin h → Nat), p.Prime → (∀ i, 0 < e i) →
  let Q := fun i => p ^ e i
  let U := Finset (Fin d)
  let Model := fun (m : Fin h → Nat) (f : U → U → Bool) =>
    ∃ (L R : ∀ i, Fin (m i) → U → Prop) (w : ∀ i, Fin (m i) → Nat)
      (decode : (Fin h → Nat) → Bool),
      ∀ X Y, f X Y = decode (fun i =>
        ((Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % Q i)
  let target := fun X Y : U => decide (X ∩ Y).Nonempty
  (∀ m f, Model m f →
    let B := Finset.univ.prod (fun i => (Finset.range (Q i)).sum (fun j => (m i).choose j))
    ∃ X Y : Fin (2^d - B) ↪ U, ∀ t, f (X t) (Y t) ≠ target (X t) (Y t)) ∧
  (∀ b : Nat, d ≤ b * (Finset.univ.sum (fun i => Q i - 1)) →
    Model (fun i => (Q i - 1) * (2^b - 1)) target)
) := by
  intro p h d e hp he
  dsimp only
  constructor
  · intro m f hmod
    have hmod' : ∃ (L R : ∀ i, Fin (m i) → Finset (Fin d) → Prop) (w : ∀ i, Fin (m i) → Nat)
        (decode : (Fin h → Nat) → Bool),
        ∀ X Y, f X Y = decode (fun i =>
          (by classical exact (Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % (p ^ e i)) := by
      rcases hmod with ⟨L, R, w, decode, hdec⟩
      refine ⟨L, R, w, decode, fun X Y => ?_⟩
      rw [hdec X Y]
      congr 1; funext i; congr 1
      exact PEqualNP.Outside.L_lib_3179.filter_sum_eq_of_dec _ _ _ _
    obtain ⟨X, Y, hne⟩ := PEqualNP.Outside.L_lib_3179.main_part1 p h d e hp he m f hmod'
    refine ⟨X, Y, fun t heq => hne t ?_⟩
    rw [heq]
    exact PEqualNP.Outside.L_lib_3179.decide_eq_of_iff
      (by simp only [Finset.Nonempty, Finset.mem_inter]) _ _
  · intro b hb
    obtain ⟨L, R, w, decode, hdec⟩ := PEqualNP.Outside.L_lib_3179.main_part2 p h d e hp he b hb
    refine ⟨L, R, w, decode, fun X Y => ?_⟩
    trans decode (fun i => (by classical exact (Finset.univ.filter (fun j => L i j X ∧ R i j Y)).sum (w i)) % (p ^ e i))
    · rw [← hdec X Y]
      exact PEqualNP.Outside.L_lib_3179.decide_eq_of_iff
        (by simp only [Finset.Nonempty, Finset.mem_inter]) _ _
    · congr 1; funext i; congr 1
      exact PEqualNP.Outside.L_lib_3179.filter_sum_eq_of_dec _ _ _ _
