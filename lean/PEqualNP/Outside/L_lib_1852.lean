import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1852_aux

open Classical
noncomputable section

private def price (b : Nat) : Nat :=
  if b = 0 then 1 else if b % 2 = 1 then 2 ^ (b - 1) else 3 * 2 ^ (b - 2)

private lemma price_le_succ (n : Nat) : price n ≤ price (n + 1) := by
  unfold price
  by_cases h0 : n = 0
  · subst h0; decide
  · have h1 : n + 1 ≠ 0 := by omega
    rw [if_neg h0, if_neg h1]
    by_cases hodd : n % 2 = 1
    · have hev : ¬ ((n + 1) % 2 = 1) := by omega
      rw [if_pos hodd, if_neg hev]
      have heq : n + 1 - 2 = n - 1 := by omega
      rw [heq]; omega
    · have hodd' : (n + 1) % 2 = 1 := by omega
      rw [if_neg hodd, if_pos hodd']
      have hge2 : 2 ≤ n := by omega
      have heq : n + 1 - 1 = (n - 2) + 2 := by omega
      rw [heq, pow_add]
      have h22 : (2 : Nat) ^ 2 = 4 := by decide
      rw [h22]; omega

private lemma price_mono {a b : Nat} (h : a ≤ b) : price a ≤ price b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (price_le_succ _)

private def chi3 (t : Fin 3) : Int := if t = 0 then 2 else -1

private lemma chi3_zero : chi3 0 = 2 := rfl

private lemma chi3_neg (t : Fin 3) : chi3 (-t) = chi3 t := by
  fin_cases t <;> rfl

private lemma chi3_mul_eq (a b : Fin 3) : chi3 a * chi3 b = chi3 (a + b) + chi3 (a - b) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma chi3_sum_shift (u c : Fin 3) (hc : c ≠ 0) :
    (∑ t : Fin 3, chi3 (u + t * c)) = 0 := by
  fin_cases u <;> fin_cases c <;> first | contradiction | decide

private def dot {k : Nat} (ξ x : Fin k → Fin 3) : Fin 3 :=
  ∑ i : Fin k, ξ i * x i

private def supp {k : Nat} (ξ : Fin k → Fin 3) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ξ i ≠ 0)

private def charSet {k : Nat} (S : Finset (Fin k)) : Finset (Fin k → Fin 3) :=
  Finset.univ.filter (fun ξ => supp ξ ⊆ S)

private lemma dot_zero_left {k : Nat} (x : Fin k → Fin 3) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {k : Nat} (ξ : Fin k → Fin 3) : dot ξ 0 = 0 := by
  simp [dot]

private lemma dot_add_right {k : Nat} (ξ x y : Fin k → Fin 3) :
    dot ξ (fun i => x i + y i) = dot ξ x + dot ξ y := by
  simp only [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {k : Nat} (ξ x y : Fin k → Fin 3) :
    dot ξ (fun i => x i - y i) = dot ξ x - dot ξ y := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_neg_right {k : Nat} (ξ x : Fin k → Fin 3) :
    dot ξ (fun i => -x i) = -dot ξ x := by
  simp only [dot, mul_neg, Finset.sum_neg_distrib]

private lemma dot_eq_of_supp_subset {k : Nat} {ξ x y : Fin k → Fin 3} {S : Finset (Fin k)}
    (hξ : supp ξ ⊆ S) (hxy : ∀ i ∈ S, x i = y i) : dot ξ x = dot ξ y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ξ i = 0
  · simp [hi]
  · have hiS : i ∈ S := hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [hxy i hiS]

private lemma sum_chi3_dot {k : Nat} (S : Finset (Fin k)) (z : Fin k → Fin 3) :
    (∑ ξ ∈ charSet S, chi3 (dot ξ z)) =
      if (∀ i ∈ S, z i = 0) then 2 * (3 : Int) ^ S.card else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have hcs : charSet (∅ : Finset (Fin k)) = {0} := by
      ext ξ
      simp only [charSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.subset_empty]
      constructor
      · intro h; funext i; by_contra hi
        have : i ∈ supp ξ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [h] at this; exact Finset.notMem_empty _ this
      · intro h; subst h; ext i; simp [supp]
    rw [hcs, Finset.sum_singleton, dot_zero_left, chi3_zero]
    simp
  | @insert a T ha ih =>
    have hbij : (∑ ξ ∈ charSet (insert a T), chi3 (dot ξ z)) =
        ∑ p ∈ charSet T ×ˢ (Finset.univ : Finset (Fin 3)),
          chi3 (dot (Function.update p.1 a p.2) z) := by
      symm
      refine Finset.sum_bij (fun p _ => Function.update p.1 a p.2) ?_ ?_ ?_ ?_
      · intro ⟨ξ₀, t⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hξ₀, _⟩
        have hsub : supp ξ₀ ⊆ T := (Finset.mem_filter.mp hξ₀).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        have hne : Function.update ξ₀ a t i ≠ 0 := (Finset.mem_filter.mp hi).2
        by_cases hia : i = a
        · subst hia; exact Finset.mem_insert_self _ _
        · rw [Function.update_of_ne hia] at hne
          exact Finset.mem_insert_of_mem (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      · intro ⟨ξ₁, t₁⟩ hp₁ ⟨ξ₂, t₂⟩ hp₂ heq
        have hξ₁ : supp ξ₁ ⊆ T := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
        have hξ₂ : supp ξ₂ ⊆ T := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
        have ht : t₁ = t₂ := by
          have := congrFun heq a
          simpa using this
        have hξ : ξ₁ = ξ₂ := by
          funext i
          by_cases hia : i = a
          · subst hia
            have h1 : ξ₁ i = 0 := by
              by_contra hne; exact ha (hξ₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
            have h2 : ξ₂ i = 0 := by
              by_contra hne; exact ha (hξ₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
            rw [h1, h2]
          · have := congrFun heq i
            simpa [Function.update_of_ne hia] using this
        exact Prod.ext hξ ht
      · intro ξ hξ
        have hsub : supp ξ ⊆ insert a T := (Finset.mem_filter.mp hξ).2
        refine ⟨(Function.update ξ a 0, ξ a), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
          intro i hi
          have hne : Function.update ξ a 0 i ≠ 0 := (Finset.mem_filter.mp hi).2
          by_cases hia : i = a
          · subst hia; simp at hne
          · rw [Function.update_of_ne hia] at hne
            have hi' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            exact (Finset.mem_insert.mp hi').resolve_left hia
        · ext i
          by_cases hia : i = a
          · subst hia; simp
          · simp [Function.update_of_ne hia]
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hdot_upd : ∀ ξ₀ ∈ charSet T, ∀ t : Fin 3,
        dot (Function.update ξ₀ a t) z = dot ξ₀ z + t * z a := by
      intro ξ₀ hξ₀ t
      have hsub : supp ξ₀ ⊆ T := (Finset.mem_filter.mp hξ₀).2
      have hξa : ξ₀ a = 0 := by
        by_contra hne; exact ha (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      unfold dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ (fun i => ξ₀ i * z i) (Finset.mem_univ a)]
      simp only [Function.update_self, hξa, zero_mul, zero_add]
      have hrest : ∑ x ∈ Finset.univ.erase a, Function.update ξ₀ a t x * z x =
          ∑ x ∈ Finset.univ.erase a, ξ₀ x * z x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest, add_comm]
    have hsum_eq : (∑ ξ₀ ∈ charSet T, ∑ t : Fin 3, chi3 (dot (Function.update ξ₀ a t) z)) =
        ∑ ξ₀ ∈ charSet T, ∑ t : Fin 3, chi3 (dot ξ₀ z + t * z a) := by
      apply Finset.sum_congr rfl
      intro ξ₀ hξ₀
      apply Finset.sum_congr rfl
      intro t _
      rw [hdot_upd ξ₀ hξ₀ t]
    rw [hsum_eq]
    by_cases hza : z a = 0
    · have hinner : ∀ ξ₀, (∑ t : Fin 3, chi3 (dot ξ₀ z + t * z a)) = 3 * chi3 (dot ξ₀ z) := by
        intro ξ₀; simp [hza, Finset.sum_const, Finset.card_univ]
      simp_rw [hinner, ← Finset.mul_sum, ih]
      by_cases hT : ∀ i ∈ T, z i = 0
      · have hAll : ∀ i ∈ insert a T, z i = 0 := by
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | hiT
          · exact hza
          · exact hT i hiT
        rw [if_pos hT, if_pos hAll, Finset.card_insert_of_notMem ha, pow_succ]
        ring
      · have hNotAll : ¬ ∀ i ∈ insert a T, z i = 0 := fun h =>
          hT (fun i hi => h i (Finset.mem_insert_of_mem hi))
        rw [if_neg hT, if_neg hNotAll, mul_zero]
    · have hinner : ∀ ξ₀, (∑ t : Fin 3, chi3 (dot ξ₀ z + t * z a)) = 0 :=
        fun ξ₀ => chi3_sum_shift (dot ξ₀ z) (z a) hza
      simp_rw [hinner, Finset.sum_const_zero]
      have hNotAll : ¬ ∀ i ∈ insert a T, z i = 0 := fun h => hza (h a (Finset.mem_insert_self _ _))
      rw [if_neg hNotAll]

private def signedSum {k m : Nat} (A : Fin k → Fin m → Fin 3) (s : Fin m → Bool) (i : Fin k) : Fin 3 :=
  ∑ j : Fin m, if s j then A i j else -A i j

private def col {k m : Nat} (A : Fin k → Fin m → Fin 3) (j : Fin m) : Fin k → Fin 3 :=
  fun i => A i j

private lemma sum_signs_chi3 {k : Nat} :
    ∀ (m : Nat) (A : Fin k → Fin m → Fin 3) (ξ : Fin k → Fin 3),
      (∑ s : Fin m → Bool, chi3 (dot ξ (signedSum A s))) =
        2 * ∏ j : Fin m, chi3 (dot ξ (col A j)) := by
  intro m
  induction m with
  | zero =>
    intro A ξ
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    rw [hcard, Finset.sum_singleton]
    have hs0 : signedSum A Fin.elim0 = 0 := by ext i; simp [signedSum]
    rw [hs0, dot_zero_right, chi3_zero]
    simp
  | succ m ih =>
    intro A ξ
    let A' : Fin k → Fin m → Fin 3 := fun i j => A i j.succ
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun s => (s 0, fun j => s j.succ)
        left_inv := fun ⟨b, s'⟩ => by ext <;> simp
        right_inv := fun s => by
          ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ s' : Fin m → Bool,
        (∑ b : Bool, chi3 (dot ξ (signedSum A (Fin.cons b s')))) =
        chi3 (dot ξ (signedSum A' s')) * chi3 (dot ξ (col A 0)) := by
      intro s'
      rw [Fintype.sum_bool]
      have htrue : dot ξ (signedSum A (Fin.cons true s')) =
          dot ξ (signedSum A' s') + dot ξ (col A 0) := by
        have hvec : signedSum A (Fin.cons true s') =
            fun i => signedSum A' s' i + col A 0 i := by
          ext i
          simp only [signedSum, col, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_true, A']
          rw [add_comm]
        rw [hvec, dot_add_right]
      have hfalse : dot ξ (signedSum A (Fin.cons false s')) =
          dot ξ (signedSum A' s') - dot ξ (col A 0) := by
        have hvec : signedSum A (Fin.cons false s') =
            fun i => signedSum A' s' i - col A 0 i := by
          ext i
          simp only [signedSum, col, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Bool.false_eq_true, ite_false, A']
          rw [sub_eq_add_neg, add_comm]
        rw [hvec, dot_sub_right]
      rw [htrue, hfalse, chi3_mul_eq]
    have hcomm : (∑ b : Bool, ∑ s' : Fin m → Bool, chi3 (dot ξ (signedSum A (e (b, s'))))) =
        ∑ s' : Fin m → Bool, ∑ b : Bool, chi3 (dot ξ (signedSum A (Fin.cons b s'))) :=
      Finset.sum_comm
    rw [hcomm]
    simp_rw [hstep, ← Finset.sum_mul, ih A' ξ]
    rw [Fin.prod_univ_succ]
    have hcol : ∀ j : Fin m, col A' j = col A j.succ := fun j => rfl
    simp_rw [hcol]
    ring

private def ansAux {k m : Nat} (A : Fin k → Fin m → Fin 3) (S : Finset (Fin k))
    (x : Fin k → Fin 3) : Nat :=
  (Finset.univ.filter (fun s : Fin m → Bool => ∀ i ∈ S, signedSum A s i = x i)).card

private def zeroCount {k m : Nat} (A : Fin k → Fin m → Fin 3) (ξ : Fin k → Fin 3) : Nat :=
  (Finset.univ.filter (fun j : Fin m => dot ξ (col A j) = 0)).card

private lemma prod_chi3_eq {k m : Nat} (A : Fin k → Fin m → Fin 3) (ξ : Fin k → Fin 3) :
    (∏ j : Fin m, chi3 (dot ξ (col A j))) =
      (2 : Int) ^ (zeroCount A ξ) * (-1 : Int) ^ (m - zeroCount A ξ) := by
  let Z : Finset (Fin m) := Finset.univ.filter (fun j => dot ξ (col A j) = 0)
  let N : Finset (Fin m) := Finset.univ.filter (fun j => dot ξ (col A j) ≠ 0)
  have hdisj : Disjoint Z N := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : Z ∪ N = Finset.univ := by
    ext j; simp only [Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em _
  have hcards : Z.card + N.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hNcard : N.card = m - Z.card := by omega
  rw [← hunion, Finset.prod_union hdisj]
  have hZ : ∏ j ∈ Z, chi3 (dot ξ (col A j)) = (2 : Int) ^ Z.card := by
    calc ∏ j ∈ Z, chi3 (dot ξ (col A j))
        = ∏ _j ∈ Z, (2 : Int) := by
          apply Finset.prod_congr rfl; intro j hj
          simp [chi3, (Finset.mem_filter.mp hj).2]
      _ = (2 : Int) ^ Z.card := Finset.prod_const _
  have hN : ∏ j ∈ N, chi3 (dot ξ (col A j)) = (-1 : Int) ^ N.card := by
    calc ∏ j ∈ N, chi3 (dot ξ (col A j))
        = ∏ _j ∈ N, (-1 : Int) := by
          apply Finset.prod_congr rfl; intro j hj
          simp [chi3, (Finset.mem_filter.mp hj).2]
      _ = (-1 : Int) ^ N.card := Finset.prod_const _
  rw [hZ, hN, hNcard]; rfl

private lemma zeroCount_eq_of_prod_eq {k m : Nat} {A B : Fin k → Fin m → Fin 3}
    {ξ : Fin k → Fin 3}
    (h : (∏ j : Fin m, chi3 (dot ξ (col A j))) = ∏ j : Fin m, chi3 (dot ξ (col B j))) :
    zeroCount A ξ = zeroCount B ξ := by
  rw [prod_chi3_eq, prod_chi3_eq] at h
  have habs := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one] at habs
  have h2 : (2 : Int).natAbs = 2 := rfl
  rw [h2] at habs
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) habs

private lemma ite_not_neg_fin3 (b : Bool) (a : Fin 3) :
    (if (!b) = true then a else -a) = -(if b = true then a else -a) := by
  cases b <;> simp

private lemma ite_not_two_one (b : Bool) :
    (if (!b) = true then (2 : Fin 3) else 1) = -(if b = true then 2 else 1) := by
  cases b <;> decide

private lemma answer_inversion {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (S : Finset (Fin k)) (x : Fin k → Fin 3) :
    4 * (3 : Int) ^ S.card * (ansAux A S x : Int) =
      ∑ ξ ∈ charSet S, chi3 (dot ξ x) * (2 * ∏ j : Fin m, chi3 (dot ξ (col A j))) := by
  simp_rw [← sum_signs_chi3 m A]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin m → Bool,
      (∑ ξ ∈ charSet S, chi3 (dot ξ x) * chi3 (dot ξ (signedSum A s))) =
        (if (∀ i ∈ S, x i + signedSum A s i = 0) then 2 * (3 : Int) ^ S.card else 0) +
        (if (∀ i ∈ S, x i - signedSum A s i = 0) then 2 * (3 : Int) ^ S.card else 0) := by
    intro s
    have h1 : ∀ ξ, chi3 (dot ξ x) * chi3 (dot ξ (signedSum A s)) =
        chi3 (dot ξ (fun i => x i + signedSum A s i)) +
        chi3 (dot ξ (fun i => x i - signedSum A s i)) := by
      intro ξ; rw [dot_add_right, dot_sub_right, chi3_mul_eq]
    simp_rw [h1, Finset.sum_add_distrib, sum_chi3_dot]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_pos : (∑ s : Fin m → Bool,
      if (∀ i ∈ S, x i - signedSum A s i = 0) then (2 * (3 : Int) ^ S.card) else 0) =
      2 * (3 : Int) ^ S.card * (ansAux A S x : Int) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    congr 2; unfold ansAux; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi; exact (sub_eq_zero.mp (h i hi)).symm
    · intro h i hi; rw [h i hi, sub_self]
  have hsum_neg : (∑ s : Fin m → Bool,
      if (∀ i ∈ S, x i + signedSum A s i = 0) then (2 * (3 : Int) ^ S.card) else 0) =
      2 * (3 : Int) ^ S.card * (ansAux A S x : Int) := by
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun s j => !s j
        invFun := fun s j => !s j
        left_inv := fun s => by ext j; simp
        right_inv := fun s => by ext j; simp }
    rw [← Equiv.sum_comp flip]
    have hneg_ss : ∀ s i, signedSum A (flip s) i = -signedSum A s i := by
      intro s i
      simp only [signedSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      simp only [flip, Equiv.coe_fn_mk]
      exact ite_not_neg_fin3 (s j) (A i j)
    have hcond : ∀ s, (∀ i ∈ S, x i + signedSum A (flip s) i = 0) ↔
        (∀ i ∈ S, x i - signedSum A s i = 0) := by
      intro s
      simp_rw [hneg_ss, ← sub_eq_add_neg]
    simp_rw [hcond]
    exact hsum_pos
  rw [hsum_pos, hsum_neg]; ring

private lemma sum_signs_eq_sum_ans {k m : Nat} (A : Fin k → Fin m → Fin 3)
    (S : Finset (Fin k)) (ξ : Fin k → Fin 3) (hξ : supp ξ ⊆ S) :
    (∑ s : Fin m → Bool, chi3 (dot ξ (signedSum A s))) =
      ∑ x ∈ charSet S, (ansAux A S x : Int) * chi3 (dot ξ x) := by
  let proj : (Fin m → Bool) → (Fin k → Fin 3) :=
    fun s i => if i ∈ S then signedSum A s i else 0
  have hproj_mem : ∀ s, proj s ∈ charSet S := by
    intro s
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    have hne : proj s i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hiS
    simp [proj, hiS] at hne
  have hdot_proj : ∀ s, dot ξ (signedSum A s) = dot ξ (proj s) := by
    intro s
    apply dot_eq_of_supp_subset hξ
    intro i hi; simp [proj, hi]
  simp_rw [hdot_proj]
  rw [← Finset.sum_fiberwise_of_maps_to (fun s _ => hproj_mem s)]
  apply Finset.sum_congr rfl
  intro x hx
  have hxS : supp x ⊆ S := (Finset.mem_filter.mp hx).2
  have hfiber : Finset.univ.filter (fun s : Fin m → Bool => proj s = x) =
      Finset.univ.filter (fun s : Fin m → Bool => ∀ i ∈ S, signedSum A s i = x i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi; have := congrFun h i; simpa [proj, hi] using this
    · intro h; funext i; by_cases hi : i ∈ S
      · simp [proj, hi, h i hi]
      · simp only [proj, hi, ite_false]
        by_contra hne
        exact hi (hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩))
  have hconst : ∑ s ∈ Finset.univ.filter (fun s : Fin m → Bool => proj s = x),
      chi3 (dot ξ (proj s)) =
      ∑ _s ∈ Finset.univ.filter (fun s : Fin m → Bool => proj s = x), chi3 (dot ξ x) := by
    apply Finset.sum_congr rfl; intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber]; rfl

private lemma ansAux_eq_iff_zeroCount {k m : Nat} (A B : Fin k → Fin m → Fin 3)
    (S : Finset (Fin k)) :
    ansAux A S = ansAux B S ↔ ∀ ξ : Fin k → Fin 3, supp ξ ⊆ S → zeroCount A ξ = zeroCount B ξ := by
  constructor
  · intro heq ξ hξ
    have h1 := sum_signs_eq_sum_ans A S ξ hξ
    have h2 := sum_signs_eq_sum_ans B S ξ hξ
    rw [heq] at h1
    have h3 : (∑ s : Fin m → Bool, chi3 (dot ξ (signedSum A s))) =
        ∑ s : Fin m → Bool, chi3 (dot ξ (signedSum B s)) := h1.trans h2.symm
    rw [sum_signs_chi3, sum_signs_chi3] at h3
    have h4 : (∏ j : Fin m, chi3 (dot ξ (col A j))) = ∏ j : Fin m, chi3 (dot ξ (col B j)) := by
      omega
    exact zeroCount_eq_of_prod_eq h4
  · intro hzc
    ext x
    have hA := answer_inversion A S x
    have hB := answer_inversion B S x
    have hrhs : (∑ ξ ∈ charSet S, chi3 (dot ξ x) * (2 * ∏ j : Fin m, chi3 (dot ξ (col A j)))) =
        ∑ ξ ∈ charSet S, chi3 (dot ξ x) * (2 * ∏ j : Fin m, chi3 (dot ξ (col B j))) := by
      apply Finset.sum_congr rfl
      intro ξ hξ
      have hsub : supp ξ ⊆ S := (Finset.mem_filter.mp hξ).2
      rw [prod_chi3_eq A ξ, prod_chi3_eq B ξ, hzc ξ hsub]
    have hmul : 4 * (3 : Int) ^ S.card * (ansAux A S x : Int) =
        4 * (3 : Int) ^ S.card * (ansAux B S x : Int) := by
      rw [hA, hB, hrhs]
    have hpos : (0 : Int) < 4 * (3 : Int) ^ S.card := by positivity
    have hint : (ansAux A S x : Int) = (ansAux B S x : Int) :=
      mul_left_cancel₀ (ne_of_gt hpos) hmul
    exact Int.ofNat.inj hint

private def isCanon {t : Nat} (v : Fin t → Fin 3) : Prop :=
  v = 0 ∨ ∃ i : Fin t, v i = 1 ∧ ∀ j < i, v j = 0

private def canon {t : Nat} (v : Fin t → Fin 3) : Fin t → Fin 3 :=
  if isCanon v then v else -v

private def CanonLines (t : Nat) : Finset (Fin t → Fin 3) :=
  Finset.univ.filter isCanon

private lemma fin3_neg_eq_one {a : Fin 3} (h0 : a ≠ 0) (h1 : a ≠ 1) : -a = 1 := by
  fin_cases a <;> first | contradiction | decide

private lemma isCanon_or_neg {t : Nat} (v : Fin t → Fin 3) : isCanon v ∨ isCanon (-v) := by
  by_cases hv : v = 0
  · exact Or.inl (Or.inl hv)
  · have hex : ∃ i : Fin t, v i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv (funext hall)
    have hne : (Finset.univ.filter (fun i : Fin t => v i ≠ 0)).Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i0 := (Finset.univ.filter (fun i : Fin t => v i ≠ 0)).min' hne
    have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin t => v i ≠ 0) := Finset.min'_mem _ hne
    have hi0_ne : v i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
    have hlt0 : ∀ j < i0, v j = 0 := by
      intro j hj; by_contra hne'
      have hjmem : j ∈ Finset.univ.filter (fun i : Fin t => v i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
      have hle : i0 ≤ j := Finset.min'_le _ _ hjmem
      exact not_lt_of_ge hle hj
    by_cases h1 : v i0 = 1
    · exact Or.inl (Or.inr ⟨i0, h1, hlt0⟩)
    · refine Or.inr (Or.inr ⟨i0, ?_, fun j hj => by simp [hlt0 j hj]⟩)
      change -v i0 = 1
      exact fin3_neg_eq_one hi0_ne h1

private lemma not_isCanon_both {t : Nat} {v : Fin t → Fin 3} (hv : v ≠ 0)
    (h1 : isCanon v) (h2 : isCanon (-v)) : False := by
  rcases h1 with rfl | ⟨i1, hi1, hlt1⟩
  · exact hv rfl
  · rcases h2 with hneg | ⟨i2, hi2, hlt2⟩
    · exact hv (neg_eq_zero.mp hneg)
    · rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · have := hlt2 i1 hlt; simp [hi1] at this
      · change -v i1 = 1 at hi2; rw [hi1] at hi2; revert hi2; decide
      · have := hlt1 i2 hgt; change -v i2 = 1 at hi2; rw [this] at hi2; revert hi2; decide

private lemma isCanon_canon {t : Nat} (v : Fin t → Fin 3) : isCanon (canon v) := by
  unfold canon
  split_ifs with h
  · exact h
  · exact (isCanon_or_neg v).resolve_left h

private lemma canon_mem {t : Nat} (v : Fin t → Fin 3) : canon v ∈ CanonLines t :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCanon_canon v⟩

private lemma canon_of_isCanon {t : Nat} {v : Fin t → Fin 3} (h : isCanon v) : canon v = v := by
  unfold canon; rw [if_pos h]

private lemma canon_neg {t : Nat} (v : Fin t → Fin 3) : canon (-v) = canon v := by
  by_cases hv : v = 0
  · subst hv; simp [canon]
  · unfold canon
    by_cases h1 : isCanon v
    · have h2 : ¬ isCanon (-v) := fun h => not_isCanon_both hv h1 h
      rw [if_pos h1, if_neg h2, neg_neg]
    · have h2 : isCanon (-v) := (isCanon_or_neg v).resolve_left h1
      rw [if_neg h1, if_pos h2]

private lemma canon_eq_self_or_neg {t : Nat} (v : Fin t → Fin 3) : canon v = v ∨ canon v = -v := by
  unfold canon; split_ifs <;> simp

private lemma canon_eq_iff {t : Nat} (v w : Fin t → Fin 3) :
    canon v = canon w ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    rcases canon_eq_self_or_neg v with hv | hv <;> rcases canon_eq_self_or_neg w with hw | hw
    · left; rw [← hv, h, hw]
    · right; rw [← hv, h, hw]
    · right; rw [← neg_neg v, ← hv, h, hw]
    · left; rw [← neg_neg v, ← hv, h, hw, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · exact canon_neg w

private lemma supp_neg {t : Nat} (v : Fin t → Fin 3) : supp (-v) = supp v := by
  ext i; simp [supp]

private lemma supp_canon {t : Nat} (v : Fin t → Fin 3) : supp (canon v) = supp v := by
  rcases canon_eq_self_or_neg v with h | h
  · rw [h]
  · rw [h, supp_neg]

private lemma chi3_dot_canon {t : Nat} (ξ v : Fin t → Fin 3) :
    chi3 (dot ξ (canon v)) = chi3 (dot ξ v) := by
  rcases canon_eq_self_or_neg v with h | h
  · rw [h]
  · rw [h]
    have hneg : dot ξ (-v) = -dot ξ v := dot_neg_right ξ v
    rw [hneg, chi3_neg]

private def mu {t m : Nat} (A B : Fin t → Fin m → Fin 3) (v : Fin t → Fin 3) : Int :=
  ((Finset.univ.filter (fun j : Fin m => canon (col A j) = v)).card : Int) -
  ((Finset.univ.filter (fun j : Fin m => canon (col B j) = v)).card : Int)

private lemma sum_mu_natAbs_le {t m : Nat} (A B : Fin t → Fin m → Fin 3) :
    (∑ v ∈ CanonLines t, (mu A B v).natAbs) ≤ 2 * m := by
  have hle : ∀ v, (mu A B v).natAbs ≤
      (Finset.univ.filter (fun j : Fin m => canon (col A j) = v)).card +
      (Finset.univ.filter (fun j : Fin m => canon (col B j) = v)).card := by
    intro v; unfold mu; omega
  calc ∑ v ∈ CanonLines t, (mu A B v).natAbs
      ≤ ∑ v ∈ CanonLines t,
          ((Finset.univ.filter (fun j : Fin m => canon (col A j) = v)).card +
           (Finset.univ.filter (fun j : Fin m => canon (col B j) = v)).card) :=
        Finset.sum_le_sum (fun v _ => hle v)
    _ = (∑ v ∈ CanonLines t, (Finset.univ.filter (fun j : Fin m => canon (col A j) = v)).card) +
        (∑ v ∈ CanonLines t, (Finset.univ.filter (fun j : Fin m => canon (col B j) = v)).card) :=
        Finset.sum_add_distrib
    _ = m + m := by
        have hpart : ∀ (C : Fin t → Fin m → Fin 3),
            (∑ v ∈ CanonLines t, (Finset.univ.filter (fun j : Fin m => canon (col C j) = v)).card) = m := by
          intro C
          have := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m))
            (CanonLines t) (fun j => canon (col C j))
          have hall : (Finset.univ.filter (fun j : Fin m => canon (col C j) ∈ CanonLines t)) = Finset.univ := by
            ext j; simp [canon_mem]
          rw [hall, Finset.card_univ, Fintype.card_fin] at this
          exact this
        rw [hpart A, hpart B]
    _ = 2 * m := by omega

private lemma sum_mu_chi3 {t m : Nat} (A B : Fin t → Fin m → Fin 3) (ξ : Fin t → Fin 3) :
    (∑ v ∈ CanonLines t, mu A B v * chi3 (dot ξ v)) =
      3 * ((zeroCount A ξ : Int) - (zeroCount B ξ : Int)) := by
  have hsingle : ∀ (C : Fin t → Fin m → Fin 3),
      (∑ v ∈ CanonLines t,
        ((Finset.univ.filter (fun j : Fin m => canon (col C j) = v)).card : Int) * chi3 (dot ξ v)) =
      3 * (zeroCount C ξ : Int) - (m : Int) := by
    intro C
    have h1 : (∑ v ∈ CanonLines t,
        ((Finset.univ.filter (fun j : Fin m => canon (col C j) = v)).card : Int) * chi3 (dot ξ v)) =
        ∑ j : Fin m, chi3 (dot ξ (canon (col C j))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => canon_mem (col C j))]
      apply Finset.sum_congr rfl; intro v _
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => canon (col C j) = v),
          chi3 (dot ξ (canon (col C j))) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin m => canon (col C j) = v), chi3 (dot ξ v) := by
        apply Finset.sum_congr rfl; intro j hj; rw [(Finset.mem_filter.mp hj).2]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    simp_rw [chi3_dot_canon]
    have hchi : ∀ a : Fin 3, chi3 a = (if a = 0 then (3 : Int) else 0) - 1 := by
      intro a; fin_cases a <;> rfl
    simp only [hchi, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    unfold zeroCount; ring
  simp only [mu, sub_mul, Finset.sum_sub_distrib]
  rw [hsingle A, hsingle B]; ring

private lemma line_inversion_zero {t : Nat} (ν : (Fin t → Fin 3) → Int)
    (U : Finset (Fin t))
    (hchar : ∀ ξ : Fin t → Fin 3, supp ξ ⊆ U → (∑ v ∈ CanonLines t, ν v * chi3 (dot ξ v)) = 0)
    (hhigh : ∀ v ∈ CanonLines t, U.card < (supp v).card → ν v = 0)
    (w : Fin t → Fin 3) (hw : w ∈ CanonLines t) (hwU : supp w = U) :
    ν w = 0 := by
  have hsum0 : (∑ ξ ∈ charSet U, chi3 (dot ξ w) * (∑ v ∈ CanonLines t, ν v * chi3 (dot ξ v))) = 0 := by
    apply Finset.sum_eq_zero; intro ξ hξ
    rw [hchar ξ (Finset.mem_filter.mp hξ).2, mul_zero]
  simp_rw [Finset.mul_sum] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hterm : ∀ v ∈ CanonLines t,
      (∑ ξ ∈ charSet U, chi3 (dot ξ w) * (ν v * chi3 (dot ξ v))) =
      ν v * ((if (∀ i ∈ U, w i + v i = 0) then 2 * (3 : Int) ^ U.card else 0) +
             (if (∀ i ∈ U, w i - v i = 0) then 2 * (3 : Int) ^ U.card else 0)) := by
    intro v _
    have h1 : ∀ ξ, chi3 (dot ξ w) * (ν v * chi3 (dot ξ v)) =
        ν v * (chi3 (dot ξ (fun i => w i + v i)) + chi3 (dot ξ (fun i => w i - v i))) := by
      intro ξ
      rw [dot_add_right, dot_sub_right, ← chi3_mul_eq]; ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, sum_chi3_dot]
  have hsum1 : (∑ v ∈ CanonLines t,
      ν v * ((if (∀ i ∈ U, w i + v i = 0) then 2 * (3 : Int) ^ U.card else 0) +
             (if (∀ i ∈ U, w i - v i = 0) then 2 * (3 : Int) ^ U.card else 0))) = 0 := by
    calc ∑ v ∈ CanonLines t,
          ν v * ((if (∀ i ∈ U, w i + v i = 0) then 2 * (3 : Int) ^ U.card else 0) +
                 (if (∀ i ∈ U, w i - v i = 0) then 2 * (3 : Int) ^ U.card else 0))
        = ∑ v ∈ CanonLines t, ∑ ξ ∈ charSet U, chi3 (dot ξ w) * (ν v * chi3 (dot ξ v)) :=
          Finset.sum_congr rfl (fun v hv => (hterm v hv).symm)
      _ = 0 := hsum0
  have honly : ∀ v ∈ CanonLines t, v ≠ w →
      ν v * ((if (∀ i ∈ U, w i + v i = 0) then 2 * (3 : Int) ^ U.card else 0) +
             (if (∀ i ∈ U, w i - v i = 0) then 2 * (3 : Int) ^ U.card else 0)) = 0 := by
    intro v hv hne
    by_cases hν : ν v = 0
    · simp [hν]
    · have hle : (supp v).card ≤ U.card := not_lt.mp (fun hlt => hν (hhigh v hv hlt))
      have hno_add : ¬ ∀ i ∈ U, w i + v i = 0 := by
        intro hadd
        have hsub : U ⊆ supp v := by
          intro i hi
          have hwi : w i ≠ 0 := by
            rw [← hwU] at hi; exact (Finset.mem_filter.mp hi).2
          have hvi : v i = -w i := eq_neg_of_add_eq_zero_right (hadd i hi)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hvi]; exact neg_ne_zero.mpr hwi
        have hsupp_eq : supp v = U := (Finset.eq_of_subset_of_card_le hsub hle).symm
        have hveq : v = -w := by
          funext i; by_cases hi : i ∈ U
          · exact eq_neg_of_add_eq_zero_right (hadd i hi)
          · have hwi : w i = 0 := by
              by_contra h; exact hi (hwU ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hvi : v i = 0 := by
              by_contra h; exact hi (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hvi, hwi]
        have hcanon_eq : v = w := by
          have hv1 := canon_of_isCanon (Finset.mem_filter.mp hv).2
          have hw1 := canon_of_isCanon (Finset.mem_filter.mp hw).2
          rw [← hv1, hveq, canon_neg, hw1]
        exact hne hcanon_eq
      have hno_sub : ¬ ∀ i ∈ U, w i - v i = 0 := by
        intro hsub'
        have hsub : U ⊆ supp v := by
          intro i hi
          have hwi : w i ≠ 0 := by
            rw [← hwU] at hi; exact (Finset.mem_filter.mp hi).2
          have hvi : v i = w i := (sub_eq_zero.mp (hsub' i hi)).symm
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hvi]; exact hwi
        have hsupp_eq : supp v = U := (Finset.eq_of_subset_of_card_le hsub hle).symm
        have hveq : v = w := by
          funext i; by_cases hi : i ∈ U
          · exact (sub_eq_zero.mp (hsub' i hi)).symm
          · have hwi : w i = 0 := by
              by_contra h; exact hi (hwU ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hvi : v i = 0 := by
              by_contra h; exact hi (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [hvi, hwi]
        exact hne hveq
      rw [if_neg hno_add, if_neg hno_sub, add_zero, mul_zero]
  rw [Finset.sum_eq_single w honly (fun h => absurd hw h)] at hsum1
  have hsub_self : ∀ i ∈ U, w i - w i = 0 := fun i _ => sub_self _
  rw [if_pos hsub_self] at hsum1
  have hcoeff_pos : (0 : Int) <
      (if (∀ i ∈ U, w i + w i = 0) then 2 * (3 : Int) ^ U.card else 0) +
      2 * (3 : Int) ^ U.card := by
    have hp : (0 : Int) < 2 * (3 : Int) ^ U.card := by positivity
    split_ifs <;> linarith
  exact (mul_eq_zero.mp hsum1).resolve_right (ne_of_gt hcoeff_pos)

private lemma nu_zero_below {t : Nat} (ν : (Fin t → Fin 3) → Int) (bound : Nat)
    (hchar : ∀ ξ : Fin t → Fin 3, (supp ξ).card ≤ bound →
      (∑ v ∈ CanonLines t, ν v * chi3 (dot ξ v)) = 0)
    (hhigh : ∀ v ∈ CanonLines t, bound < (supp v).card → ν v = 0) :
    ∀ v ∈ CanonLines t, ν v = 0 := by

  have hdown : ∀ k : Nat, ∀ v ∈ CanonLines t, bound < (supp v).card + k → ν v = 0 := by
    intro k
    induction k with
    | zero => intro v hv hlt; exact hhigh v hv (by omega)
    | succ k ih =>
      intro v hv hlt
      by_cases hgt : bound < (supp v).card + k
      · exact ih v hv hgt
      · have heq : (supp v).card + k = bound := by omega
        apply line_inversion_zero ν (supp v)
        · intro ξ hξ
          exact hchar ξ (le_trans (Finset.card_le_card hξ) (by omega))
        · intro u hu hcard
          exact ih u hu (by omega)
        · exact hv
        · rfl
  intro v hv
  exact hdown (bound + 1) v hv (by omega)

private lemma mu_eq_zero_of_all_zeroCount {t m : Nat} {A B : Fin t → Fin m → Fin 3}
    (h : ∀ ξ : Fin t → Fin 3, zeroCount A ξ = zeroCount B ξ) :
    ∀ v ∈ CanonLines t, mu A B v = 0 := by
  apply nu_zero_below (mu A B) t
  · intro ξ _; rw [sum_mu_chi3, h ξ, sub_self, mul_zero]
  · intro v _ hlt
    have : (supp v).card ≤ t := le_trans (Finset.card_le_univ _) (by simp)
    omega

private def fullVec {d : Nat} (x : Fin d → Bool) : Fin (d + 1) → Fin 3 :=
  Fin.cons 1 (fun i => if x i then 2 else 1)

private def restrictVec {t : Nat} (s : Fin t → Fin 3) (T : Finset (Fin t)) : Fin t → Fin 3 :=
  fun i => if i ∈ T then s i else 0

private lemma fullVec_isCanon {d : Nat} (x : Fin d → Bool) : isCanon (fullVec x) := by
  refine Or.inr ⟨0, rfl, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

private lemma fullVec_supp {d : Nat} (x : Fin d → Bool) : supp (fullVec x) = Finset.univ := by
  ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine Fin.cases ?_ ?_ i
  · simp [fullVec]
  · intro j; simp only [fullVec, Fin.cons_succ]; cases x j <;> decide

private lemma fullVec_inj {d : Nat} : Function.Injective (@fullVec d) := by
  intro x y h
  ext i
  have hi := congrFun h i.succ
  simp only [fullVec, Fin.cons_succ] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

private lemma fin3_eq_ite_two {a : Fin 3} (ha : a ≠ 0) :
    a = if decide (a = 2) then 2 else 1 := by
  fin_cases a <;> first | contradiction | decide

private lemma fin3_neg_eq_ite_two {a : Fin 3} (ha : a ≠ 0) :
    (if !decide (a = 2) then (2 : Fin 3) else 1) = -a := by
  fin_cases a <;> first | contradiction | decide

private lemma canon_full_eq_fullVec {d : Nat} {v : Fin (d + 1) → Fin 3}
    (hv : v ∈ CanonLines (d + 1)) (hsupp : supp v = Finset.univ) :
    ∃ x : Fin d → Bool, v = fullVec x := by
  have hv0_ne : v 0 ≠ 0 := by
    have h0 : (0 : Fin (d + 1)) ∈ supp v := hsupp ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp h0).2
  have hv0 : v 0 = 1 := by
    rcases (Finset.mem_filter.mp hv).2 with h0 | ⟨i, hi1, hlt⟩
    · exfalso; exact hv0_ne (by simp [h0])
    · by_cases hi0 : i = 0
      · subst hi0; exact hi1
      · have h0lt : (0 : Fin (d + 1)) < i := Fin.pos_of_ne_zero hi0
        exact absurd (hlt 0 h0lt) hv0_ne
  refine ⟨fun i => decide (v i.succ = 2), ?_⟩
  funext j
  refine Fin.cases ?_ ?_ j
  · exact hv0
  · intro i
    have hne : v i.succ ≠ 0 := by
      have hm : i.succ ∈ supp v := hsupp ▸ Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    simp only [fullVec, Fin.cons_succ]
    exact fin3_eq_ite_two hne

private def muOf {d : Nat} (g : (Fin d → Bool) → Int) (v : Fin (d + 1) → Fin 3) : Int :=
  ∑ x : Fin d → Bool, ∑ T : Finset (Fin (d + 1)),
    if canon (restrictVec (fullVec x) T) = v then (-1 : Int) ^ ((d + 1) - T.card) * g x else 0

private lemma supp_restrictVec_fullVec {d : Nat} (x : Fin d → Bool) (T : Finset (Fin (d + 1))) :
    supp (restrictVec (fullVec x) T) = T := by
  ext i
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [restrictVec]
  by_cases hi : i ∈ T
  · simp only [hi, ite_true, iff_true]
    have : i ∈ supp (fullVec x) := fullVec_supp x ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp this).2
  · simp [hi]

private lemma muOf_fullVec {d : Nat} (g : (Fin d → Bool) → Int) (x : Fin d → Bool) :
    muOf g (fullVec x) = g x := by
  unfold muOf
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single Finset.univ]
    · have hres : restrictVec (fullVec x) Finset.univ = fullVec x := by
        ext i; simp [restrictVec]
      rw [hres, canon_of_isCanon (fullVec_isCanon x), if_pos rfl,
          Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
    · intro T _ hT
      rw [if_neg]
      intro heq
      have hs := congrArg supp heq
      rw [supp_canon, supp_restrictVec_fullVec, fullVec_supp] at hs
      exact hT hs
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero; intro T _
    rw [if_neg]
    intro heq
    have hs := congrArg supp heq
    rw [supp_canon, supp_restrictVec_fullVec, fullVec_supp] at hs
    subst hs
    have hres : restrictVec (fullVec y) Finset.univ = fullVec y := by
      ext i; simp [restrictVec]
    rw [hres, canon_of_isCanon (fullVec_isCanon y)] at heq
    exact hy (fullVec_inj heq)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_muOf_chi3_lt {d : Nat} (g : (Fin d → Bool) → Int)
    (ξ : Fin (d + 1) → Fin 3) (hlt : (supp ξ).card < d + 1) :
    (∑ v ∈ CanonLines (d + 1), muOf g v * chi3 (dot ξ v)) = 0 := by
  have h0 : ∃ i0 : Fin (d + 1), ξ i0 = 0 := by
    by_contra hall; push_neg at hall
    have : supp ξ = Finset.univ := by ext i; simp [supp, hall i]
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt; omega
  rcases h0 with ⟨i0, hi0⟩

  have hswap : (∑ v ∈ CanonLines (d + 1), muOf g v * chi3 (dot ξ v)) =
      ∑ x : Fin d → Bool, ∑ T : Finset (Fin (d + 1)),
        (-1 : Int) ^ ((d + 1) - T.card) * g x * chi3 (dot ξ (restrictVec (fullVec x) T)) := by
    simp only [muOf, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    have hite : ∀ v : Fin (d + 1) → Fin 3,
        (if canon (restrictVec (fullVec x) T) = v then (-1 : Int) ^ ((d + 1) - T.card) * g x else 0) *
          chi3 (dot ξ v) =
        if canon (restrictVec (fullVec x) T) = v then
          (-1 : Int) ^ ((d + 1) - T.card) * g x * chi3 (dot ξ (restrictVec (fullVec x) T)) else 0 := by
      intro v; split_ifs with h
      · rw [← h, chi3_dot_canon]
      · simp
    simp_rw [hite]
    rw [Finset.sum_ite_eq, if_pos (canon_mem _)]
  rw [hswap]
  apply Finset.sum_eq_zero; intro x _

  let tog : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) :=
    fun T => if i0 ∈ T then T.erase i0 else insert i0 T
  have htog_inv : ∀ T, tog (tog T) = T := by
    intro T; dsimp only [tog]
    by_cases h : i0 ∈ T
    · rw [if_pos h, if_neg (Finset.notMem_erase _ _), Finset.insert_erase h]
    · rw [if_neg h, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert h]
  have htog_dot : ∀ T, dot ξ (restrictVec (fullVec x) (tog T)) =
      dot ξ (restrictVec (fullVec x) T) := by
    intro T; apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = i0
    · subst hi; simp [hi0]
    · by_cases hT : i0 ∈ T <;> simp [tog, restrictVec, hT, hi]
  have htog_sign : ∀ T, (-1 : Int) ^ ((d + 1) - (tog T).card) =
      -((-1 : Int) ^ ((d + 1) - T.card)) := by
    intro T; dsimp only [tog]
    have hle : T.card ≤ d + 1 := le_trans (Finset.card_le_univ _) (by simp)
    by_cases h : i0 ∈ T
    · rw [if_pos h]
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i0, h⟩
      have hcard : (T.erase i0).card = T.card - 1 := Finset.card_erase_of_mem h
      have hexp : (d + 1) - (T.erase i0).card = ((d + 1) - T.card) + 1 := by omega
      rw [hexp, pow_succ]; ring
    · rw [if_neg h]
      have hcard : (insert i0 T).card = T.card + 1 := Finset.card_insert_of_notMem h
      have hlt' : T.card < d + 1 := by
        have hss : T ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun heq => h (heq ▸ Finset.mem_univ _))
        simpa using Finset.card_lt_card hss
      have hexp : (d + 1) - T.card = ((d + 1) - (insert i0 T).card) + 1 := by omega
      rw [hexp, pow_succ]; ring
  let e : Finset (Fin (d + 1)) ≃ Finset (Fin (d + 1)) :=
    ⟨tog, tog, htog_inv, htog_inv⟩
  set S := ∑ T : Finset (Fin (d + 1)),
    (-1 : Int) ^ ((d + 1) - T.card) * g x * chi3 (dot ξ (restrictVec (fullVec x) T))
  have hneg : S = -S := by
    calc S = ∑ T : Finset (Fin (d + 1)),
            (-1 : Int) ^ ((d + 1) - (tog T).card) * g x * chi3 (dot ξ (restrictVec (fullVec x) (tog T))) :=
          (Equiv.sum_comp e _).symm
      _ = ∑ T : Finset (Fin (d + 1)),
            -((-1 : Int) ^ ((d + 1) - T.card) * g x * chi3 (dot ξ (restrictVec (fullVec x) T))) := by
          apply Finset.sum_congr rfl; intro T _
          rw [htog_sign T, htog_dot T]; ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

private lemma mu_eq_muOf {d m : Nat} {A B : Fin (d + 1) → Fin m → Fin 3}
    (hlt : ∀ ξ : Fin (d + 1) → Fin 3, (supp ξ).card < d + 1 → zeroCount A ξ = zeroCount B ξ) :
    let g : (Fin d → Bool) → Int := fun x => mu A B (fullVec x)
    ∀ v ∈ CanonLines (d + 1), mu A B v = muOf g v := by
  intro g
  let ν : (Fin (d + 1) → Fin 3) → Int := fun v => mu A B v - muOf g v
  have hν0 : ∀ v ∈ CanonLines (d + 1), ν v = 0 := by
    apply nu_zero_below ν d
    · intro ξ hξ
      have hcard : (supp ξ).card < d + 1 := by omega
      simp only [ν, sub_mul, Finset.sum_sub_distrib]
      rw [sum_mu_chi3, hlt ξ hcard, sub_self, mul_zero, sum_muOf_chi3_lt g ξ hcard, sub_self]
    · intro v hv hcard
      have hle : (supp v).card ≤ d + 1 := le_trans (Finset.card_le_univ _) (by simp)
      have heq : (supp v).card = d + 1 := by omega
      have hsupp : supp v = Finset.univ := Finset.eq_univ_of_card _ (by simpa using heq)
      rcases canon_full_eq_fullVec hv hsupp with ⟨x, rfl⟩
      simp only [ν, muOf_fullVec, g, sub_self]
  intro v hv
  have := hν0 v hv
  dsimp only [ν] at this
  omega

private def normA : (d : Nat) → ((Fin d → Bool) → Int) → Nat
  | 0, g => (g Fin.elim0).natAbs
  | d + 1, g =>
    let gp : (Fin d → Bool) → Int := fun x => g (Fin.cons false x)
    let gm : (Fin d → Bool) → Int := fun x => g (Fin.cons true x)
    normA d gp + normA d gm + normA d (fun x => gp x + gm x)

private lemma normA_neg (d : Nat) (g : (Fin d → Bool) → Int) :
    normA d (fun x => -g x) = normA d g := by
  induction d with
  | zero => simp [normA]
  | succ d ih =>
    simp only [normA]
    have h1 := ih (fun x => g (Fin.cons false x))
    have h2 := ih (fun x => g (Fin.cons true x))
    have h3 : (fun x => -g (Fin.cons false x) + -g (Fin.cons true x)) =
        (fun x => -(g (Fin.cons false x) + g (Fin.cons true x))) := by ext x; ring
    rw [h1, h2, h3, ih]

private lemma normA_add_le (d : Nat) (g h : (Fin d → Bool) → Int) :
    normA d (fun x => g x + h x) ≤ normA d g + normA d h := by
  induction d with
  | zero => simp only [normA]; exact Int.natAbs_add_le _ _
  | succ d ih =>
    simp only [normA]
    have h1 := ih (fun x => g (Fin.cons false x)) (fun x => h (Fin.cons false x))
    have h2 := ih (fun x => g (Fin.cons true x)) (fun x => h (Fin.cons true x))
    have h3 := ih (fun x => g (Fin.cons false x) + g (Fin.cons true x))
                  (fun x => h (Fin.cons false x) + h (Fin.cons true x))
    have heq : (fun x => g (Fin.cons false x) + h (Fin.cons false x) +
        (g (Fin.cons true x) + h (Fin.cons true x))) =
        (fun x => (g (Fin.cons false x) + g (Fin.cons true x)) +
        (h (Fin.cons false x) + h (Fin.cons true x))) := by ext x; ring
    rw [heq]; omega

private lemma normA_flip (d : Nat) (g : (Fin d → Bool) → Int) :
    normA d (fun x => g (fun i => !x i)) = normA d g := by
  induction d with
  | zero =>
    simp only [normA]
    have : (fun i : Fin 0 => !(Fin.elim0 i : Bool)) = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [this]
  | succ d ih =>
    simp only [normA]
    have hf1 : ∀ x : Fin d → Bool, g (fun i => !(Fin.cons (α := fun _ => Bool) false x) i) =
        g (Fin.cons true (fun i => !x i)) := by
      intro x; congr 1; ext j; refine Fin.cases ?_ ?_ j <;> simp
    have hf2 : ∀ x : Fin d → Bool, g (fun i => !(Fin.cons (α := fun _ => Bool) true x) i) =
        g (Fin.cons false (fun i => !x i)) := by
      intro x; congr 1; ext j; refine Fin.cases ?_ ?_ j <;> simp
    simp_rw [hf1, hf2]
    have h1 := ih (fun x => g (Fin.cons true x))
    have h2 := ih (fun x => g (Fin.cons false x))
    have h3 : (fun x : Fin d → Bool =>
        g (Fin.cons true (fun i => !x i)) + g (Fin.cons false (fun i => !x i))) =
        fun x => (fun y => g (Fin.cons false y) + g (Fin.cons true y)) (fun i => !x i) := by
      ext x; ring
    have h4 := ih (fun y => g (Fin.cons false y) + g (Fin.cons true y))
    rw [h3, h1, h2, h4]; omega

private lemma normA_ge_pow :
    ∀ (d : Nat) (g : (Fin d → Bool) → Int), (∃ x, g x ≠ 0) → 2 ^ d ≤ normA d g := by
  intro d
  induction d with
  | zero =>
    intro g ⟨x, hx⟩
    have hx0 : x = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hx0; simp only [normA, pow_zero]
    exact Int.natAbs_pos.mpr hx
  | succ d ih =>
    intro g ⟨x, hx⟩
    let gp : (Fin d → Bool) → Int := fun y => g (Fin.cons false y)
    let gm : (Fin d → Bool) → Int := fun y => g (Fin.cons true y)
    have htri_p : normA d gp ≤ normA d (fun y => gp y + gm y) + normA d gm := by
      have h1 := normA_add_le d (fun y => gp y + gm y) (fun y => -gm y)
      have heq : (fun y => gp y + gm y + -gm y) = gp := by ext y; ring
      rw [heq, normA_neg] at h1; exact h1
    have htri_m : normA d gm ≤ normA d (fun y => gp y + gm y) + normA d gp := by
      have h1 := normA_add_le d (fun y => gp y + gm y) (fun y => -gp y)
      have heq : (fun y => gp y + gm y + -gp y) = gm := by ext y; ring
      rw [heq, normA_neg] at h1; exact h1
    have hdef : normA (d + 1) g = normA d gp + normA d gm + normA d (fun y => gp y + gm y) := rfl
    have hsplit : x = Fin.cons (x 0) (fun j => x j.succ) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hsplit] at hx
    cases hx0 : x 0 with
    | false =>
      rw [hx0] at hx
      have hp := ih gp ⟨fun j => x j.succ, hx⟩
      rw [pow_succ]; omega
    | true =>
      rw [hx0] at hx
      have hm := ih gm ⟨fun j => x j.succ, hx⟩
      rw [pow_succ]; omega

private lemma normA_ge_three_halves :
    ∀ (d : Nat) (g : (Fin d → Bool) → Int),
      (∃ x, g x ≠ 0) →
      (∀ x, g (fun i => !x i) = (-1 : Int) ^ (d + 1) * g x) →
      3 * 2 ^ d ≤ 2 * normA d g := by
  intro d
  induction d with
  | zero =>
    intro g ⟨x, hx⟩ hsym
    have hx0 : x = Fin.elim0 := by ext i; exact Fin.elim0 i
    subst hx0
    have h := hsym Fin.elim0
    have hfl : (fun i : Fin 0 => !(Fin.elim0 i : Bool)) = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [hfl] at h; simp at h; omega
  | succ d ih =>
    intro g ⟨x, hx⟩ hsym
    let gp : (Fin d → Bool) → Int := fun y => g (Fin.cons false y)
    let gm : (Fin d → Bool) → Int := fun y => g (Fin.cons true y)
    have hgm : ∀ y, gm y = (-1 : Int) ^ (d + 2) * gp (fun i => !y i) := by
      intro y
      have h := hsym (Fin.cons false (fun i => !y i))
      have hfl : (fun i : Fin (d + 1) => !(Fin.cons (α := fun _ => Bool) false (fun j => !y j) i)) =
          Fin.cons true y := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hfl] at h; exact h
    have hnorm_eq : normA d gm = normA d gp := by
      have heq : gm = fun y => (-1 : Int) ^ (d + 2) * gp (fun i => !y i) := funext hgm
      rw [heq]
      rcases Nat.even_or_odd (d + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (-1 : Int) ^ (d + 2) = 1 := by
          rw [show d + 2 = 2 * k by omega, pow_mul]; norm_num
        simp_rw [h1, one_mul]; exact normA_flip d gp
      · have h1 : (-1 : Int) ^ (d + 2) = -1 := by
          rw [hk, pow_add, pow_mul]; norm_num
        simp_rw [h1, neg_one_mul]; rw [normA_neg, normA_flip]
    have hgp_nz : ∃ y, gp y ≠ 0 := by
      have hsplit : x = Fin.cons (x 0) (fun j => x j.succ) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hsplit] at hx
      cases hx0 : x 0 with
      | false => rw [hx0] at hx; exact ⟨fun j => x j.succ, hx⟩
      | true =>
        rw [hx0] at hx
        refine ⟨fun j => !x j.succ, ?_⟩
        intro h0
        have h1 := hgm (fun j => x j.succ)
        rw [h0, mul_zero] at h1
        exact hx h1
    have hdef : normA (d + 1) g = normA d gp + normA d gm + normA d (fun y => gp y + gm y) := rfl
    rw [hdef, hnorm_eq]
    by_cases hsum_nz : ∃ y, gp y + gm y ≠ 0
    · have h1 := normA_ge_pow d gp hgp_nz
      have h2 := normA_ge_pow d (fun y => gp y + gm y) hsum_nz
      rw [pow_succ]; omega
    · push_neg at hsum_nz
      have hgp_sym : ∀ y, gp (fun i => !y i) = (-1 : Int) ^ (d + 1) * gp y := by
        intro y
        have h1 := hsum_nz y
        rw [hgm y] at h1
        have h2 : (-1 : Int) ^ (d + 2) * gp (fun i => !y i) = -gp y := by omega
        have h3 := congrArg (fun z : Int => (-1 : Int) ^ (d + 2) * z) h2
        simp only [← mul_assoc, ← pow_add] at h3
        have hev : (-1 : Int) ^ ((d + 2) + (d + 2)) = 1 := by
          rw [show (d + 2) + (d + 2) = 2 * (d + 2) by omega, pow_mul]; norm_num
        rw [hev, one_mul] at h3
        rw [h3, show (-1 : Int) ^ (d + 2) * -gp y = -((-1 : Int) ^ (d + 2)) * gp y by ring]
        congr 1; rw [pow_succ]; ring
      have hih := ih gp hgp_nz hgp_sym
      rw [pow_succ]; omega

private def normASum (d : Nat) (g : (Fin d → Bool) → Int) : Nat :=
  ∑ S : Finset (Fin d), ∑ a : Fin d → Bool,
    if (∀ i ∉ S, a i = false) then
      (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g x else 0).natAbs
    else 0

private lemma normA_eq_sum (d : Nat) (g : (Fin d → Bool) → Int) :
    normA d g = normASum d g := by
  induction d with
  | zero =>
    unfold normA normASum
    have hS : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact Fin.elim0 i
    have hA : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [hS, Finset.sum_singleton, hA, Finset.sum_singleton, if_pos (by intro i; exact Fin.elim0 i)]
    rw [Finset.sum_singleton, if_pos (by intro i; exact Fin.elim0 i)]
  | succ d ih =>
    let gp : (Fin d → Bool) → Int := fun x => g (Fin.cons false x)
    let gm : (Fin d → Bool) → Int := fun x => g (Fin.cons true x)
    simp only [normA]
    rw [ih gp, ih gm, ih (fun x => gp x + gm x)]
    unfold normASum

    let P0 : Finset (Finset (Fin (d + 1))) := Finset.univ.filter (fun S => (0 : Fin (d + 1)) ∈ S)
    let N0 : Finset (Finset (Fin (d + 1))) := Finset.univ.filter (fun S => (0 : Fin (d + 1)) ∉ S)
    have hdisj : Disjoint P0 N0 := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : P0 ∪ N0 = Finset.univ := by
      ext S; simp only [P0, N0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    rw [← hunion, Finset.sum_union hdisj]
    let eBool : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun s => (s 0, fun j => s j.succ)
        left_inv := fun ⟨b, s'⟩ => by ext <;> simp
        right_inv := fun s => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    have hP0 : (∑ S ∈ P0, ∑ a : Fin (d + 1) → Bool,
        if (∀ i ∉ S, a i = false) then
          (∑ x : Fin (d + 1) → Bool, if (∀ i ∈ S, x i = a i) then g x else 0).natAbs else 0) =
        (∑ S : Finset (Fin d), ∑ a : Fin d → Bool,
          if (∀ i ∉ S, a i = false) then
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then gp x else 0).natAbs else 0) +
        (∑ S : Finset (Fin d), ∑ a : Fin d → Bool,
          if (∀ i ∉ S, a i = false) then
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then gm x else 0).natAbs else 0) := by
      rw [← Finset.sum_add_distrib]
      symm
      refine Finset.sum_bij (fun S _ => insert 0 (S.map (Fin.succEmb d))) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      · intro S1 _ S2 _ heq
        ext i
        have := Finset.ext_iff.mp heq i.succ
        simpa [Fin.succ_ne_zero] using this
      · intro S hS
        have h0 : (0 : Fin (d + 1)) ∈ S := (Finset.mem_filter.mp hS).2
        refine ⟨Finset.univ.filter (fun i : Fin d => i.succ ∈ S), Finset.mem_univ _, ?_⟩
        ext j; refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro i; simp [Fin.succ_ne_zero]
      · intro S _
        rw [← Equiv.sum_comp eBool, Fintype.sum_prod_type, Fintype.sum_bool]

        conv_rhs => rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro a _
          have hc1 : (∀ i ∉ insert 0 (S.map (Fin.succEmb d)), eBool (false, a) i = false) ↔
              (∀ i ∉ S, a i = false) := by
            constructor
            · intro h i hi
              have := h i.succ (by simp [Fin.succ_ne_zero, hi])
              simpa [eBool] using this
            · intro h j; refine Fin.cases ?_ ?_ j
              · intro _; simp [eBool]
              · intro i hj; simp only [eBool, Fin.cons_succ]
                exact h i (fun hi => hj (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)))
          by_cases ha : ∀ i ∉ S, a i = false
          · rw [if_pos ha, if_pos (hc1.mpr ha)]
            congr 1
            rw [← Equiv.sum_comp eBool, Fintype.sum_prod_type, Fintype.sum_bool]
            have htrue0 : (∑ x : Fin d → Bool,
                if (∀ i ∈ insert 0 (S.map (Fin.succEmb d)), eBool (true, x) i = eBool (false, a) i)
                then g (eBool (true, x)) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro x _
              rw [if_neg]; intro h
              have := h 0 (Finset.mem_insert_self _ _); simp [eBool] at this
            rw [htrue0, zero_add]
            apply Finset.sum_congr rfl; intro x _
            have hcx : (∀ i ∈ insert 0 (S.map (Fin.succEmb d)), eBool (false, x) i = eBool (false, a) i) ↔
                (∀ i ∈ S, x i = a i) := by
              constructor
              · intro h i hi
                have := h i.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
                simpa [eBool] using this
              · intro h j; refine Fin.cases ?_ ?_ j
                · intro _; simp [eBool]
                · intro i hj; simp only [eBool, Fin.cons_succ]
                  have hi : i ∈ S := by simpa [Fin.succ_ne_zero] using hj
                  exact h i hi
            by_cases hx : ∀ i ∈ S, x i = a i
            · rw [if_pos hx, if_pos (hcx.mpr hx)]; rfl
            · rw [if_neg hx, if_neg (mt hcx.mp hx)]
          · rw [if_neg ha, if_neg (mt hc1.mp ha)]
        · apply Finset.sum_congr rfl; intro a _
          have hc1 : (∀ i ∉ insert 0 (S.map (Fin.succEmb d)), eBool (true, a) i = false) ↔
              (∀ i ∉ S, a i = false) := by
            constructor
            · intro h i hi
              have := h i.succ (by simp [Fin.succ_ne_zero, hi])
              simpa [eBool] using this
            · intro h j; refine Fin.cases ?_ ?_ j
              · intro hj; exfalso; exact hj (Finset.mem_insert_self _ _)
              · intro i hj; simp only [eBool, Fin.cons_succ]
                exact h i (fun hi => hj (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)))
          by_cases ha : ∀ i ∉ S, a i = false
          · rw [if_pos ha, if_pos (hc1.mpr ha)]
            congr 1
            rw [← Equiv.sum_comp eBool, Fintype.sum_prod_type, Fintype.sum_bool]
            have hfalse0 : (∑ x : Fin d → Bool,
                if (∀ i ∈ insert 0 (S.map (Fin.succEmb d)), eBool (false, x) i = eBool (true, a) i)
                then g (eBool (false, x)) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro x _
              rw [if_neg]; intro h
              have := h 0 (Finset.mem_insert_self _ _); simp [eBool] at this
            rw [hfalse0, add_zero]
            apply Finset.sum_congr rfl; intro x _
            have hcx : (∀ i ∈ insert 0 (S.map (Fin.succEmb d)), eBool (true, x) i = eBool (true, a) i) ↔
                (∀ i ∈ S, x i = a i) := by
              constructor
              · intro h i hi
                have := h i.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
                simpa [eBool] using this
              · intro h j; refine Fin.cases ?_ ?_ j
                · intro _; simp [eBool]
                · intro i hj; simp only [eBool, Fin.cons_succ]
                  have hi : i ∈ S := by simpa [Fin.succ_ne_zero] using hj
                  exact h i hi
            by_cases hx : ∀ i ∈ S, x i = a i
            · rw [if_pos hx, if_pos (hcx.mpr hx)]; rfl
            · rw [if_neg hx, if_neg (mt hcx.mp hx)]
          · rw [if_neg ha, if_neg (mt hc1.mp ha)]
    have hN0 : (∑ S ∈ N0, ∑ a : Fin (d + 1) → Bool,
        if (∀ i ∉ S, a i = false) then
          (∑ x : Fin (d + 1) → Bool, if (∀ i ∈ S, x i = a i) then g x else 0).natAbs else 0) =
        ∑ S : Finset (Fin d), ∑ a : Fin d → Bool,
          if (∀ i ∉ S, a i = false) then
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then (gp x + gm x) else 0).natAbs else 0 := by
      symm
      refine Finset.sum_bij (fun S _ => S.map (Fin.succEmb d)) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro S1 _ S2 _ heq
        ext i; have := Finset.ext_iff.mp heq i.succ; simpa using this
      · intro S hS
        have h0 : (0 : Fin (d + 1)) ∉ S := (Finset.mem_filter.mp hS).2
        refine ⟨Finset.univ.filter (fun i : Fin d => i.succ ∈ S), Finset.mem_univ _, ?_⟩
        ext j; refine Fin.cases ?_ ?_ j
        · simp [h0]
        · intro i; simp
      · intro S _
        rw [← Equiv.sum_comp eBool, Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue0 : (∑ a : Fin d → Bool,
            if (∀ i ∉ S.map (Fin.succEmb d), eBool (true, a) i = false) then
              (∑ x : Fin (d + 1) → Bool,
                if (∀ i ∈ S.map (Fin.succEmb d), x i = eBool (true, a) i) then g x else 0).natAbs
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rw [if_neg]; intro h
          have := h 0 (by simp); simp [eBool] at this
        rw [htrue0, zero_add]
        apply Finset.sum_congr rfl; intro a _
        have hc1 : (∀ i ∉ S.map (Fin.succEmb d), eBool (false, a) i = false) ↔
            (∀ i ∉ S, a i = false) := by
          constructor
          · intro h i hi
            have := h i.succ (by simp [hi])
            simpa [eBool] using this
          · intro h j; refine Fin.cases ?_ ?_ j
            · intro _; simp [eBool]
            · intro i hj; simp only [eBool, Fin.cons_succ]
              exact h i (fun hi => hj (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
        by_cases ha : ∀ i ∉ S, a i = false
        · rw [if_pos ha, if_pos (hc1.mpr ha)]
          congr 1
          rw [← Equiv.sum_comp eBool, Fintype.sum_prod_type, Fintype.sum_bool, add_comm,
              ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          have hcx : ∀ b : Bool,
              (∀ i ∈ S.map (Fin.succEmb d), eBool (b, x) i = eBool (false, a) i) ↔
              (∀ i ∈ S, x i = a i) := by
            intro b
            constructor
            · intro h i hi
              have := h i.succ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
              simpa [eBool] using this
            · intro h j hj
              rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
              simpa [eBool] using h i hi
          by_cases hx : ∀ i ∈ S, x i = a i
          · rw [if_pos hx, if_pos ((hcx false).mpr hx), if_pos ((hcx true).mpr hx)]; rfl
          · rw [if_neg hx, if_neg (mt (hcx false).mp hx), if_neg (mt (hcx true).mp hx), add_zero]
        · rw [if_neg ha, if_neg (mt hc1.mp ha)]
    rw [hP0, hN0]

private lemma two_mul_sum_muOf_natAbs {d : Nat} (g : (Fin d → Bool) → Int) :
    2 * (∑ v ∈ CanonLines (d + 1), (muOf g v).natAbs) =
      2 * normA d g + normA d (fun x => g x + g (fun i => !x i)) := by
  rw [normA_eq_sum d g, normA_eq_sum d (fun x => g x + g (fun i => !x i))]
  let C0 : Finset (Fin (d + 1) → Fin 3) := (CanonLines (d + 1)).filter (fun v => v 0 ≠ 0)
  let C1 : Finset (Fin (d + 1) → Fin 3) := (CanonLines (d + 1)).filter (fun v => v 0 = 0)
  have hdisj : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : C0 ∪ C1 = CanonLines (d + 1) := by
    ext v; simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h0 : v 0 = 0
      · exact Or.inr ⟨h, h0⟩
      · exact Or.inl ⟨h, h0⟩
  rw [← hunion, Finset.sum_union hdisj, mul_add]

  have hmu_eq_T : ∀ v ∈ CanonLines (d + 1),
      (muOf g v).natAbs =
      (∑ x : Fin d → Bool,
        if canon (restrictVec (fullVec x) (supp v)) = v then g x else 0).natAbs := by
    intro v _
    have hinner : ∀ x : Fin d → Bool,
        (∑ T : Finset (Fin (d + 1)),
          if canon (restrictVec (fullVec x) T) = v then (-1 : Int) ^ ((d + 1) - T.card) * g x else 0) =
        (-1 : Int) ^ ((d + 1) - (supp v).card) *
          (if canon (restrictVec (fullVec x) (supp v)) = v then g x else 0) := by
      intro x
      rw [Finset.sum_eq_single (supp v)]
      · split_ifs <;> ring
      · intro T _ hT; rw [if_neg]; intro heq
        have hs := congrArg supp heq
        rw [supp_canon, supp_restrictVec_fullVec] at hs; exact hT hs
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold muOf
    simp_rw [hinner, ← Finset.mul_sum, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul]

  have hC0 : (∑ v ∈ C0, (muOf g v).natAbs) = normASum d g := by
    unfold normASum

    let mkV : Finset (Fin d) → (Fin d → Bool) → (Fin (d + 1) → Fin 3) :=
      fun S a => restrictVec (fullVec a) (insert 0 (S.map (Fin.succEmb d)))
    have hmkV_canon : ∀ S a, mkV S a ∈ C0 := by
      intro S a
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine Or.inr ⟨0, ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
        simp [mkV, restrictVec, fullVec]
      · simp [mkV, restrictVec, fullVec]
    have hmkV_supp : ∀ S a, supp (mkV S a) = insert 0 (S.map (Fin.succEmb d)) := fun S a =>
      supp_restrictVec_fullVec a _

    have hrhs : (∑ S : Finset (Fin d), ∑ a : Fin d → Bool,
        if (∀ i ∉ S, a i = false) then
          (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g x else 0).natAbs else 0) =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin d))).sigma
            (fun S => Finset.univ.filter (fun a : Fin d → Bool => ∀ i ∉ S, a i = false)),
          (∑ x : Fin d → Bool, if (∀ i ∈ p.1, x i = p.2 i) then g x else 0).natAbs := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro S _
      rw [Finset.sum_filter]
    rw [hrhs]
    symm
    refine Finset.sum_bij (fun p _ => mkV p.1 p.2) ?_ ?_ ?_ ?_
    · intro p _; exact hmkV_canon p.1 p.2
    · intro ⟨S1, a1⟩ hp1 ⟨S2, a2⟩ hp2 heq
      have ha1 : ∀ i ∉ S1, a1 i = false := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2
      have ha2 : ∀ i ∉ S2, a2 i = false := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).2
      have hS : S1 = S2 := by
        have hs := congrArg supp heq
        rw [hmkV_supp, hmkV_supp] at hs
        ext i; have := Finset.ext_iff.mp hs i.succ; simpa [Fin.succ_ne_zero] using this
      subst hS
      have ha : a1 = a2 := by
        ext i; by_cases hi : i ∈ S1
        · have hi' := congrFun heq i.succ
          simp only [mkV, restrictVec, fullVec, Finset.mem_insert, Finset.mem_map,
            Fin.succ_ne_zero, false_or, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right, hi,
            ite_true, Fin.cons_succ] at hi'
          cases h1 : a1 i <;> cases h2 : a2 i <;> simp_all
        · rw [ha1 i hi, ha2 i hi]
      subst ha; rfl
    · intro v hv
      have hv_canon : isCanon v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hv0_ne : v 0 ≠ 0 := (Finset.mem_filter.mp hv).2
      have hv0 : v 0 = 1 := by
        rcases hv_canon with h0 | ⟨i, hi1, hlt⟩
        · exfalso; exact hv0_ne (by simp [h0])
        · by_cases hi0 : i = 0
          · subst hi0; exact hi1
          · exact absurd (hlt 0 (Fin.pos_of_ne_zero hi0)) hv0_ne
      let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => v i.succ ≠ 0)
      let a : Fin d → Bool := fun i => decide (v i.succ = 2)
      refine ⟨⟨S, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · intro i hi
        have hvi : v i.succ = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [a, hvi]
      · funext j; refine Fin.cases ?_ ?_ j
        · simp [mkV, restrictVec, fullVec, hv0]
        · intro i
          simp only [mkV, restrictVec, fullVec, Finset.mem_insert, Finset.mem_map,
            Fin.succ_ne_zero, false_or, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right,
            Fin.cons_succ]
          by_cases hne : v i.succ ≠ 0
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [if_pos hiS]; simp only [a]
            exact (fin3_eq_ite_two hne).symm
          · push_neg at hne
            have hiS : i ∉ S := fun h => (Finset.mem_filter.mp h).2 hne
            rw [if_neg hiS, hne]
    · intro ⟨S, a⟩ _
      rw [hmu_eq_T (mkV S a) (Finset.mem_filter.mp (hmkV_canon S a)).1, hmkV_supp]
      congr 1; apply Finset.sum_congr rfl; intro x _
      have hiff : canon (restrictVec (fullVec x) (insert 0 (S.map (Fin.succEmb d)))) = mkV S a ↔
          ∀ i ∈ S, x i = a i := by
        have hc : isCanon (restrictVec (fullVec x) (insert 0 (S.map (Fin.succEmb d)))) := by
          refine Or.inr ⟨0, ?_, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
          simp [restrictVec, fullVec]
        rw [canon_of_isCanon hc]
        constructor
        · intro h i hi
          have hi' := congrFun h i.succ
          simp only [mkV, restrictVec, fullVec, Finset.mem_insert, Finset.mem_map,
            Fin.succ_ne_zero, false_or, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right, hi,
            ite_true, Fin.cons_succ] at hi'
          cases h1 : x i <;> cases h2 : a i <;> simp_all
        · intro h; ext j; refine Fin.cases ?_ ?_ j
          · simp [mkV, restrictVec, fullVec]
          · intro i
            simp only [mkV, restrictVec, fullVec, Finset.mem_insert, Finset.mem_map,
              Fin.succ_ne_zero, false_or, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right,
              Fin.cons_succ]
            by_cases hi : i ∈ S
            · rw [if_pos hi, if_pos hi, h i hi]
            · rw [if_neg hi, if_neg hi]
      by_cases hx : ∀ i ∈ S, x i = a i
      · rw [if_pos hx, if_pos (hiff.mpr hx)]
      · rw [if_neg hx, if_neg (mt hiff.mp hx)]

  have hC1 : 2 * (∑ v ∈ C1, (muOf g v).natAbs) =
      normASum d (fun x => g x + g (fun i => !x i)) := by
    unfold normASum

    have hsplit_C1 : (∑ v ∈ C1, (muOf g v).natAbs) =
        ∑ S : Finset (Fin d),
          ∑ v ∈ C1.filter (fun v => supp v = S.map (Fin.succEmb d)), (muOf g v).natAbs := by
      have hmaps : ∀ v ∈ C1, Finset.univ.filter (fun i : Fin d => v i.succ ≠ 0) ∈
          (Finset.univ : Finset (Finset (Fin d))) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro S _
      congr 1; ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hS⟩; refine ⟨hv, ?_⟩
        have hv0 : v 0 = 0 := (Finset.mem_filter.mp hv).2
        ext j; refine Fin.cases ?_ ?_ j
        · simp [supp, hv0]
        · intro i
          have := Finset.ext_iff.mp hS i
          simpa [supp] using this
      · rintro ⟨hv, hS⟩; refine ⟨hv, ?_⟩
        ext i
        have := Finset.ext_iff.mp hS i.succ
        simpa [supp] using this
    rw [hsplit_C1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _
    by_cases hS : S = ∅
    · subst hS
      have hfilt : C1.filter (fun v => supp v = (∅ : Finset (Fin d)).map (Fin.succEmb d)) = {0} := by
        ext v
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsupp⟩
          rw [Finset.map_empty] at hsupp
          funext j; by_contra hne
          have : j ∈ supp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hsupp] at this; exact Finset.notMem_empty _ this
        · rintro rfl
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, rfl⟩, ?_⟩
          rw [Finset.map_empty]; ext j; simp [supp]
      rw [hfilt, Finset.sum_singleton]
      have hA0 : (∑ a : Fin d → Bool,
          if (∀ i ∉ (∅ : Finset (Fin d)), a i = false) then
            (∑ x : Fin d → Bool,
              if (∀ i ∈ (∅ : Finset (Fin d)), x i = a i) then g x + g (fun i => !x i) else 0).natAbs
          else 0) = (∑ x : Fin d → Bool, (g x + g (fun i => !x i))).natAbs := by
        rw [Finset.sum_eq_single (fun _ => false)]
        · rw [if_pos (fun _ _ => rfl)]
          congr 1; apply Finset.sum_congr rfl; intro x _; simp
        · intro a _ ha; rw [if_neg]; intro hall
          exact ha (funext fun i => hall i (Finset.notMem_empty i))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hA0]
      have hmu0 : (muOf g 0).natAbs = (∑ x : Fin d → Bool, g x).natAbs := by
        rw [hmu_eq_T 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)]
        have hs0 : supp (0 : Fin (d + 1) → Fin 3) = ∅ := by ext j; simp [supp]
        rw [hs0]
        congr 1; apply Finset.sum_congr rfl; intro x _
        have hr0 : restrictVec (fullVec x) ∅ = 0 := by ext j; simp [restrictVec]
        rw [hr0, canon_of_isCanon (Or.inl rfl), if_pos rfl]
      rw [hmu0]
      have hsum_flip : (∑ x : Fin d → Bool, g (fun i => !x i)) = ∑ x : Fin d → Bool, g x := by
        let fl : (Fin d → Bool) ≃ (Fin d → Bool) :=
          ⟨fun x i => !x i, fun x i => !x i, fun x => by ext i; simp, fun x => by ext i; simp⟩
        exact Equiv.sum_comp fl g
      rw [Finset.sum_add_distrib, hsum_flip, ← two_mul, Int.natAbs_mul]
      rfl
    ·
      let dom : Finset (Fin d → Bool) := Finset.univ.filter (fun a => ∀ i ∉ S, a i = false)
      let mkW : (Fin d → Bool) → (Fin (d + 1) → Fin 3) :=
        fun a => restrictVec (fullVec a) (S.map (Fin.succEmb d))
      have hW_ne0 : ∀ a, mkW a ≠ 0 := by
        intro a h0
        rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i0, hi0⟩
        have := congrFun h0 i0.succ
        simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
          exists_eq_right, hi0, ite_true, Fin.cons_succ, Pi.zero_apply] at this
        cases ha : a i0 <;> (rw [ha] at this; revert this; decide)
      have hW_mem : ∀ a ∈ dom, canon (mkW a) ∈ C1.filter (fun v => supp v = S.map (Fin.succEmb d)) := by
        intro a _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨canon_mem _, ?_⟩, ?_⟩
        · have h0 : mkW a 0 = 0 := by simp [mkW, restrictVec]
          rcases canon_eq_self_or_neg (mkW a) with hc | hc <;> simp [hc, h0]
        · rw [supp_canon, supp_restrictVec_fullVec]

      have hinner_a : ∀ a ∈ dom,
          (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g x + g (fun i => !x i) else 0).natAbs =
          (muOf g (canon (mkW a))).natAbs := by
        intro a _
        have hc_mem : canon (mkW a) ∈ CanonLines (d + 1) := canon_mem _
        rw [hmu_eq_T _ hc_mem, supp_canon, supp_restrictVec_fullVec]

        have hdisj_x : ∀ x : Fin d → Bool, ¬ ((∀ i ∈ S, x i = a i) ∧ (∀ i ∈ S, x i = !a i)) := by
          intro x ⟨h1, h2⟩
          rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i0, hi0⟩
          have := (h1 i0 hi0).symm.trans (h2 i0 hi0)
          cases a i0 <;> simp at this
        have hiff_x : ∀ x : Fin d → Bool,
            canon (restrictVec (fullVec x) (S.map (Fin.succEmb d))) = canon (mkW a) ↔
            (∀ i ∈ S, x i = a i) ∨ (∀ i ∈ S, x i = !a i) := by
          intro x
          rw [canon_eq_iff]
          constructor
          · rintro (heq | heq)
            · left; intro i hi
              have hi' := congrFun heq i.succ
              simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
                exists_eq_right, hi, ite_true, Fin.cons_succ] at hi'
              cases h1 : x i <;> cases h2 : a i <;> simp_all
            · right; intro i hi
              have hi' := congrFun heq i.succ
              simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
                exists_eq_right, hi, ite_true, Fin.cons_succ, Pi.neg_apply] at hi'
              cases h1 : x i <;> cases h2 : a i <;> (rw [h1, h2] at hi'; first | rfl | (revert hi'; decide))
          · rintro (heq | heq)
            · left; ext j; refine Fin.cases ?_ ?_ j
              · simp [mkW, restrictVec]
              · intro i; simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                  Fin.succ_inj, exists_eq_right, Fin.cons_succ]
                by_cases hi : i ∈ S
                · rw [if_pos hi, if_pos hi, heq i hi]
                · rw [if_neg hi, if_neg hi]
            · right; ext j; refine Fin.cases ?_ ?_ j
              · simp [mkW, restrictVec]
              · intro i; simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                  Fin.succ_inj, exists_eq_right, Fin.cons_succ, Pi.neg_apply]
                by_cases hi : i ∈ S
                · rw [if_pos hi, if_pos hi, heq i hi]; cases a i <;> decide
                · rw [if_neg hi, if_neg hi]; simp
        have hsum_split : (∑ x : Fin d → Bool,
            if canon (restrictVec (fullVec x) (S.map (Fin.succEmb d))) = canon (mkW a) then g x else 0) =
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g x else 0) +
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = !a i) then g x else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          by_cases h1 : ∀ i ∈ S, x i = a i
          · have h2 : ¬ ∀ i ∈ S, x i = !a i := fun h => hdisj_x x ⟨h1, h⟩
            rw [if_pos ((hiff_x x).mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
          · by_cases h2 : ∀ i ∈ S, x i = !a i
            · rw [if_pos ((hiff_x x).mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
            · rw [if_neg (fun h => by rcases (hiff_x x).mp h with ha' | ha' <;> contradiction),
                  if_neg h1, if_neg h2, add_zero]
        rw [hsum_split]
        have hfl_sum : (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = !a i) then g x else 0) =
            ∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g (fun i => !x i) else 0 := by
          let fl : (Fin d → Bool) ≃ (Fin d → Bool) :=
            ⟨fun x i => !x i, fun x i => !x i, fun x => by ext i; simp, fun x => by ext i; simp⟩
          rw [← Equiv.sum_comp fl]
          apply Finset.sum_congr rfl; intro x _
          simp only [fl, Equiv.coe_fn_mk]
          have hcond : (∀ i ∈ S, (!x i) = (!a i)) ↔ (∀ i ∈ S, x i = a i) := by
            constructor <;> intro h i hi
            · have := h i hi; cases hx : x i <;> cases ha : a i <;> simp_all
            · rw [h i hi]
          by_cases hx : ∀ i ∈ S, x i = a i
          · rw [if_pos hx, if_pos (hcond.mpr hx)]
          · rw [if_neg hx, if_neg (mt hcond.mp hx)]
        rw [hfl_sum, ← Finset.sum_add_distrib]
        congr 1; apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp

      have hrhs_dom : (∑ a : Fin d → Bool,
          if (∀ i ∉ S, a i = false) then
            (∑ x : Fin d → Bool, if (∀ i ∈ S, x i = a i) then g x + g (fun i => !x i) else 0).natAbs
          else 0) =
          ∑ a ∈ dom, (muOf g (canon (mkW a))).natAbs := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl hinner_a
      rw [hrhs_dom, ← Finset.sum_fiberwise_of_maps_to hW_mem, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v hv
      have hconst : ∑ a ∈ dom.filter (fun a => canon (mkW a) = v), (muOf g (canon (mkW a))).natAbs =
          ∑ _a ∈ dom.filter (fun a => canon (mkW a) = v), (muOf g v).natAbs := by
        apply Finset.sum_congr rfl; intro a ha; rw [(Finset.mem_filter.mp ha).2]
      rw [hconst, Finset.sum_const, smul_eq_mul]
      congr 1

      have hv_supp : supp v = S.map (Fin.succEmb d) := (Finset.mem_filter.mp hv).2
      have hv_canon : isCanon v := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2
      let a0 : Fin d → Bool := fun i => if i ∈ S then decide (v i.succ = 2) else false
      let a1 : Fin d → Bool := fun i => if i ∈ S then !decide (v i.succ = 2) else false
      have ha0_W : mkW a0 = v := by
        funext j; refine Fin.cases ?_ ?_ j
        · have hv0 : v 0 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          simp [mkW, restrictVec, hv0]
        · intro i
          simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
            exists_eq_right, Fin.cons_succ]
          by_cases hi : i ∈ S
          · rw [if_pos hi]; simp only [a0, hi, ite_true]
            have hne : v i.succ ≠ 0 := by
              have : i.succ ∈ supp v := hv_supp ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp this).2
            exact (fin3_eq_ite_two hne).symm
          · rw [if_neg hi]
            by_contra hne
            have : i.succ ∈ supp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
            rw [hv_supp] at this
            rcases Finset.mem_map.mp this with ⟨i', hi', heq⟩
            exact hi (Fin.succ_inj.mp heq ▸ hi')
      have ha1_W : mkW a1 = -v := by
        funext j; refine Fin.cases ?_ ?_ j
        · have hv0 : v 0 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          simp [mkW, restrictVec, hv0]
        · intro i
          simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
            exists_eq_right, Fin.cons_succ, Pi.neg_apply]
          by_cases hi : i ∈ S
          · rw [if_pos hi]; simp only [a1, hi, ite_true]
            have hne : v i.succ ≠ 0 := by
              have : i.succ ∈ supp v := hv_supp ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp this).2
            exact fin3_neg_eq_ite_two hne
          · rw [if_neg hi]
            have hvi : v i.succ = 0 := by
              by_contra hne
              have : i.succ ∈ supp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
              rw [hv_supp] at this
              rcases Finset.mem_map.mp this with ⟨i', hi', heq⟩
              exact hi (Fin.succ_inj.mp heq ▸ hi')
            simp [hvi]
      have ha_ne : a0 ≠ a1 := by
        intro heq
        rcases Finset.nonempty_iff_ne_empty.mpr hS with ⟨i0, hi0⟩
        have := congrFun heq i0
        simp [a0, a1, hi0] at this
      have hpair : dom.filter (fun a => canon (mkW a) = v) = {a0, a1} := by
        ext a
        simp only [Finset.mem_filter, dom, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨ha, hca⟩
          rw [← canon_of_isCanon hv_canon, canon_eq_iff] at hca
          rcases hca with heq | heq
          · left; ext i; by_cases hi : i ∈ S
            · have hi' := congrFun (heq.trans ha0_W.symm) i.succ
              simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                Fin.succ_inj, exists_eq_right, hi, ite_true, Fin.cons_succ] at hi'
              cases h1 : a i <;> cases h2 : a0 i <;> simp_all
            · rw [ha i hi]; simp [a0, hi]
          · right; ext i; by_cases hi : i ∈ S
            · have hi' := congrFun (heq.trans ha1_W.symm) i.succ
              simp only [mkW, restrictVec, fullVec, Finset.mem_map, Fin.succEmb, Function.Embedding.coeFn_mk,
                Fin.succ_inj, exists_eq_right, hi, ite_true, Fin.cons_succ] at hi'
              cases h1 : a i <;> cases h2 : a1 i <;> simp_all
            · rw [ha i hi]; simp [a1, hi]
        · rintro (rfl | rfl)
          · exact ⟨fun i hi => by simp [a0, hi], by rw [ha0_W, canon_of_isCanon hv_canon]⟩
          · exact ⟨fun i hi => by simp [a1, hi], by rw [ha1_W, canon_neg, canon_of_isCanon hv_canon]⟩
      rw [hpair, Finset.card_pair ha_ne]
  rw [hC0, hC1]

private lemma price_le_of_min_diff {t m : Nat} (ht : 0 < t)
    {A B : Fin t → Fin m → Fin 3}
    (hlt : ∀ ξ : Fin t → Fin 3, (supp ξ).card < t → zeroCount A ξ = zeroCount B ξ)
    (hdiff : ∃ ξ : Fin t → Fin 3, zeroCount A ξ ≠ zeroCount B ξ) :
    price (t - 1) ≤ m := by
  cases t with
  | zero => omega
  | succ d =>
    simp only [Nat.add_sub_cancel]
    let g : (Fin d → Bool) → Int := fun x => mu A B (fullVec x)
    have hmu : ∀ v ∈ CanonLines (d + 1), mu A B v = muOf g v := mu_eq_muOf hlt
    have hg_nz : ∃ x, g x ≠ 0 := by
      by_contra hall; push_neg at hall
      have hzero : ∀ v ∈ CanonLines (d + 1), mu A B v = 0 := by
        intro v hv
        rw [hmu v hv]
        unfold muOf
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro T _
        simp [hall x]
      rcases hdiff with ⟨ξ, hξ⟩
      have h1 := sum_mu_chi3 A B ξ
      have h2 : (∑ v ∈ CanonLines (d + 1), mu A B v * chi3 (dot ξ v)) = 0 := by
        apply Finset.sum_eq_zero; intro v hv; rw [hzero v hv, zero_mul]
      rw [h2] at h1; omega
    have h2l1 : 2 * (∑ v ∈ CanonLines (d + 1), (muOf g v).natAbs) =
        2 * normA d g + normA d (fun x => g x + g (fun i => !x i)) :=
      two_mul_sum_muOf_natAbs g
    have hl1_le : (∑ v ∈ CanonLines (d + 1), (muOf g v).natAbs) ≤ 2 * m := by
      calc ∑ v ∈ CanonLines (d + 1), (muOf g v).natAbs
          = ∑ v ∈ CanonLines (d + 1), (mu A B v).natAbs := by
            apply Finset.sum_congr rfl; intro v hv; rw [hmu v hv]
        _ ≤ 2 * m := sum_mu_natAbs_le A B
    have h4p : 4 * price d ≤ 2 * normA d g + normA d (fun x => g x + g (fun i => !x i)) := by
      unfold price
      by_cases hd0 : d = 0
      · subst hd0
        simp only [ite_true]
        rcases hg_nz with ⟨x, hx⟩
        have hx0 : x = Fin.elim0 := by ext i; exact Fin.elim0 i
        subst hx0
        have hfl : (fun i : Fin 0 => !(Fin.elim0 i : Bool)) = Fin.elim0 := by ext i; exact Fin.elim0 i
        simp only [normA, hfl]
        have hpos : 1 ≤ (g Fin.elim0).natAbs := Int.natAbs_pos.mpr hx
        have h2 : (g Fin.elim0 + g Fin.elim0).natAbs = 2 * (g Fin.elim0).natAbs := by
          rw [← two_mul, Int.natAbs_mul]; rfl
        omega
      · rw [if_neg hd0]
        by_cases hodd : d % 2 = 1
        · rw [if_pos hodd]
          have h1 := normA_ge_pow d g hg_nz
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            ring
          omega
        · rw [if_neg hodd]
          have hge2 : 2 ≤ d := by omega
          have hpow : 2 ^ d = 4 * 2 ^ (d - 2) := by
            conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
            ring
          by_cases hev_nz : ∃ x, g x + g (fun i => !x i) ≠ 0
          · have h1 := normA_ge_pow d g hg_nz
            have h2 := normA_ge_pow d (fun x => g x + g (fun i => !x i)) hev_nz
            omega
          · push_neg at hev_nz
            have hsym : ∀ x, g (fun i => !x i) = (-1 : Int) ^ (d + 1) * g x := by
              intro x
              have h1 := hev_nz x
              have hneg1 : (-1 : Int) ^ (d + 1) = -1 := by
                rw [show d + 1 = 2 * (d / 2) + 1 by omega, pow_add, pow_mul]; norm_num
              rw [hneg1]; omega
            have h3 := normA_ge_three_halves d g hg_nz hsym
            omega
    omega

private lemma exists_small_diff {k m r : Nat} (hm : m < price r)
    {A B : Fin k → Fin m → Fin 3} (hdiff : ∃ ξ : Fin k → Fin 3, zeroCount A ξ ≠ zeroCount B ξ) :
    ∃ ξ : Fin k → Fin 3, (supp ξ).card ≤ r ∧ zeroCount A ξ ≠ zeroCount B ξ := by

  let S : Finset Nat := (Finset.univ.filter (fun ξ : Fin k → Fin 3 => zeroCount A ξ ≠ zeroCount B ξ)).image
    (fun ξ => (supp ξ).card)
  have hSne : S.Nonempty := by
    rcases hdiff with ⟨ξ, hξ⟩
    exact ⟨(supp ξ).card, Finset.mem_image.mpr ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩, rfl⟩⟩
  let t := S.min' hSne
  have ht_mem : t ∈ S := Finset.min'_mem S hSne
  rcases Finset.mem_image.mp ht_mem with ⟨ξ0, hξ0_mem, hξ0_card⟩
  have hξ0_diff : zeroCount A ξ0 ≠ zeroCount B ξ0 := (Finset.mem_filter.mp hξ0_mem).2
  by_cases htr : t ≤ r
  · exact ⟨ξ0, hξ0_card.symm ▸ htr, hξ0_diff⟩
  · exfalso
    have ht_pos : 0 < t := by omega
    let R : Finset (Fin k) := supp ξ0
    have hRcard : R.card = t := hξ0_card
    let eR : Fin t ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
    let Ar : Fin t → Fin m → Fin 3 := fun i j => A (eR i).1 j
    let Br : Fin t → Fin m → Fin 3 := fun i j => B (eR i).1 j

    let lift : (Fin t → Fin 3) → (Fin k → Fin 3) :=
      fun η i => if hi : i ∈ R then η (eR.symm ⟨i, hi⟩) else 0
    have hdot_lift : ∀ (C : Fin k → Fin m → Fin 3) (Cr : Fin t → Fin m → Fin 3),
        (∀ i j, Cr i j = C (eR i).1 j) →
        ∀ η j, dot η (col Cr j) = dot (lift η) (col C j) := by
      intro C Cr hCr η j
      unfold dot col
      rw [← Finset.sum_subset (Finset.subset_univ R) (fun i _ hi => by simp [lift, hi])]
      rw [← Finset.sum_coe_sort R (fun i => lift η i * C i j)]
      rw [← Equiv.sum_comp eR]
      apply Finset.sum_congr rfl; intro i _
      have hi : (eR i).1 ∈ R := (eR i).2
      have heta : (⟨(eR i).1, hi⟩ : R) = eR i := Subtype.eta _ _
      simp only [lift, hi, dite_true, heta, Equiv.symm_apply_apply, hCr]
    have hzc_lift : ∀ η, zeroCount Ar η = zeroCount A (lift η) ∧
        zeroCount Br η = zeroCount B (lift η) := by
      intro η
      constructor <;> (unfold zeroCount; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      · rw [hdot_lift A Ar (fun _ _ => rfl)]
      · rw [hdot_lift B Br (fun _ _ => rfl)]
    have hsupp_lift : ∀ η, (supp (lift η)).card = (supp η).card := by
      intro η
      symm
      refine Finset.card_bij (fun i _ => (eR i).1) ?_ ?_ ?_
      · intro i hi
        have hne : η i ≠ 0 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heta : (⟨(eR i).1, (eR i).2⟩ : R) = eR i := Subtype.eta _ _
        simp only [lift, (eR i).2, dite_true, heta, Equiv.symm_apply_apply]; exact hne
      · intro i1 _ i2 _ heq
        exact eR.injective (Subtype.ext heq)
      · intro i hi
        have hne : lift η i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiR : i ∈ R := by by_contra h; simp [lift, h] at hne
        refine ⟨eR.symm ⟨i, hiR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [lift, hiR] using hne
        · simp
    have hlt_r : ∀ η : Fin t → Fin 3, (supp η).card < t → zeroCount Ar η = zeroCount Br η := by
      intro η hη
      rw [(hzc_lift η).1, (hzc_lift η).2]
      by_contra hne
      have hmem : (supp (lift η)).card ∈ S :=
        Finset.mem_image.mpr ⟨lift η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      have hle : t ≤ (supp (lift η)).card := Finset.min'_le S _ hmem
      rw [hsupp_lift η] at hle; omega
    have hdiff_r : ∃ η : Fin t → Fin 3, zeroCount Ar η ≠ zeroCount Br η := by
      let η0 : Fin t → Fin 3 := fun i => ξ0 (eR i).1
      have hlift0 : lift η0 = ξ0 := by
        funext i; by_cases hi : i ∈ R
        · simp [lift, hi, η0]
        · simp only [lift, hi, dite_false]
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩)
      refine ⟨η0, ?_⟩
      rw [(hzc_lift η0).1, (hzc_lift η0).2, hlift0]; exact hξ0_diff
    have hprice_le : price (t - 1) ≤ m := price_le_of_min_diff ht_pos hlt_r hdiff_r
    have hmono : price r ≤ price (t - 1) := price_mono (by omega)
    omega

private def boolPar {n : Nat} (u : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin n => u i = true)).card % 2 = 1)

private lemma boolPar_update_not {n : Nat} (u : Fin n → Bool) (i0 : Fin n) :
    boolPar (Function.update u i0 (!u i0)) = !boolPar u := by
  unfold boolPar
  let S := Finset.univ.filter (fun i : Fin n => u i = true)
  let S' := Finset.univ.filter (fun i : Fin n => Function.update u i0 (!u i0) i = true)
  have hcard : S'.card = if u i0 = true then S.card - 1 else S.card + 1 := by
    by_cases h : u i0 = true
    · rw [if_pos h]
      have hmem : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have heq : S' = S.erase i0 := by
        ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = i0
        · subst hi; simp [h]
        · simp [Function.update_of_ne hi, hi]
      rw [heq, Finset.card_erase_of_mem hmem]
    · rw [if_neg h]
      have hnmem : i0 ∉ S := fun hm => h (Finset.mem_filter.mp hm).2
      have hu0 : u i0 = false := Bool.eq_false_iff.mpr h
      have heq : S' = insert i0 S := by
        ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi : i = i0
        · subst hi; simp [hu0]
        · simp [Function.update_of_ne hi, hi]
      rw [heq, Finset.card_insert_of_notMem hnmem]
  change decide (S'.card % 2 = 1) = !decide (S.card % 2 = 1)
  by_cases h : u i0 = true
  · have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hcard, if_pos h]
    by_cases hmod : S.card % 2 = 1
    · have : (S.card - 1) % 2 ≠ 1 := by omega
      simp [hmod, this]
    · have : (S.card - 1) % 2 = 1 := by omega
      simp [hmod, this]
  · rw [hcard, if_neg h]
    by_cases hmod : S.card % 2 = 1
    · have : (S.card + 1) % 2 ≠ 1 := by omega
      simp [hmod, this]
    · have : (S.card + 1) % 2 = 1 := by omega
      simp [hmod, this]

private lemma boolPar_not_even {n : Nat} (heven : n % 2 = 0) (u : Fin n → Bool) :
    boolPar (fun i => !u i) = boolPar u := by
  unfold boolPar
  let S := Finset.univ.filter (fun i : Fin n => u i = true)
  let S' := Finset.univ.filter (fun i : Fin n => (!u i) = true)
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    simp [a] at b
  have hunion : S ∪ S' = Finset.univ := by
    ext i; simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases u i <;> simp
  have hsum : S.card + S'.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change decide (S'.card % 2 = 1) = decide (S.card % 2 = 1)
  have hiff : S'.card % 2 = 1 ↔ S.card % 2 = 1 := by omega
  simp [hiff]

private def evenCol {r : Nat} (hr : 2 ≤ r) (b : Bool) (u : Fin (r - 2) → Bool) : Fin r → Fin 3 :=
  fun i =>
    if h0 : i.val = 0 then 1
    else if hlt : i.val - 1 < r - 2 then
      if u ⟨i.val - 1, hlt⟩ then 2 else 1
    else
      if xor (boolPar u) b then 2 else 1

private lemma exists_pair_on_fin_r (r : Nat) (hr : 0 < r) :
    ∃ A B : Fin r → Fin (price (r - 1)) → Fin 3,
      (∀ ξ : Fin r → Fin 3, (supp ξ).card < r → zeroCount A ξ = zeroCount B ξ) ∧
      (∃ ξ : Fin r → Fin 3, zeroCount A ξ ≠ zeroCount B ξ) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hp : price 0 = 1 := rfl
    refine ⟨fun _ _ => 1, fun _ _ => 0, ?_, ?_⟩
    · intro ξ hlt
      have hξ0 : ξ = 0 := by
        funext i; by_contra hne
        have : 1 ≤ (supp ξ).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      subst hξ0; simp [zeroCount, dot]
    · refine ⟨fun _ => 1, ?_⟩
      unfold zeroCount dot col
      simp [Fin.sum_univ_one, hp]
  · by_cases heven : r % 2 = 0
    ·
      have hr2 : 2 ≤ r := by omega
      have hcard_eq : Fintype.card (Fin (r - 2) → Bool) = price (r - 1) := by
        have hodd : (r - 1) % 2 = 1 := by omega
        have hnz : r - 1 ≠ 0 := by omega
        have hsub : r - 1 - 1 = r - 2 := by omega
        simp [price, hnz, hodd, hsub, Fintype.card_pi]
      let eIdx : Fin (price (r - 1)) ≃ (Fin (r - 2) → Bool) :=
        (Fintype.equivFinOfCardEq hcard_eq).symm
      let A : Fin r → Fin (price (r - 1)) → Fin 3 := fun i j => evenCol hr2 false (eIdx j) i
      let B : Fin r → Fin (price (r - 1)) → Fin 3 := fun i j => evenCol hr2 true (eIdx j) i
      refine ⟨A, B, ?_, ?_⟩
      · intro ξ hlt
        have hex0 : ∃ i0 : Fin r, ξ i0 = 0 := by
          by_contra hall; push_neg at hall
          have : supp ξ = Finset.univ := by ext i; simp [supp, hall i]
          rw [this, Finset.card_univ, Fintype.card_fin] at hlt; omega
        rcases hex0 with ⟨i0, hi0⟩

        have hzc_eq : ∀ (f : (Fin (r - 2) → Bool) → (Fin (r - 2) → Bool)),
            Function.Involutive f →
            (∀ u, dot ξ (evenCol hr2 false u) = 0 ↔ dot ξ (evenCol hr2 true (f u)) = 0) →
            zeroCount A ξ = zeroCount B ξ := by
          intro f hinv hpres
          unfold zeroCount
          refine Finset.card_bij (fun j _ => eIdx.symm (f (eIdx j))) ?_ ?_ ?_
          · intro j hj
            have h0 : dot ξ (evenCol hr2 false (eIdx j)) = 0 := (Finset.mem_filter.mp hj).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change dot ξ (evenCol hr2 true (eIdx (eIdx.symm (f (eIdx j))))) = 0
            rw [Equiv.apply_symm_apply]; exact (hpres (eIdx j)).mp h0
          · intro j1 _ j2 _ heq
            have h1 := eIdx.symm.injective heq
            have h2 := hinv.injective h1
            exact eIdx.injective h2
          · intro j hj
            have h0 : dot ξ (evenCol hr2 true (eIdx j)) = 0 := (Finset.mem_filter.mp hj).2
            refine ⟨eIdx.symm (f (eIdx j)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change dot ξ (evenCol hr2 false (eIdx (eIdx.symm (f (eIdx j))))) = 0
              rw [Equiv.apply_symm_apply]
              exact (hpres (f (eIdx j))).mpr (by rw [hinv (eIdx j)]; exact h0)
            · simp [hinv (eIdx j)]
        by_cases h0 : i0.val = 0
        · apply hzc_eq (fun u i => !u i) (fun u => by ext i; simp)
          intro u
          have hneg : dot ξ (evenCol hr2 true (fun i => !u i)) = -dot ξ (evenCol hr2 false u) := by
            rw [← dot_neg_right]
            apply Finset.sum_congr rfl; intro i _
            by_cases hi : i = i0
            · subst hi; simp [hi0]
            · have hi_ne0 : i.val ≠ 0 := fun h => hi (Fin.ext (by omega))
              congr 1; simp only [Pi.neg_apply]; unfold evenCol
              rw [dif_neg hi_ne0, dif_neg hi_ne0]
              by_cases hlt' : i.val - 1 < r - 2
              · rw [dif_pos hlt', dif_pos hlt']
                exact ite_not_two_one (u ⟨i.val - 1, hlt'⟩)
              · rw [dif_neg hlt', dif_neg hlt', boolPar_not_even (by omega)]
                cases boolPar u <;> decide
          rw [hneg, neg_eq_zero]
        · by_cases hlt' : i0.val - 1 < r - 2
          · let k0 : Fin (r - 2) := ⟨i0.val - 1, hlt'⟩
            apply hzc_eq (fun u => Function.update u k0 (!u k0))
              (fun u => by ext j; by_cases h : j = k0 <;> simp [h])
            intro u
            have heq : dot ξ (evenCol hr2 true (Function.update u k0 (!u k0))) =
                dot ξ (evenCol hr2 false u) := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : i = i0
              · subst hi; simp [hi0]
              · congr 1; unfold evenCol
                by_cases hi0' : i.val = 0
                · rw [dif_pos hi0', dif_pos hi0']
                · rw [dif_neg hi0', dif_neg hi0']
                  by_cases hilt : i.val - 1 < r - 2
                  · rw [dif_pos hilt, dif_pos hilt]
                    have hne_k : (⟨i.val - 1, hilt⟩ : Fin (r - 2)) ≠ k0 := by
                      intro h; apply hi; apply Fin.ext
                      have := congrArg Fin.val h; dsimp only [k0] at this; omega
                    rw [Function.update_of_ne hne_k]
                  · rw [dif_neg hilt, dif_neg hilt, boolPar_update_not]
                    cases boolPar u <;> rfl
            rw [heq]
          · apply hzc_eq id (fun _ => rfl)
            intro u
            have heq : dot ξ (evenCol hr2 true u) = dot ξ (evenCol hr2 false u) := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : i = i0
              · subst hi; simp [hi0]
              · have hilt : i.val = 0 ∨ i.val - 1 < r - 2 := by
                  have hne_val : i.val ≠ i0.val := fun h => hi (Fin.ext h)
                  omega
                congr 1; unfold evenCol
                rcases hilt with h1 | h1
                · rw [dif_pos h1, dif_pos h1]
                · by_cases h2 : i.val = 0
                  · rw [dif_pos h2, dif_pos h2]
                  · rw [dif_neg h2, dif_neg h2, dif_pos h1, dif_pos h1]
            dsimp only [id]; rw [heq]
      ·
        by_contra hall; push_neg at hall
        have hmu0 := mu_eq_zero_of_all_zeroCount hall
        let w : Fin r → Fin 3 := evenCol hr2 false (fun _ => false)
        have hw_canon : isCanon w := by
          refine Or.inr ⟨⟨0, hr⟩, ?_, fun j hj => absurd hj (Nat.not_lt_zero j.val)⟩
          simp [w, evenCol]
        have hmw := hmu0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_canon⟩)
        have hA_pos : 0 < (Finset.univ.filter (fun j : Fin (price (r - 1)) => canon (col A j) = w)).card := by
          refine Finset.card_pos.mpr ⟨eIdx.symm (fun _ => false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hcol : col A (eIdx.symm (fun _ => false)) = w := by
            ext i; simp [col, A, w]
          rw [hcol, canon_of_isCanon hw_canon]
        have hB_zero : (Finset.univ.filter (fun j : Fin (price (r - 1)) => canon (col B j) = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ heq
          have hbc : isCanon (col B j) := by
            refine Or.inr ⟨⟨0, hr⟩, ?_, fun i hi => absurd hi (Nat.not_lt_zero i.val)⟩
            simp [col, B, evenCol]
          rw [canon_of_isCanon hbc] at heq
          have hu : eIdx j = fun _ => false := by
            ext k
            have hk_lt : k.val + 1 < r := by have := k.isLt; omega
            have hi := congrFun heq ⟨k.val + 1, hk_lt⟩
            simp only [col, B, w, evenCol] at hi
            have hne0 : k.val + 1 ≠ 0 := by omega
            have hsub : k.val + 1 - 1 < r - 2 := by have := k.isLt; omega
            rw [dif_neg hne0, dif_neg hne0, dif_pos hsub, dif_pos hsub] at hi
            have hidx : (⟨k.val + 1 - 1, hsub⟩ : Fin (r - 2)) = k := Fin.ext (by simp)
            rw [hidx] at hi
            cases h : eIdx j k <;> simp_all
          have hlast := congrFun heq ⟨r - 1, by omega⟩
          simp only [col, B, w, evenCol, hu] at hlast
          have hne0 : r - 1 ≠ 0 := by omega
          have hnotlt : ¬ (r - 1 - 1 < r - 2) := by omega
          rw [dif_neg hne0, dif_neg hne0, dif_neg hnotlt, dif_neg hnotlt] at hlast
          have hpar0 : boolPar (fun _ : Fin (r - 2) => false) = false := by
            unfold boolPar; simp
          rw [hpar0] at hlast
          revert hlast; decide
        unfold mu at hmw; omega
    ·
      have hr3 : 3 ≤ r := by omega
      have hcard_eq : Fintype.card (Fin 3 × (Fin (r - 3) → Bool)) = price (r - 1) := by
        have hnz : r - 1 ≠ 0 := by omega
        have hev : ¬ ((r - 1) % 2 = 1) := by omega
        have hsub : r - 1 - 2 = r - 3 := by omega
        simp [price, hnz, hev, hsub, Fintype.card_pi]
      let eIdx : Fin (price (r - 1)) ≃ (Fin 3 × (Fin (r - 3) → Bool)) :=
        (Fintype.equivFinOfCardEq hcard_eq).symm
      have hr1_ge2 : 2 ≤ r - 1 := by omega
      let oddCol : Bool → Fin 3 → (Fin (r - 3) → Bool) → Fin r → Fin 3 :=
        fun b kind u i =>
          if hlast : i.val = r - 1 then
            if kind = 1 then 0 else 1
          else
            let i' : Fin (r - 1) := ⟨i.val, by omega⟩
            if kind = 0 then
              evenCol hr1_ge2 b u i'
            else if kind = 1 then
              evenCol hr1_ge2 (!b) u i'
            else
              if i.val = 0 then 0 else evenCol hr1_ge2 (!b) u i'
      let A : Fin r → Fin (price (r - 1)) → Fin 3 :=
        fun i j => oddCol false (eIdx j).1 (eIdx j).2 i
      let B : Fin r → Fin (price (r - 1)) → Fin 3 :=
        fun i j => oddCol true (eIdx j).1 (eIdx j).2 i
      refine ⟨A, B, ?_, ?_⟩
      · intro ξ hlt
        have hex0 : ∃ i0 : Fin r, ξ i0 = 0 := by
          by_contra hall; push_neg at hall
          have : supp ξ = Finset.univ := by ext i; simp [supp, hall i]
          rw [this, Finset.card_univ, Fintype.card_fin] at hlt; omega
        rcases hex0 with ⟨i0, hi0⟩
        have hzc_eq : ∀ (f : Fin 3 × (Fin (r - 3) → Bool) → Fin 3 × (Fin (r - 3) → Bool)),
            Function.Involutive f →
            (∀ p, dot ξ (oddCol false p.1 p.2) = 0 ↔ dot ξ (oddCol true (f p).1 (f p).2) = 0) →
            zeroCount A ξ = zeroCount B ξ := by
          intro f hinv hpres
          unfold zeroCount
          refine Finset.card_bij (fun j _ => eIdx.symm (f (eIdx j))) ?_ ?_ ?_
          · intro j hj
            have h0 : dot ξ (oddCol false (eIdx j).1 (eIdx j).2) = 0 := (Finset.mem_filter.mp hj).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change dot ξ (oddCol true (eIdx (eIdx.symm (f (eIdx j)))).1
              (eIdx (eIdx.symm (f (eIdx j)))).2) = 0
            rw [Equiv.apply_symm_apply]; exact (hpres (eIdx j)).mp h0
          · intro j1 _ j2 _ heq
            exact eIdx.injective (hinv.injective (eIdx.symm.injective heq))
          · intro j hj
            have h0 : dot ξ (oddCol true (eIdx j).1 (eIdx j).2) = 0 := (Finset.mem_filter.mp hj).2
            refine ⟨eIdx.symm (f (eIdx j)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change dot ξ (oddCol false (eIdx (eIdx.symm (f (eIdx j)))).1
                (eIdx (eIdx.symm (f (eIdx j)))).2) = 0
              rw [Equiv.apply_symm_apply]
              exact (hpres (f (eIdx j))).mpr (by rw [hinv (eIdx j)]; exact h0)
            · simp [hinv (eIdx j)]
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        by_cases hlast : i0.val = r - 1
        ·
          let f : Fin 3 × (Fin (r - 3) → Bool) → Fin 3 × (Fin (r - 3) → Bool) :=
            fun p => if p.1 = 0 then (1, p.2) else if p.1 = 1 then (0, p.2) else (2, fun k => !p.2 k)
          apply hzc_eq f
          · intro ⟨k, u⟩; fin_cases k <;> simp [f]
          · intro ⟨k, u⟩; fin_cases k
            ·
              change dot ξ (oddCol false 0 u) = 0 ↔ dot ξ (oddCol true (f (0, u)).1 (f (0, u)).2) = 0
              have heq : dot ξ (oddCol true 1 u) = dot ξ (oddCol false 0 u) := by
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hi0]
                · have hil : i.val ≠ r - 1 := fun h => hi (Fin.ext (by omega))
                  simp [oddCol, hil]
              simp only [f, ite_true]; rw [heq]
            ·
              change dot ξ (oddCol false 1 u) = 0 ↔ dot ξ (oddCol true (f (1, u)).1 (f (1, u)).2) = 0
              have heq : dot ξ (oddCol true 0 u) = dot ξ (oddCol false 1 u) := by
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hi0]
                · have hil : i.val ≠ r - 1 := fun h => hi (Fin.ext (by omega))
                  simp [oddCol, hil]
              simp only [f, h10, ite_false, ite_true]; rw [heq]
            ·
              change dot ξ (oddCol false 2 u) = 0 ↔ dot ξ (oddCol true (f (2, u)).1 (f (2, u)).2) = 0
              have hneg : dot ξ (oddCol true 2 (fun j => !u j)) = -dot ξ (oddCol false 2 u) := by
                rw [← dot_neg_right]
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hi0]
                · have hil : i.val ≠ r - 1 := fun h => hi (Fin.ext (by omega))
                  congr 1; simp only [Pi.neg_apply, oddCol, hil, dite_false, h20, h21, ite_false]
                  by_cases h0 : i.val = 0
                  · simp [h0]
                  · simp only [h0, ite_false]; unfold evenCol
                    rw [dif_neg h0, dif_neg h0]
                    by_cases hlt' : i.val - 1 < r - 1 - 2
                    · rw [dif_pos hlt', dif_pos hlt']
                      exact ite_not_two_one (u ⟨i.val - 1, hlt'⟩)
                    · rw [dif_neg hlt', dif_neg hlt']
                      have hpar : boolPar (fun j => !u j) = boolPar u :=
                        boolPar_not_even (by omega) u
                      rw [hpar]; cases boolPar u <;> decide
              simp only [f, h20, h21, ite_false]; rw [hneg, neg_eq_zero]
        · by_cases h0 : i0.val = 0
          ·
            let f : Fin 3 × (Fin (r - 3) → Bool) → Fin 3 × (Fin (r - 3) → Bool) :=
              fun p => if p.1 = 0 then (2, p.2) else if p.1 = 2 then (0, p.2) else (1, fun k => !p.2 k)
            apply hzc_eq f
            · intro ⟨k, u⟩; fin_cases k <;> simp [f]
            · intro ⟨k, u⟩; fin_cases k
              · change dot ξ (oddCol false 0 u) = 0 ↔ dot ξ (oddCol true (f (0, u)).1 (f (0, u)).2) = 0
                have heq : dot ξ (oddCol true 2 u) = dot ξ (oddCol false 0 u) := by
                  apply Finset.sum_congr rfl; intro i _
                  by_cases hi : i = i0
                  · subst hi; simp [hi0]
                  · have hi0' : i.val ≠ 0 := fun h => hi (Fin.ext (by omega))
                    by_cases hil : i.val = r - 1 <;> simp [oddCol, hil, hi0']
                simp only [f, ite_true]; rw [heq]
              · change dot ξ (oddCol false 1 u) = 0 ↔ dot ξ (oddCol true (f (1, u)).1 (f (1, u)).2) = 0
                have hneg : dot ξ (oddCol true 1 (fun j => !u j)) = -dot ξ (oddCol false 1 u) := by
                  rw [← dot_neg_right]
                  apply Finset.sum_congr rfl; intro i _
                  by_cases hi : i = i0
                  · subst hi; simp [hi0]
                  · have hi0' : i.val ≠ 0 := fun h => hi (Fin.ext (by omega))
                    congr 1; simp only [Pi.neg_apply]
                    by_cases hil : i.val = r - 1
                    · simp [oddCol, hil]
                    · simp only [oddCol, hil, dite_false, h10, ite_false, ite_true]; unfold evenCol
                      rw [dif_neg hi0', dif_neg hi0']
                      by_cases hlt' : i.val - 1 < r - 1 - 2
                      · rw [dif_pos hlt', dif_pos hlt']
                        exact ite_not_two_one (u ⟨i.val - 1, hlt'⟩)
                      · rw [dif_neg hlt', dif_neg hlt']
                        have hpar : boolPar (fun j => !u j) = boolPar u :=
                          boolPar_not_even (by omega) u
                        rw [hpar]; cases boolPar u <;> decide
                have h12 : (1 : Fin 3) ≠ 2 := by decide
                simp only [f, h10, h12, ite_false]; rw [hneg, neg_eq_zero]
              · change dot ξ (oddCol false 2 u) = 0 ↔ dot ξ (oddCol true (f (2, u)).1 (f (2, u)).2) = 0
                have heq : dot ξ (oddCol true 0 u) = dot ξ (oddCol false 2 u) := by
                  apply Finset.sum_congr rfl; intro i _
                  by_cases hi : i = i0
                  · subst hi; simp [hi0]
                  · have hi0' : i.val ≠ 0 := fun h => hi (Fin.ext (by omega))
                    by_cases hil : i.val = r - 1 <;> simp [oddCol, hil, hi0']
                simp only [f, h20, ite_false, ite_true]; rw [heq]
          · by_cases hlt' : i0.val - 1 < r - 3
            ·
              let k0 : Fin (r - 3) := ⟨i0.val - 1, hlt'⟩
              apply hzc_eq (fun p => (p.1, Function.update p.2 k0 (!p.2 k0)))
                (fun ⟨k, u⟩ => Prod.ext rfl (by ext j; by_cases h : j = k0 <;> simp [h]))
              intro ⟨k, u⟩
              have heven_eq : ∀ (b : Bool) (i : Fin (r - 1)), i.val ≠ i0.val →
                  evenCol hr1_ge2 (!b) (Function.update u k0 (!u k0)) i = evenCol hr1_ge2 b u i := by
                intro b i hne
                unfold evenCol
                by_cases hi0' : i.val = 0
                · rw [dif_pos hi0', dif_pos hi0']
                · rw [dif_neg hi0', dif_neg hi0']
                  by_cases hilt : i.val - 1 < r - 1 - 2
                  · rw [dif_pos hilt, dif_pos hilt]
                    have hne_k : (⟨i.val - 1, hilt⟩ : Fin (r - 1 - 2)) ≠ k0 := by
                      intro h; apply hne; have := congrArg Fin.val h; dsimp only [k0] at this; omega
                    rw [Function.update_of_ne hne_k]
                  · rw [dif_neg hilt, dif_neg hilt, boolPar_update_not]
                    cases b <;> cases boolPar u <;> rfl
              have heq : dot ξ (oddCol true k (Function.update u k0 (!u k0))) =
                  dot ξ (oddCol false k u) := by
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hi0]
                · have hne : i.val ≠ i0.val := fun h => hi (Fin.ext h)
                  congr 1; simp only [oddCol]
                  by_cases hil : i.val = r - 1
                  · rw [dif_pos hil, dif_pos hil]
                  · rw [dif_neg hil, dif_neg hil]
                    fin_cases k
                    · change evenCol hr1_ge2 true (Function.update u k0 (!u k0)) ⟨i.val, _⟩ =
                        evenCol hr1_ge2 false u ⟨i.val, _⟩
                      exact heven_eq false ⟨i.val, by omega⟩ hne
                    · change evenCol hr1_ge2 (!true) (Function.update u k0 (!u k0)) ⟨i.val, _⟩ =
                        evenCol hr1_ge2 (!false) u ⟨i.val, _⟩
                      exact heven_eq true ⟨i.val, by omega⟩ hne
                    · change (if i.val = 0 then 0 else evenCol hr1_ge2 (!true) (Function.update u k0 (!u k0)) ⟨i.val, _⟩) =
                        (if i.val = 0 then 0 else evenCol hr1_ge2 (!false) u ⟨i.val, _⟩)
                      by_cases hi0' : i.val = 0
                      · simp [hi0']
                      · simp only [hi0', ite_false]; exact heven_eq true ⟨i.val, by omega⟩ hne
              dsimp only; rw [heq]
            ·
              apply hzc_eq id (fun _ => rfl)
              intro ⟨k, u⟩
              have heven_eq : ∀ (b : Bool) (i : Fin (r - 1)), i.val ≠ i0.val →
                  evenCol hr1_ge2 (!b) u i = evenCol hr1_ge2 b u i := by
                intro b i hne
                unfold evenCol
                by_cases hi0' : i.val = 0
                · rw [dif_pos hi0', dif_pos hi0']
                · rw [dif_neg hi0', dif_neg hi0']
                  have hilt : i.val - 1 < r - 1 - 2 := by have := i.isLt; omega
                  rw [dif_pos hilt, dif_pos hilt]
              have heq : dot ξ (oddCol true k u) = dot ξ (oddCol false k u) := by
                apply Finset.sum_congr rfl; intro i _
                by_cases hi : i = i0
                · subst hi; simp [hi0]
                · have hne : i.val ≠ i0.val := fun h => hi (Fin.ext h)
                  congr 1; simp only [oddCol]
                  by_cases hil : i.val = r - 1
                  · rw [dif_pos hil, dif_pos hil]
                  · rw [dif_neg hil, dif_neg hil]
                    fin_cases k
                    · change evenCol hr1_ge2 true u ⟨i.val, _⟩ = evenCol hr1_ge2 false u ⟨i.val, _⟩
                      exact heven_eq false ⟨i.val, by omega⟩ hne
                    · change evenCol hr1_ge2 (!true) u ⟨i.val, _⟩ = evenCol hr1_ge2 (!false) u ⟨i.val, _⟩
                      exact heven_eq true ⟨i.val, by omega⟩ hne
                    · change (if i.val = 0 then 0 else evenCol hr1_ge2 (!true) u ⟨i.val, _⟩) =
                        (if i.val = 0 then 0 else evenCol hr1_ge2 (!false) u ⟨i.val, _⟩)
                      by_cases hi0' : i.val = 0
                      · simp [hi0']
                      · simp only [hi0', ite_false]; exact heven_eq true ⟨i.val, by omega⟩ hne
              dsimp only [id]; rw [heq]
      ·
        by_contra hall; push_neg at hall
        have hmu0 := mu_eq_zero_of_all_zeroCount hall
        let w : Fin r → Fin 3 := oddCol false 0 (fun _ => false)
        have hw0 : w ⟨0, hr⟩ = 1 := by
          have hne : (0 : Nat) ≠ r - 1 := by omega
          simp [w, oddCol, hne, evenCol]
        have hw_canon : isCanon w := Or.inr ⟨⟨0, hr⟩, hw0, fun j hj => absurd hj (Nat.not_lt_zero j.val)⟩
        have hmw := hmu0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_canon⟩)
        have hA_pos : 0 < (Finset.univ.filter (fun j : Fin (price (r - 1)) => canon (col A j) = w)).card := by
          refine Finset.card_pos.mpr ⟨eIdx.symm (0, fun _ => false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hcol : col A (eIdx.symm (0, fun _ => false)) = w := by
            ext i; simp [col, A, w]
          rw [hcol, canon_of_isCanon hw_canon]
        have hB_zero : (Finset.univ.filter (fun j : Fin (price (r - 1)) => canon (col B j) = w)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ heq
          rw [← canon_of_isCanon hw_canon, canon_eq_iff] at heq
          have hw_last : w ⟨r - 1, by omega⟩ = 1 := by simp [w, oddCol]
          rcases hkj : (eIdx j).1 with k
          fin_cases k
          ·
            have hkj' : (eIdx j).1 = 0 := hkj
            have hb0 : col B j ⟨0, hr⟩ = 1 := by
              have hne : (0 : Nat) ≠ r - 1 := by omega
              simp [col, B, hkj', oddCol, hne, evenCol]
            rcases heq with heq | heq
            · have hu : (eIdx j).2 = fun _ => false := by
                ext idx
                have hlt : idx.val + 1 < r := by have := idx.isLt; omega
                have hne_last : idx.val + 1 ≠ r - 1 := by have := idx.isLt; omega
                have hne0 : idx.val + 1 ≠ 0 := by omega
                have hsub : idx.val + 1 - 1 < r - 1 - 2 := by have := idx.isLt; omega
                have hi := congrFun heq ⟨idx.val + 1, hlt⟩
                simp only [col, B, w, hkj', oddCol, hne_last, dite_false, ite_true, evenCol,
                  hne0, hsub, dite_true] at hi
                have hidx : (⟨idx.val + 1 - 1, hsub⟩ : Fin (r - 1 - 2)) = idx := Fin.ext (by simp)
                rw [hidx] at hi
                cases h : (eIdx j).2 idx <;> simp_all
              have hmid := congrFun heq ⟨r - 2, by omega⟩
              have hne_last : r - 2 ≠ r - 1 := by omega
              have hne0 : r - 2 ≠ 0 := by omega
              have hnotlt : ¬ (r - 2 - 1 < r - 1 - 2) := by omega
              simp only [col, B, w, hkj', oddCol, hne_last, dite_false, ite_true, evenCol,
                hne0, hnotlt, hu] at hmid
              have hpar0 : boolPar (fun _ : Fin (r - 3) => false) = false := by
                unfold boolPar; simp
              rw [hpar0] at hmid; revert hmid; decide
            · have h0 := congrFun heq ⟨0, hr⟩
              rw [Pi.neg_apply, hb0, hw0] at h0; revert h0; decide
          ·
            have hkj' : (eIdx j).1 = 1 := hkj
            have hbl : col B j ⟨r - 1, by omega⟩ = 0 := by simp [col, B, hkj', oddCol]
            rcases heq with heq | heq <;>
              (have hl := congrFun heq ⟨r - 1, by omega⟩; simp [hbl, hw_last] at hl)
          ·
            have hkj' : (eIdx j).1 = 2 := hkj
            have hb0 : col B j ⟨0, hr⟩ = 0 := by
              have hne : (0 : Nat) ≠ r - 1 := by omega
              simp [col, B, hkj', oddCol, hne]
            rcases heq with heq | heq <;>
              (have h0 := congrFun heq ⟨0, hr⟩; simp [hb0, hw0] at h0)
        unfold mu at hmw; omega

private lemma exists_pair_on_J {k m r : Nat} (hr : 0 < r) (hpm : price (r - 1) ≤ m)
    (J : Finset (Fin k)) (hJ : J.card = r) :
    ∃ A B : Fin k → Fin m → Fin 3,
      ansAux A Finset.univ ≠ ansAux B Finset.univ ∧
      ∀ S : Finset (Fin k), (ansAux A S ≠ ansAux B S) ↔ J ⊆ S := by
  rcases exists_pair_on_fin_r r hr with ⟨Ar, Br, hlt, ⟨ξr, hdiff⟩⟩
  let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ])).symm
  let A : Fin k → Fin m → Fin 3 := fun i j =>
    if hi : i ∈ J then
      if hj : j.val < price (r - 1) then Ar (eJ.symm ⟨i, hi⟩) ⟨j.val, hj⟩ else 0
    else 0
  let B : Fin k → Fin m → Fin 3 := fun i j =>
    if hi : i ∈ J then
      if hj : j.val < price (r - 1) then Br (eJ.symm ⟨i, hi⟩) ⟨j.val, hj⟩ else 0
    else 0
  have hzc_eq : ∀ ξ : Fin k → Fin 3,
      let ξ' : Fin r → Fin 3 := fun i => ξ (eJ i).1
      zeroCount A ξ = zeroCount Ar ξ' + (m - price (r - 1)) ∧
      zeroCount B ξ = zeroCount Br ξ' + (m - price (r - 1)) := by
    intro ξ ξ'
    have hfor : ∀ (Cr : Fin r → Fin (price (r - 1)) → Fin 3) (C : Fin k → Fin m → Fin 3),
        (∀ i j, C i j = if hi : i ∈ J then
          if hj : j.val < price (r - 1) then Cr (eJ.symm ⟨i, hi⟩) ⟨j.val, hj⟩ else 0 else 0) →
        zeroCount C ξ = zeroCount Cr ξ' + (m - price (r - 1)) := by
      intro Cr C hC
      let L : Finset (Fin m) := Finset.univ.filter (fun j => j.val < price (r - 1))
      let R : Finset (Fin m) := Finset.univ.filter (fun j => ¬ j.val < price (r - 1))
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : L ∪ R = Finset.univ := by
        ext j; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Classical.em _
      unfold zeroCount
      rw [← hunion, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      · refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)
          ?_ ?_ ?_
        · intro j hj
          have hltj : j.val < price (r - 1) := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have hd0 : dot ξ (col C j) = 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hd_eq : dot ξ' (col Cr ⟨j.val, hltj⟩) = dot ξ (col C j) := by
            unfold dot col
            rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [hC, hi])]
            rw [← Finset.sum_coe_sort J (fun i => ξ i * C i j)]
            rw [← Equiv.sum_comp eJ]
            apply Finset.sum_congr rfl; intro i _
            have heta : (⟨(eJ i).1, (eJ i).2⟩ : J) = eJ i := Subtype.eta _ _
            simp [ξ', hC, (eJ i).2, heta, hltj]
          exact hd_eq.trans hd0
        · intro j1 _ j2 _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          have hd0 : dot ξ' (col Cr j) = 0 := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val, lt_of_lt_of_le j.2 hpm⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, j.2⟩, ?_⟩, Fin.ext rfl⟩
          have hd_eq : dot ξ (col C ⟨j.val, lt_of_lt_of_le j.2 hpm⟩) = dot ξ' (col Cr j) := by
            unfold dot col
            rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [hC, hi])]
            rw [← Finset.sum_coe_sort J (fun i => ξ i * C i ⟨j.val, lt_of_lt_of_le j.2 hpm⟩)]
            rw [← Equiv.sum_comp eJ]
            apply Finset.sum_congr rfl; intro i _
            have heta : (⟨(eJ i).1, (eJ i).2⟩ : J) = eJ i := Subtype.eta _ _
            simp [ξ', hC, (eJ i).2, heta, j.2]
          exact hd_eq.trans hd0
      · have hall : R.filter (fun j => dot ξ (col C j) = 0) = R := by
          ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj
          have hge : ¬ j.val < price (r - 1) := (Finset.mem_filter.mp hj).2
          unfold dot col
          apply Finset.sum_eq_zero; intro i _
          by_cases hi : i ∈ J <;> simp [hC, hi, hge]
        rw [hall]
        have hLcard : L.card = price (r - 1) := by
          rw [← Fintype.card_fin (price (r - 1)), ← Finset.card_univ]
          symm
          refine Finset.card_bij (fun (j : Fin (price (r - 1))) _ => (⟨j.val, lt_of_lt_of_le j.2 hpm⟩ : Fin m)) ?_ ?_ ?_
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
          · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have htot : L.card + R.card = m := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
    exact ⟨hfor Ar A (fun _ _ => rfl), hfor Br B (fun _ _ => rfl)⟩
  have hS_iff : ∀ S : Finset (Fin k), (ansAux A S ≠ ansAux B S) ↔ J ⊆ S := by
    intro S
    rw [ne_eq, ansAux_eq_iff_zeroCount]
    constructor
    · intro hne
      by_contra hnot
      apply hne
      intro ξ hξ
      let ξ' : Fin r → Fin 3 := fun i => ξ (eJ i).1
      have hcard_lt : (supp ξ').card < r := by
        rcases Finset.not_subset.mp hnot with ⟨i0, hi0J, hi0S⟩
        have hi0_not : eJ.symm ⟨i0, hi0J⟩ ∉ supp ξ' := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not, ξ',
            Equiv.apply_symm_apply]
          by_contra hne0
          exact hi0S (hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))
        have hss : supp ξ' ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr (fun h => hi0_not (h ▸ Finset.mem_univ _))
        simpa using Finset.card_lt_card hss
      have h1 := (hzc_eq ξ).1
      have h2 := (hzc_eq ξ).2
      rw [h1, h2, hlt ξ' hcard_lt]
    · intro hJS hall
      let ξ : Fin k → Fin 3 := fun i => if hi : i ∈ J then ξr (eJ.symm ⟨i, hi⟩) else 0
      have hsub : supp ξ ⊆ S := by
        intro i hi
        have hne : ξ i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hiJ : i ∈ J := by by_contra h; simp [ξ, h] at hne
        exact hJS hiJ
      have heq := hall ξ hsub
      have h1 := (hzc_eq ξ).1
      have h2 := (hzc_eq ξ).2
      have hξ' : (fun i : Fin r => ξ (eJ i).1) = ξr := by
        ext i; simp [ξ, (eJ i).2]
      rw [hξ'] at h1 h2
      omega
  refine ⟨A, B, (hS_iff Finset.univ).mpr (Finset.subset_univ _), hS_iff⟩

private lemma main_aux (k m r N e u : Nat) (Q : Fin N → Finset (Fin k))
    (hr : 0 < r) (hrk : r ≤ k) (hpm : price (r - 1) ≤ m) (htop : r = k ∨ m < price r) :
    (∀ J : Finset (Fin k), J.card = r → ∃ A B : Fin k → Fin m → Fin 3,
      ansAux A Finset.univ ≠ ansAux B Finset.univ ∧
      ∀ n : Fin N, (ansAux A (Q n) ≠ ansAux B (Q n)) ↔ J ⊆ Q n) ∧
    ((∀ (K : Finset (Fin N)) (y : Fin N → (Fin k → Fin 3) → Nat) (A B : Fin k → Fin m → Fin 3),
      N - K.card ≤ u →
      (K.filter (fun n => ansAux A (Q n) ≠ y n)).card ≤ e →
      (K.filter (fun n => ansAux B (Q n) ≠ y n)).card ≤ e →
      ansAux A Finset.univ = ansAux B Finset.univ) ↔
      ∀ J : Finset (Fin k), J.card = r →
        2 * e + u < (Finset.univ.filter (fun n => J ⊆ Q n)).card) := by
  have hpart1 : ∀ J : Finset (Fin k), J.card = r →
      ∃ A B : Fin k → Fin m → Fin 3,
        ansAux A Finset.univ ≠ ansAux B Finset.univ ∧
        ∀ n : Fin N, (ansAux A (Q n) ≠ ansAux B (Q n)) ↔ J ⊆ Q n := by
    intro J hJ
    rcases exists_pair_on_J hr hpm J hJ with ⟨A, B, hfull, hiff⟩
    exact ⟨A, B, hfull, fun n => hiff (Q n)⟩
  refine ⟨hpart1, ?_⟩
  constructor
  ·
    intro hrec J hJ
    by_contra hle
    push_neg at hle
    set W : Finset (Fin N) := Finset.univ.filter (fun n => J ⊆ Q n)
    rcases hpart1 J hJ with ⟨A, B, hfull, hiff⟩
    have hmin_u : min u W.card ≤ W.card := Nat.min_le_right _ _
    rcases Finset.exists_subset_card_eq hmin_u with ⟨U, hUW, hUcard⟩
    let K : Finset (Fin N) := Finset.univ \ U
    have hKcard : K.card = N - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have hU_le_N : U.card ≤ N := le_trans (Finset.card_le_univ U) (by simp)
    have hNK : N - K.card ≤ u := by rw [hKcard]; omega
    let R : Finset (Fin N) := W \ U
    have hRcard : R.card = W.card - U.card := Finset.card_sdiff_of_subset hUW
    have hR_le : R.card ≤ 2 * e := by omega
    have hmin_e : min e R.card ≤ R.card := Nat.min_le_right _ _
    rcases Finset.exists_subset_card_eq hmin_e with ⟨R1, hR1R, hR1card⟩
    let R2 : Finset (Fin N) := R \ R1
    have hR2card : R2.card = R.card - R1.card := Finset.card_sdiff_of_subset hR1R
    have hR1_le : R1.card ≤ e := by omega
    have hR2_le : R2.card ≤ e := by omega
    let y : Fin N → (Fin k → Fin 3) → Nat := fun n =>
      if n ∈ R1 then ansAux B (Q n) else ansAux A (Q n)
    have hfitA : (K.filter (fun n => ansAux A (Q n) ≠ y n)).card ≤ e := by
      refine le_trans (Finset.card_le_card ?_) hR1_le
      intro n hn
      have hne : ansAux A (Q n) ≠ y n := (Finset.mem_filter.mp hn).2
      by_contra hnR1
      apply hne; simp [y, hnR1]
    have hfitB : (K.filter (fun n => ansAux B (Q n) ≠ y n)).card ≤ e := by
      refine le_trans (Finset.card_le_card ?_) hR2_le
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnK, hne⟩
      have hnR1 : n ∉ R1 := by intro h; apply hne; simp [y, h]
      have hAB : ansAux A (Q n) ≠ ansAux B (Q n) := by
        intro heq; apply hne; simp [y, hnR1, heq]
      have hnW : n ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff n).mp hAB⟩
      have hnU : n ∉ U := (Finset.mem_sdiff.mp hnK).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hnW, hnU⟩, hnR1⟩
    exact hfull (hrec K y A B hNK hfitA hfitB)
  ·
    intro hcov K y A B hNK hfitA hfitB
    by_contra hfull
    have hexJ : ∃ J : Finset (Fin k), J.card = r ∧
        ∀ n : Fin N, J ⊆ Q n → ansAux A (Q n) ≠ ansAux B (Q n) := by
      rcases htop with rfl | hlt
      · refine ⟨Finset.univ, by simp, fun n hsub => ?_⟩
        have hQ : Q n = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun i => hsub (Finset.mem_univ i))
        rw [hQ]; exact hfull
      · have hdiff_zc : ∃ ξ : Fin k → Fin 3, zeroCount A ξ ≠ zeroCount B ξ := by
          by_contra hall; push_neg at hall
          exact hfull ((ansAux_eq_iff_zeroCount A B Finset.univ).mpr (fun ξ _ => hall ξ))
        rcases exists_small_diff hlt hdiff_zc with ⟨ξ, hξcard, hξdiff⟩
        have hneed : r - (supp ξ).card ≤ (Finset.univ \ supp ξ).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.exists_subset_card_eq hneed with ⟨T, hTsub, hTcard⟩
        have hdisj : Disjoint (supp ξ) T :=
          Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
        let J := supp ξ ∪ T
        have hJcard : J.card = r := by
          rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
        refine ⟨J, hJcard, fun n hJQ heq => ?_⟩
        have hsub : supp ξ ⊆ Q n := Finset.Subset.trans Finset.subset_union_left hJQ
        exact hξdiff ((ansAux_eq_iff_zeroCount A B (Q n)).mp heq ξ hsub)
    rcases hexJ with ⟨J, hJcard, hJdiff⟩
    have hcovJ := hcov J hJcard
    set W : Finset (Fin N) := Finset.univ.filter (fun n => J ⊆ Q n)
    have hWK_card : (W \ K).card ≤ u := by
      have hsub : W \ K ⊆ Finset.univ \ K := Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl K)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hWsplit : (W ∩ K).card + (W \ K).card = W.card := Finset.card_inter_add_card_sdiff W K
    have hWsub : W ∩ K ⊆ (K.filter (fun n => ansAux A (Q n) ≠ y n)) ∪
        (K.filter (fun n => ansAux B (Q n) ≠ y n)) := by
      intro n hn
      rcases Finset.mem_inter.mp hn with ⟨hnW, hnK⟩
      have hne := hJdiff n (Finset.mem_filter.mp hnW).2
      by_cases hA : ansAux A (Q n) = y n
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnK, fun hB => hne (hA.trans hB.symm)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnK, hA⟩)
    have hle2e : (W ∩ K).card ≤ 2 * e := by
      calc (W ∩ K).card
          ≤ ((K.filter (fun n => ansAux A (Q n) ≠ y n)) ∪
             (K.filter (fun n => ansAux B (Q n) ≠ y n))).card := Finset.card_le_card hWsub
        _ ≤ (K.filter (fun n => ansAux A (Q n) ≠ y n)).card +
            (K.filter (fun n => ansAux B (Q n) ≠ y n)).card := Finset.card_union_le _ _
        _ ≤ e + e := Nat.add_le_add hfitA hfitB
        _ = 2 * e := by omega
    omega

private lemma card_filter_eq_any {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext a; simp

private lemma card_filter_univ_eq_any {α : Type*} (f1 f2 : Fintype α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 (@Finset.univ α f1)).card =
    (@Finset.filter α p d2 (@Finset.univ α f2)).card := by
  congr 1; ext a; simp

theorem main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k m r N e u : Nat) (Q : Fin N → Finset (Fin k)),
      let price := fun (b : Nat) =>
        if b = 0 then 1 else if b % 2 = 1 then 2^(b-1) else 3*2^(b-2)
      0 < r → r ≤ k → price (r-1) ≤ m → (r = k ∨ m < price r) →
      let Mat := Fin k → Fin m → Fin 3
      let Word := Fin k → Fin 3
      let answer := fun (A : Mat) (S : Finset (Fin k)) (x : Word) =>
        (Finset.univ.filter (fun s : Fin m → Bool =>
          ∀ i ∈ S, (∑ j : Fin m, if s j then A i j else -A i j) = x i)).card
      let full := fun (A : Mat) => answer A Finset.univ
      let fits := fun (A : Mat) (K : Finset (Fin N)) (y : Fin N → Word → Nat) =>
        (K.filter (fun n => answer A (Q n) ≠ y n)).card ≤ e
      (∀ J : Finset (Fin k), J.card = r → ∃ A B : Mat, full A ≠ full B ∧
        ∀ n, (answer A (Q n) ≠ answer B (Q n)) ↔ J ⊆ Q n) ∧
      ((∀ (K : Finset (Fin N)) (y : Fin N → Word → Nat) (A B : Mat),
        N - K.card ≤ u → fits A K y → fits B K y → full A = full B) ↔
        ∀ J : Finset (Fin k), J.card = r →
          2*e+u < (Finset.univ.filter (fun n => J ⊆ Q n)).card) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k m r N e u Q priceLocal hr hrk hpm htop
  have hprice_eq : ∀ b : Nat, priceLocal b = price b := by
    intro b; dsimp only [priceLocal]; unfold price
    by_cases h0 : b = 0
    · simp [h0]
    · by_cases h1 : b % 2 = 1 <;> simp [h0, h1]
  have hpm' : price (r - 1) ≤ m := by rwa [hprice_eq] at hpm
  have htop' : r = k ∨ m < price r := by
    rcases htop with h | h
    · exact Or.inl h
    · rw [hprice_eq] at h; exact Or.inr h
  have hans_eq : ∀ (A : Fin k → Fin m → Fin 3) (S : Finset (Fin k)) (x : Fin k → Fin 3),
      (Finset.univ.filter (fun s : Fin m → Bool =>
        ∀ i ∈ S, (∑ j : Fin m, if s j then A i j else -A i j) = x i)).card =
      ansAux A S x := by
    intro A S x; unfold ansAux signedSum
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'; intro i; apply imp_congr_right; intro _
    exact Iff.of_eq (congrArg (· = x i) (Finset.sum_congr rfl fun j _ => by cases s j <;> simp))
  have hans_fun_eq : ∀ (A : Fin k → Fin m → Fin 3) (S : Finset (Fin k)),
      (fun x : Fin k → Fin 3 =>
        (Finset.univ.filter (fun s : Fin m → Bool =>
          ∀ i ∈ S, (∑ j : Fin m, if s j then A i j else -A i j) = x i)).card) =
      ansAux A S := fun A S => funext (hans_eq A S)
  rcases main_aux k m r N e u Q hr hrk hpm' htop' with ⟨h1, h2⟩
  constructor
  · intro J hJ
    rcases h1 J hJ with ⟨A, B, hfull, hiff⟩
    refine ⟨A, B, ?_, ?_⟩
    · dsimp only; rw [hans_fun_eq, hans_fun_eq]; exact hfull
    · intro n; dsimp only; rw [hans_fun_eq, hans_fun_eq]; exact hiff n
  · constructor
    · intro hrec J hJ
      have hres := h2.mp (fun K y A B hNK hA hB => by
        have heq := hrec K y A B hNK
          (by dsimp only; simp_rw [hans_fun_eq]; exact le_trans (le_of_eq (card_filter_eq_any K _ _ _)) hA)
          (by dsimp only; simp_rw [hans_fun_eq]; exact le_trans (le_of_eq (card_filter_eq_any K _ _ _)) hB)
        dsimp only at heq; rw [hans_fun_eq, hans_fun_eq] at heq; exact heq) J hJ
      exact lt_of_lt_of_eq hres (card_filter_univ_eq_any _ _ _ _ _)
    · intro hcov K y A B hNK hA hB
      dsimp only at hA hB ⊢
      simp_rw [hans_fun_eq] at hA hB
      rw [hans_fun_eq, hans_fun_eq]
      refine h2.mpr (fun J hJ => ?_) K y A B hNK ?_ ?_
      · exact lt_of_lt_of_eq (hcov J hJ) (card_filter_univ_eq_any _ _ _ _ _)
      · exact le_trans (le_of_eq (card_filter_eq_any K _ _ _)) hA
      · exact le_trans (le_of_eq (card_filter_eq_any K _ _ _)) hB

end
end PEqualNP.Outside.L_lib_1852_aux

theorem PEqualNP.Outside.L_lib_1852 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m r N e u : Nat) (Q : Fin N → Finset (Fin k)),
  let price := fun (b : Nat) =>
    if b = 0 then 1 else if b % 2 = 1 then 2^(b-1) else 3*2^(b-2)
  0 < r → r ≤ k → price (r-1) ≤ m → (r = k ∨ m < price r) →
  let Mat := Fin k → Fin m → Fin 3
  let Word := Fin k → Fin 3
  let answer := fun (A : Mat) (S : Finset (Fin k)) (x : Word) =>
    (Finset.univ.filter (fun s : Fin m → Bool =>
      ∀ i ∈ S, (∑ j : Fin m, if s j then A i j else -A i j) = x i)).card
  let full := fun (A : Mat) => answer A Finset.univ
  let fits := fun (A : Mat) (K : Finset (Fin N)) (y : Fin N → Word → Nat) =>
    (K.filter (fun n => answer A (Q n) ≠ y n)).card ≤ e
  (∀ J : Finset (Fin k), J.card = r → ∃ A B : Mat, full A ≠ full B ∧
    ∀ n, (answer A (Q n) ≠ answer B (Q n)) ↔ J ⊆ Q n) ∧
  ((∀ (K : Finset (Fin N)) (y : Fin N → Word → Nat) (A B : Mat),
    N - K.card ≤ u → fits A K y → fits B K y → full A = full B) ↔
    ∀ J : Finset (Fin k), J.card = r →
      2*e+u < (Finset.univ.filter (fun n => J ⊆ Q n)).card)) :=
  PEqualNP.Outside.L_lib_1852_aux.main_proof
