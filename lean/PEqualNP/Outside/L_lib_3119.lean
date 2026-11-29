import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3119_aux

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

private def walsh {R : Type*} [Fintype R] (a b : R → Bool) : ℝ :=
  ∏ i : R, if a i = true ∧ b i = true then (-1 : ℝ) else 1

private lemma walsh_symm {R : Type*} [Fintype R] (a b : R → Bool) :
    walsh a b = walsh b a := by
  unfold walsh
  apply Finset.prod_congr rfl
  intro i _
  by_cases ha : a i = true <;> by_cases hb : b i = true <;> simp [ha, hb]

private lemma walsh_eq_neg_one_pow {R : Type*} [Fintype R] (a b : R → Bool) :
    walsh a b = (-1 : ℝ) ^ (Finset.univ.filter (fun i : R => a i = true ∧ b i = true)).card := by
  unfold walsh
  rw [Finset.prod_ite]
  simp

private lemma neg_one_pow_mod_two (n : ℕ) :
    ((-1 : ℝ) ^ n) = if n % 2 = 1 then -1 else 1 := by
  have h := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, if_neg (by decide)]
    rw [← h, hm, add_zero, pow_mul]
    norm_num
  · rw [hm, if_pos rfl]
    rw [← h, hm, pow_add, pow_mul]
    norm_num

private lemma walsh_ortho {R : Type*} [Fintype R] [DecidableEq R] (a1 a2 : R → Bool) :
    (∑ b : R → Bool, walsh a1 b * walsh a2 b) =
      if a1 = a2 then (2 : ℝ) ^ Fintype.card R else 0 := by
  have hmul : ∀ b : R → Bool, walsh a1 b * walsh a2 b =
      ∏ i : R, (if a1 i = a2 i then (1 : ℝ) else if b i = true then -1 else 1) := by
    intro b
    unfold walsh
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases ha1 : a1 i <;> cases ha2 : a2 i <;> cases hb : b i <;> norm_num
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun i x => if a1 i = a2 i then (1 : ℝ) else if x = true then -1 else 1)]
  have hterm : ∀ i : R,
      (∑ x : Bool, if a1 i = a2 i then (1 : ℝ) else if x = true then -1 else 1) =
        if a1 i = a2 i then 2 else 0 := by
    intro i
    by_cases h : a1 i = a2 i
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  by_cases heq : a1 = a2
  · subst heq
    simp
  · rw [if_neg heq]
    have hex : ∃ i : R, a1 i ≠ a2 i := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

private lemma lindsay_left {R : Type*} [Fintype R] [DecidableEq R]
    (A B : Finset (R → Bool)) (f : (R → Bool) → ℝ) (hf : ∀ a, f a ^ 2 ≤ 1) :
    (∑ a ∈ A, ∑ b ∈ B, f a * walsh a b) ^ 2 ≤
      (2 : ℝ) ^ Fintype.card R * (A.card : ℝ) * (B.card : ℝ) := by
  rw [Finset.sum_comm]
  have hcs : (∑ b ∈ B, ∑ a ∈ A, f a * walsh a b) ^ 2 ≤
      (B.card : ℝ) * ∑ b ∈ B, (∑ a ∈ A, f a * walsh a b) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => ∑ a ∈ A, f a * walsh a b)
    simpa [nsmul_eq_mul] using this
  have hext : (∑ b ∈ B, (∑ a ∈ A, f a * walsh a b) ^ 2) ≤
      ∑ b : R → Bool, (∑ a ∈ A, f a * walsh a b) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => sq_nonneg _)
  have hexpand : (∑ b : R → Bool, (∑ a ∈ A, f a * walsh a b) ^ 2) =
      ∑ a1 ∈ A, ∑ a2 ∈ A, f a1 * f a2 * (∑ b : R → Bool, walsh a1 b * walsh a2 b) := by
    calc (∑ b : R → Bool, (∑ a ∈ A, f a * walsh a b) ^ 2)
        = ∑ b : R → Bool, ∑ a1 ∈ A, ∑ a2 ∈ A, (f a1 * walsh a1 b) * (f a2 * walsh a2 b) := by
          apply Finset.sum_congr rfl; intro b _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a1 _
          rw [Finset.mul_sum]
      _ = ∑ a1 ∈ A, ∑ b : R → Bool, ∑ a2 ∈ A, (f a1 * walsh a1 b) * (f a2 * walsh a2 b) :=
          Finset.sum_comm
      _ = ∑ a1 ∈ A, ∑ a2 ∈ A, ∑ b : R → Bool, (f a1 * f a2) * (walsh a1 b * walsh a2 b) := by
          apply Finset.sum_congr rfl; intro a1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a2 _
          apply Finset.sum_congr rfl; intro b _; ring
      _ = ∑ a1 ∈ A, ∑ a2 ∈ A, f a1 * f a2 * (∑ b : R → Bool, walsh a1 b * walsh a2 b) := by
          apply Finset.sum_congr rfl; intro a1 _
          apply Finset.sum_congr rfl; intro a2 _
          rw [← Finset.mul_sum]
  have hdiag : (∑ a1 ∈ A, ∑ a2 ∈ A, f a1 * f a2 * (∑ b : R → Bool, walsh a1 b * walsh a2 b)) =
      ∑ a ∈ A, f a ^ 2 * (2 : ℝ) ^ Fintype.card R := by
    apply Finset.sum_congr rfl; intro a1 ha1
    simp_rw [walsh_ortho]
    rw [Finset.sum_eq_single a1]
    · simp [sq]
    · intro a2 _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot ha1)
  have hbound : (∑ a ∈ A, f a ^ 2 * (2 : ℝ) ^ Fintype.card R) ≤
      (A.card : ℝ) * (2 : ℝ) ^ Fintype.card R := by
    have hle : (∑ a ∈ A, f a ^ 2 * (2 : ℝ) ^ Fintype.card R) ≤
        ∑ _a ∈ A, (1 : ℝ) * (2 : ℝ) ^ Fintype.card R :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hf a) (by positivity))
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  calc (∑ b ∈ B, ∑ a ∈ A, f a * walsh a b) ^ 2
      ≤ (B.card : ℝ) * ∑ b ∈ B, (∑ a ∈ A, f a * walsh a b) ^ 2 := hcs
    _ ≤ (B.card : ℝ) * ∑ b : R → Bool, (∑ a ∈ A, f a * walsh a b) ^ 2 :=
        mul_le_mul_of_nonneg_left hext hB0
    _ = (B.card : ℝ) * ∑ a ∈ A, f a ^ 2 * (2 : ℝ) ^ Fintype.card R := by rw [hexpand, hdiag]
    _ ≤ (B.card : ℝ) * ((A.card : ℝ) * (2 : ℝ) ^ Fintype.card R) :=
        mul_le_mul_of_nonneg_left hbound hB0
    _ = (2 : ℝ) ^ Fintype.card R * (A.card : ℝ) * (B.card : ℝ) := by ring

private lemma lindsay_right {R : Type*} [Fintype R] [DecidableEq R]
    (A B : Finset (R → Bool)) (g : (R → Bool) → ℝ) (hg : ∀ b, g b ^ 2 ≤ 1) :
    (∑ a ∈ A, ∑ b ∈ B, g b * walsh a b) ^ 2 ≤
      (2 : ℝ) ^ Fintype.card R * (A.card : ℝ) * (B.card : ℝ) := by
  rw [Finset.sum_comm]
  have heq : (∑ b ∈ B, ∑ a ∈ A, g b * walsh a b) = ∑ b ∈ B, ∑ a ∈ A, g b * walsh b a := by
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    rw [walsh_symm]
  rw [heq]
  have h := lindsay_left B A g hg
  linarith

private lemma foldl_range_succ {α : Type*} (f : α → ℕ → α) (z : α) (k : ℕ) :
    (List.range (k + 1)).foldl f z = f ((List.range k).foldl f z) k := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma card_split_prefix (q : ℕ) (a b : Fin q) :
    ((Finset.range (q - 1)).filter (fun k => ¬ (a.val ≤ k ↔ b.val ≤ k))).card =
      max a.val b.val - min a.val b.val := by
  let lo := min a.val b.val
  let hi := max a.val b.val
  have hhi_lt : hi < q := max_lt a.isLt b.isLt
  have hset : (Finset.range (q - 1)).filter (fun k => ¬ (a.val ≤ k ↔ b.val ≤ k)) =
      Finset.Ico lo hi := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lo, hi]
    constructor
    · rintro ⟨_, hne⟩
      by_cases hab : a.val ≤ b.val
      · rw [min_eq_left hab, max_eq_right hab]
        by_contra hnot; push Not at hnot
        have : a.val ≤ k ↔ b.val ≤ k := by omega
        exact hne this
      · rw [min_eq_right (le_of_not_ge hab), max_eq_left (le_of_not_ge hab)]
        by_contra hnot; push Not at hnot
        have : a.val ≤ k ↔ b.val ≤ k := by omega
        exact hne this
    · rintro ⟨hlo, hhi⟩
      refine ⟨by omega, ?_⟩
      by_cases hab : a.val ≤ b.val
      · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
        intro hiff; have := hiff.mp hlo; omega
      · rw [min_eq_right (le_of_not_ge hab)] at hlo; rw [max_eq_left (le_of_not_ge hab)] at hhi
        intro hiff; have := hiff.mpr hlo; omega
  rw [hset, Nat.card_Ico]

open Classical in
set_option maxHeartbeats 800000 in
private lemma main_thm (q g : ℕ) (src dst : Fin g → Fin q)
    (L w seeds : ℕ) (hL : 0 < L) (hseeds : 0 < seeds)
    (visit : Fin seeds → ℕ → Fin q) (init : Fin seeds → Fin (2 ^ w))
    (step : Fin seeds → ℕ → Fin (2 ^ w) → ((Fin g → Bool) × (Fin g → Bool)) → Fin (2 ^ w))
    (read : Fin seeds → Fin (2 ^ w) → Bool) :
    let B := Fin q
    let I := Fin g
    let X := (I → Bool) × (I → Bool)
    let mask := fun (b : B) (x : X) =>
      ((fun i : I => decide (src i = b) && x.1 i),
       (fun i : I => decide (dst i = b) && x.2 i))
    let target := fun x : X => (Finset.univ.filter (fun i : I =>
      x.1 i = true ∧ x.2 i = true)).card % 2 = 1
    let ans := fun (u : Fin seeds) (x : X) => read u
      ((List.range L).foldl (fun z i => step u i z (mask (visit u i) x)) (init u))
    let count := fun u : Fin seeds => (Finset.univ.filter (fun x : X =>
      ans u x = true ↔ target x)).card
    let split := fun (S : Finset B) (a b : B) => ¬ (a ∈ S ↔ b ∈ S)
    (∀ (u : Fin seeds) (S : Finset B),
      let p : ℝ := (count u : ℝ) / (Fintype.card X : ℝ)
      let r := (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card
      let changes := ((Finset.range (L - 1)).filter
        (fun i => split S (visit u i) (visit u (i + 1)))).card
      (2 * p - 1) ^ 2 * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (w * changes)) ∧
    (3 * (seeds * Fintype.card X) ≤ 4 * (∑ u : Fin seeds, count u) →
      seeds ≤ 3 * (Finset.univ.filter (fun u : Fin seeds => ∀ layout : B ≃ B,
        let d := fun left right : B => max (layout left).val (layout right).val -
          min (layout left).val (layout right).val
        (∑ i : I, d (src i) (dst i)) ≤ w *
          (∑ i ∈ Finset.range (L - 1), d (visit u i) (visit u (i + 1))) + 4 * (q - 1))).card) := by
  intro B I X mask target ans count split
  have hpart1 : ∀ (u : Fin seeds) (S : Finset B),
      let p : ℝ := (count u : ℝ) / (Fintype.card X : ℝ)
      let r := (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card
      let changes := ((Finset.range (L - 1)).filter
        (fun i => split S (visit u i) (visit u (i + 1)))).card
      (2 * p - 1) ^ 2 * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (w * changes) := by
    intro u S p r changes
    let chi : X → ℝ := fun x => if target x then 1 else -1
    have hXcard_pos : 0 < Fintype.card X := by
      dsimp [X]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hXcard_pos
    have hbias : (∑ x : X, sgn (ans u x) * chi x) = 2 * (count u : ℝ) - (Fintype.card X : ℝ) := by
      have hterm : ∀ x : X, sgn (ans u x) * chi x =
          if (ans u x = true ↔ target x) then (1 : ℝ) else -1 := by
        intro x
        cases ha : ans u x <;> by_cases ht : target x <;> simp [sgn, chi, ha, ht]
      simp_rw [hterm]
      have hsplit : (∑ x : X, if (ans u x = true ↔ target x) then (1 : ℝ) else -1) =
          (∑ x : X, if (ans u x = true ↔ target x) then (2 : ℝ) else 0) -
          (∑ _x : X, (1 : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> ring
      rw [hsplit]
      have h1 : (∑ x : X, if (ans u x = true ↔ target x) then (2 : ℝ) else 0) = 2 * (count u : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        dsimp [count]; ring
      have h2 : (∑ _x : X, (1 : ℝ)) = (Fintype.card X : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [h1, h2]
    have hp_eq : (2 * p - 1) * (Fintype.card X : ℝ) = ∑ x : X, sgn (ans u x) * chi x := by
      dsimp [p]
      rw [hbias, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hXpos)]
    let R : Finset I := Finset.univ.filter (fun i : I => split S (src i) (dst i))
    let Y := {i : I // i ∉ R} → Bool × Bool
    let combine : Y → ({i : I // i ∈ R} → Bool) → ({i : I // i ∈ R} → Bool) → X :=
      fun y a b =>
        (fun i => if hi : i ∈ R then (if src i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩) else (y ⟨i, hi⟩).1,
         fun i => if hi : i ∈ R then (if src i ∈ S then b ⟨i, hi⟩ else a ⟨i, hi⟩) else (y ⟨i, hi⟩).2)
    let splitX : X → Y × (({i : I // i ∈ R} → Bool) × ({i : I // i ∈ R} → Bool)) :=
      fun x =>
        (fun i => (x.1 i.val, x.2 i.val),
         (fun i => if src i.val ∈ S then x.1 i.val else x.2 i.val,
          fun i => if src i.val ∈ S then x.2 i.val else x.1 i.val))
    let hequivX : X ≃ Y × (({i : I // i ∈ R} → Bool) × ({i : I // i ∈ R} → Bool)) :=
      { toFun := splitX
        invFun := fun p => combine p.1 p.2.1 p.2.2
        left_inv := fun x => by
          apply Prod.ext <;> funext i
          · dsimp [combine, splitX]; split_ifs <;> rfl
          · dsimp [combine, splitX]; split_ifs <;> rfl
        right_inv := fun ⟨y, a, b⟩ => by
          apply Prod.ext
          · funext ⟨i, hi⟩; dsimp [combine, splitX]; simp [hi]
          · apply Prod.ext
            · funext ⟨i, hi⟩; dsimp [combine, splitX]; simp only [hi, ↓reduceDIte]; split_ifs <;> rfl
            · funext ⟨i, hi⟩; dsimp [combine, splitX]; simp only [hi, ↓reduceDIte]; split_ifs <;> rfl }
    have hcard_R : Fintype.card {i : I // i ∈ R} = r := Fintype.card_coe R
    have hcard_X_eq : (Fintype.card X : ℝ) = (Fintype.card Y : ℝ) * (2 : ℝ) ^ (2 * r) := by
      have hc : Fintype.card X = Fintype.card Y * (2 ^ r * 2 ^ r) := by
        rw [Fintype.card_congr hequivX, Fintype.card_prod, Fintype.card_prod]
        have hrb : Fintype.card ({i : I // i ∈ R} → Bool) = 2 ^ r := by
          rw [Fintype.card_fun, Fintype.card_bool, hcard_R]
        rw [hrb]
      rw [hc]
      push_cast
      rw [show 2 * r = r + r by ring, pow_add]
    have hmask_in : ∀ (y : Y) (b0 : B), b0 ∈ S →
        ∀ (a b1 b2 : {i : I // i ∈ R} → Bool),
          mask b0 (combine y a b1) = mask b0 (combine y a b2) := by
      intro y b0 hb0 a b1 b2
      apply Prod.ext <;> funext i
      · dsimp [mask, combine]
        by_cases hsrc : src i = b0
        · by_cases hi : i ∈ R <;> simp [hsrc, hi, hb0]
        · simp [hsrc]
      · dsimp [mask, combine]
        by_cases hdst : dst i = b0
        · by_cases hi : i ∈ R
          · have hsp : split S (src i) (dst i) := (Finset.mem_filter.mp hi).2
            have hsrcN : src i ∉ S := fun hs => hsp ⟨fun _ => hdst ▸ hb0, fun _ => hs⟩
            simp [hdst, hi, hsrcN]
          · simp [hdst, hi]
        · simp [hdst]
    have hmask_out : ∀ (y : Y) (b0 : B), b0 ∉ S →
        ∀ (a1 a2 b : {i : I // i ∈ R} → Bool),
          mask b0 (combine y a1 b) = mask b0 (combine y a2 b) := by
      intro y b0 hb0 a1 a2 b
      apply Prod.ext <;> funext i
      · dsimp [mask, combine]
        by_cases hsrc : src i = b0
        · by_cases hi : i ∈ R <;> simp [hsrc, hi, hb0]
        · simp [hsrc]
      · dsimp [mask, combine]
        by_cases hdst : dst i = b0
        · by_cases hi : i ∈ R
          · have hsp : split S (src i) (dst i) := (Finset.mem_filter.mp hi).2
            have hsrcS : src i ∈ S := by
              by_contra hnot
              exact hsp ⟨fun hs => False.elim (hnot hs), fun hd => False.elim (hb0 (hdst ▸ hd))⟩
            simp [hdst, hi, hsrcS]
          · simp [hdst, hi]
        · simp [hdst]
    let C : Finset ℕ := (Finset.range (L - 1)).filter (fun i => split S (visit u i) (visit u (i + 1)))
    have hCcard : C.card = changes := rfl
    have hfixed_y : ∀ y : Y,
        (∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
          sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2 ≤
          (2 : ℝ) ^ (w * changes) * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) := by
      intro y
      let chiY : ℝ := -((-1 : ℝ) ^ (Finset.univ.filter (fun i : {i : I // i ∉ R} =>
        (y i).1 = true ∧ (y i).2 = true)).card)
      have hchi_fac : ∀ (a b : {i : I // i ∈ R} → Bool),
          chi (combine y a b) = chiY * walsh a b := by
        intro a b
        have hpart : (Finset.univ.filter (fun i : I => (combine y a b).1 i = true ∧ (combine y a b).2 i = true)).card =
            (Finset.univ.filter (fun i : {i : I // i ∉ R} => (y i).1 = true ∧ (y i).2 = true)).card +
            (Finset.univ.filter (fun i : {i : I // i ∈ R} => a i = true ∧ b i = true)).card := by
          let S1 := Rᶜ.filter (fun i : I => (combine y a b).1 i = true ∧ (combine y a b).2 i = true)
          let S2 := R.filter (fun i : I => (combine y a b).1 i = true ∧ (combine y a b).2 i = true)
          have hun : Finset.univ.filter (fun i : I => (combine y a b).1 i = true ∧ (combine y a b).2 i = true) = S1 ∪ S2 := by
            ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
            by_cases hi : i ∈ R <;> simp [hi]
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact (Finset.mem_compl.mp (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).1
          rw [hun, Finset.card_union_of_disjoint hdisj]
          congr 1
          · have hbij : (Finset.univ.filter (fun i : {i : I // i ∉ R} => (y i).1 = true ∧ (y i).2 = true)).image Subtype.val = S1 := by
              ext i
              simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
              constructor
              · rintro ⟨⟨j, hj⟩, hyj, rfl⟩
                refine ⟨hj, ?_⟩
                dsimp [combine]; simp [hj, hyj]
              · rintro ⟨hi, h1, h2⟩
                refine ⟨⟨i, hi⟩, ?_, rfl⟩
                dsimp [combine] at h1 h2; simp only [hi, ↓reduceDIte] at h1 h2; exact ⟨h1, h2⟩
            rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
          · have hbij : (Finset.univ.filter (fun i : {i : I // i ∈ R} => a i = true ∧ b i = true)).image Subtype.val = S2 := by
              ext i
              simp only [S2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨j, hj⟩, hab, rfl⟩
                refine ⟨hj, ?_⟩
                dsimp [combine]; simp only [hj, ↓reduceDIte]
                by_cases hs : src j ∈ S <;> simp [hs, hab.1, hab.2]
              · rintro ⟨hi, h1, h2⟩
                refine ⟨⟨i, hi⟩, ?_, rfl⟩
                dsimp [combine] at h1 h2; simp only [hi, ↓reduceDIte] at h1 h2
                by_cases hs : src i ∈ S
                · simp only [hs, ↓reduceIte] at h1 h2; exact ⟨h1, h2⟩
                · simp only [hs, ↓reduceIte] at h1 h2; exact ⟨h2, h1⟩
            rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have hchi_neg : chi (combine y a b) = -((-1 : ℝ) ^ (Finset.univ.filter (fun i : I =>
            (combine y a b).1 i = true ∧ (combine y a b).2 i = true)).card) := by
          dsimp [chi, target]
          rw [neg_one_pow_mod_two]
          split_ifs <;> norm_num
        rw [hchi_neg, hpart, pow_add, walsh_eq_neg_one_pow]
        dsimp [chiY]; ring
      let st : ℕ → ({i : I // i ∈ R} → Bool) → ({i : I // i ∈ R} → Bool) → Fin (2 ^ w) :=
        fun k a b => (List.range k).foldl (fun z i => step u i z (mask (visit u i) (combine y a b))) (init u)
      have hst_step : ∀ k (a b a' b' : {i : I // i ∈ R} → Bool), 1 ≤ k → k ≤ L →
          (∀ i ∈ C, i + 1 < k → st (i + 1) a b = st (i + 1) a' b') →
          ((visit u (k - 1) ∈ S ∧ a = a') ∨ (visit u (k - 1) ∉ S ∧ b = b')) →
          st k a b = st k a' b' := by
        intro k
        induction k with
        | zero => intro _ _ _ _ h1; omega
        | succ k ih =>
          intro a b a' b' _ hkL hagree hside
          cases k with
          | zero =>
            dsimp [st]
            rcases hside with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
            · rw [hmask_in y (visit u 0) hs a b b']
            · rw [hmask_out y (visit u 0) hs a a' b]
          | succ m =>
            have hprev_eq : st (m + 1) a b = st (m + 1) a' b' := by
              by_cases hsplit : split S (visit u m) (visit u (m + 1))
              · have hmC : m ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsplit⟩
                exact hagree m hmC (by omega)
              · apply ih a b a' b' (by omega) (by omega) (fun i hi hlt => hagree i hi (by omega))
                rcases hside with ⟨hs, ha⟩ | ⟨hs, hb⟩
                · left; refine ⟨?_, ha⟩
                  by_contra hnot; exact hsplit (fun hiff => hnot (hiff.mpr hs))
                · right; refine ⟨?_, hb⟩
                  by_contra hmem; exact hsplit (fun hiff => hs (hiff.mp hmem))
            dsimp [st]
            conv_lhs => rw [foldl_range_succ]
            conv_rhs => rw [foldl_range_succ]
            have hprev' : (List.range (m + 1)).foldl (fun z i => step u i z (mask (visit u i) (combine y a b))) (init u) =
                (List.range (m + 1)).foldl (fun z i => step u i z (mask (visit u i) (combine y a' b'))) (init u) := hprev_eq
            rw [hprev']
            rcases hside with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
            · rw [hmask_in y (visit u (m + 1)) hs a b b']
            · rw [hmask_out y (visit u (m + 1)) hs a a' b]
      let tr : ({i : I // i ∈ R} → Bool) → ({i : I // i ∈ R} → Bool) → ({i : ℕ // i ∈ C} → Fin (2 ^ w)) :=
        fun a b i => st (i.val + 1) a b
      let Aset : ({i : ℕ // i ∈ C} → Fin (2 ^ w)) → Finset ({i : I // i ∈ R} → Bool) :=
        fun τ => Finset.univ.filter (fun a => ∃ b, tr a b = τ)
      let Bset : ({i : ℕ // i ∈ C} → Fin (2 ^ w)) → Finset ({i : I // i ∈ R} → Bool) :=
        fun τ => Finset.univ.filter (fun b => ∃ a, tr a b = τ)
      have hrect : ∀ τ a b, tr a b = τ ↔ a ∈ Aset τ ∧ b ∈ Bset τ := by
        intro τ a b
        simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
        · rintro ⟨⟨b1, hb1⟩, ⟨a1, ha1⟩⟩
          funext ⟨i, hiC⟩
          have hind : ∀ k : ℕ, ∀ (hk : k ∈ C), st (k + 1) a b = τ ⟨k, hk⟩ := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
              intro hkC
              have hkL : k + 1 ≤ L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hkC).1; omega
              by_cases hside : visit u k ∈ S
              · have h1 := hst_step (k + 1) a b a b1 (by omega) hkL (fun j hj hlt => by
                  have hlt' : j < k := by omega
                  rw [ih j hlt' hj]
                  exact (congrFun hb1 ⟨j, hj⟩).symm) (Or.inl ⟨hside, rfl⟩)
                exact h1.trans (congrFun hb1 ⟨k, hkC⟩)
              · have h1 := hst_step (k + 1) a b a1 b (by omega) hkL (fun j hj hlt => by
                  have hlt' : j < k := by omega
                  rw [ih j hlt' hj]
                  exact (congrFun ha1 ⟨j, hj⟩).symm) (Or.inr ⟨hside, rfl⟩)
                exact h1.trans (congrFun ha1 ⟨k, hkC⟩)
          exact hind i hiC
      have hper_tau : ∀ τ : {i : ℕ // i ∈ C} → Fin (2 ^ w),
          (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2 ≤
            (2 : ℝ) ^ r * ((Aset τ).card : ℝ) * ((Bset τ).card : ℝ) := by
        intro τ
        have hchiY_sq : chiY ^ 2 = 1 := by
          dsimp [chiY]; rw [neg_sq, ← pow_mul, mul_comm, pow_mul]; norm_num
        by_cases hlast : visit u (L - 1) ∈ S
        · let b_ref : {i : I // i ∈ R} → Bool := fun _ => false
          let fτ : ({i : I // i ∈ R} → Bool) → ℝ := fun a =>
            if h : a ∈ Aset τ then
              sgn (ans u (combine y a (Classical.choose (Finset.mem_filter.mp h).2))) * chiY
            else 0
          have hfτ_sq : ∀ a, fτ a ^ 2 ≤ 1 := by
            intro a; dsimp [fτ]
            split_ifs
            · rw [mul_pow, sgn_sq, hchiY_sq]; norm_num
            · norm_num
          have hsum_eq : (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) =
              ∑ a ∈ Aset τ, ∑ b ∈ Bset τ, fτ a * walsh a b := by
            apply Finset.sum_congr rfl; intro a ha
            apply Finset.sum_congr rfl; intro b hb
            rw [hchi_fac a b]
            dsimp [fτ]; rw [dif_pos ha]
            have htr1 : tr a b = τ := (hrect τ a b).mpr ⟨ha, hb⟩
            have htr2 : tr a (Classical.choose (Finset.mem_filter.mp ha).2) = τ :=
              Classical.choose_spec (Finset.mem_filter.mp ha).2
            have hst_eq : st L a b = st L a (Classical.choose (Finset.mem_filter.mp ha).2) :=
              hst_step L a b a (Classical.choose (Finset.mem_filter.mp ha).2) hL le_rfl
                (fun i hi _ => (congrFun htr1 ⟨i, hi⟩).trans (congrFun htr2 ⟨i, hi⟩).symm)
                (Or.inl ⟨hlast, rfl⟩)
            have hans_eq : ans u (combine y a b) = ans u (combine y a (Classical.choose (Finset.mem_filter.mp ha).2)) :=
              congrArg (read u) hst_eq
            rw [hans_eq]; ring
          rw [hsum_eq, ← hcard_R]
          exact lindsay_left (Aset τ) (Bset τ) fτ hfτ_sq
        · let gτ : ({i : I // i ∈ R} → Bool) → ℝ := fun b =>
            if h : b ∈ Bset τ then
              sgn (ans u (combine y (Classical.choose (Finset.mem_filter.mp h).2) b)) * chiY
            else 0
          have hgτ_sq : ∀ b, gτ b ^ 2 ≤ 1 := by
            intro b; dsimp [gτ]
            split_ifs
            · rw [mul_pow, sgn_sq, hchiY_sq]; norm_num
            · norm_num
          have hsum_eq : (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) =
              ∑ a ∈ Aset τ, ∑ b ∈ Bset τ, gτ b * walsh a b := by
            apply Finset.sum_congr rfl; intro a ha
            apply Finset.sum_congr rfl; intro b hb
            rw [hchi_fac a b]
            dsimp [gτ]; rw [dif_pos hb]
            have htr1 : tr a b = τ := (hrect τ a b).mpr ⟨ha, hb⟩
            have htr2 : tr (Classical.choose (Finset.mem_filter.mp hb).2) b = τ :=
              Classical.choose_spec (Finset.mem_filter.mp hb).2
            have hst_eq : st L a b = st L (Classical.choose (Finset.mem_filter.mp hb).2) b :=
              hst_step L a b (Classical.choose (Finset.mem_filter.mp hb).2) b hL le_rfl
                (fun i hi _ => (congrFun htr1 ⟨i, hi⟩).trans (congrFun htr2 ⟨i, hi⟩).symm)
                (Or.inr ⟨hlast, rfl⟩)
            have hans_eq : ans u (combine y a b) = ans u (combine y (Classical.choose (Finset.mem_filter.mp hb).2) b) :=
              congrArg (read u) hst_eq
            rw [hans_eq]; ring
          rw [hsum_eq, ← hcard_R]
          exact lindsay_right (Aset τ) (Bset τ) gτ hgτ_sq
      have hdecomp : (∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
            sgn (ans u (combine y a b)) * chi (combine y a b)) =
          ∑ τ : {i : ℕ // i ∈ C} → Fin (2 ^ w),
            ∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b) := by
        have h1 : ∀ τ, (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) =
            ∑ p ∈ (Finset.univ : Finset (({i : I // i ∈ R} → Bool) × ({i : I // i ∈ R} → Bool))).filter
              (fun p => tr p.1 p.2 = τ), sgn (ans u (combine y p.1 p.2)) * chi (combine y p.1 p.2) := by
          intro τ
          have hset : Aset τ ×ˢ Bset τ = Finset.univ.filter (fun p => tr p.1 p.2 = τ) := by
            ext ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hrect τ a b).symm
          rw [← hset, Finset.sum_product]
        simp_rw [h1]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (({i : I // i ∈ R} → Bool) × ({i : I // i ∈ R} → Bool))))
          (t := (Finset.univ : Finset ({i : ℕ // i ∈ C} → Fin (2 ^ w))))
          (g := fun p => tr p.1 p.2)
          (f := fun p => sgn (ans u (combine y p.1 p.2)) * chi (combine y p.1 p.2))
          (fun _ _ => Finset.mem_univ _)
        rw [hfib, Fintype.sum_prod_type]
      have hTcard : (Fintype.card ({i : ℕ // i ∈ C} → Fin (2 ^ w)) : ℝ) = (2 : ℝ) ^ (w * changes) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hCcard, ← pow_mul]
        push_cast; rfl
      have harea : (∑ τ : {i : ℕ // i ∈ C} → Fin (2 ^ w), ((Aset τ).card : ℝ) * ((Bset τ).card : ℝ)) =
          (2 : ℝ) ^ (2 * r) := by
        have hnat : (∑ τ : {i : ℕ // i ∈ C} → Fin (2 ^ w), (Aset τ).card * (Bset τ).card) = 2 ^ (2 * r) := by
          have h1 : ∀ τ, (Aset τ).card * (Bset τ).card =
              ((Finset.univ : Finset (({i : I // i ∈ R} → Bool) × ({i : I // i ∈ R} → Bool))).filter
                (fun p => tr p.1 p.2 = τ)).card := by
            intro τ
            have hset : Aset τ ×ˢ Bset τ = Finset.univ.filter (fun p => tr p.1 p.2 = τ) := by
              ext ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hrect τ a b).symm
            rw [← hset, Finset.card_product]
          simp_rw [h1]
          rw [Finset.sum_card_fiberwise_eq_card_filter]
          simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fun, Fintype.card_bool, hcard_R]
          rw [show 2 * r = r + r by ring, pow_add]
        exact_mod_cast hnat
      rw [hdecomp]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ({i : ℕ // i ∈ C} → Fin (2 ^ w))))
        (f := fun τ => ∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b))
      simp only [Finset.card_univ, nsmul_eq_mul, hTcard] at hcs
      have hsum_le : (∑ τ : {i : ℕ // i ∈ C} → Fin (2 ^ w),
            (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2) ≤
          (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) := by
        calc _ ≤ ∑ τ, (2 : ℝ) ^ r * ((Aset τ).card : ℝ) * ((Bset τ).card : ℝ) :=
              Finset.sum_le_sum (fun τ _ => hper_tau τ)
          _ = (2 : ℝ) ^ r * ∑ τ, ((Aset τ).card : ℝ) * ((Bset τ).card : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
          _ = (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) := by rw [harea]
      calc _ ≤ (2 : ℝ) ^ (w * changes) * ∑ τ,
            (∑ a ∈ Aset τ, ∑ b ∈ Bset τ, sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2 := hcs
        _ ≤ (2 : ℝ) ^ (w * changes) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 : ℝ) ^ (w * changes) * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) := by ring
    have hsum_all : (∑ x : X, sgn (ans u x) * chi x) =
        ∑ y : Y, ∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
          sgn (ans u (combine y a b)) * chi (combine y a b) := by
      rw [← Equiv.sum_comp hequivX.symm]
      simp only [Fintype.sum_prod_type]
      rfl
    have htotal : (∑ x : X, sgn (ans u x) * chi x) ^ 2 * (2 : ℝ) ^ r ≤
        (2 : ℝ) ^ (w * changes) * (Fintype.card X : ℝ) ^ 2 := by
      rw [hsum_all]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Y))
        (f := fun y => ∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
          sgn (ans u (combine y a b)) * chi (combine y a b))
      simp only [Finset.card_univ, nsmul_eq_mul] at hcs
      have hYsum : (∑ y : Y, (∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
            sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2) ≤
          (Fintype.card Y : ℝ) * ((2 : ℝ) ^ (w * changes) * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r)) := by
        have hle := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hfixed_y y)
        simpa [Finset.sum_const, nsmul_eq_mul] using hle
      have h1 : (∑ y : Y, ∑ a : {i : I // i ∈ R} → Bool, ∑ b : {i : I // i ∈ R} → Bool,
            sgn (ans u (combine y a b)) * chi (combine y a b)) ^ 2 ≤
          (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) *
            ((2 : ℝ) ^ (w * changes) * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r))) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hYsum (Nat.cast_nonneg _))
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity)
      have hrhs : (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) *
            ((2 : ℝ) ^ (w * changes) * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r))) * (2 : ℝ) ^ r =
          (2 : ℝ) ^ (w * changes) * (Fintype.card X : ℝ) ^ 2 := by
        rw [hcard_X_eq]
        have hpow : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
          rw [show 2 * r = r + r by ring, pow_add]
        calc _ = (2 : ℝ) ^ (w * changes) * (Fintype.card Y : ℝ) ^ 2 * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * (2 : ℝ) ^ (2 * r) := by ring
          _ = (2 : ℝ) ^ (w * changes) * (Fintype.card Y : ℝ) ^ 2 * (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (2 * r) := by rw [hpow]
          _ = (2 : ℝ) ^ (w * changes) * ((Fintype.card Y : ℝ) * (2 : ℝ) ^ (2 * r)) ^ 2 := by ring
      rwa [hrhs] at h2
    have hX2pos : (0 : ℝ) < (Fintype.card X : ℝ) ^ 2 := by positivity
    rw [← hp_eq, mul_pow] at htotal
    have hlt' : (2 * p - 1) ^ 2 * (2 : ℝ) ^ r * (Fintype.card X : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (w * changes) * (Fintype.card X : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hlt' hX2pos
  refine ⟨hpart1, ?_⟩
  intro havg
  let Good : Finset (Fin seeds) := Finset.univ.filter (fun u : Fin seeds => 5 * Fintype.card X ≤ 8 * count u)
  have hmarkov : seeds ≤ 3 * Good.card := by
    have hXpos : 0 < Fintype.card X := by
      dsimp [X]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
    have hsum_split : (∑ u : Fin seeds, 8 * count u) =
        (∑ u ∈ Good, 8 * count u) + (∑ u ∈ Goodᶜ, 8 * count u) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hgood_le : (∑ u ∈ Good, 8 * count u) ≤ Good.card * (8 * Fintype.card X) := by
      have hle : (∑ u ∈ Good, 8 * count u) ≤ ∑ _u ∈ Good, 8 * Fintype.card X := by
        apply Finset.sum_le_sum; intro u _
        have hc : count u ≤ Fintype.card X := by
          have := Finset.card_le_univ (Finset.univ.filter (fun x : X => ans u x = true ↔ target x))
          simpa using this
        omega
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hbad_le : (∑ u ∈ Goodᶜ, 8 * count u) ≤ Goodᶜ.card * (5 * Fintype.card X) := by
      have hle : (∑ u ∈ Goodᶜ, 8 * count u) ≤ ∑ _u ∈ Goodᶜ, 5 * Fintype.card X := by
        apply Finset.sum_le_sum; intro u hu
        have hnot : ¬ (5 * Fintype.card X ≤ 8 * count u) := by
          intro h5; exact (Finset.mem_compl.mp hu) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h5⟩)
        omega
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hcompl_card : Goodᶜ.card = seeds - Good.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hG_le_s : Good.card ≤ seeds := by
      have := Finset.card_le_univ Good; simpa [Fintype.card_fin] using this
    have h8 : 6 * (seeds * Fintype.card X) ≤ ∑ u : Fin seeds, 8 * count u := by
      rw [← Finset.mul_sum]; omega
    have hcomb : 6 * (seeds * Fintype.card X) ≤ (3 * Good.card + 5 * seeds) * Fintype.card X := by
      have : Good.card * (8 * Fintype.card X) + (seeds - Good.card) * (5 * Fintype.card X) =
          (3 * Good.card + 5 * seeds) * Fintype.card X := by
        zify [hG_le_s]; ring
      rw [hcompl_card] at hbad_le
      linarith
    have hmul_le : seeds * Fintype.card X ≤ (3 * Good.card) * Fintype.card X := by
      have : (3 * Good.card + 5 * seeds) * Fintype.card X = 3 * Good.card * Fintype.card X + 5 * (seeds * Fintype.card X) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul_le hXpos
  have hsub : Good ⊆ Finset.univ.filter (fun u : Fin seeds => ∀ layout : B ≃ B,
      let d := fun left right : B => max (layout left).val (layout right).val -
        min (layout left).val (layout right).val
      (∑ i : I, d (src i) (dst i)) ≤ w *
        (∑ i ∈ Finset.range (L - 1), d (visit u i) (visit u (i + 1))) + 4 * (q - 1)) := by
    intro u hu
    have h58 : 5 * Fintype.card X ≤ 8 * count u := (Finset.mem_filter.mp hu).2
    have hXcard_pos : 0 < Fintype.card X := by
      dsimp [X]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
    have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hXcard_pos
    have hcut_bound : ∀ S : Finset B,
        (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card ≤
          w * ((Finset.range (L - 1)).filter (fun i => split S (visit u i) (visit u (i + 1)))).card + 4 := by
      intro S
      have h1 := hpart1 u S
      dsimp only at h1
      have hp_ge : (5 : ℝ) / 8 ≤ (count u : ℝ) / (Fintype.card X : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hXpos]
        have h58' : 5 * Fintype.card X ≤ count u * 8 := by omega
        exact_mod_cast h58'
      have h2p : (1 : ℝ) / 4 ≤ 2 * ((count u : ℝ) / (Fintype.card X : ℝ)) - 1 := by linarith
      have hsq : (1 : ℝ) / 16 ≤ (2 * ((count u : ℝ) / (Fintype.card X : ℝ)) - 1) ^ 2 := by
        have := mul_self_le_mul_self (by norm_num) h2p
        linarith
      have hpow_le : (2 : ℝ) ^ (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card ≤
          (2 : ℝ) ^ (w * ((Finset.range (L - 1)).filter (fun i => split S (visit u i) (visit u (i + 1)))).card + 4) := by
        have h16 : (1 : ℝ) / 16 * (2 : ℝ) ^ (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card ≤
            (2 : ℝ) ^ (w * ((Finset.range (L - 1)).filter (fun i => split S (visit u i) (visit u (i + 1)))).card) :=
          le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) h1
        rw [pow_add]
        have : (2 : ℝ) ^ 4 = 16 := by norm_num
        linarith
      have hnat_pow : (2 : ℕ) ^ (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card ≤
          (2 : ℕ) ^ (w * ((Finset.range (L - 1)).filter (fun i => split S (visit u i) (visit u (i + 1)))).card + 4) := by
        exact_mod_cast hpow_le
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat_pow
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun layout => ?_⟩
    intro d
    let Sk : ℕ → Finset B := fun k => Finset.univ.filter (fun b : B => (layout b).val ≤ k)
    have hd_eq : ∀ a b : B, d a b = ((Finset.range (q - 1)).filter (fun k => split (Sk k) a b)).card := by
      intro a b
      have hfilt : (Finset.range (q - 1)).filter (fun k => split (Sk k) a b) =
          (Finset.range (q - 1)).filter (fun k => ¬ ((layout a).val ≤ k ↔ (layout b).val ≤ k)) := by
        ext k; simp [Sk, split]
      rw [hfilt, card_split_prefix q (layout a) (layout b)]
    have hlhs : (∑ i : I, d (src i) (dst i)) =
        ∑ k ∈ Finset.range (q - 1), (Finset.univ.filter (fun i : I => split (Sk k) (src i) (dst i))).card := by
      simp_rw [hd_eq, Finset.card_filter]
      exact Finset.sum_comm
    have hrhs : (∑ i ∈ Finset.range (L - 1), d (visit u i) (visit u (i + 1))) =
        ∑ k ∈ Finset.range (q - 1),
          ((Finset.range (L - 1)).filter (fun i => split (Sk k) (visit u i) (visit u (i + 1)))).card := by
      simp_rw [hd_eq, Finset.card_filter]
      exact Finset.sum_comm
    rw [hlhs, hrhs]
    have hsum_cut := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (q - 1)) => hcut_bound (Sk k))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_cut
    linarith
  exact le_trans hmarkov (Nat.mul_le_mul_left 3 (Finset.card_le_card hsub))

end PEqualNP.Outside.L_lib_3119_aux

theorem PEqualNP.Outside.L_lib_3119 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q g : ℕ,
  let B := Fin q
  let I := Fin g
  let X := (I → Bool) × (I → Bool)
  ∀ src dst : I → B,
    let mask := fun (b : B) (x : X) =>
      ((fun i : I => decide (src i = b) && x.1 i),
       (fun i : I => decide (dst i = b) && x.2 i))
    let target := fun x : X => (Finset.univ.filter (fun i : I =>
      x.1 i = true ∧ x.2 i = true)).card % 2 = 1
    ∀ L w seeds : ℕ, 0 < L → 0 < seeds →
      ∀ (visit : Fin seeds → ℕ → B) (init : Fin seeds → Fin (2^w))
        (step : Fin seeds → ℕ → Fin (2^w) → X → Fin (2^w))
        (read : Fin seeds → Fin (2^w) → Bool),
      let ans := fun (u : Fin seeds) (x : X) => read u
        ((List.range L).foldl (fun z i => step u i z (mask (visit u i) x)) (init u))
      let count := fun u : Fin seeds => (Finset.univ.filter (fun x : X =>
        ans u x = true ↔ target x)).card
      let split := fun (S : Finset B) (a b : B) => ¬ (a ∈ S ↔ b ∈ S)
      (∀ (u : Fin seeds) (S : Finset B),
        let p : ℝ := (count u : ℝ)/(Fintype.card X : ℝ)
        let r := (Finset.univ.filter (fun i : I => split S (src i) (dst i))).card
        let changes := ((Finset.range (L-1)).filter
          (fun i => split S (visit u i) (visit u (i+1)))).card
        (2*p-1)^2 * (2:ℝ)^r ≤ (2:ℝ)^(w*changes)) ∧
      (3*(seeds*Fintype.card X) ≤ 4*(∑ u : Fin seeds, count u) →
        seeds ≤ 3*(Finset.univ.filter (fun u : Fin seeds => ∀ layout : B ≃ B,
          let d := fun left right : B => max (layout left).val (layout right).val -
            min (layout left).val (layout right).val
          (∑ i : I, d (src i) (dst i)) ≤ w *
            (∑ i ∈ Finset.range (L-1), d (visit u i) (visit u (i+1))) + 4*(q-1))).card) := by
  intro q g B I X src dst mask target L w seeds hL hseeds visit init step read
  dsimp only
  convert PEqualNP.Outside.L_lib_3119_aux.main_thm q g src dst L w seeds hL hseeds visit init step read
  all_goals first
    | (apply Prod.ext <;> (funext i; dsimp only [mask]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq])))
    | (refine iff_of_eq (congrArg (fun k => k % 2 = 1) (congrArg Finset.card ?_)); ext i; simp only [Finset.mem_filter])
