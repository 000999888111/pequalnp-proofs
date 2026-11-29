import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3072_aux

private abbrev S := Fin 5 → Fin 3

private def ringOK (x : S) : Prop := ∀ i : Fin 5, x i ≠ x (i + 1)

private def hit (x y : S) : Prop := ∀ i : Fin 5, x i ≠ y i

private instance (x : S) : Decidable (ringOK x) := by
  unfold ringOK; infer_instance

private instance (x y : S) : Decidable (hit x y) := by
  unfold hit; infer_instance

private def ofTuple (p : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) : S
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2.1
  | ⟨4, _⟩ => p.2.2.2.2

private def equivS : S ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun x := (x 0, x 1, x 2, x 3, x 4)
  invFun := ofTuple
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d, e⟩; rfl

private def sum3 (f : Fin 3 → Nat) : Nat := f 0 + f 1 + f 2

private lemma sum_fin3 (f : Fin 3 → Nat) : (∑ x : Fin 3, f x) = sum3 f :=
  Fin.sum_univ_three f

private lemma sum_S (f : S → Nat) :
    (∑ x : S, f x) =
      sum3 fun a => sum3 fun b => sum3 fun c => sum3 fun d => sum3 fun e =>
        f (ofTuple (a, b, c, d, e)) := by
  rw [← Equiv.sum_comp equivS.symm]
  simp only [Fintype.sum_prod_type, sum_fin3]
  rfl

private lemma sum3_congr {f g : Fin 3 → Nat} (h : ∀ x, f x = g x) : sum3 f = sum3 g := by
  simp only [sum3, h]

private lemma ringOK_ofTuple (a b c d e : Fin 3) :
    ringOK (ofTuple (a, b, c, d, e)) ↔ (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption

private lemma hit_ofTuple (a b c d e y0 y1 y2 y3 y4 : Fin 3) :
    hit (ofTuple (a, b, c, d, e)) (ofTuple (y0, y1, y2, y3, y4)) ↔
      (a ≠ y0 ∧ b ≠ y1 ∧ c ≠ y2 ∧ d ≠ y3 ∧ e ≠ y4) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption

private def wordsCountFast : Nat :=
  sum3 fun x0 =>
  sum3 fun x1 => if x1 = x0 then 0 else
  sum3 fun x2 => if x2 = x1 then 0 else
  sum3 fun x3 => if x3 = x2 then 0 else
  sum3 fun x4 => if x4 = x3 ∨ x4 = x0 then 0 else 1

private def scoreFast (y0 y1 y2 y3 y4 : Fin 3) : Nat :=
  sum3 fun x0 => if x0 = y0 then 0 else
  sum3 fun x1 => if x1 = y1 ∨ x1 = x0 then 0 else
  sum3 fun x2 => if x2 = y2 ∨ x2 = x1 then 0 else
  sum3 fun x3 => if x3 = y3 ∨ x3 = x2 then 0 else
  sum3 fun x4 => if x4 = y4 ∨ x4 = x3 ∨ x4 = x0 then 0 else 1

private def bestCountFast : Nat :=
  sum3 fun y0 => sum3 fun y1 => sum3 fun y2 => sum3 fun y3 => sum3 fun y4 =>
    if scoreFast y0 y1 y2 y3 y4 = 6 then 1 else 0

private def hitBestFast (x0 x1 x2 x3 x4 : Fin 3) : Nat :=
  sum3 fun y0 => if y0 = x0 then 0 else
  sum3 fun y1 => if y1 = x1 then 0 else
  sum3 fun y2 => if y2 = x2 then 0 else
  sum3 fun y3 => if y3 = x3 then 0 else
  sum3 fun y4 => if y4 = x4 then 0 else
    if scoreFast y0 y1 y2 y3 y4 = 6 then 1 else 0

private def pairHitFast (x0 x1 x2 x3 x4 a0 a1 a2 : Fin 3) : Nat :=
  let ap : Fin 3 → Fin 3 := fun c => if c = 0 then a0 else if c = 1 then a1 else a2
  sum3 fun y0 => if y0 = x0 ∨ y0 = ap x0 then 0 else
  sum3 fun y1 => if y1 = x1 ∨ y1 = ap x1 then 0 else
  sum3 fun y2 => if y2 = x2 ∨ y2 = ap x2 then 0 else
  sum3 fun y3 => if y3 = x3 ∨ y3 = ap x3 then 0 else
  sum3 fun y4 => if y4 = x4 ∨ y4 = ap x4 then 0 else 1

private lemma wordsCountFast_eq : wordsCountFast = 30 := by decide

private lemma scoreFast_le_six :
    ∀ y0 y1 y2 y3 y4 : Fin 3, scoreFast y0 y1 y2 y3 y4 ≤ 6 := by decide

private lemma scoreFast_six_ex : scoreFast 0 1 2 0 1 = 6 := by decide

private lemma bestCountFast_eq : bestCountFast = 90 := by decide

private lemma hitBestFast_eq :
    ∀ x0 x1 x2 x3 x4 : Fin 3,
      x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 →
      hitBestFast x0 x1 x2 x3 x4 = 18 := by decide

private lemma pairHitFast_le :
    ∀ x0 x1 x2 x3 x4 a0 a1 a2 : Fin 3,
      x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 →
      a0 ≠ a1 → a1 ≠ a2 → a0 ≠ a2 → ¬(a0 = 0 ∧ a1 = 1 ∧ a2 = 2) →
      pairHitFast x0 x1 x2 x3 x4 a0 a1 a2 ≤ 4 := by decide

private lemma word_surj_fast :
    ∀ x0 x1 x2 x3 x4 c : Fin 3,
      x0 ≠ x1 → x1 ≠ x2 → x2 ≠ x3 → x3 ≠ x4 → x4 ≠ x0 →
      x0 = c ∨ x1 = c ∨ x2 = c ∨ x3 = c ∨ x4 = c := by decide

private lemma words_card_fast :
    ((Finset.univ : Finset S).filter ringOK).card = 30 := by
  rw [← wordsCountFast_eq, Finset.card_filter, sum_S]
  unfold wordsCountFast
  apply sum3_congr; intro x0
  apply sum3_congr; intro x1
  by_cases h1 : x1 = x0
  · simp [h1, ringOK_ofTuple, sum3]
  · simp only [h1, ↓reduceIte]
    apply sum3_congr; intro x2
    by_cases h2 : x2 = x1
    · simp [h2, ringOK_ofTuple, sum3]
    · simp only [h2, ↓reduceIte]
      apply sum3_congr; intro x3
      by_cases h3 : x3 = x2
      · simp [h3, ringOK_ofTuple, sum3]
      · simp only [h3, ↓reduceIte]
        apply sum3_congr; intro x4
        by_cases h4 : x4 = x3 ∨ x4 = x0
        · rcases h4 with rfl | rfl <;> simp [ringOK_ofTuple]
        · push Not at h4
          have hx01 : x0 ≠ x1 := Ne.symm h1
          have hx12 : x1 ≠ x2 := Ne.symm h2
          have hx23 : x2 ≠ x3 := Ne.symm h3
          have hx34 : x3 ≠ x4 := Ne.symm h4.1
          simp [ringOK_ofTuple, hx01, hx12, hx23, hx34, h4.1, h4.2]

private lemma score_ofTuple_eq (y0 y1 y2 y3 y4 : Fin 3) :
    (((Finset.univ : Finset S).filter ringOK).filter (fun x => hit x (ofTuple (y0, y1, y2, y3, y4)))).card =
      scoreFast y0 y1 y2 y3 y4 := by
  rw [Finset.filter_filter, Finset.card_filter, sum_S]
  unfold scoreFast
  apply sum3_congr; intro x0
  by_cases h0 : x0 = y0
  · simp [h0, hit_ofTuple, sum3]
  · simp only [h0, ↓reduceIte]
    apply sum3_congr; intro x1
    by_cases h1 : x1 = y1 ∨ x1 = x0
    · rcases h1 with rfl | rfl <;> simp [ringOK_ofTuple, hit_ofTuple, sum3]
    · simp only [h1, ↓reduceIte]
      push Not at h1
      apply sum3_congr; intro x2
      by_cases h2 : x2 = y2 ∨ x2 = x1
      · rcases h2 with rfl | rfl <;> simp [ringOK_ofTuple, hit_ofTuple, sum3]
      · simp only [h2, ↓reduceIte]
        push Not at h2
        apply sum3_congr; intro x3
        by_cases h3 : x3 = y3 ∨ x3 = x2
        · rcases h3 with rfl | rfl <;> simp [ringOK_ofTuple, hit_ofTuple, sum3]
        · simp only [h3, ↓reduceIte]
          push Not at h3
          apply sum3_congr; intro x4
          by_cases h4 : x4 = y4 ∨ x4 = x3 ∨ x4 = x0
          · rcases h4 with rfl | rfl | rfl <;> simp [ringOK_ofTuple, hit_ofTuple]
          · push Not at h4
            have hx01 : x0 ≠ x1 := Ne.symm h1.2
            have hx12 : x1 ≠ x2 := Ne.symm h2.2
            have hx23 : x2 ≠ x3 := Ne.symm h3.2
            have hx34 : x3 ≠ x4 := Ne.symm h4.2.1
            have hcond : ringOK (ofTuple (x0, x1, x2, x3, x4)) ∧
                hit (ofTuple (x0, x1, x2, x3, x4)) (ofTuple (y0, y1, y2, y3, y4)) := by
              rw [ringOK_ofTuple, hit_ofTuple]
              exact ⟨⟨hx01, hx12, hx23, hx34, h4.2.2⟩, ⟨h0, h1.1, h2.1, h3.1, h4.1⟩⟩
            have hnot : ¬(x4 = y4 ∨ x4 = x3 ∨ x4 = x0) := by
              rintro (rfl | rfl | rfl)
              · exact h4.1 rfl
              · exact h4.2.1 rfl
              · exact h4.2.2 rfl
            simp [hcond, hnot]

private lemma score_eq_scoreFast (y : S) :
    (((Finset.univ : Finset S).filter ringOK).filter (fun x => hit x y)).card =
      scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) := by
  have hy : y = ofTuple (y 0, y 1, y 2, y 3, y 4) := (equivS.left_inv y).symm
  conv_lhs => rw [hy]
  exact score_ofTuple_eq (y 0) (y 1) (y 2) (y 3) (y 4)

private lemma hitBest_ofTuple_eq (x0 x1 x2 x3 x4 : Fin 3) :
    ((Finset.univ : Finset S).filter
      (fun y => hit (ofTuple (x0, x1, x2, x3, x4)) y ∧
        scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) = 6)).card =
      hitBestFast x0 x1 x2 x3 x4 := by
  rw [Finset.card_filter, sum_S]
  unfold hitBestFast
  apply sum3_congr; intro y0
  by_cases h0 : y0 = x0
  · simp [h0, hit_ofTuple, sum3]
  · simp only [h0, ↓reduceIte]
    apply sum3_congr; intro y1
    by_cases h1 : y1 = x1
    · simp [h1, hit_ofTuple, sum3]
    · simp only [h1, ↓reduceIte]
      apply sum3_congr; intro y2
      by_cases h2 : y2 = x2
      · simp [h2, hit_ofTuple, sum3]
      · simp only [h2, ↓reduceIte]
        apply sum3_congr; intro y3
        by_cases h3 : y3 = x3
        · simp [h3, hit_ofTuple, sum3]
        · simp only [h3, ↓reduceIte]
          apply sum3_congr; intro y4
          by_cases h4 : y4 = x4
          · simp [h4, hit_ofTuple]
          · simp only [h4, ↓reduceIte]
            have hhit : hit (ofTuple (x0, x1, x2, x3, x4)) (ofTuple (y0, y1, y2, y3, y4)) :=
              (hit_ofTuple x0 x1 x2 x3 x4 y0 y1 y2 y3 y4).mpr
                ⟨Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
            simp [hhit, ofTuple]

private lemma pairHit_ofTuple_eq (x0 x1 x2 x3 x4 : Fin 3) (g : Equiv.Perm (Fin 3)) :
    ((Finset.univ : Finset S).filter
      (fun y => hit (ofTuple (x0, x1, x2, x3, x4)) y ∧
        hit (g ∘ ofTuple (x0, x1, x2, x3, x4)) y)).card =
      pairHitFast x0 x1 x2 x3 x4 (g 0) (g 1) (g 2) := by
  have hg_tup : g ∘ ofTuple (x0, x1, x2, x3, x4) =
      ofTuple (g x0, g x1, g x2, g x3, g x4) := by
    funext i; fin_cases i <;> rfl
  have hap : ∀ c : Fin 3, (if c = 0 then g 0 else if c = 1 then g 1 else g 2) = g c := by
    intro c; fin_cases c <;> rfl
  rw [hg_tup, Finset.card_filter, sum_S]
  unfold pairHitFast
  dsimp only
  simp_rw [hap]
  apply sum3_congr; intro y0
  by_cases h0 : y0 = x0 ∨ y0 = g x0
  · simp only [h0, ↓reduceIte, sum3]
    rcases h0 with rfl | rfl <;> simp [hit_ofTuple]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    apply sum3_congr; intro y1
    by_cases h1 : y1 = x1 ∨ y1 = g x1
    · simp only [h1, ↓reduceIte, sum3]
      rcases h1 with rfl | rfl <;> simp [hit_ofTuple]
    · simp only [h1, ↓reduceIte]
      push Not at h1
      apply sum3_congr; intro y2
      by_cases h2 : y2 = x2 ∨ y2 = g x2
      · simp only [h2, ↓reduceIte, sum3]
        rcases h2 with rfl | rfl <;> simp [hit_ofTuple]
      · simp only [h2, ↓reduceIte]
        push Not at h2
        apply sum3_congr; intro y3
        by_cases h3 : y3 = x3 ∨ y3 = g x3
        · simp only [h3, ↓reduceIte, sum3]
          rcases h3 with rfl | rfl <;> simp [hit_ofTuple]
        · simp only [h3, ↓reduceIte]
          push Not at h3
          apply sum3_congr; intro y4
          by_cases h4 : y4 = x4 ∨ y4 = g x4
          · simp only [h4, ↓reduceIte]
            rcases h4 with rfl | rfl <;> simp [hit_ofTuple]
          · simp only [h4, ↓reduceIte]
            push Not at h4
            have h1ok : hit (ofTuple (x0, x1, x2, x3, x4)) (ofTuple (y0, y1, y2, y3, y4)) :=
              (hit_ofTuple _ _ _ _ _ _ _ _ _ _).mpr
                ⟨Ne.symm h0.1, Ne.symm h1.1, Ne.symm h2.1, Ne.symm h3.1, Ne.symm h4.1⟩
            have h2ok : hit (ofTuple (g x0, g x1, g x2, g x3, g x4)) (ofTuple (y0, y1, y2, y3, y4)) :=
              (hit_ofTuple _ _ _ _ _ _ _ _ _ _).mpr
                ⟨Ne.symm h0.2, Ne.symm h1.2, Ne.symm h2.2, Ne.symm h3.2, Ne.symm h4.2⟩
            simp [h1ok, h2ok]

private lemma card_biUnion_bonferroni {α : Type*} [DecidableEq α] :
    ∀ (n : Nat) (E : Fin n → Finset α),
      (∑ i : Fin n, (E i).card) ≤
        (Finset.univ.biUnion E).card +
          ∑ i : Fin n, ∑ j : Fin n, if i < j then (E i ∩ E j).card else 0
  | 0, _ => by simp
  | n + 1, E => by
    let E' : Fin n → Finset α := fun i => E i.castSucc
    let U : Finset α := Finset.univ.biUnion E'
    let A : Finset α := E (Fin.last n)
    have ih := card_biUnion_bonferroni n E'
    have hsum_top : (∑ i : Fin (n + 1), (E i).card) = (∑ i : Fin n, (E' i).card) + A.card :=
      Fin.sum_univ_castSucc (fun i => (E i).card)
    have hbi_eq : Finset.univ.biUnion E = U ∪ A := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U, E', A]
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases ?_ ?_ i
        · intro hi; exact Or.inr hi
        · intro j hi; exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | hA)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hA⟩
    have hU_inter : (U ∩ A).card ≤ ∑ i : Fin n, (E' i ∩ A).card := by
      have hsub : U ∩ A ⊆ Finset.univ.biUnion (fun i : Fin n => E' i ∩ A) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hU, hA⟩
        rcases Finset.mem_biUnion.mp hU with ⟨i, _, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hi, hA⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hpair_split :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then (E i ∩ E j).card else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then (E' i ∩ E' j).card else 0) +
          (∑ i : Fin n, (E' i ∩ A).card) := by
      rw [Fin.sum_univ_castSucc]
      have hlast0 : (∑ j : Fin (n + 1), if Fin.last n < j then (E (Fin.last n) ∩ E j).card else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnot : ¬ Fin.last n < j := not_lt.mpr (Fin.le_last j)
        simp [hnot]
      rw [hlast0, add_zero]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin (n + 1), if i.castSucc < j then (E i.castSucc ∩ E j).card else 0) =
            (∑ j : Fin n, if i < j then (E' i ∩ E' j).card else 0) + (E' i ∩ A).card := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff, E', A]
      simp_rw [hrow, Finset.sum_add_distrib]
    have hcard_un : (U ∪ A).card + (U ∩ A).card = U.card + A.card := Finset.card_union_add_card_inter U A
    rw [hsum_top, hbi_eq, hpair_split]
    dsimp [U] at hcard_un hU_inter ⊢
    omega

private lemma sum_fin6_lt :
    (∑ i : Fin 6, ∑ j : Fin 6, if i < j then (1 : Nat) else 0) = 15 := by decide

private lemma fin6_perm3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private def wordsC : Finset S := (Finset.univ : Finset S).filter ringOK

private lemma wordsC_card : wordsC.card = 30 := words_card_fast

private def scoreSetC (y : S) : Finset S := wordsC.filter (fun x => hit x y)

private lemma scoreSetC_card (y : S) : (scoreSetC y).card = scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) :=
  score_eq_scoreFast y

private def bestC : Finset S :=
  (Finset.univ : Finset S).filter (fun y => scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) = 6)

private lemma bestC_card : bestC.card = 90 := by
  rw [← bestCountFast_eq, bestC, Finset.card_filter, sum_S]
  rfl

private def hitBestC (x : S) : Finset S :=
  (Finset.univ : Finset S).filter
    (fun y => hit (ofTuple (x 0, x 1, x 2, x 3, x 4)) y ∧
      scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) = 6)

private lemma hitBestC_card (x : S) : (hitBestC x).card = hitBestFast (x 0) (x 1) (x 2) (x 3) (x 4) :=
  hitBest_ofTuple_eq (x 0) (x 1) (x 2) (x 3) (x 4)

private def pairHitC (x : S) (g : Equiv.Perm (Fin 3)) : Finset S :=
  (Finset.univ : Finset S).filter
    (fun y => hit (ofTuple (x 0, x 1, x 2, x 3, x 4)) y ∧
      hit (g ∘ ofTuple (x 0, x 1, x 2, x 3, x 4)) y)

private lemma pairHitC_card (x : S) (g : Equiv.Perm (Fin 3)) :
    (pairHitC x g).card = pairHitFast (x 0) (x 1) (x 2) (x 3) (x 4) (g 0) (g 1) (g 2) :=
  pairHit_ofTuple_eq (x 0) (x 1) (x 2) (x 3) (x 4) g

open Classical in
private lemma main_thm :
    let S := Fin 5 → Fin 3
    let ringOK := fun (x : S) => ∀ i : Fin 5, x i ≠ x (i+1)
    let hit := fun (x y : S) => ∀ i, x i ≠ y i
    let words := (Finset.univ : Finset S).filter ringOK
    let score := fun (y : S) => (words.filter (fun x => hit x y)).card
    let best := (Finset.univ : Finset S).filter (fun y => ∀ z, score z ≤ score y)
    let d := best.card
    let s : Nat := 18
    let h : Nat := 4
    words.card = 30 ∧ d = 90 ∧ (∀ y ∈ best, score y = 6) ∧
      (∀ x ∈ words, (best.filter (hit x)).card = s) ∧
      (∀ x ∈ words, ∀ g : Equiv.Perm (Fin 3), g ≠ 1 →
        (best.filter (fun y => hit x y ∧ hit (g ∘ x) y)).card ≤ h) ∧
      ∀ t : Nat, 0 < t →
        let V := Fin t × Fin 5
        let yes := fun (G : SimpleGraph V) =>
          (∀ i j, G.Adj (i,j) (i,j+1)) ∧
          ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
        let accepts := fun (G : SimpleGraph V) (y : V → Fin 3) =>
          ∃ c : V → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, c v ≠ y v
        let wins := fun (N : Nat) (f : Fin N → V → Fin 3) (G : SimpleGraph V) =>
          ((Finset.univ : Finset (Fin N)).filter (fun j => accepts G (f j))).card
        (∀ (N : Nat) (f : Fin N → V → Fin 3), 0 < N →
          ∃ G, yes G ∧ d^t * wins N f G ≤ 6 * s^t * N) ∧
        (∃ (N : Nat) (f : Fin N → V → Fin 3), 0 < N ∧
          (∀ j i, (fun v => f j (i,v)) ∈ best) ∧
          ∀ G, yes G → 6*s^t*N ≤ d^t * wins N f G + 15*h^t*N) := by
  intro S' ringOK' hit' words score best d s h
  have hwords_eq : words = wordsC := by
    ext x
    simp only [words, wordsC, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hwords_card : words.card = 30 := by
    rw [hwords_eq]; exact wordsC_card
  have hscore_eq : ∀ y : S, score y = scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) := by
    intro y
    have hfilt : words.filter (fun x => hit' x y) = scoreSetC y := by
      ext x
      simp only [words, scoreSetC, wordsC, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    dsimp [score]; rw [hfilt]; exact scoreSetC_card y
  have hscore_le6 : ∀ y : S, score y ≤ 6 := by
    intro y; rw [hscore_eq]; exact scoreFast_le_six (y 0) (y 1) (y 2) (y 3) (y 4)
  have hbest_iff : ∀ y : S, y ∈ best ↔ scoreFast (y 0) (y 1) (y 2) (y 3) (y 4) = 6 := by
    intro y
    simp only [best, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmax
      have h6 : score (ofTuple (0, 1, 2, 0, 1)) ≤ score y := hmax (ofTuple (0, 1, 2, 0, 1))
      rw [hscore_eq, hscore_eq] at h6
      have hex : scoreFast (ofTuple (0, 1, 2, 0, 1) 0) (ofTuple (0, 1, 2, 0, 1) 1)
          (ofTuple (0, 1, 2, 0, 1) 2) (ofTuple (0, 1, 2, 0, 1) 3) (ofTuple (0, 1, 2, 0, 1) 4) = 6 :=
        scoreFast_six_ex
      have hle := scoreFast_le_six (y 0) (y 1) (y 2) (y 3) (y 4)
      omega
    · intro h6 z
      rw [hscore_eq, hscore_eq, h6]
      exact scoreFast_le_six (z 0) (z 1) (z 2) (z 3) (z 4)
  have hbest_eq : best = bestC := by
    ext y; simp only [bestC, Finset.mem_filter, Finset.mem_univ, true_and]; exact hbest_iff y
  have hd_eq : d = 90 := by
    dsimp [d]; rw [hbest_eq]; exact bestC_card
  have hbest_score : ∀ y ∈ best, score y = 6 := by
    intro y hy; rw [hscore_eq]; exact (hbest_iff y).mp hy
  have hhit_best : ∀ x ∈ words, (best.filter (hit' x)).card = s := by
    intro x hx
    have hxok : PEqualNP.Outside.L_lib_3072_aux.ringOK x := by
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    have hx_tup : x = ofTuple (x 0, x 1, x 2, x 3, x 4) := (equivS.left_inv x).symm
    have hset : best.filter (hit' x) = hitBestC x := by
      ext y
      simp only [hitBestC, Finset.mem_filter, Finset.mem_univ, true_and, hbest_iff]
      rw [← hx_tup]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [hset, hitBestC_card]
    exact hitBestFast_eq (x 0) (x 1) (x 2) (x 3) (x 4) (hxok 0) (hxok 1) (hxok 2) (hxok 3) (hxok 4)
  have hpair_le : ∀ x ∈ words, ∀ g : Equiv.Perm (Fin 3), g ≠ 1 →
      (best.filter (fun y => hit' x y ∧ hit' (g ∘ x) y)).card ≤ h := by
    intro x hx g hg
    have hxok : PEqualNP.Outside.L_lib_3072_aux.ringOK x := by
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    have hx_tup : x = ofTuple (x 0, x 1, x 2, x 3, x 4) := (equivS.left_inv x).symm
    have hsub_all : (best.filter (fun y => hit' x y ∧ hit' (g ∘ x) y)).card ≤ (pairHitC x g).card := by
      apply Finset.card_le_card
      intro y hy
      simp only [pairHitC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx_tup]
      exact (Finset.mem_filter.mp hy).2
    refine le_trans hsub_all ?_
    rw [pairHitC_card]
    have hnotid : ¬(g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2) := by
      rintro ⟨h0, h1, h2⟩
      apply hg
      ext c; fin_cases c <;> simp [h0, h1, h2]
    exact pairHitFast_le (x 0) (x 1) (x 2) (x 3) (x 4) (g 0) (g 1) (g 2)
      (hxok 0) (hxok 1) (hxok 2) (hxok 3) (hxok 4)
      (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide)) hnotid
  refine ⟨hwords_card, hd_eq, hbest_score, hhit_best, hpair_le, ?_⟩
  intro t ht V yes accepts wins
  have hword_perm : ∀ (x : S) (g : Equiv.Perm (Fin 3)), x ∈ words → g ∘ x ∈ words := by
    intro x g hx
    rw [hwords_eq] at hx ⊢
    simp only [wordsC, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i; exact g.injective.ne (hx i)
  have hword_surj : ∀ x ∈ words, ∀ c : Fin 3, ∃ j : Fin 5, x j = c := by
    intro x hx c
    have hxok : PEqualNP.Outside.L_lib_3072_aux.ringOK x := by
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    have hdisj := word_surj_fast (x 0) (x 1) (x 2) (x 3) (x 4) c
      (hxok 0) (hxok 1) (hxok 2) (hxok 3) (hxok 4)
    rcases hdisj with h0 | h1 | h2 | h3 | h4
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  constructor
  · intro N f _
    let W : Finset (Fin t → S) := Fintype.piFinset (fun _ : Fin t => words)
    have hWcard : W.card = 30 ^ t := by
      simp [W, Fintype.card_piFinset, hwords_card]
    let Gw : (Fin t → S) → SimpleGraph V := fun w =>
      { Adj := fun u v => w u.1 u.2 ≠ w v.1 v.2
        symm := ⟨fun _ _ hne => hne.symm⟩
        loopless := ⟨fun _ hne => hne rfl⟩ }
    have hGw_yes : ∀ w ∈ W, yes (Gw w) := by
      intro w hw
      have hwi : ∀ i, w i ∈ words := fun i => Fintype.mem_piFinset.mp hw i
      refine ⟨fun i j => ?_, fun u => w u.1 u.2, fun _ _ hadj => hadj⟩
      have hx := hwi i
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx j
    have hGw_acc : ∀ w ∈ W, ∀ y : V → Fin 3,
        accepts (Gw w) y → ∃ g : Equiv.Perm (Fin 3), ∀ i : Fin t, hit' (g ∘ w i) (fun j => y (i, j)) := by
      intro w hw y ⟨c, hc_prop, hc_avoid⟩
      have hwi : ∀ i, w i ∈ words := fun i => Fintype.mem_piFinset.mp hw i
      let i0 : Fin t := ⟨0, ht⟩
      obtain ⟨j0, hj0⟩ := hword_surj (w i0) (hwi i0) 0
      obtain ⟨j1, hj1⟩ := hword_surj (w i0) (hwi i0) 1
      obtain ⟨j2, hj2⟩ := hword_surj (w i0) (hwi i0) 2
      let v : Fin 3 → V := fun a =>
        match a with
        | ⟨0, _⟩ => (i0, j0)
        | ⟨1, _⟩ => (i0, j1)
        | ⟨2, _⟩ => (i0, j2)
      have hv_val : ∀ a : Fin 3, w (v a).1 (v a).2 = a := by
        intro a; fin_cases a
        · exact hj0
        · exact hj1
        · exact hj2
      have hcv_inj : Function.Injective (fun a : Fin 3 => c (v a)) := by
        intro a b hab
        by_contra hne
        have hadj : (Gw w).Adj (v a) (v b) := by
          dsimp [Gw]; rw [hv_val a, hv_val b]; exact hne
        exact hc_prop (v a) (v b) hadj hab
      let g : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (fun a : Fin 3 => c (v a)) (Finite.injective_iff_bijective.mp hcv_inj)
      have hcg : ∀ u : V, c u = g (w u.1 u.2) := by
        intro u
        obtain ⟨a, ha⟩ := g.surjective (c u)
        have ha_eq : a = w u.1 u.2 := by
          by_contra hne
          have hadj : (Gw w).Adj (v a) u := by
            dsimp [Gw]; rw [hv_val a]; exact hne
          have : c (v a) = c u := ha
          exact hc_prop (v a) u hadj this
        rw [← ha, ha_eq]
      refine ⟨g, fun i j => ?_⟩
      change g (w i j) ≠ y (i, j)
      rw [← hcg (i, j)]
      exact hc_avoid (i, j)
    have hfix_y : ∀ y : V → Fin 3, (W.filter (fun w => accepts (Gw w) y)).card ≤ 6 * 6 ^ t := by
      intro y
      have hsub : W.filter (fun w => accepts (Gw w) y) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion
            (fun g => W.filter (fun w => ∀ i : Fin t, hit' (g ∘ w i) (fun j => y (i, j)))) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, hacc⟩
        obtain ⟨g, hg⟩ := hGw_acc w hwW y hacc
        exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, Finset.mem_filter.mpr ⟨hwW, hg⟩⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      have hper_g : ∀ g : Equiv.Perm (Fin 3),
          (W.filter (fun w => ∀ i : Fin t, hit' (g ∘ w i) (fun j => y (i, j)))).card ≤ 6 ^ t := by
        intro g
        let T : Finset (Fin t → S) :=
          Fintype.piFinset (fun i : Fin t => words.filter (fun x => hit' x (fun j => y (i, j))))
        have hTcard : T.card ≤ 6 ^ t := by
          rw [Fintype.card_piFinset]
          have hle : (∏ i : Fin t, (words.filter (fun x => hit' x (fun j => y (i, j)))).card) ≤
              ∏ _ : Fin t, 6 :=
            Finset.prod_le_prod (fun i _ => hscore_le6 (fun j => y (i, j)))
          simpa using hle
        refine le_trans ?_ hTcard
        have hinj : Set.InjOn (fun (w : Fin t → S) (i : Fin t) => g ∘ w i)
            (W.filter (fun w => ∀ i : Fin t, hit' (g ∘ w i) (fun j => y (i, j)))) := by
          intro w1 _ w2 _ heq
          funext i j
          exact g.injective (congrFun (congrFun heq i) j)
        have hmap : (W.filter (fun w => ∀ i : Fin t, hit' (g ∘ w i) (fun j => y (i, j)))).image
            (fun (w : Fin t → S) (i : Fin t) => g ∘ w i) ⊆ T := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨hwW, hhit⟩
          refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨?_, hhit i⟩
          exact hword_perm (w i) g (Fintype.mem_piFinset.mp hwW i)
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hmap
      have hsum := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) => hper_g g)
      simp only [Finset.sum_const, Finset.card_univ, fin6_perm3, smul_eq_mul] at hsum
      exact hsum
    have hdouble : (∑ w ∈ W, wins N f (Gw w)) ≤ 6 * 6 ^ t * N := by
      have hswap : (∑ w ∈ W, wins N f (Gw w)) =
          ∑ j : Fin N, (W.filter (fun w => accepts (Gw w) (f j))).card := by
        simp only [wins, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro w _
        congr 1
      rw [hswap]
      have hle := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hfix_y (f j))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      nlinarith
    have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hWcard]; positivity)
    obtain ⟨w0, hw0W, hw0min⟩ := Finset.exists_min_image W (fun w => wins N f (Gw w)) hWne
    have hmin_le : W.card * wins N f (Gw w0) ≤ ∑ w ∈ W, wins N f (Gw w) := by
      have hle := Finset.sum_le_sum (fun w hw => hw0min w hw)
      simp only [Finset.sum_const, smul_eq_mul] at hle
      exact hle
    have h30 : 30 ^ t * wins N f (Gw w0) ≤ 6 * 6 ^ t * N := by
      rw [hWcard] at hmin_le; exact le_trans hmin_le hdouble
    refine ⟨Gw w0, hGw_yes w0 hw0W, ?_⟩
    have hmul : 3 ^ t * (30 ^ t * wins N f (Gw w0)) ≤ 3 ^ t * (6 * 6 ^ t * N) :=
      Nat.mul_le_mul_left (3 ^ t) h30
    have hlhs : d ^ t * wins N f (Gw w0) = 3 ^ t * (30 ^ t * wins N f (Gw w0)) := by
      rw [hd_eq, show (90 : Nat) = 3 * 30 by decide, Nat.mul_pow]; ring
    have hrhs : 6 * s ^ t * N = 3 ^ t * (6 * 6 ^ t * N) := by
      dsimp [s]; rw [show (18 : Nat) = 3 * 6 by decide, Nat.mul_pow]; ring
    rw [hlhs, hrhs]
    exact hmul
  · let B : Finset (Fin t → S) := Fintype.piFinset (fun _ : Fin t => best)
    have hBcard : B.card = d ^ t := by
      simp [B, Fintype.card_piFinset, d]
    have hBpos : 0 < B.card := by rw [hBcard, hd_eq]; positivity
    let eB : Fin B.card ≃ {y : Fin t → S // y ∈ B} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let f : Fin B.card → V → Fin 3 := fun j p => (eB j).val p.1 p.2
    refine ⟨B.card, f, hBpos, ?_, ?_⟩
    · intro j i
      exact Fintype.mem_piFinset.mp (eB j).property i
    · intro G ⟨hcyc, c, hc_prop⟩
      have hci_word : ∀ i : Fin t, (fun j => c (i, j)) ∈ words := by
        intro i
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        exact hc_prop (i, j) (i, j + 1) (hcyc i j)
      let eP : Fin 6 ≃ Equiv.Perm (Fin 3) :=
        (Fintype.equivFinOfCardEq fin6_perm3).symm
      let E : Fin 6 → Finset (Fin t → S) := fun k =>
        B.filter (fun y => ∀ i : Fin t, hit' (eP k ∘ (fun j => c (i, j))) (y i))
      have hEk_card : ∀ k : Fin 6, (E k).card = s ^ t := by
        intro k
        have hEq : E k = Fintype.piFinset (fun i : Fin t => best.filter (hit' (eP k ∘ (fun j => c (i, j))))) := by
          ext y
          simp only [E, B, Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hyB, hhit⟩ i; exact ⟨hyB i, hhit i⟩
          · intro hall; exact ⟨fun i => (hall i).1, fun i => (hall i).2⟩
        rw [hEq, Fintype.card_piFinset]
        have hprod : ∀ i : Fin t, (best.filter (hit' (eP k ∘ (fun j => c (i, j))))).card = s :=
          fun i => hhit_best _ (hword_perm _ (eP k) (hci_word i))
        simp [hprod]
      have hE_inter : ∀ k1 k2 : Fin 6, k1 ≠ k2 → (E k1 ∩ E k2).card ≤ h ^ t := by
        intro k1 k2 hne
        have hEq : E k1 ∩ E k2 =
            Fintype.piFinset (fun i : Fin t =>
              best.filter (fun y => hit' (eP k1 ∘ (fun j => c (i, j))) y ∧
                hit' (eP k2 ∘ (fun j => c (i, j))) y)) := by
          ext y
          simp only [E, B, Finset.mem_inter, Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨⟨hyB, h1⟩, ⟨_, h2⟩⟩ i; exact ⟨hyB i, h1 i, h2 i⟩
          · intro hall; exact ⟨⟨fun i => (hall i).1, fun i => (hall i).2.1⟩,
              ⟨fun i => (hall i).1, fun i => (hall i).2.2⟩⟩
        rw [hEq, Fintype.card_piFinset]
        have hper : ∀ i : Fin t,
            (best.filter (fun y => hit' (eP k1 ∘ (fun j => c (i, j))) y ∧
              hit' (eP k2 ∘ (fun j => c (i, j))) y)).card ≤ h := by
          intro i
          let x1 : S := eP k1 ∘ (fun j => c (i, j))
          let g0 : Equiv.Perm (Fin 3) := eP k2 * (eP k1)⁻¹
          have hg0_ne : g0 ≠ 1 := by
            intro h1
            have : eP k2 = eP k1 := by
              have := congrArg (· * eP k1) h1
              simpa [g0, mul_assoc] using this
            exact hne (eP.injective this.symm)
          have hcomp : g0 ∘ x1 = eP k2 ∘ (fun j => c (i, j)) := by
            funext j; simp [g0, x1]
          rw [← hcomp]
          exact hpair_le x1 (hword_perm _ (eP k1) (hci_word i)) g0 hg0_ne
        have hle : (∏ i : Fin t,
            (best.filter (fun y => hit' (eP k1 ∘ (fun j => c (i, j))) y ∧
              hit' (eP k2 ∘ (fun j => c (i, j))) y)).card) ≤ ∏ _ : Fin t, h :=
          Finset.prod_le_prod (fun i _ => hper i)
        simpa using hle
      have hbonf := card_biUnion_bonferroni 6 E
      have hlhs_sum : (∑ k : Fin 6, (E k).card) = 6 * s ^ t := by
        simp [hEk_card]
      have hrhs_pair : (∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then (E k1 ∩ E k2).card else 0) ≤ 15 * h ^ t := by
        have hle : (∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then (E k1 ∩ E k2).card else 0) ≤
            ∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then h ^ t else 0 := by
          apply Finset.sum_le_sum; intro k1 _
          apply Finset.sum_le_sum; intro k2 _
          split_ifs with hlt
          · exact hE_inter k1 k2 (ne_of_lt hlt)
          · exact le_rfl
        have hmul : (∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then h ^ t else 0) =
            (∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then (1 : Nat) else 0) * h ^ t := by
          simp_rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k1 _
          apply Finset.sum_congr rfl; intro k2 _
          split_ifs <;> simp
        have h15 : (∑ k1 : Fin 6, ∑ k2 : Fin 6, if k1 < k2 then (1 : Nat) else 0) = 15 := by
          convert sum_fin6_lt
        rw [hmul, h15] at hle
        exact hle
      have hbi_le_wins : (Finset.univ.biUnion E).card ≤ wins B.card f G := by
        have hsub : Finset.univ.biUnion E ⊆
            ((Finset.univ : Finset (Fin B.card)).filter (fun j => accepts G (f j))).image (fun j => (eB j).val) := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨k, _, hyEk⟩
          rcases Finset.mem_filter.mp hyEk with ⟨hyB, hhit⟩
          let j : Fin B.card := eB.symm ⟨y, hyB⟩
          have hjval : (eB j).val = y := by simp [j]
          refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hjval⟩
          refine ⟨fun p => eP k (c p), fun u v hadj => (eP k).injective.ne (hc_prop u v hadj), fun p => ?_⟩
          change eP k (c p) ≠ (eB j).val p.1 p.2
          rw [hjval]
          exact hhit p.1 p.2
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hcore : 6 * s ^ t ≤ wins B.card f G + 15 * h ^ t := by omega
      have hmul := Nat.mul_le_mul_right B.card hcore
      rw [Nat.add_mul] at hmul
      have hcomm : wins B.card f G * B.card = d ^ t * wins B.card f G := by
        rw [mul_comm]; exact congrArg (· * wins B.card f G) hBcard
      linarith

end PEqualNP.Outside.L_lib_3072_aux

theorem PEqualNP.Outside.L_lib_3072 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let S := Fin 5 → Fin 3
let ringOK := fun (x : S) => ∀ i : Fin 5, x i ≠ x (i+1)
let hit := fun (x y : S) => ∀ i, x i ≠ y i
let words := (Finset.univ : Finset S).filter ringOK
let score := fun (y : S) => (words.filter (fun x => hit x y)).card
let best := (Finset.univ : Finset S).filter (fun y => ∀ z, score z ≤ score y)
let d := best.card
let s : Nat := 18
let h : Nat := 4
words.card = 30 ∧ d = 90 ∧ (∀ y ∈ best, score y = 6) ∧
  (∀ x ∈ words, (best.filter (hit x)).card = s) ∧
  (∀ x ∈ words, ∀ g : Equiv.Perm (Fin 3), g ≠ 1 →
    (best.filter (fun y => hit x y ∧ hit (g ∘ x) y)).card ≤ h) ∧
  ∀ t : Nat, 0 < t →
    let V := Fin t × Fin 5
    let yes := fun (G : SimpleGraph V) =>
      (∀ i j, G.Adj (i,j) (i,j+1)) ∧
      ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
    let accepts := fun (G : SimpleGraph V) (y : V → Fin 3) =>
      ∃ c : V → Fin 3, (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ v, c v ≠ y v
    let wins := fun (N : Nat) (f : Fin N → V → Fin 3) (G : SimpleGraph V) =>
      ((Finset.univ : Finset (Fin N)).filter (fun j => accepts G (f j))).card
    (∀ (N : Nat) (f : Fin N → V → Fin 3), 0 < N →
      ∃ G, yes G ∧ d^t * wins N f G ≤ 6 * s^t * N) ∧
    (∃ (N : Nat) (f : Fin N → V → Fin 3), 0 < N ∧
      (∀ j i, (fun v => f j (i,v)) ∈ best) ∧
      ∀ G, yes G → 6*s^t*N ≤ d^t * wins N f G + 15*h^t*N) := by
  dsimp only
  have h := PEqualNP.Outside.L_lib_3072_aux.main_thm
  convert h
