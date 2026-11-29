import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2648_aux

noncomputable section

open scoped Classical
open Polynomial

-- =====================================================================
-- Section 1: Step function on Fin 3 and transfer matrix for 2-column strips
-- =====================================================================

private def step3 (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then (1 : Int) else -1

private lemma step3_vals (u v : Fin 3) : step3 u v = 1 ∨ step3 u v = -1 := by
  unfold step3
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma step3_antisym (u v : Fin 3) (h : u ≠ v) : step3 u v + step3 v u = 0 := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma step3_ne_mod3 (u v : Fin 3) (h : u ≠ v) :
    ((u.val : Int) + step3 u v) % 3 = (v.val : Int) := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma step3_four_cycle (u v u' v' : Fin 3)
    (h1 : u ≠ v) (h2 : u' ≠ v') (h3 : u ≠ u') (h4 : v ≠ v') :
    step3 v u + step3 u u' = step3 v v' + step3 v' u' := by
  revert h1 h2 h3 h4
  fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;> decide

private def nextPair (a b : Fin 3) (c : Fin 3) : Fin 3 × Fin 3 :=
  if c.val = 0 then (a + 1, b + 1)
  else if c.val = 1 then (a + 2, b + 2)
  else (b, a)

private lemma nextPair_valid (a b c : Fin 3) (hab : a ≠ b) :
    let p := nextPair a b c
    p.1 ≠ p.2 ∧ a ≠ p.1 ∧ b ≠ p.2 := by
  revert hab
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma nextPair_inj (a b : Fin 3) (hab : a ≠ b) :
    Function.Injective (nextPair a b) := by
  intro c1 c2 h
  revert hab h
  fin_cases a <;> fin_cases b <;> fin_cases c1 <;> fin_cases c2 <;> decide

private lemma nextPair_surj (a b a' b' : Fin 3)
    (hab : a ≠ b) (h1 : a' ≠ b') (h2 : a ≠ a') (h3 : b ≠ b') :
    ∃ c : Fin 3, nextPair a b c = (a', b') := by
  revert hab h1 h2 h3
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> decide

private lemma nextPair_steps (a b c : Fin 3) (hab : a ≠ b) :
    let p := nextPair a b c
    (c.val = 0 → step3 p.2 p.1 = step3 b a ∧ step3 b p.2 = 1) ∧
    (c.val = 1 → step3 p.2 p.1 = step3 b a ∧ step3 b p.2 = -1) ∧
    (c.val = 2 → step3 p.2 p.1 = -step3 b a ∧ step3 b p.2 = step3 b a) := by
  revert hab
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private abbrev StripStart (L : Nat) : Type :=
  { g : Fin 2 → Fin (L + 1) → Fin 3 //
    g 0 0 = 1 ∧ g 1 0 = 0 ∧
    (∀ y : Fin (L + 1), g 0 y ≠ g 1 y) ∧
    (∀ y : Fin L, g 0 y.castSucc ≠ g 0 y.succ ∧ g 1 y.castSucc ≠ g 1 y.succ) }

private def stripDeltaF (L : Nat) (g : Fin 2 → Fin (L + 1) → Fin 3) : Int :=
  ∑ j : Fin L, step3 (g 1 j.castSucc) (g 1 j.succ)

private lemma stripStart_props {L : Nat} (g : StripStart L) :
    let Δ := stripDeltaF L g.val
    let a1 := g.val 0 (Fin.last L)
    let b1 := g.val 1 (Fin.last L)
    (Δ - (L : Int)) % 2 = 0 ∧
    Δ % 3 = (b1.val : Int) ∧
    -(L : Int) ≤ Δ ∧ Δ ≤ (L : Int) ∧
    -(L : Int) ≤ Δ + (step3 b1 a1 - 1) ∧ Δ + (step3 b1 a1 - 1) ≤ (L : Int) := by
  rcases g with ⟨g, ha0, hb0, hhor, hver⟩
  have hpart : ∀ (k : Nat) (hk : k ≤ L),
      let S1 := ∑ j : Fin k, step3 (g 1 ⟨j.val, by omega⟩) (g 1 ⟨j.val + 1, by omega⟩)
      let S0 := ∑ j : Fin k, step3 (g 0 ⟨j.val, by omega⟩) (g 0 ⟨j.val + 1, by omega⟩)
      (S1 - (k : Int)) % 2 = 0 ∧
      S1 % 3 = ((g 1 ⟨k, by omega⟩).val : Int) ∧
      -(k : Int) ≤ S1 ∧ S1 ≤ (k : Int) ∧
      -(k : Int) ≤ S0 ∧ S0 ≤ (k : Int) ∧
      step3 (g 1 ⟨k, by omega⟩) (g 0 ⟨k, by omega⟩) - 1 = S0 - S1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, sub_zero]
      have hz0 : g 0 ⟨0, by omega⟩ = 1 := ha0
      have hz1 : g 1 ⟨0, by omega⟩ = 0 := hb0
      rw [hz0, hz1]
      refine ⟨by omega, by decide, by omega, by omega, by omega, by omega, by decide⟩
    | succ k ih =>
      intro hk
      obtain ⟨hpar, hmod, hlo1, hhi1, hlo0, hhi0, hdiff⟩ := ih (by omega)
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      have hs1 := step3_vals (g 1 ⟨k, by omega⟩) (g 1 ⟨k + 1, by omega⟩)
      have hs0 := step3_vals (g 0 ⟨k, by omega⟩) (g 0 ⟨k + 1, by omega⟩)
      have hne01 := hhor ⟨k, by omega⟩
      have hne01' := hhor ⟨k + 1, by omega⟩
      have ⟨hne0, hne1⟩ := hver ⟨k, by omega⟩
      have hstep1 := step3_ne_mod3 (g 1 ⟨k, by omega⟩) (g 1 ⟨k + 1, by omega⟩) hne1
      have hcyc := step3_four_cycle (g 0 ⟨k, by omega⟩) (g 1 ⟨k, by omega⟩)
        (g 0 ⟨k + 1, by omega⟩) (g 1 ⟨k + 1, by omega⟩) hne01 hne01' hne0 hne1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hs1 with h | h <;> omega
      · have : ((∑ j : Fin k, step3 (g 1 ⟨j.val, by omega⟩) (g 1 ⟨j.val + 1, by omega⟩)) +
            step3 (g 1 ⟨k, by omega⟩) (g 1 ⟨k + 1, by omega⟩)) % 3 =
            (((∑ j : Fin k, step3 (g 1 ⟨j.val, by omega⟩) (g 1 ⟨j.val + 1, by omega⟩)) % 3) +
              step3 (g 1 ⟨k, by omega⟩) (g 1 ⟨k + 1, by omega⟩)) % 3 := by omega
        rw [this, hmod, hstep1]
      · rcases hs1 with h | h <;> omega
      · rcases hs1 with h | h <;> omega
      · rcases hs0 with h | h <;> omega
      · rcases hs0 with h | h <;> omega
      · linarith
  obtain ⟨hpar, hmod, hlo1, hhi1, hlo0, hhi0, hdiff⟩ := hpart L le_rfl
  have hsum_eq : stripDeltaF L g =
      ∑ j : Fin L, step3 (g 1 ⟨j.val, by omega⟩) (g 1 ⟨j.val + 1, by omega⟩) := rfl
  have hlast : (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L := rfl
  rw [← hsum_eq] at hpar hmod hlo1 hhi1 hdiff
  rw [hlast] at hmod hdiff
  refine ⟨hpar, hmod, hlo1, hhi1, ?_, ?_⟩ <;> linarith

private def stripStartSuccEquiv (L : Nat) : StripStart (L + 1) ≃ StripStart L × Fin 3 :=
  { toFun := fun ⟨g, ha0, hb0, hhor, hver⟩ =>
      let g' : StripStart L :=
        ⟨fun i y => g i y.castSucc, ha0, hb0, fun y => hhor y.castSucc,
          fun y => hver y.castSucc⟩
      have hex := nextPair_surj (g 0 (Fin.last L).castSucc) (g 1 (Fin.last L).castSucc)
        (g 0 (Fin.last (L + 1))) (g 1 (Fin.last (L + 1)))
        (hhor (Fin.last L).castSucc) (hhor (Fin.last (L + 1)))
        (hver (Fin.last L)).1 (hver (Fin.last L)).2
      (g', Classical.choose hex)
    invFun := fun ⟨⟨g', ha0, hb0, hhor, hver⟩, c⟩ =>
      let p := nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c
      let g : Fin 2 → Fin (L + 2) → Fin 3 := fun i y =>
        if hy : y.val < L + 1 then g' i ⟨y.val, hy⟩
        else if i.val = 0 then p.1 else p.2
      have hval := nextPair_valid (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c (hhor (Fin.last L))
      ⟨g, by simp [g, ha0], by simp [g, hb0],
        fun y => by
          dsimp only [g]
          by_cases hy : y.val < L + 1
          · simp only [dif_pos hy]; exact hhor ⟨y.val, hy⟩
          · simp only [dif_neg hy]; exact hval.1,
        fun y => by
          dsimp only [g]
          have hy1 : y.castSucc.val < L + 1 := y.isLt
          simp only [dif_pos hy1]
          by_cases hy2 : y.succ.val < L + 1
          · simp only [dif_pos hy2]
            have hylt : y.val < L := by
              have : y.succ.val = y.val + 1 := rfl; omega
            exact hver ⟨y.val, hylt⟩
          · simp only [dif_neg hy2]
            have hyeq : (⟨y.castSucc.val, hy1⟩ : Fin (L + 1)) = Fin.last L := by
              apply Fin.ext; have : y.succ.val = y.val + 1 := rfl
              have : y.val < L + 1 := y.isLt
              show y.val = L; omega
            rw [hyeq]
            exact ⟨hval.2.1, hval.2.2⟩⟩
    left_inv := fun ⟨g, ha0, hb0, hhor, hver⟩ => by
      apply Subtype.ext
      funext i y
      dsimp only
      by_cases hy : y.val < L + 1
      · simp only [dif_pos hy]
        have heq : (⟨y.val, hy⟩ : Fin (L + 1)).castSucc = y := Fin.ext rfl
        rw [heq]
      · simp only [dif_neg hy]
        have hspec := Classical.choose_spec (nextPair_surj (g 0 (Fin.last L).castSucc)
          (g 1 (Fin.last L).castSucc) (g 0 (Fin.last (L + 1))) (g 1 (Fin.last (L + 1)))
          (hhor (Fin.last L).castSucc) (hhor (Fin.last (L + 1)))
          (hver (Fin.last L)).1 (hver (Fin.last L)).2)
        have hylast : y = Fin.last (L + 1) := by
          apply Fin.ext; have := y.isLt; show y.val = L + 1; omega
        rw [hspec, hylast]
        fin_cases i <;> rfl
    right_inv := fun ⟨⟨g', ha0, hb0, hhor, hver⟩, c⟩ => by
      apply Prod.ext
      · apply Subtype.ext
        funext i y
        dsimp only
        have hy : y.castSucc.val < L + 1 := y.isLt
        simp only [dif_pos hy]
        rfl
      · dsimp only
        have hval := nextPair_valid (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c (hhor (Fin.last L))
        apply nextPair_inj (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) (hhor (Fin.last L))
        have hlt1 : (Fin.last L).castSucc.val < L + 1 := by simp
        have hnot2 : ¬ (Fin.last (L + 1)).val < L + 1 := by simp
        have hspec := Classical.choose_spec (nextPair_surj
          (if hy : (Fin.last L).castSucc.val < L + 1 then g' 0 ⟨(Fin.last L).castSucc.val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).1)
          (if hy : (Fin.last L).castSucc.val < L + 1 then g' 1 ⟨(Fin.last L).castSucc.val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).2)
          (if hy : (Fin.last (L + 1)).val < L + 1 then g' 0 ⟨(Fin.last (L + 1)).val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).1)
          (if hy : (Fin.last (L + 1)).val < L + 1 then g' 1 ⟨(Fin.last (L + 1)).val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).2)
          (by simp only [dite_eq_left hlt1]; exact hhor (Fin.last L))
          (by simp only [dite_eq_right hnot2]; exact hval.1)
          (by simp only [dite_eq_left hlt1, dite_eq_right hnot2]; exact hval.2.1)
          (by simp only [dite_eq_left hlt1, dite_eq_right hnot2]; exact hval.2.2))
        generalize Classical.choose (nextPair_surj
          (if hy : (Fin.last L).castSucc.val < L + 1 then g' 0 ⟨(Fin.last L).castSucc.val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).1)
          (if hy : (Fin.last L).castSucc.val < L + 1 then g' 1 ⟨(Fin.last L).castSucc.val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).2)
          (if hy : (Fin.last (L + 1)).val < L + 1 then g' 0 ⟨(Fin.last (L + 1)).val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).1)
          (if hy : (Fin.last (L + 1)).val < L + 1 then g' 1 ⟨(Fin.last (L + 1)).val, hy⟩ else (nextPair (g' 0 (Fin.last L)) (g' 1 (Fin.last L)) c).2)
          (by simp only [dite_eq_left hlt1]; exact hhor (Fin.last L))
          (by simp only [dite_eq_right hnot2]; exact hval.1)
          (by simp only [dite_eq_left hlt1, dite_eq_right hnot2]; exact hval.2.1)
          (by simp only [dite_eq_left hlt1, dite_eq_right hnot2]; exact hval.2.2)) = c' at hspec ⊢
        simp only [dite_eq_left hlt1, dite_eq_right hnot2] at hspec
        have hfl : (⟨(Fin.last L).castSucc.val, hlt1⟩ : Fin (L + 1)) = Fin.last L := Fin.ext rfl
        rw [hfl] at hspec
        exact hspec }

private def P_sum (L : Nat) (z : ℂ) : ℂ :=
  ∑ g : StripStart L,
    if step3 (g.val 1 (Fin.last L)) (g.val 0 (Fin.last L)) = 1 then z ^ (stripDeltaF L g.val) else 0

private def Q_sum (L : Nat) (z : ℂ) : ℂ :=
  ∑ g : StripStart L,
    if step3 (g.val 1 (Fin.last L)) (g.val 0 (Fin.last L)) = -1 then z ^ (stripDeltaF L g.val) else 0

private lemma PQ_sum_closed (L : Nat) (z : ℂ) (hz : z ≠ 0) :
    P_sum L z = ((z + z⁻¹ + 1) ^ L + (z + z⁻¹ - 1) ^ L) / 2 ∧
    Q_sum L z = z * ((z + z⁻¹ + 1) ^ L - (z + z⁻¹ - 1) ^ L) / 2 := by
  induction L with
  | zero =>
    let g0 : StripStart 0 :=
      ⟨fun i _ => if i.val = 0 then 1 else 0, rfl, rfl, fun _ => by dsimp only; decide, fun y => Fin.elim0 y⟩
    have huniq : ∀ g : StripStart 0, g = g0 := by
      intro g; apply Subtype.ext; funext i y
      have hy : y = 0 := Fin.ext (by have := y.isLt; omega)
      subst hy
      fin_cases i
      · exact g.property.1
      · exact g.property.2.1
    have huniv : (Finset.univ : Finset (StripStart 0)) = {g0} := by
      ext g; simp [huniq g]
    unfold P_sum Q_sum
    rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
    have hst : step3 (g0.val 1 (Fin.last 0)) (g0.val 0 (Fin.last 0)) = 1 := by decide
    have hdel : stripDeltaF 0 g0.val = 0 := by simp [stripDeltaF]
    rw [hst, hdel]
    constructor <;> simp
  | succ L ih =>
    obtain ⟨ihP, ihQ⟩ := ih
    have hreidx : ∀ (target : Int),
        (∑ g : StripStart (L + 1),
          if step3 (g.val 1 (Fin.last (L + 1))) (g.val 0 (Fin.last (L + 1))) = target
          then z ^ (stripDeltaF (L + 1) g.val) else 0) =
        ∑ g' : StripStart L, ∑ c : Fin 3,
          let p := nextPair (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) c
          if step3 p.2 p.1 = target
          then z ^ (stripDeltaF L g'.val + step3 (g'.val 1 (Fin.last L)) p.2) else 0 := by
      intro target
      rw [← Equiv.sum_comp (stripStartSuccEquiv L).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro g' _
      apply Finset.sum_congr rfl; intro c _
      let g := (stripStartSuccEquiv L).symm (g', c)
      have hlast0 : g.val 0 (Fin.last (L + 1)) = (nextPair (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) c).1 := by
        simp [g, stripStartSuccEquiv]
      have hlast1 : g.val 1 (Fin.last (L + 1)) = (nextPair (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) c).2 := by
        simp [g, stripStartSuccEquiv]
      have hdel : stripDeltaF (L + 1) g.val =
          stripDeltaF L g'.val + step3 (g'.val 1 (Fin.last L)) (nextPair (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) c).2 := by
        unfold stripDeltaF
        rw [Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl; intro j _
          have hj : j.val < L := j.isLt
          have h1 : g.val 1 j.castSucc.castSucc = g'.val 1 j.castSucc := by
            simp [g, stripStartSuccEquiv]; rfl
          have h2 : g.val 1 j.castSucc.succ = g'.val 1 j.succ := by
            simp [g, stripStartSuccEquiv]; rfl
          rw [h1, h2]
        · have h1 : g.val 1 (Fin.last L).castSucc = g'.val 1 (Fin.last L) := by
            simp [g, stripStartSuccEquiv]; rfl
          have h2 : g.val 1 (Fin.last L).succ = (nextPair (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) c).2 := by
            exact hlast1
          rw [h1, h2]
      rw [hlast0, hlast1, hdel]
    have hP_rec : P_sum (L + 1) z = (z + z⁻¹) * P_sum L z + z⁻¹ * Q_sum L z := by
      unfold P_sum Q_sum
      rw [hreidx 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro g' _
      rw [Fin.sum_univ_three]
      have hne := g'.property.2.2.1 (Fin.last L)
      have h0 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 0 hne).1 rfl
      have h1 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 1 hne).2.1 rfl
      have h2 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 2 hne).2.2 rfl
      rcases step3_vals (g'.val 1 (Fin.last L)) (g'.val 0 (Fin.last L)) with hd | hd
      · simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hd, ↓reduceIte,
          show (-1 : Int) ≠ 1 by decide, show (1 : Int) ≠ -1 by decide]
        rw [zpow_add₀ hz, zpow_add₀ hz, zpow_one, zpow_neg_one]
        ring
      · simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hd, ↓reduceIte,
          show (-1 : Int) ≠ 1 by decide, show -(-1 : Int) = 1 by decide]
        rw [zpow_add₀ hz, zpow_neg_one]
        ring
    have hQ_rec : Q_sum (L + 1) z = z * P_sum L z + (z + z⁻¹) * Q_sum L z := by
      unfold P_sum Q_sum
      rw [hreidx (-1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro g' _
      rw [Fin.sum_univ_three]
      have hne := g'.property.2.2.1 (Fin.last L)
      have h0 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 0 hne).1 rfl
      have h1 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 1 hne).2.1 rfl
      have h2 := (nextPair_steps (g'.val 0 (Fin.last L)) (g'.val 1 (Fin.last L)) 2 hne).2.2 rfl
      rcases step3_vals (g'.val 1 (Fin.last L)) (g'.val 0 (Fin.last L)) with hd | hd
      · simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hd, ↓reduceIte,
          show (-1 : Int) ≠ 1 by decide, show (1 : Int) ≠ -1 by decide]
        rw [zpow_add₀ hz, zpow_one]
        ring
      · simp only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hd, ↓reduceIte,
          show (-1 : Int) ≠ 1 by decide, show -(-1 : Int) = 1 by decide, show (1 : Int) ≠ -1 by decide]
        rw [zpow_add₀ hz, zpow_add₀ hz, zpow_one, zpow_neg_one]
        ring
    constructor
    · rw [hP_rec, ihP, ihQ]
      have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      linear_combination ((z + z⁻¹ + 1) ^ L - (z + z⁻¹ - 1) ^ L) / 2 * hzz
    · rw [hQ_rec, ihP, ihQ]
      ring

private abbrev StripGood (n : Nat) : Type :=
  { g : StripStart (3 * n) // g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1 }

private def stripCount (n r : Nat) : Nat :=
  (Finset.univ.filter (fun g : StripGood n =>
    stripDeltaF (3 * n) g.val.val = -(3 * (n : Int)) + 4 + 6 * (r : Int))).card

private lemma stripGood_iff_mod3 (n : Nat) (g : StripStart (3 * n)) :
    (g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1) ↔
    (step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1 ∧
     stripDeltaF (3 * n) g.val % 3 = 1) := by
  have hmod := (stripStart_props g).2.1
  have hne := g.property.2.2.1 (Fin.last (3 * n))
  constructor
  · rintro ⟨h0, h1⟩
    rw [h1] at hmod
    rw [h0, h1]
    exact ⟨by decide, by simpa using hmod⟩
  · rintro ⟨hst, hΔ⟩
    rw [hΔ] at hmod
    have hb1 : g.val 1 (Fin.last (3 * n)) = 1 := by
      apply Fin.ext; omega
    rw [hb1] at hst hne
    have ha1 : g.val 0 (Fin.last (3 * n)) = 0 := by
      revert hst hne
      generalize g.val 0 (Fin.last (3 * n)) = a
      fin_cases a <;> decide
    exact ⟨ha1, hb1⟩

private lemma stripGood_delta_range (n : Nat) (hn : 1 ≤ n) (g : StripGood n) :
    ∃ r : Fin n, stripDeltaF (3 * n) g.val.val = -(3 * (n : Int)) + 4 + 6 * (r.val : Int) := by
  have hp := stripStart_props g.val
  dsimp only at hp
  have h01 := g.property
  rw [h01.1, h01.2] at hp
  have hst : step3 (1 : Fin 3) 0 = -1 := by decide
  rw [hst] at hp
  have hpar : (stripDeltaF (3 * n) g.val.val - (3 * (n : Int))) % 2 = 0 := by simpa using hp.1
  have hmod : stripDeltaF (3 * n) g.val.val % 3 = 1 := by simpa using hp.2.1
  have hhi : stripDeltaF (3 * n) g.val.val ≤ 3 * (n : Int) := by simpa using hp.2.2.2.1
  have hlo : -(3 * (n : Int)) + 2 ≤ stripDeltaF (3 * n) g.val.val := by
    have := hp.2.2.2.2.1; push_cast at this; omega
  let rInt := (stripDeltaF (3 * n) g.val.val + 3 * (n : Int) - 4) / 6
  have hr0 : 0 ≤ rInt := by dsimp [rInt]; omega
  have hr1 : rInt < (n : Int) := by dsimp [rInt]; omega
  refine ⟨⟨rInt.toNat, by omega⟩, ?_⟩
  dsimp only [rInt]; omega

-- =====================================================================

-- Section 2-4 from 2507
private def omegaRoot (p : Nat) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private def chat (n : Nat) (ξ : ZMod (2 * n)) : ℂ :=
  ∑ r : Fin n, (stripCount n r.val : ℂ) * (omegaRoot (2 * n)) ^ (ξ.val * r.val)

private lemma omegaRoot_ne_zero (p : Nat) : omegaRoot p ≠ 0 := Complex.exp_ne_zero _

private lemma omegaRoot_pow_n (n : Nat) (hn : 1 ≤ n) :
    (omegaRoot (2 * n)) ^ n = -1 := by
  unfold omegaRoot
  rw [← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : Nat) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hn0]
  rw [harg, Complex.exp_pi_mul_I]

private lemma omegaRoot_pow_p (n : Nat) (hn : 1 ≤ n) :
    (omegaRoot (2 * n)) ^ (2 * n) = 1 := by
  have h1 : (omegaRoot (2 * n)) ^ (2 * n) = ((omegaRoot (2 * n)) ^ n) ^ 2 := by
    rw [← pow_mul, show n * 2 = 2 * n by ring]
  rw [h1, omegaRoot_pow_n n hn]
  norm_num

private lemma cubeZetaSum (d : Int) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (1 : ℂ) + ζ ^ d + (ζ ^ 2) ^ d = if d % 3 = 0 then 3 else 0 := by
  intro ζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ3 : ζ ^ 3 = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have : ((3 : Nat) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hζne1 : ζ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    dsimp only [ζ] at him
    have harg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hsum0 : (1 : ℂ) + ζ + ζ ^ 2 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2) = ζ ^ 3 - 1 := by ring
    rw [hζ3, sub_self] at hfac
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hζne1)
  have hdiv : d = 3 * (d / 3) + (d % 3) := by omega
  have hζpow : ∀ k : Int, ζ ^ (3 * k) = 1 := by
    intro k
    rw [zpow_mul, show ζ ^ (3 : Int) = ζ ^ (3 : Nat) by rfl, hζ3, one_zpow]
  have hζd : ζ ^ d = ζ ^ (d % 3) := by
    conv_lhs => rw [hdiv, zpow_add₀ hζ0, hζpow, one_mul]
  have hζ2d : (ζ ^ 2) ^ d = (ζ ^ d) ^ 2 := by
    rw [← zpow_natCast ζ 2, ← zpow_mul, mul_comm ((2 : Nat) : Int) d, zpow_mul, zpow_natCast]
  rw [hζ2d, hζd]
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h | h | h
  · rw [h]; simp; norm_num
  · rw [h]; simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte, zpow_one]; exact hsum0
  · rw [h]; simp only [show (2 : Int) ≠ 0 by decide, ↓reduceIte]
    have h4 : (ζ ^ (2 : Int)) ^ 2 = ζ := by
      have : (ζ ^ (2 : Int)) ^ 2 = ζ ^ 3 * ζ := by
        change (ζ ^ (2 : Nat)) ^ 2 = ζ ^ 3 * ζ; ring
      rw [this, hζ3, one_mul]
    rw [h4, show ζ ^ (2 : Int) = ζ ^ (2 : Nat) by rfl]
    linear_combination hsum0

private lemma add_pow_ge_sum_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ j : Nat, 1 ≤ j → a ^ j + b ^ j ≤ (a + b) ^ j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have h1 := ih (by omega)
      have h2 : (a + b) * (a ^ (j' + 1) + b ^ (j' + 1)) ≤ (a + b) * (a + b) ^ (j' + 1) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 0 ≤ a * b ^ (j' + 1) + b * a ^ (j' + 1) := by positivity
      calc a ^ (j' + 2) + b ^ (j' + 2)
          ≤ a ^ (j' + 2) + b ^ (j' + 2) + (a * b ^ (j' + 1) + b * a ^ (j' + 1)) := by linarith
        _ = (a + b) * (a ^ (j' + 1) + b ^ (j' + 1)) := by ring
        _ ≤ (a + b) * (a + b) ^ (j' + 1) := h2
        _ = (a + b) ^ (j' + 2) := by ring

private lemma even_poly_superadd {N : Nat} (hN : 4 ≤ N) (hNeven : N % 2 = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a + 1) ^ N - (a - 1) ^ N) + ((b + 1) ^ N - (b - 1) ^ N) <
    ((a + b + 1) ^ N - (a + b - 1) ^ N) := by
  let g : ℝ → ℝ := fun x => (x + 1) ^ N - (x - 1) ^ N
  have hg_exp : ∀ x : ℝ, g x = ∑ j ∈ Finset.range (N + 1),
      (if j % 2 = 1 then 2 * (N.choose j : ℝ) else 0) * x ^ j := by
    intro x
    dsimp only [g]
    rw [add_pow, show x - 1 = x + (-1 : ℝ) by ring, add_pow, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hparity : (N - j) % 2 = j % 2 := by omega
    by_cases hodd : j % 2 = 1
    · rw [if_pos hodd]
      have hneg : (-1 : ℝ) ^ (N - j) = -1 := Odd.neg_one_pow ⟨(N - j) / 2, by omega⟩
      rw [one_pow, hneg]; ring
    · rw [if_neg hodd]
      have hpos : (-1 : ℝ) ^ (N - j) = 1 := Even.neg_one_pow ⟨(N - j) / 2, by omega⟩
      rw [one_pow, hpos]; ring
  change g a + g b < g (a + b)
  rw [hg_exp a, hg_exp b, hg_exp (a + b), ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    split_ifs with hodd
    · have hge := add_pow_ge_sum_pow ha.le hb.le j (by omega)
      have hc : 0 ≤ 2 * (N.choose j : ℝ) := by positivity
      nlinarith
    · simp
  · refine ⟨3, Finset.mem_range.2 (by omega), ?_⟩
    simp only [show (3 : Nat) % 2 = 1 by decide, ↓reduceIte]
    have hch : 0 < (N.choose 3 : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
    have hcube : a ^ 3 + b ^ 3 < (a + b) ^ 3 := by
      have h1 : (a + b) ^ 3 - (a ^ 3 + b ^ 3) = 3 * a * b * (a + b) := by ring
      have h2 : 0 < 3 * a * b * (a + b) := by positivity
      linarith
    nlinarith

private lemma chat_zero_iff (n : Nat) (hn : 1 ≤ n) (ξ : ZMod (2 * n)) :
    chat n ξ = 0 ↔ n % 2 = 0 ∧ ξ.val = n := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let θ : ℝ := Real.pi * (ξ.val : ℝ) / (6 * (n : ℝ))
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  -- Step 1: relate 6 * z^{-3n + 3} * chat n ξ to the 3-term cosine sum
  have hmain_id : (6 : ℂ) * z ^ (-(3 * (n : Int)) + 3) * chat n ξ =
      ∑ k : Fin 3,
        (((2 * Real.cos (θ + (k.val : ℝ) * (2 * Real.pi / 3)) + 1) ^ (3 * n) -
          (2 * Real.cos (θ + (k.val : ℝ) * (2 * Real.pi / 3)) - 1) ^ (3 * n) : ℝ) : ℂ) := by
    have hz6 : z ^ (6 : Nat) = (omegaRoot (2 * n)) ^ ξ.val := by
      dsimp only [z, θ, omegaRoot]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hn0]
    -- Express 3 * z^{-3n + 3} * chat n ξ via sum over StripStart (3 * n)
    have hchat_strip : (3 : ℂ) * z ^ (-(3 * (n : Int)) + 3) * chat n ξ =
        ∑ k : Fin 3, (ζ ^ k.val * z)⁻¹ * Q_sum (3 * n) (ζ ^ k.val * z) := by
      -- First expand RHS using definition of Q_sum
      have hRHS : (∑ k : Fin 3, (ζ ^ k.val * z)⁻¹ * Q_sum (3 * n) (ζ ^ k.val * z)) =
          ∑ g : StripStart (3 * n),
            if step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1 then
              z ^ (stripDeltaF (3 * n) g.val - 1) *
                ((1 : ℂ) + ζ ^ (stripDeltaF (3 * n) g.val - 1) + (ζ ^ 2) ^ (stripDeltaF (3 * n) g.val - 1))
            else 0 := by
        unfold Q_sum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro g _
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        split_ifs
        · have hterm : ∀ k : Nat, (ζ ^ k * z)⁻¹ * (ζ ^ k * z) ^ (stripDeltaF (3 * n) g.val) =
              z ^ (stripDeltaF (3 * n) g.val - 1) * (ζ ^ k) ^ (stripDeltaF (3 * n) g.val - 1) := by
            intro k
            have hkz0 : ζ ^ k * z ≠ 0 := mul_ne_zero (pow_ne_zero k hζ0) hz0
            rw [← zpow_neg_one, ← zpow_add₀ hkz0, add_comm (-1 : Int), ← sub_eq_add_neg,
                mul_zpow, mul_comm]
          rw [hterm 0, hterm 1, hterm 2, pow_zero, one_zpow, pow_one]
          ring
        · simp
      rw [hRHS]
      -- Simplify cubeZetaSum on each term
      have hsimp : (∑ g : StripStart (3 * n),
            if step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1 then
              z ^ (stripDeltaF (3 * n) g.val - 1) *
                ((1 : ℂ) + ζ ^ (stripDeltaF (3 * n) g.val - 1) + (ζ ^ 2) ^ (stripDeltaF (3 * n) g.val - 1))
            else 0) =
          (3 : ℂ) * ∑ g : StripGood n, z ^ (stripDeltaF (3 * n) g.val.val - 1) := by
        rw [Finset.mul_sum]
        have hstep1 : ∀ g : StripStart (3 * n),
            (if step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1 then
              z ^ (stripDeltaF (3 * n) g.val - 1) *
                ((1 : ℂ) + ζ ^ (stripDeltaF (3 * n) g.val - 1) + (ζ ^ 2) ^ (stripDeltaF (3 * n) g.val - 1))
            else 0) =
            if g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1 then
              (3 : ℂ) * z ^ (stripDeltaF (3 * n) g.val - 1)
            else 0 := by
          intro g
          rw [cubeZetaSum (stripDeltaF (3 * n) g.val - 1)]
          have hiff := stripGood_iff_mod3 n g
          have hmod_iff : (stripDeltaF (3 * n) g.val - 1) % 3 = 0 ↔ stripDeltaF (3 * n) g.val % 3 = 1 := by
            omega
          by_cases hg : g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1
          · obtain ⟨hst, hm⟩ := hiff.1 hg
            rw [if_pos hg, if_pos hst, if_pos (hmod_iff.2 hm)]; ring
          · rw [if_neg hg]
            by_cases hst : step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1
            · rw [if_pos hst]
              have hnm : ¬ (stripDeltaF (3 * n) g.val - 1) % 3 = 0 := fun h => hg (hiff.2 ⟨hst, hmod_iff.1 h⟩)
              rw [if_neg hnm, mul_zero]
            · rw [if_neg hst]
        simp_rw [hstep1]
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun (g : StripGood n) _ => g.val)
        · intro g _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g.property⟩
        · intro g1 _ g2 _ h; exact Subtype.ext h
        · intro g hg; exact ⟨⟨g, (Finset.mem_filter.1 hg).2⟩, Finset.mem_univ _, rfl⟩
        · intro g _; rfl
      rw [hsimp]
      -- Group StripGood n by r : Fin n
      have hgroup : (∑ g : StripGood n, z ^ (stripDeltaF (3 * n) g.val.val - 1)) =
          z ^ (-(3 * (n : Int)) + 3) * chat n ξ := by
        unfold chat
        rw [Finset.mul_sum]
        have hpart : (Finset.univ : Finset (StripGood n)) =
            Finset.univ.biUnion (fun r : Fin n => Finset.univ.filter (fun g : StripGood n =>
              stripDeltaF (3 * n) g.val.val = -(3 * (n : Int)) + 4 + 6 * (r.val : Int))) := by
          ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          exact stripGood_delta_range n hn g
        have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
            (fun r : Fin n => Finset.univ.filter (fun g : StripGood n =>
              stripDeltaF (3 * n) g.val.val = -(3 * (n : Int)) + 4 + 6 * (r.val : Int))) := by
          intro r1 _ r2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g h1 h2
          have e1 := (Finset.mem_filter.1 h1).2
          have e2 := (Finset.mem_filter.1 h2).2
          exact hne (Fin.ext (by omega))
        conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
        apply Finset.sum_congr rfl; intro r _
        have hconst : ∀ g ∈ Finset.univ.filter (fun g : StripGood n =>
            stripDeltaF (3 * n) g.val.val = -(3 * (n : Int)) + 4 + 6 * (r.val : Int)),
            z ^ (stripDeltaF (3 * n) g.val.val - 1) =
            z ^ (-(3 * (n : Int)) + 3) * (omegaRoot (2 * n)) ^ (ξ.val * r.val) := by
          intro g hg
          have heq := (Finset.mem_filter.1 hg).2
          rw [heq, show -(3 * (n : Int)) + 4 + 6 * (r.val : Int) - 1 =
              (-(3 * (n : Int)) + 3) + ((6 * r.val : Nat) : Int) by push_cast; ring,
              zpow_add₀ hz0, zpow_natCast, pow_mul, hz6, ← pow_mul]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        unfold stripCount; ring
      rw [hgroup]; ring
    -- Plug in PQ_sum_closed for Q_sum
    have h2 : (6 : ℂ) * z ^ (-(3 * (n : Int)) + 3) * chat n ξ =
        (2 : ℂ) * ∑ k : Fin 3, (ζ ^ k.val * z)⁻¹ * Q_sum (3 * n) (ζ ^ k.val * z) := by
      rw [← hchat_strip]; ring
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have hkz0 : ζ ^ k.val * z ≠ 0 := mul_ne_zero (pow_ne_zero k.val hζ0) hz0
    rw [(PQ_sum_closed (3 * n) (ζ ^ k.val * z) hkz0).2]
    have hcancel : (2 : ℂ) * ((ζ ^ k.val * z)⁻¹ * ((ζ ^ k.val * z) *
        ((ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ + 1) ^ (3 * n) -
         (ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ - 1) ^ (3 * n)) / 2)) =
        (ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ + 1) ^ (3 * n) -
        (ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ - 1) ^ (3 * n) := by
      have hi : (ζ ^ k.val * z)⁻¹ * (ζ ^ k.val * z) = 1 := inv_mul_cancel₀ hkz0
      linear_combination ((ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ + 1) ^ (3 * n) -
         (ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ - 1) ^ (3 * n)) * hi
    rw [hcancel]
    have hcos : ζ ^ k.val * z + (ζ ^ k.val * z)⁻¹ =
        ((2 * Real.cos (θ + (k.val : ℝ) * (2 * Real.pi / 3)) : ℝ) : ℂ) := by
      let φ : ℝ := θ + (k.val : ℝ) * (2 * Real.pi / 3)
      have hkz_exp : ζ ^ k.val * z = Complex.exp ((φ : ℂ) * Complex.I) := by
        dsimp only [ζ, z, φ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hkz_inv : (ζ ^ k.val * z)⁻¹ = Complex.exp (-((φ : ℂ) * Complex.I)) := by
        rw [hkz_exp, Complex.exp_neg]
      rw [hkz_inv, hkz_exp]
      have h2cos : ((2 * Real.cos φ : ℝ) : ℂ) = 2 * Complex.cos (φ : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      rw [h2cos, Complex.cos]
      ring
    rw [hcos]
    push_cast
    rfl
  -- Step 2: analyze the real 3-term sum S(θ)
  let Sreal : ℝ → ℝ := fun ψ => ∑ k : Fin 3,
    ((2 * Real.cos (ψ + (k.val : ℝ) * (2 * Real.pi / 3)) + 1) ^ (3 * n) -
     (2 * Real.cos (ψ + (k.val : ℝ) * (2 * Real.pi / 3)) - 1) ^ (3 * n))
  have hS_eq : (6 : ℂ) * z ^ (-(3 * (n : Int)) + 3) * chat n ξ = (Sreal θ : ℂ) := by
    rw [hmain_id]; dsimp only [Sreal]; push_cast; rfl
  have hchat_iff_S : chat n ξ = 0 ↔ Sreal θ = 0 := by
    have hcoeff : (6 : ℂ) * z ^ (-(3 * (n : Int)) + 3) ≠ 0 :=
      mul_ne_zero (by norm_num) (zpow_ne_zero _ hz0)
    constructor
    · intro h
      rw [h, mul_zero] at hS_eq
      exact Complex.ofReal_eq_zero.1 hS_eq.symm
    · intro h
      rw [h, Complex.ofReal_zero] at hS_eq
      exact (mul_eq_zero.1 hS_eq).resolve_left hcoeff
  -- Key symmetry: Sreal (π/3 - ψ) = (-1)^(3n) * Sreal ψ (actually we only need Sreal (π/3 - ψ) = Sreal ψ for odd n, -Sreal ψ for even n)
  have hS_pos_lt : ∀ ψ : ℝ, 0 ≤ ψ → ψ < Real.pi / 6 → 0 < Sreal ψ := by
    intro ψ hψ0 hψ1
    by_cases hodd : n % 2 = 1
    · -- 3 * n is odd: every term (x + 1)^(3n) - (x - 1)^(3n) > 0
      have h3odd : Odd (3 * n) := ⟨(3 * n) / 2, by omega⟩
      dsimp only [Sreal]
      apply Finset.sum_pos
      · intro k _
        have hlt : 2 * Real.cos (ψ + (k.val : ℝ) * (2 * Real.pi / 3)) - 1 <
            2 * Real.cos (ψ + (k.val : ℝ) * (2 * Real.pi / 3)) + 1 := by linarith
        have hpow := h3odd.strictMono_pow hlt
        linarith
      · exact Finset.univ_nonempty
    · -- 3 * n is even, n ≥ 2, 3 * n ≥ 6 ≥ 4
      have hneven : n % 2 = 0 := by omega
      have h3even : (3 * n) % 2 = 0 := by omega
      have h3ge : 4 ≤ 3 * n := by omega
      let t0 := 2 * Real.cos ψ
      let t1 := 2 * Real.cos (ψ + 2 * Real.pi / 3)
      let t2 := 2 * Real.cos (ψ + 4 * Real.pi / 3)
      have hS_exp : Sreal ψ = ((t0 + 1) ^ (3 * n) - (t0 - 1) ^ (3 * n)) +
          ((t1 + 1) ^ (3 * n) - (t1 - 1) ^ (3 * n)) +
          ((t2 + 1) ^ (3 * n) - (t2 - 1) ^ (3 * n)) := by
        dsimp only [Sreal, t0, t1, t2]
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
          zero_mul, add_zero, one_mul]
        have h4 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
        rw [h4]
      have ht_sum : t0 + t1 + t2 = 0 := by
        dsimp only [t0, t1, t2]
        rw [Real.cos_add, Real.cos_add]
        have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hc2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
        have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
        rw [hc1, hs1, hc2, hs2]; ring
      have ht1_neg : t1 < 0 := by
        dsimp only [t1]
        have hrew : Real.cos (ψ + 2 * Real.pi / 3) = -Real.cos (Real.pi / 3 - ψ) := by
          rw [show ψ + 2 * Real.pi / 3 = Real.pi - (Real.pi / 3 - ψ) by ring, Real.cos_pi_sub]
        rw [hrew]
        have hpos : 0 < Real.cos (Real.pi / 3 - ψ) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        linarith
      have ht2_neg : t2 < 0 := by
        dsimp only [t2]
        have hrew : Real.cos (ψ + 4 * Real.pi / 3) = -Real.cos (ψ + Real.pi / 3) := by
          rw [show ψ + 4 * Real.pi / 3 = (ψ + Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
        rw [hrew]
        have hpos : 0 < Real.cos (ψ + Real.pi / 3) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        linarith
      have hneg_even : ∀ x : ℝ, ((-x) + 1) ^ (3 * n) - ((-x) - 1) ^ (3 * n) = -((x + 1) ^ (3 * n) - (x - 1) ^ (3 * n)) := by
        intro x
        have hev : Even (3 * n) := ⟨(3 * n) / 2, by omega⟩
        have h1 : ((-x) + 1) ^ (3 * n) = (x - 1) ^ (3 * n) := by
          rw [show (-x) + 1 = -(x - 1) by ring, hev.neg_pow]
        have h2 : ((-x) - 1) ^ (3 * n) = (x + 1) ^ (3 * n) := by
          rw [show (-x) - 1 = -(x + 1) by ring, hev.neg_pow]
        rw [h1, h2]; ring
      have ha : 0 < -t1 := by linarith
      have hb : 0 < -t2 := by linarith
      have ht0_eq : t0 = (-t1) + (-t2) := by linarith
      have hsup := even_poly_superadd h3ge h3even ha hb
      have he1 := hneg_even (-t1)
      have he2 := hneg_even (-t2)
      simp only [neg_neg] at he1 he2
      rw [hS_exp, ht0_eq, he1, he2]
      linarith
  have hS_refl : ∀ ψ : ℝ, Sreal (Real.pi / 3 - ψ) = if n % 2 = 0 then -Sreal ψ else Sreal ψ := by
    intro ψ
    have hc0 : Real.cos (Real.pi / 3 - ψ) = -Real.cos (ψ + 2 * Real.pi / 3) := by
      rw [show Real.pi / 3 - ψ = Real.pi - (ψ + 2 * Real.pi / 3) by ring, Real.cos_pi_sub]
    have hc1 : Real.cos (Real.pi / 3 - ψ + 2 * Real.pi / 3) = -Real.cos ψ := by
      rw [show Real.pi / 3 - ψ + 2 * Real.pi / 3 = Real.pi - ψ by ring, Real.cos_pi_sub]
    have hc2 : Real.cos (Real.pi / 3 - ψ + 4 * Real.pi / 3) = -Real.cos (ψ + 4 * Real.pi / 3) := by
      rw [show Real.pi / 3 - ψ + 4 * Real.pi / 3 = 2 * Real.pi - (ψ + Real.pi / 3) by ring,
          Real.cos_two_pi_sub,
          show ψ + 4 * Real.pi / 3 = (ψ + Real.pi / 3) + Real.pi by ring, Real.cos_add_pi, neg_neg]
    have hterm_neg : ∀ x : ℝ,
        ((-x) + 1) ^ (3 * n) - ((-x) - 1) ^ (3 * n) =
        if n % 2 = 0 then -((x + 1) ^ (3 * n) - (x - 1) ^ (3 * n))
        else ((x + 1) ^ (3 * n) - (x - 1) ^ (3 * n)) := by
      intro x
      by_cases heven : n % 2 = 0
      · rw [if_pos heven]
        have hev : Even (3 * n) := ⟨(3 * n) / 2, by omega⟩
        have h1 : ((-x) + 1) ^ (3 * n) = (x - 1) ^ (3 * n) := by
          rw [show (-x) + 1 = -(x - 1) by ring, hev.neg_pow]
        have h2 : ((-x) - 1) ^ (3 * n) = (x + 1) ^ (3 * n) := by
          rw [show (-x) - 1 = -(x + 1) by ring, hev.neg_pow]
        rw [h1, h2]; ring
      · rw [if_neg heven]
        have hodd : Odd (3 * n) := ⟨(3 * n) / 2, by omega⟩
        have h1 : ((-x) + 1) ^ (3 * n) = -(x - 1) ^ (3 * n) := by
          rw [show (-x) + 1 = -(x - 1) by ring, hodd.neg_pow]
        have h2 : ((-x) - 1) ^ (3 * n) = -(x + 1) ^ (3 * n) := by
          rw [show (-x) - 1 = -(x + 1) by ring, hodd.neg_pow]
        rw [h1, h2]; ring
    dsimp only [Sreal]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, add_zero, one_mul, show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
    rw [hc0, hc1, hc2]
    have h0 := hterm_neg (2 * Real.cos (ψ + 2 * Real.pi / 3))
    have h1 := hterm_neg (2 * Real.cos ψ)
    have h2 := hterm_neg (2 * Real.cos (ψ + 4 * Real.pi / 3))
    simp only [mul_neg]
    rw [h0, h1, h2]
    split_ifs <;> ring
  rw [hchat_iff_S]
  -- Split on ξ.val < n, ξ.val = n, ξ.val > n
  have hξlt : ξ.val < 2 * n := ZMod.val_lt ξ
  by_cases hlt : ξ.val < n
  · have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ1 : θ < Real.pi / 6 := by
      dsimp only [θ]
      have h1 : (ξ.val : ℝ) < (n : ℝ) := Nat.cast_lt.2 hlt
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hpos := hS_pos_lt θ hθ0 hθ1
    constructor
    · intro h; linarith
    · rintro ⟨_, heq⟩; omega
  · by_cases heq : ξ.val = n
    · have hθeq : θ = Real.pi / 6 := by
        dsimp only [θ]; rw [heq]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hn0]
      rw [hθeq]
      by_cases heven : n % 2 = 0
      · have hzero : Sreal (Real.pi / 6) = 0 := by
          have := hS_refl (Real.pi / 6)
          rw [if_pos heven, show Real.pi / 3 - Real.pi / 6 = Real.pi / 6 by ring] at this
          linarith
        simp [hzero, heven, heq]
      · have h3odd : Odd (3 * n) := ⟨(3 * n) / 2, by omega⟩
        have hpos : 0 < Sreal (Real.pi / 6) := by
          dsimp only [Sreal]
          apply Finset.sum_pos
          · intro k _
            have hlt' := h3odd.strictMono_pow
              (show 2 * Real.cos (Real.pi / 6 + (k.val : ℝ) * (2 * Real.pi / 3)) - 1 <
                    2 * Real.cos (Real.pi / 6 + (k.val : ℝ) * (2 * Real.pi / 3)) + 1 by linarith)
            linarith
          · exact Finset.univ_nonempty
        simp [ne_of_gt hpos, heven]
    · -- ξ.val > n: use θ' = π/3 - θ ∈ (0, π/6)
      have hgt : n < ξ.val := by omega
      let θ' := Real.pi / 3 - θ
      have hθ'0 : 0 ≤ θ' := by
        dsimp only [θ', θ]
        have h1 : (ξ.val : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast (by omega : ξ.val ≤ 2 * n)
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
        have hdiv : Real.pi * (ξ.val : ℝ) / (6 * (n : ℝ)) ≤ Real.pi / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
        linarith
      have hθ'1 : θ' < Real.pi / 6 := by
        dsimp only [θ', θ]
        have h1 : (n : ℝ) < (ξ.val : ℝ) := Nat.cast_lt.2 hgt
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
        have hdiv : Real.pi / 6 < Real.pi * (ξ.val : ℝ) / (6 * (n : ℝ)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [Real.pi_pos]
        linarith
      have hpos' := hS_pos_lt θ' hθ'0 hθ'1
      have href := hS_refl θ
      have hne0 : Sreal θ ≠ 0 := by
        intro h0
        rw [h0] at href
        change Sreal θ' = _ at href
        split_ifs at href <;> linarith
      constructor
      · intro h; exact absurd h hne0
      · rintro ⟨_, h⟩; omega

-- =====================================================================
-- Section 3: Exact factorization of mass into 3^(m+1) * ∏ autoA
-- =====================================================================

private def bottomN (n i : Nat) : Nat :=
  1 + i * (3 * n + 1)

private def liveN (n m x y : Nat) : Prop :=
  ∀ i < m, ¬ (x = 2 ∧ bottomN n i < y ∧ y < bottomN n i + 3 * n)

private def okN (n m : Nat) (f : Fin 5 → Fin (bottomN n m + 1) → Fin 3)
    (names : Nat → Nat) (t : Nat) : Prop :=
  let Y := bottomN n m
  let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
  (∀ x ≤ 4, ∀ y ≤ Y,
    (¬ liveN n m x y → c x y = 0) ∧
    (liveN n m x y → (x < 4 → liveN n m (x + 1) y → c x y ≠ c (x + 1) y) ∧
      (y < Y → liveN n m x (y + 1) → c x y ≠ c x (y + 1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
    let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
    let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
    c x 0 = u ∧ c x Y = b ∧
      ∀ i < m, c x (bottomN n i) = b ∧ c x (bottomN n i + 3 * n) = u) ∧
  (∀ i < m,
    let y := bottomN n i
    let rise :=
      (∑ x ∈ Finset.range 2, (step3 (c (1 + x) y) (c (2 + x) y) -
        step3 (c (1 + x) (y + 3 * n)) (c (2 + x) (y + 3 * n)))) +
      (∑ j ∈ Finset.range (3 * n), (step3 (c 3 (y + j)) (c 3 (y + j + 1)) -
        step3 (c 1 (y + j)) (c 1 (y + j + 1))))
    rise % (6 * ((2 * n : Nat) : Int)) =
      (6 * ((n : Int) - (names i : Int) + (t : Int))) % (6 * ((2 * n : Nat) : Int)))

private def massN (n m : Nat) [NeZero m] (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)) : Nat :=
  (Finset.univ.filter (fun f : Fin 5 → Fin (bottomN n m + 1) → Fin 3 =>
    okN n m f (fun i => (word (Fin.ofNat m i)).val) t.val)).card

private def autoA (n : Nat) (u : ZMod (2 * n)) : Nat :=
  ∑ rR : Fin n, ∑ rL : Fin n,
    if ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u)
    then stripCount n rR.val * stripCount n rL.val else 0

private lemma liveN_of_ne_two (n m x y : Nat) (hx : x ≠ 2) : liveN n m x y := by
  intro i _ h; exact hx h.1

private lemma liveN_two_iff (n m y : Nat) (hn : 1 ≤ n) (hy : y ≤ bottomN n m) :
    liveN n m 2 y ↔ y % (3 * n + 1) = 0 ∨ y % (3 * n + 1) = 1 := by
  unfold liveN
  unfold bottomN at hy ⊢
  constructor
  · intro h
    by_cases h0 : y = 0
    · left; subst h0; simp
    · by_cases hY : y = 1 + m * (3 * n + 1)
      · right; subst hY
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · have hy1 : 1 ≤ y := by omega
        have hylt : y < 1 + m * (3 * n + 1) := by omega
        let i := (y - 1) / (3 * n + 1)
        let r := (y - 1) % (3 * n + 1)
        have hi : i < m := by
          have : y - 1 < m * (3 * n + 1) := by omega
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
        have hdiv : y - 1 = i * (3 * n + 1) + r := by
          have hdm := Nat.div_add_mod (y - 1) (3 * n + 1)
          have hdm' : i * (3 * n + 1) + r = y - 1 := by
            dsimp only [i, r]; rw [mul_comm]; exact hdm
          exact hdm'.symm
        have hr : r < 3 * n + 1 := Nat.mod_lt _ (by omega)
        have hnot := h i hi
        have hr0 : r = 0 ∨ r = 3 * n := by
          by_contra hne
          apply hnot
          refine ⟨rfl, by omega, by omega⟩
        rcases hr0 with hr0 | hr3n
        · right
          have : y = 1 + i * (3 * n + 1) := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · left
          have : y = (i + 1) * (3 * n + 1) := by
            have : (i + 1) * (3 * n + 1) = i * (3 * n + 1) + (3 * n + 1) := by ring
            omega
          rw [this, Nat.mul_mod_left]
  · intro hmod i hi ⟨_, hlo, hhi⟩
    let d := y - (1 + i * (3 * n + 1))
    have hd1 : 1 ≤ d := by omega
    have hd2 : d < 3 * n := by omega
    have hy_eq : y = (d + 1) + i * (3 * n + 1) := by omega
    have hmod_eq : y % (3 * n + 1) = d + 1 := by
      rw [hy_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega

private abbrev MidPair : Type :=
  { p : Fin 3 × Fin 3 // p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 }

private lemma card_midPair : Fintype.card MidPair = 3 := by
  decide

private abbrev HolePair (n : Nat) (u : ZMod (2 * n)) : Type :=
  { p : StripGood n × StripGood n //
    ∃ rL rR : Fin n,
      stripDeltaF (3 * n) p.1.val.val = -(3 * (n : Int)) + 4 + 6 * (rL.val : Int) ∧
      stripDeltaF (3 * n) p.2.val.val = -(3 * (n : Int)) + 4 + 6 * (rR.val : Int) ∧
      (rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u }

private lemma card_holePair (n : Nat) (hn : 1 ≤ n) (u : ZMod (2 * n)) :
    Fintype.card (HolePair n u) = autoA n u := by
  unfold autoA
  rw [← Finset.sum_product']
  let S_idx : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n =>
    (p.1.val : ZMod (2 * n)) - (p.2.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u)
  have hsum_filt : (∑ x ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
      if (x.1.val : ZMod (2 * n)) - (x.2.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u
      then stripCount n x.1.val * stripCount n x.2.val else 0) =
      ∑ x ∈ S_idx, stripCount n x.1.val * stripCount n x.2.val := by
    rw [Finset.univ_product_univ, ← Finset.sum_filter]
  rw [hsum_filt]
  let fiber : (Fin n × Fin n) → Finset (StripGood n × StripGood n) := fun x =>
    (Finset.univ.filter (fun gL : StripGood n =>
      stripDeltaF (3 * n) gL.val.val = -(3 * (n : Int)) + 4 + 6 * (x.2.val : Int))) ×ˢ
    (Finset.univ.filter (fun gR : StripGood n =>
      stripDeltaF (3 * n) gR.val.val = -(3 * (n : Int)) + 4 + 6 * (x.1.val : Int)))
  have hdisj : (↑S_idx : Set (Fin n × Fin n)).PairwiseDisjoint fiber := by
    intro x1 _ x2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨gL, gR⟩ h1 h2
    simp only [fiber, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    apply Prod.ext
    · apply Fin.ext; omega
    · apply Fin.ext; omega
  have hcov : S_idx.biUnion fiber =
      Finset.univ.filter (fun p : StripGood n × StripGood n =>
        ∃ rL rR : Fin n,
          stripDeltaF (3 * n) p.1.val.val = -(3 * (n : Int)) + 4 + 6 * (rL.val : Int) ∧
          stripDeltaF (3 * n) p.2.val.val = -(3 * (n : Int)) + 4 + 6 * (rR.val : Int) ∧
          (rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u) := by
    ext ⟨gL, gR⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S_idx, fiber,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨rR, rL⟩, hcond, hL, hR⟩
      exact ⟨rL, rR, hL, hR, hcond⟩
    · rintro ⟨rL, rR, hL, hR, hcond⟩
      exact ⟨(rR, rL), hcond, hL, hR⟩
  have hcard1 : Fintype.card (HolePair n u) = (S_idx.biUnion fiber).card := by
    rw [hcov, ← Fintype.card_subtype]
  rw [hcard1, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [fiber]
  rw [Finset.card_product, mul_comm]
  rfl

private lemma int_mod_eq_iff_zmod {p : Nat} (hp : 0 < p) (a b : Int) :
    a % (p : Int) = b % (p : Int) ↔ (a : ZMod p) = (b : ZMod p) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]

private def gridRaw (n m : Nat) [NeZero m] (word : Fin m → Fin (2 * n)) (t : Fin (2 * n))
    (mid : Fin (m + 1) → MidPair)
    (holes : ∀ i : Fin m, HolePair n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n))))
    (x y : Nat) : Fin 3 :=
  if x = 2 then
    let b := y / (3 * n + 1)
    if hb : b < m + 1 then
      if y % (3 * n + 1) = 0 then (mid ⟨b, hb⟩).val.1
      else if y % (3 * n + 1) = 1 then (mid ⟨b, hb⟩).val.2
      else 0
    else 0
  else if y = 0 then (if x = 0 ∨ x = 4 then 0 else 1)
  else if y = bottomN n m then (if x = 0 ∨ x = 4 then 1 else 0)
  else
    let i := (y - 1) / (3 * n + 1)
    let r := (y - 1) % (3 * n + 1)
    if hi : i < m then
      if hr : r < 3 * n + 1 then
        let gL := (holes ⟨i, hi⟩).val.1.val.val
        let gR := (holes ⟨i, hi⟩).val.2.val.val
        if x = 0 then gL 0 ⟨r, hr⟩
        else if x = 1 then gL 1 ⟨r, hr⟩
        else if x = 3 then gR 1 ⟨r, hr⟩
        else gR 0 ⟨r, hr⟩
      else 0
    else 0

private lemma gridRaw_ok (n m : Nat) [NeZero m] (hn : 1 ≤ n)
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n))
    (mid : Fin (m + 1) → MidPair)
    (holes : ∀ i : Fin m, HolePair n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n)))) :
    okN n m (fun x y => gridRaw n m word t mid holes x.val y.val)
      (fun i => (word (Fin.ofNat m i)).val) t.val := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let Y := bottomN n m
  let raw := gridRaw n m word t mid holes
  let f : Fin 5 → Fin (Y + 1) → Fin 3 := fun x y => raw x.val y.val
  have hhole_le : ∀ (i : Fin m) (j : Fin (3 * n + 1)), bottomN n i.val + j.val ≤ Y := by
    intro i j; unfold Y bottomN
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val ≤ 3 * n := Nat.lt_succ_iff.1 j.isLt
    have hmul : (i.val + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ hi
    have hlin : (i.val + 1) * (3 * n + 1) = i.val * (3 * n + 1) + (3 * n + 1) := by ring
    omega
  have hc_eq : ∀ x ≤ 4, ∀ y ≤ Y,
      gridRaw n m word t mid holes (Fin.ofNat 5 x).val (Fin.ofNat (bottomN n m + 1) y).val = raw x y := by
    intro x hx y hy
    simp only [raw, Fin.ofNat, Nat.mod_eq_of_lt (by omega : x < 5),
      Nat.mod_eq_of_lt (by omega : y < bottomN n m + 1)]
  have hraw_zero : raw 0 0 = 0 ∧ raw 1 0 = 1 ∧ raw 2 0 = (mid ⟨0, by omega⟩).val.1 ∧
      raw 3 0 = 1 ∧ raw 4 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [raw, gridRaw]
  have hraw_Y : raw 0 Y = 1 ∧ raw 1 Y = 0 ∧ raw 2 Y = (mid ⟨m, by omega⟩).val.2 ∧
      raw 3 Y = 0 ∧ raw 4 Y = 1 := by
    have hY0 : Y ≠ 0 := by unfold Y bottomN; omega
    have hYdiv : Y / (3 * n + 1) = m := by
      unfold Y bottomN
      rw [add_comm, mul_comm m (3 * n + 1), Nat.mul_add_div (by omega : 0 < 3 * n + 1)]
      have : 1 / (3 * n + 1) = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hYmod : Y % (3 * n + 1) = 1 := by
      unfold Y bottomN; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [raw, gridRaw, Y, hY0]
    · simp [raw, gridRaw, Y, hY0]
    · simp [raw, gridRaw, hYdiv, hYmod]
    · simp [raw, gridRaw, Y, hY0]
    · simp [raw, gridRaw, Y, hY0]
  have hraw_in : ∀ (i : Fin m) (j : Fin (3 * n + 1)),
      raw 0 (bottomN n i.val + j.val) = (holes i).val.1.val.val 0 j ∧
      raw 1 (bottomN n i.val + j.val) = (holes i).val.1.val.val 1 j ∧
      raw 3 (bottomN n i.val + j.val) = (holes i).val.2.val.val 1 j ∧
      raw 4 (bottomN n i.val + j.val) = (holes i).val.2.val.val 0 j := by
    intro i j
    have hy0 : bottomN n i.val + j.val ≠ 0 := by unfold bottomN; omega
    have hyY : bottomN n i.val + j.val ≠ bottomN n m := by
      unfold bottomN
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val ≤ 3 * n := Nat.lt_succ_iff.1 j.isLt
      have h1 : (i.val + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ hi
      have h2 : (i.val + 1) * (3 * n + 1) = i.val * (3 * n + 1) + (3 * n + 1) := by ring
      omega
    have hsub : bottomN n i.val + j.val - 1 = (3 * n + 1) * i.val + j.val := by
      unfold bottomN; ring_nf; omega
    have hdiv : (bottomN n i.val + j.val - 1) / (3 * n + 1) = i.val := by
      rw [hsub, Nat.mul_add_div (by omega : 0 < 3 * n + 1)]
      have : j.val / (3 * n + 1) = 0 := Nat.div_eq_of_lt j.isLt
      omega
    have hrem : (bottomN n i.val + j.val - 1) % (3 * n + 1) = j.val := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hidx : ∀ (i' : Fin m) (j' : Fin (3 * n + 1)), i'.val = i.val → j'.val = j.val →
        (holes i').val.1.val.val 0 j' = (holes i).val.1.val.val 0 j ∧
        (holes i').val.1.val.val 1 j' = (holes i).val.1.val.val 1 j ∧
        (holes i').val.2.val.val 1 j' = (holes i).val.2.val.val 1 j ∧
        (holes i').val.2.val.val 0 j' = (holes i).val.2.val.val 0 j := by
      intro i' j' hi' hj'
      cases Fin.ext hi'; cases Fin.ext hj'; exact ⟨rfl, rfl, rfl, rfl⟩
    have hi_lt : (bottomN n i.val + j.val - 1) / (3 * n + 1) < m := by omega
    have hj_lt : (bottomN n i.val + j.val - 1) % (3 * n + 1) < 3 * n + 1 := by omega
    have hidx' := hidx ⟨(bottomN n i.val + j.val - 1) / (3 * n + 1), hi_lt⟩
      ⟨(bottomN n i.val + j.val - 1) % (3 * n + 1), hj_lt⟩ hdiv hrem
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [raw, gridRaw, hy0, hyY, show (0 : Nat) ≠ 2 by decide, ↓reduceIte,
        dif_pos hi_lt, dif_pos hj_lt]; exact hidx'.1
    · simp only [raw, gridRaw, hy0, hyY, show (1 : Nat) ≠ 2 by decide,
        show (1 : Nat) ≠ 0 by decide, ↓reduceIte, dif_pos hi_lt, dif_pos hj_lt]; exact hidx'.2.1
    · simp only [raw, gridRaw, hy0, hyY, show (3 : Nat) ≠ 2 by decide,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte,
        dif_pos hi_lt, dif_pos hj_lt]; exact hidx'.2.2.1
    · simp only [raw, gridRaw, hy0, hyY, show (4 : Nat) ≠ 2 by decide,
        show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 3 by decide,
        ↓reduceIte, dif_pos hi_lt, dif_pos hj_lt]; exact hidx'.2.2.2
  have hraw_bot : ∀ i : Fin m,
      raw 0 (bottomN n i.val) = 1 ∧ raw 1 (bottomN n i.val) = 0 ∧
      raw 2 (bottomN n i.val) = (mid ⟨i.val, by omega⟩).val.2 ∧
      raw 3 (bottomN n i.val) = 0 ∧ raw 4 (bottomN n i.val) = 1 := by
    intro i
    have hin := hraw_in i 0
    simp only [Fin.val_zero, add_zero] at hin
    have hdiv : bottomN n i.val / (3 * n + 1) = i.val := by
      unfold bottomN
      rw [add_comm, mul_comm i.val (3 * n + 1), Nat.mul_add_div (by omega : 0 < 3 * n + 1)]
      have : 1 / (3 * n + 1) = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hmod : bottomN n i.val % (3 * n + 1) = 1 := by
      unfold bottomN; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hin.1.trans (holes i).val.1.val.property.1, hin.2.1.trans (holes i).val.1.val.property.2.1,
      ?_, hin.2.2.1.trans (holes i).val.2.val.property.2.1, hin.2.2.2.trans (holes i).val.2.val.property.1⟩
    simp only [raw, gridRaw, ↓reduceIte, hdiv, hmod, dif_pos (by omega : i.val < m + 1),
      show (1 : Nat) ≠ 0 by decide]
  have hraw_top : ∀ i : Fin m,
      raw 0 (bottomN n i.val + 3 * n) = 0 ∧ raw 1 (bottomN n i.val + 3 * n) = 1 ∧
      raw 2 (bottomN n i.val + 3 * n) = (mid ⟨i.val + 1, by omega⟩).val.1 ∧
      raw 3 (bottomN n i.val + 3 * n) = 1 ∧ raw 4 (bottomN n i.val + 3 * n) = 0 := by
    intro i
    have hin := hraw_in i (Fin.last (3 * n))
    simp only [Fin.val_last] at hin
    have heq_mul : bottomN n i.val + 3 * n = (i.val + 1) * (3 * n + 1) := by unfold bottomN; ring
    have hdiv : (bottomN n i.val + 3 * n) / (3 * n + 1) = i.val + 1 := by
      rw [heq_mul, Nat.mul_div_cancel _ (by omega : 0 < 3 * n + 1)]
    have hmod : (bottomN n i.val + 3 * n) % (3 * n + 1) = 0 := by
      rw [heq_mul, Nat.mul_mod_left]
    refine ⟨hin.1.trans (holes i).val.1.property.1, hin.2.1.trans (holes i).val.1.property.2,
      ?_, hin.2.2.1.trans (holes i).val.2.property.2, hin.2.2.2.trans (holes i).val.2.property.1⟩
    simp only [raw, gridRaw, ↓reduceIte, hdiv, hmod, dif_pos (by omega : i.val + 1 < m + 1)]
  have hy_decomp : ∀ y : Nat, 0 < y → y < Y →
      ∃ (i : Fin m) (r : Fin (3 * n + 1)), y = bottomN n i.val + r.val := by
    intro y hy0 hyY
    let i := (y - 1) / (3 * n + 1)
    let r := (y - 1) % (3 * n + 1)
    have hi : i < m := by
      have : y - 1 < m * (3 * n + 1) := by unfold Y bottomN at hyY; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
    have hr : r < 3 * n + 1 := Nat.mod_lt _ (by omega)
    have heq : y = bottomN n i + r := by
      unfold bottomN
      have hdm := Nat.div_add_mod (y - 1) (3 * n + 1)
      have hdm' : i * (3 * n + 1) + r = y - 1 := by
        dsimp only [i, r]; rw [mul_comm]; exact hdm
      omega
    exact ⟨⟨i, hi⟩, ⟨r, hr⟩, heq⟩
  have hlive_rend : ∀ (i : Fin m) (r : Fin (3 * n + 1)),
      liveN n m 2 (bottomN n i.val + r.val) → r.val = 0 ∨ r.val = 3 * n := by
    intro i r hl
    have hmod := (liveN_two_iff n m (bottomN n i.val + r.val) hn (hhole_le i r)).1 hl
    have hrmod : (bottomN n i.val + r.val) % (3 * n + 1) = (r.val + 1) % (3 * n + 1) := by
      unfold bottomN
      have : 1 + i.val * (3 * n + 1) + r.val = (r.val + 1) + i.val * (3 * n + 1) := by ring
      rw [this, Nat.add_mul_mod_self_right]
    have hrlt : r.val < 3 * n + 1 := r.isLt
    rcases hmod with h0 | h1
    · rw [hrmod] at h0
      by_cases hlt : r.val + 1 < 3 * n + 1
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · right; omega
    · rw [hrmod] at h1
      by_cases hlt : r.val + 1 < 3 * n + 1
      · rw [Nat.mod_eq_of_lt hlt] at h1; left; omega
      · have : r.val + 1 = 3 * n + 1 := by omega
        rw [this, Nat.mod_self] at h1; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Grid legality
    intro x hx y hy
    dsimp only
    rw [hc_eq x hx y hy]
    constructor
    · intro hnotlive
      have hx2 : x = 2 := by by_contra hne; exact hnotlive (liveN_of_ne_two _ _ x y hne)
      subst hx2
      have hnm : ¬ (y % (3 * n + 1) = 0 ∨ y % (3 * n + 1) = 1) := by
        rwa [← liveN_two_iff n m y hn hy]
      have hne0 : y % (3 * n + 1) ≠ 0 := fun h => hnm (Or.inl h)
      have hne1 : y % (3 * n + 1) ≠ 1 := fun h => hnm (Or.inr h)
      dsimp only [raw, gridRaw]
      by_cases hb : y / (3 * n + 1) < m + 1
      · simp only [↓reduceIte, dif_pos hb, hne0, hne1]
      · simp only [↓reduceIte, dif_neg hb]
    · intro hlive
      constructor
      · intro hx4 hlive'
        rw [hc_eq (x + 1) (by omega) y hy]
        by_cases hy0 : y = 0
        · subst hy0
          have hm0 := (mid ⟨0, by omega⟩).property
          have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hxc with rfl | rfl | rfl | rfl
          · rw [hraw_zero.1, hraw_zero.2.1]; decide
          · rw [hraw_zero.2.1, hraw_zero.2.2.1]; exact hm0.1.symm
          · rw [hraw_zero.2.2.1, hraw_zero.2.2.2.1]; exact hm0.1
          · rw [hraw_zero.2.2.2.1, hraw_zero.2.2.2.2]; decide
        · by_cases hyY : y = Y
          · subst hyY
            have hmm := (mid ⟨m, by omega⟩).property
            have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hxc with rfl | rfl | rfl | rfl
            · rw [hraw_Y.1, hraw_Y.2.1]; decide
            · rw [hraw_Y.2.1, hraw_Y.2.2.1]; exact hmm.2.1.symm
            · rw [hraw_Y.2.2.1, hraw_Y.2.2.2.1]; exact hmm.2.1
            · rw [hraw_Y.2.2.2.1, hraw_Y.2.2.2.2]; decide
          · obtain ⟨i, r, rfl⟩ := hy_decomp y (by omega) (by omega)
            have hin := hraw_in i r
            have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hxc with rfl | rfl | rfl | rfl
            · rw [hin.1, hin.2.1]; exact (holes i).val.1.val.property.2.2.1 r
            · rcases hlive_rend i r hlive' with hr0 | hr3n
              · rw [hr0, add_zero, (hraw_bot i).2.1, (hraw_bot i).2.2.1]
                exact (mid ⟨i.val, by omega⟩).property.2.1.symm
              · rw [hr3n, (hraw_top i).2.1, (hraw_top i).2.2.1]
                exact (mid ⟨i.val + 1, by omega⟩).property.1.symm
            · rcases hlive_rend i r hlive with hr0 | hr3n
              · rw [hr0, add_zero, (hraw_bot i).2.2.1, (hraw_bot i).2.2.2.1]
                exact (mid ⟨i.val, by omega⟩).property.2.1
              · rw [hr3n, (hraw_top i).2.2.1, (hraw_top i).2.2.2.1]
                exact (mid ⟨i.val + 1, by omega⟩).property.1
            · rw [hin.2.2.1, hin.2.2.2]; exact ((holes i).val.2.val.property.2.2.1 r).symm
      · intro hyY hlive'
        rw [hc_eq x hx (y + 1) (by omega)]
        by_cases hy0 : y = 0
        · subst hy0
          have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
          have h1bot : 0 + 1 = bottomN n 0 := by unfold bottomN; simp
          rw [h1bot]
          have hb0 := hraw_bot ⟨0, hm0⟩
          have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
          rcases hxc with rfl | rfl | rfl | rfl | rfl
          · rw [hraw_zero.1, hb0.1]; decide
          · rw [hraw_zero.2.1, hb0.2.1]; decide
          · rw [hraw_zero.2.2.1, hb0.2.2.1]; exact (mid ⟨0, by omega⟩).property.2.2
          · rw [hraw_zero.2.2.2.1, hb0.2.2.2.1]; decide
          · rw [hraw_zero.2.2.2.2, hb0.2.2.2.2]; decide
        · obtain ⟨i, r, rfl⟩ := hy_decomp y (by omega) hyY
          by_cases hrlt : r.val < 3 * n
          · have hx2 : x ≠ 2 := by
              intro hx_eq; subst hx_eq
              by_cases hr0 : r.val = 0
              · exact hlive' i.val i.isLt ⟨rfl, by omega, by omega⟩
              · exact hlive i.val i.isLt ⟨rfl, by omega, by omega⟩
            have hin1 := hraw_in i r
            have hin2 := hraw_in i ⟨r.val + 1, by omega⟩
            have hstepL := (holes i).val.1.val.property.2.2.2 ⟨r.val, hrlt⟩
            have hstepR := (holes i).val.2.val.property.2.2.2 ⟨r.val, hrlt⟩
            rw [show bottomN n i.val + r.val + 1 = bottomN n i.val + (r.val + 1) by omega]
            have hxc : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
            rcases hxc with rfl | rfl | rfl | rfl
            · rw [hin1.1, hin2.1]; exact hstepL.1
            · rw [hin1.2.1, hin2.2.1]; exact hstepL.2
            · rw [hin1.2.2.1, hin2.2.2.1]; exact hstepR.2
            · rw [hin1.2.2.2, hin2.2.2.2]; exact hstepR.1
          · have hr3n : r.val = 3 * n := by have := r.isLt; omega
            rw [hr3n]
            have hnext : bottomN n i.val + 3 * n + 1 = bottomN n (i.val + 1) := by unfold bottomN; ring
            rw [hnext]
            have ht' := hraw_top i
            by_cases hi1 : i.val + 1 = m
            · have hnextY : bottomN n (i.val + 1) = Y := by unfold Y; rw [hi1]
              rw [hnextY]
              have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
              rcases hxc with rfl | rfl | rfl | rfl | rfl
              · rw [ht'.1, hraw_Y.1]; decide
              · rw [ht'.2.1, hraw_Y.2.1]; decide
              · rw [ht'.2.2.1, hraw_Y.2.2.1]
                have hfeq : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext hi1
                rw [hfeq]; exact (mid ⟨m, by omega⟩).property.2.2
              · rw [ht'.2.2.2.1, hraw_Y.2.2.2.1]; decide
              · rw [ht'.2.2.2.2, hraw_Y.2.2.2.2]; decide
            · have hi1lt : i.val + 1 < m := by have := i.isLt; omega
              have hb' := hraw_bot ⟨i.val + 1, hi1lt⟩
              have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
              rcases hxc with rfl | rfl | rfl | rfl | rfl
              · rw [ht'.1, hb'.1]; decide
              · rw [ht'.2.1, hb'.2.1]; decide
              · rw [ht'.2.2.1, hb'.2.2.1]; exact (mid ⟨i.val + 1, by omega⟩).property.2.2
              · rw [ht'.2.2.2.1, hb'.2.2.2.1]; decide
              · rw [ht'.2.2.2.2, hb'.2.2.2.2]; decide
  · -- Boundary values
    intro x hx hx2
    dsimp only
    have hxc : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hc_eq x hx 0 (by omega)]
      rcases hxc with rfl | rfl | rfl | rfl
      · simp [hraw_zero.1]
      · simp [hraw_zero.2.1]
      · simp [hraw_zero.2.2.2.1]
      · simp [hraw_zero.2.2.2.2]
    · rw [hc_eq x hx Y le_rfl]
      rcases hxc with rfl | rfl | rfl | rfl
      · simp [hraw_Y.1]
      · simp [hraw_Y.2.1]
      · simp [hraw_Y.2.2.2.1]
      · simp [hraw_Y.2.2.2.2]
    · intro i hi
      have hbiY : bottomN n i + 3 * n ≤ Y := hhole_le ⟨i, hi⟩ (Fin.last (3 * n))
      have hb' := hraw_bot ⟨i, hi⟩
      have ht' := hraw_top ⟨i, hi⟩
      constructor
      · rw [hc_eq x hx (bottomN n i) (by omega)]
        rcases hxc with rfl | rfl | rfl | rfl
        · simp [hb'.1]
        · simp [hb'.2.1]
        · simp [hb'.2.2.2.1]
        · simp [hb'.2.2.2.2]
      · rw [hc_eq x hx (bottomN n i + 3 * n) hbiY]
        rcases hxc with rfl | rfl | rfl | rfl
        · simp [ht'.1]
        · simp [ht'.2.1]
        · simp [ht'.2.2.2.1]
        · simp [ht'.2.2.2.2]
  · -- Rise condition
    intro i hi
    dsimp only
    let ii : Fin m := ⟨i, hi⟩
    let y := bottomN n i
    have hyY : y + 3 * n ≤ Y := hhole_le ii (Fin.last (3 * n))
    have hhor : (∑ x ∈ Finset.range 2,
        (step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (Y + 1) y))
            (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (Y + 1) y)) -
          step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (Y + 1) (y + 3 * n)))
            (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (Y + 1) (y + 3 * n))))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.add_zero, show (1 : Nat) + 1 = 2 by rfl, show (2 : Nat) + 1 = 3 by rfl]
      dsimp only [f, Y, raw]
      rw [hc_eq 1 (by omega) y (by omega), hc_eq 2 (by omega) y (by omega),
          hc_eq 3 (by omega) y (by omega),
          hc_eq 1 (by omega) (y + 3 * n) hyY, hc_eq 2 (by omega) (y + 3 * n) hyY,
          hc_eq 3 (by omega) (y + 3 * n) hyY]
      have hb := hraw_bot ii
      have ht' := hraw_top ii
      have hne_b : raw 1 y ≠ raw 2 y := by
        rw [hb.2.1, hb.2.2.1]; exact (mid ⟨i, by omega⟩).property.2.1.symm
      have hne_t : raw 1 (y + 3 * n) ≠ raw 2 (y + 3 * n) := by
        rw [ht'.2.1, ht'.2.2.1]; exact (mid ⟨i + 1, by omega⟩).property.1.symm
      have h1 : step3 (raw 1 y) (raw 2 y) + step3 (raw 2 y) (raw 3 y) = 0 := by
        rw [hb.2.2.2.1, ← hb.2.1]; exact step3_antisym (raw 1 y) (raw 2 y) hne_b
      have h2 : step3 (raw 1 (y + 3 * n)) (raw 2 (y + 3 * n)) +
          step3 (raw 2 (y + 3 * n)) (raw 3 (y + 3 * n)) = 0 := by
        rw [ht'.2.2.2.1, ← ht'.2.1]; exact step3_antisym (raw 1 (y + 3 * n)) (raw 2 (y + 3 * n)) hne_t
      linarith
    have hver : (∑ j ∈ Finset.range (3 * n),
        (step3 (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y + j)))
            (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y + j + 1))) -
          step3 (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y + j)))
            (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y + j + 1))))) =
        stripDeltaF (3 * n) (holes ii).val.2.val.val - stripDeltaF (3 * n) (holes ii).val.1.val.val := by
      rw [Finset.sum_sub_distrib]
      unfold stripDeltaF
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [f, Y, raw]
        have hj0 : y + j.val = bottomN n ii.val + j.castSucc.val := rfl
        have hj1 : y + j.val + 1 = bottomN n ii.val + j.succ.val := by dsimp [y, ii]; omega
        rw [hc_eq 3 (by omega) (y + j.val) (hhole_le ii j.castSucc),
            hc_eq 3 (by omega) (y + j.val + 1) (by rw [hj1]; exact hhole_le ii j.succ),
            hj1, hj0,
            (hraw_in ii j.castSucc).2.2.1, (hraw_in ii j.succ).2.2.1]
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [f, Y, raw]
        have hj0 : y + j.val = bottomN n ii.val + j.castSucc.val := rfl
        have hj1 : y + j.val + 1 = bottomN n ii.val + j.succ.val := by dsimp [y, ii]; omega
        rw [hc_eq 1 (by omega) (y + j.val) (hhole_le ii j.castSucc),
            hc_eq 1 (by omega) (y + j.val + 1) (by rw [hj1]; exact hhole_le ii j.succ),
            hj1, hj0,
            (hraw_in ii j.castSucc).2.1, (hraw_in ii j.succ).2.1]
    rw [hhor, zero_add, hver]
    obtain ⟨rL, rR, hrL, hrR, hcond⟩ := (holes ii).property
    rw [hrL, hrR]
    have hsub6 : -(3 * (n : Int)) + 4 + 6 * (rR.val : Int) - (-(3 * (n : Int)) + 4 + 6 * (rL.val : Int)) =
        6 * ((rR.val : Int) - (rL.val : Int)) := by ring
    rw [hsub6, Int.mul_emod_mul_of_pos _ _ (by omega : (0 : Int) < 6),
        Int.mul_emod_mul_of_pos _ _ (by omega : (0 : Int) < 6)]
    congr 1
    have hfin : Fin.ofNat m i = ii := by
      apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hi, ii]
    rw [hfin]
    apply (int_mod_eq_iff_zmod (by omega : 0 < 2 * n) _ _).2
    push_cast
    linear_combination hcond

set_option maxHeartbeats 800000 in
private lemma massN_eq_prod (n m : Nat) [NeZero m] (hn : 1 ≤ n)
    (word : Fin m → Fin (2 * n)) (t : Fin (2 * n)) :
    massN n m word t =
    3 ^ (m + 1) * ∏ i : Fin m, autoA n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n))) := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let Y := bottomN n m
  let names : Nat → Nat := fun i => (word (Fin.ofNat m i)).val
  let OkType := { f : Fin 5 → Fin (Y + 1) → Fin 3 // okN n m f names t.val }
  let Target := (Fin (m + 1) → MidPair) ×
    (∀ i : Fin m, HolePair n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n))))
  have hbi_le : ∀ b : Fin (m + 1), b.val * (3 * n + 1) + 1 ≤ Y := by
    intro b; unfold Y bottomN
    have hb : b.val ≤ m := Nat.lt_succ_iff.1 b.isLt
    have := Nat.mul_le_mul_right (3 * n + 1) hb; omega
  have hhole_le : ∀ (i : Fin m) (j : Fin (3 * n + 1)), bottomN n i.val + j.val ≤ Y := by
    intro i j; unfold Y bottomN
    have hi : i.val + 1 ≤ m := i.isLt
    have hj : j.val ≤ 3 * n := Nat.lt_succ_iff.1 j.isLt
    have hmul : (i.val + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ hi
    have hlin : (i.val + 1) * (3 * n + 1) = i.val * (3 * n + 1) + (3 * n + 1) := by ring
    omega
  let toTarget : OkType → Target := fun ⟨f, hgrid, hbd, hrise⟩ =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
    let mid : Fin (m + 1) → MidPair := fun b =>
      let ylo := b.val * (3 * n + 1)
      let yhi := ylo + 1
      have hylo_le : ylo ≤ Y := by have := hbi_le b; omega
      have hyhi_le : yhi ≤ Y := hbi_le b
      have hlive_lo : liveN n m 2 ylo := by
        rw [liveN_two_iff n m ylo hn hylo_le]; left; exact Nat.mul_mod_left b.val (3 * n + 1)
      have hlive_hi : liveN n m 2 yhi := by
        rw [liveN_two_iff n m yhi hn hyhi_le]; right; dsimp only [yhi, ylo]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hc1_lo : c 1 ylo = 1 := by
        have h1 := hbd 1 (by omega) (by omega)
        simp only [show ¬(1 = 0 ∨ 1 = 4) by decide, ↓reduceIte] at h1
        cases hb : b.val with
        | zero =>
          have : ylo = 0 := by simp [ylo, hb]
          rw [this]; exact h1.1
        | succ i =>
          have hi : i < m := by have := b.isLt; omega
          have : ylo = bottomN n i + 3 * n := by unfold bottomN; simp only [ylo, hb]; ring
          rw [this]; exact (h1.2.2 i hi).2
      have hc1_hi : c 1 yhi = 0 := by
        have h1 := hbd 1 (by omega) (by omega)
        simp only [show ¬(1 = 0 ∨ 1 = 4) by decide, ↓reduceIte] at h1
        by_cases hbm : b.val = m
        · have : yhi = Y := by unfold Y bottomN; simp only [yhi, ylo, hbm]; ring
          rw [this]; exact h1.2.1
        · have hi : b.val < m := by have := b.isLt; omega
          have : yhi = bottomN n b.val := by unfold bottomN; simp only [yhi, ylo]; ring
          rw [this]; exact (h1.2.2 b.val hi).1
      ⟨(c 2 ylo, c 2 yhi),
        by rw [← hc1_lo]; exact (((hgrid 1 (by omega) ylo hylo_le).2 (liveN_of_ne_two _ _ 1 _ (by omega))).1 (by omega) hlive_lo).symm,
        by rw [← hc1_hi]; exact (((hgrid 1 (by omega) yhi hyhi_le).2 (liveN_of_ne_two _ _ 1 _ (by omega))).1 (by omega) hlive_hi).symm,
        ((hgrid 2 (by omega) ylo hylo_le).2 hlive_lo).2 (by omega) hlive_hi⟩
    let holes : ∀ i : Fin m, HolePair n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n))) := fun i =>
      let y := bottomN n i.val
      have hc0 : c 0 y = 1 ∧ c 0 (y + 3 * n) = 0 := by
        have h0 := (hbd 0 (by omega) (by omega)).2.2 i.val i.isLt
        simpa only [c, y, Y, true_or, or_true, ↓reduceIte] using h0
      have hc1 : c 1 y = 0 ∧ c 1 (y + 3 * n) = 1 := by
        have h1 := (hbd 1 (by omega) (by omega)).2.2 i.val i.isLt
        simpa only [c, y, Y, show ¬(1 = 0 ∨ 1 = 4) by decide, ↓reduceIte] using h1
      have hc3 : c 3 y = 0 ∧ c 3 (y + 3 * n) = 1 := by
        have h3 := (hbd 3 (by omega) (by omega)).2.2 i.val i.isLt
        simpa only [c, y, Y, show ¬(3 = 0 ∨ 3 = 4) by decide, ↓reduceIte] using h3
      have hc4 : c 4 y = 1 ∧ c 4 (y + 3 * n) = 0 := by
        have h4 := (hbd 4 (by omega) (by omega)).2.2 i.val i.isLt
        simpa only [c, y, Y, true_or, or_true, ↓reduceIte] using h4
      let gL : StripGood n :=
        ⟨⟨fun a j => if a.val = 0 then c 0 (y + j.val) else c 1 (y + j.val),
          by change c 0 (y + 0) = 1; exact hc0.1, by change c 1 (y + 0) = 0; exact hc1.1,
          fun j => by
            change c 0 (y + j.val) ≠ c 1 (y + j.val)
            exact ((hgrid 0 (by omega) (y + j.val) (hhole_le i j)).2
              (liveN_of_ne_two _ _ 0 _ (by omega))).1 (by omega) (liveN_of_ne_two _ _ 1 _ (by omega)),
          fun j => by
            have hjle : y + j.val < Y := by have := hhole_le i j.succ; have : j.succ.val = j.val + 1 := rfl; omega
            constructor
            · change c 0 (y + j.val) ≠ c 0 (y + (j.val + 1))
              rw [show y + (j.val + 1) = y + j.val + 1 by omega]
              exact ((hgrid 0 (by omega) (y + j.val) (by omega)).2 (liveN_of_ne_two _ _ 0 _ (by omega))).2 hjle (liveN_of_ne_two _ _ 0 _ (by omega))
            · change c 1 (y + j.val) ≠ c 1 (y + (j.val + 1))
              rw [show y + (j.val + 1) = y + j.val + 1 by omega]
              exact ((hgrid 1 (by omega) (y + j.val) (by omega)).2 (liveN_of_ne_two _ _ 1 _ (by omega))).2 hjle (liveN_of_ne_two _ _ 1 _ (by omega))⟩,
          by change c 0 (y + 3 * n) = 0; exact hc0.2, by change c 1 (y + 3 * n) = 1; exact hc1.2⟩
      let gR : StripGood n :=
        ⟨⟨fun a j => if a.val = 0 then c 4 (y + j.val) else c 3 (y + j.val),
          by change c 4 (y + 0) = 1; exact hc4.1, by change c 3 (y + 0) = 0; exact hc3.1,
          fun j => by
            change c 4 (y + j.val) ≠ c 3 (y + j.val)
            exact (((hgrid 3 (by omega) (y + j.val) (hhole_le i j)).2
              (liveN_of_ne_two _ _ 3 _ (by omega))).1 (by omega) (liveN_of_ne_two _ _ 4 _ (by omega))).symm,
          fun j => by
            have hjle : y + j.val < Y := by have := hhole_le i j.succ; have : j.succ.val = j.val + 1 := rfl; omega
            constructor
            · change c 4 (y + j.val) ≠ c 4 (y + (j.val + 1))
              rw [show y + (j.val + 1) = y + j.val + 1 by omega]
              exact ((hgrid 4 (by omega) (y + j.val) (by omega)).2 (liveN_of_ne_two _ _ 4 _ (by omega))).2 hjle (liveN_of_ne_two _ _ 4 _ (by omega))
            · change c 3 (y + j.val) ≠ c 3 (y + (j.val + 1))
              rw [show y + (j.val + 1) = y + j.val + 1 by omega]
              exact ((hgrid 3 (by omega) (y + j.val) (by omega)).2 (liveN_of_ne_two _ _ 3 _ (by omega))).2 hjle (liveN_of_ne_two _ _ 3 _ (by omega))⟩,
          by change c 4 (y + 3 * n) = 0; exact hc4.2, by change c 3 (y + 3 * n) = 1; exact hc3.2⟩
      ⟨(gL, gR), by
        obtain ⟨rL, hrL⟩ := stripGood_delta_range n hn gL
        obtain ⟨rR, hrR⟩ := stripGood_delta_range n hn gR
        refine ⟨rL, rR, hrL, hrR, ?_⟩
        have hyY : y + 3 * n ≤ Y := hhole_le i (Fin.last (3 * n))
        have hlive_bot : liveN n m 2 y := by
          rw [liveN_two_iff n m y hn (by omega)]; right; unfold y bottomN
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hlive_top : liveN n m 2 (y + 3 * n) := by
          rw [liveN_two_iff n m (y + 3 * n) hn hyY]; left; unfold y bottomN
          have : 1 + i.val * (3 * n + 1) + 3 * n = (i.val + 1) * (3 * n + 1) := by ring
          rw [this, Nat.mul_mod_left]
        have hne_bot : c 1 y ≠ c 2 y :=
          ((hgrid 1 (by omega) y (by omega)).2 (liveN_of_ne_two _ _ 1 _ (by omega))).1 (by omega) hlive_bot
        have hne_top : c 1 (y + 3 * n) ≠ c 2 (y + 3 * n) :=
          ((hgrid 1 (by omega) (y + 3 * n) hyY).2 (liveN_of_ne_two _ _ 1 _ (by omega))).1 (by omega) hlive_top
        have hhor : (∑ x ∈ Finset.range 2, (step3 (c (1 + x) y) (c (2 + x) y) -
              step3 (c (1 + x) (y + 3 * n)) (c (2 + x) (y + 3 * n)))) = 0 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          have h1 : step3 (c 1 y) (c 2 y) + step3 (c 2 y) (c 3 y) = 0 := by
            rw [hc3.1, ← hc1.1]; exact step3_antisym (c 1 y) (c 2 y) hne_bot
          have h2 : step3 (c 1 (y + 3 * n)) (c 2 (y + 3 * n)) +
              step3 (c 2 (y + 3 * n)) (c 3 (y + 3 * n)) = 0 := by
            rw [hc3.2, ← hc1.2]; exact step3_antisym (c 1 (y + 3 * n)) (c 2 (y + 3 * n)) hne_top
          linarith
        have hver : (∑ j ∈ Finset.range (3 * n), (step3 (c 3 (y + j)) (c 3 (y + j + 1)) -
              step3 (c 1 (y + j)) (c 1 (y + j + 1)))) =
            stripDeltaF (3 * n) gR.val.val - stripDeltaF (3 * n) gL.val.val := by
          rw [Finset.sum_sub_distrib]; unfold stripDeltaF; congr 1
          · rw [← Fin.sum_univ_eq_sum_range]; rfl
          · rw [← Fin.sum_univ_eq_sum_range]; rfl
        have hri := hrise i.val i.isLt
        dsimp only at hri
        change ((∑ x ∈ Finset.range 2, (step3 (c (1 + x) y) (c (2 + x) y) -
              step3 (c (1 + x) (y + 3 * n)) (c (2 + x) (y + 3 * n)))) +
            (∑ j ∈ Finset.range (3 * n), (step3 (c 3 (y + j)) (c 3 (y + j + 1)) -
              step3 (c 1 (y + j)) (c 1 (y + j + 1))))) % (6 * ((2 * n : Nat) : Int)) =
            (6 * ((n : Int) - (names i.val : Int) + (t.val : Int))) % (6 * ((2 * n : Nat) : Int)) at hri
        rw [hhor, zero_add, hver, hrR, hrL] at hri
        have hsub6 : -(3 * (n : Int)) + 4 + 6 * (rR.val : Int) - (-(3 * (n : Int)) + 4 + 6 * (rL.val : Int)) =
            6 * ((rR.val : Int) - (rL.val : Int)) := by ring
        rw [hsub6, Int.mul_emod_mul_of_pos _ _ (by omega : (0 : Int) < 6),
            Int.mul_emod_mul_of_pos _ _ (by omega : (0 : Int) < 6)] at hri
        have hmod : ((rR.val : Int) - (rL.val : Int)) % ((2 * n : Nat) : Int) =
            ((n : Int) - (names i.val : Int) + (t.val : Int)) % ((2 * n : Nat) : Int) := by omega
        have hni : names i.val = (word i).val := by
          dsimp only [names]
          have hfin : Fin.ofNat m i.val = i := by apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
          rw [hfin]
        rw [hni] at hmod
        have hz := (int_mod_eq_iff_zmod (by omega : 0 < 2 * n) _ _).1 hmod
        push_cast at hz; linear_combination hz⟩
    (mid, holes)
  let fromTarget : Target → OkType := fun ⟨mid, holes⟩ =>
    ⟨fun x y => gridRaw n m word t mid holes x.val y.val, gridRaw_ok n m hn word t mid holes⟩
  have hbij : OkType ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := fun ⟨f, hgrid, hbd, hrise⟩ => by
        apply Subtype.ext
        funext x y
        have hx4 : x.val ≤ 4 := Nat.lt_succ_iff.1 x.isLt
        have hyY : y.val ≤ Y := Nat.lt_succ_iff.1 y.isLt
        have hfx : f (Fin.ofNat 5 x.val) (Fin.ofNat (Y + 1) y.val) = f x y := by
          have hxlt : x.val < 5 := x.isLt
          have hylt : y.val < Y + 1 := y.isLt
          congr 1 <;> (apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega)])
        change gridRaw n m word t (toTarget ⟨f, hgrid, hbd, hrise⟩).1
          (toTarget ⟨f, hgrid, hbd, hrise⟩).2 x.val y.val = f x y
        unfold gridRaw
        by_cases hx2 : x.val = 2
        · simp only [hx2, ↓reduceIte]
          by_cases hlive : liveN n m 2 y.val
          · have hmod := (liveN_two_iff n m y.val hn hyY).1 hlive
            have hb_lt : y.val / (3 * n + 1) < m + 1 := by
              unfold Y bottomN at hyY
              have : y.val < (m + 1) * (3 * n + 1) := by
                have : (m + 1) * (3 * n + 1) = m * (3 * n + 1) + (3 * n + 1) := by ring
                omega
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
            have hdiv_eq : (y.val / (3 * n + 1)) * (3 * n + 1) + y.val % (3 * n + 1) = y.val := by
              rw [mul_comm]; exact Nat.div_add_mod y.val (3 * n + 1)
            rcases hmod with h0 | h1
            · simp only [dif_pos hb_lt, h0, ↓reduceIte]
              dsimp only [toTarget]
              have hy0 : (y.val / (3 * n + 1)) * (3 * n + 1) = y.val := by omega
              rw [hy0, ← hx2]; exact hfx
            · simp only [dif_pos hb_lt, h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
              dsimp only [toTarget]
              have hy1 : (y.val / (3 * n + 1)) * (3 * n + 1) + 1 = y.val := by omega
              rw [hy1, ← hx2]; exact hfx
          · have hnm : ¬ (y.val % (3 * n + 1) = 0 ∨ y.val % (3 * n + 1) = 1) := by
              rwa [← liveN_two_iff n m y.val hn hyY]
            have hne0 : y.val % (3 * n + 1) ≠ 0 := fun h => hnm (Or.inl h)
            have hne1 : y.val % (3 * n + 1) ≠ 1 := fun h => hnm (Or.inr h)
            have hf0 : f x y = 0 := by
              rw [← hfx]; exact (hgrid x.val hx4 y.val hyY).1 (by rwa [hx2])
            rw [hf0]
            by_cases hb : y.val / (3 * n + 1) < m + 1
            · simp only [dif_pos hb, hne0, hne1, ↓reduceIte]
            · simp only [dif_neg hb]
        · simp only [hx2, ↓reduceIte]
          by_cases hy0 : y.val = 0
          · simp only [hy0, ↓reduceIte]
            have hbx := (hbd x.val hx4 hx2).1
            dsimp only at hbx
            change f (Fin.ofNat 5 x.val) (Fin.ofNat (Y + 1) 0) = _ at hbx
            have h0eq : (Fin.ofNat (Y + 1) 0 : Fin (Y + 1)) = Fin.ofNat (Y + 1) y.val := by rw [hy0]
            rw [h0eq, hfx] at hbx; exact hbx.symm
          · simp only [hy0, ↓reduceIte]
            by_cases hyY' : y.val = bottomN n m
            · simp only [hyY', ↓reduceIte]
              have hbx := (hbd x.val hx4 hx2).2.1
              dsimp only at hbx
              change f (Fin.ofNat 5 x.val) (Fin.ofNat (Y + 1) Y) = _ at hbx
              have hYeq : (Fin.ofNat (Y + 1) Y : Fin (Y + 1)) = Fin.ofNat (Y + 1) y.val := by rw [hyY']
              rw [hYeq, hfx] at hbx; exact hbx.symm
            · simp only [hyY', ↓reduceIte]
              have hy_lt : y.val < Y := by omega
              let i := (y.val - 1) / (3 * n + 1)
              let r := (y.val - 1) % (3 * n + 1)
              have hi : i < m := by
                have : y.val - 1 < m * (3 * n + 1) := by unfold Y bottomN at hy_lt; omega
                exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
              have hr : r < 3 * n + 1 := Nat.mod_lt _ (by omega)
              have heq : bottomN n i + r = y.val := by
                unfold bottomN
                have hdm := Nat.div_add_mod (y.val - 1) (3 * n + 1)
                have hdm' : i * (3 * n + 1) + r = y.val - 1 := by dsimp only [i, r]; rw [mul_comm]; exact hdm
                omega
              simp only [show (y.val - 1) / (3 * n + 1) = i from rfl,
                show (y.val - 1) % (3 * n + 1) = r from rfl, dif_pos hi, dif_pos hr]
              dsimp only [toTarget]
              have hfx' : f (Fin.ofNat 5 x.val) (Fin.ofNat (Y + 1) (bottomN n i + r)) = f x y := by
                rw [heq]; exact hfx
              have hxc : x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 4 := by omega
              rcases hxc with h | h | h | h
              · simp only [h, ↓reduceIte]; rw [h] at hfx'; exact hfx'
              · simp only [h, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [h] at hfx'; exact hfx'
              · simp only [h, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [h] at hfx'; exact hfx'
              · simp only [h, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]; rw [h] at hfx'; exact hfx'
      right_inv := fun ⟨mid, holes⟩ => by
        apply Prod.ext
        · funext b
          apply Subtype.ext
          dsimp only [toTarget, fromTarget]
          have hb_lt : b.val < m + 1 := b.isLt
          have hylo_le : b.val * (3 * n + 1) ≤ Y := by have := hbi_le b; omega
          have hyhi_le : b.val * (3 * n + 1) + 1 ≤ Y := hbi_le b
          have hdiv0 : (b.val * (3 * n + 1)) / (3 * n + 1) = b.val := Nat.mul_div_cancel _ (by omega : 0 < 3 * n + 1)
          have hmod0 : (b.val * (3 * n + 1)) % (3 * n + 1) = 0 := Nat.mul_mod_left _ _
          have hdiv1 : (b.val * (3 * n + 1) + 1) / (3 * n + 1) = b.val := by
            rw [mul_comm b.val (3 * n + 1), Nat.mul_add_div (by omega : 0 < 3 * n + 1)]
            have : 1 / (3 * n + 1) = 0 := Nat.div_eq_of_lt (by omega)
            omega
          have hmod1 : (b.val * (3 * n + 1) + 1) % (3 * n + 1) = 1 := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          apply Prod.ext
          · simp only [gridRaw, Fin.ofNat, Nat.mod_eq_of_lt (by omega : 2 < 5),
              Nat.mod_eq_of_lt (by omega : b.val * (3 * n + 1) < Y + 1), ↓reduceIte,
              hdiv0, hmod0, dif_pos hb_lt]
          · simp only [gridRaw, Fin.ofNat, Nat.mod_eq_of_lt (by omega : 2 < 5),
              Nat.mod_eq_of_lt (by omega : b.val * (3 * n + 1) + 1 < Y + 1), ↓reduceIte,
              hdiv1, hmod1, dif_pos hb_lt, show (1 : Nat) ≠ 0 by decide]
        · funext i
          apply Subtype.ext
          have hcalc : ∀ (j : Fin (3 * n + 1)),
              bottomN n i.val + j.val ≠ 0 ∧ bottomN n i.val + j.val ≠ bottomN n m ∧
              (bottomN n i.val + j.val - 1) / (3 * n + 1) = i.val ∧
              (bottomN n i.val + j.val - 1) % (3 * n + 1) = j.val := by
            intro j
            have hy0 : bottomN n i.val + j.val ≠ 0 := by unfold bottomN; omega
            have hyY : bottomN n i.val + j.val ≠ bottomN n m := by
              unfold bottomN
              have hi : i.val + 1 ≤ m := i.isLt
              have hj : j.val ≤ 3 * n := Nat.lt_succ_iff.1 j.isLt
              have h1 : (i.val + 1) * (3 * n + 1) ≤ m * (3 * n + 1) := Nat.mul_le_mul_right _ hi
              have h2 : (i.val + 1) * (3 * n + 1) = i.val * (3 * n + 1) + (3 * n + 1) := by ring
              omega
            have hsub : bottomN n i.val + j.val - 1 = (3 * n + 1) * i.val + j.val := by unfold bottomN; ring_nf; omega
            have hdiv : (bottomN n i.val + j.val - 1) / (3 * n + 1) = i.val := by
              rw [hsub, Nat.mul_add_div (by omega : 0 < 3 * n + 1)]
              have : j.val / (3 * n + 1) = 0 := Nat.div_eq_of_lt j.isLt
              omega
            have hrem : (bottomN n i.val + j.val - 1) % (3 * n + 1) = j.val := by
              rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            exact ⟨hy0, hyY, hdiv, hrem⟩
          have hidx_eq : ∀ (j : Fin (3 * n + 1)) (i' : Fin m) (j' : Fin (3 * n + 1)),
              i'.val = i.val → j'.val = j.val →
              (holes i').val.1.val.val 0 j' = (holes i).val.1.val.val 0 j ∧
              (holes i').val.1.val.val 1 j' = (holes i).val.1.val.val 1 j ∧
              (holes i').val.2.val.val 0 j' = (holes i).val.2.val.val 0 j ∧
              (holes i').val.2.val.val 1 j' = (holes i).val.2.val.val 1 j := by
            intro j i' j' hi' hj'
            cases Fin.ext hi'; cases Fin.ext hj'; exact ⟨rfl, rfl, rfl, rfl⟩
          apply Prod.ext
          · apply Subtype.ext; apply Subtype.ext; funext a j
            obtain ⟨hy0, hyY, hdiv, hrem⟩ := hcalc j
            have hy_le : bottomN n i.val + j.val ≤ Y := hhole_le i j
            have hmodY : (bottomN n i.val + j.val) % (Y + 1) = bottomN n i.val + j.val :=
              Nat.mod_eq_of_lt (by omega)
            have hi_lt : ((bottomN n i.val + j.val) % (Y + 1) - 1) / (3 * n + 1) < m := by
              rw [hmodY, hdiv]; exact i.isLt
            have hj_lt : ((bottomN n i.val + j.val) % (Y + 1) - 1) % (3 * n + 1) < 3 * n + 1 := by
              rw [hmodY, hrem]; exact j.isLt
            have hidx' := hidx_eq j ⟨((bottomN n i.val + j.val) % (Y + 1) - 1) / (3 * n + 1), hi_lt⟩
              ⟨((bottomN n i.val + j.val) % (Y + 1) - 1) % (3 * n + 1), hj_lt⟩
              (by dsimp; rw [hmodY, hdiv]) (by dsimp; rw [hmodY, hrem])
            have hi_lt' : (bottomN n i.val + j.val - 1) / (3 * n + 1) < m := by
              rw [hdiv]; exact i.isLt
            have hj_lt' : (bottomN n i.val + j.val - 1) % (3 * n + 1) < 3 * n + 1 := by
              rw [hrem]; exact j.isLt
            dsimp only [toTarget, fromTarget]
            fin_cases a
            · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte, gridRaw, Fin.ofNat,
                Nat.mod_eq_of_lt (by omega : 0 < 5), hmodY,
                show (0 : Nat) ≠ 2 by decide, hy0, hyY, dif_pos hi_lt', dif_pos hj_lt']
              convert hidx'.1 using 2 <;> exact Fin.ext (by dsimp; rw [hmodY])
            · simp only [Fin.mk_one, Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, gridRaw, Fin.ofNat,
                Nat.mod_eq_of_lt (by omega : 1 < 5), hmodY,
                show (1 : Nat) ≠ 2 by decide, hy0, hyY, dif_pos hi_lt', dif_pos hj_lt']
              convert hidx'.2.1 using 2 <;> exact Fin.ext (by dsimp; rw [hmodY])
          · apply Subtype.ext; apply Subtype.ext; funext a j
            obtain ⟨hy0, hyY, hdiv, hrem⟩ := hcalc j
            have hy_le : bottomN n i.val + j.val ≤ Y := hhole_le i j
            have hmodY : (bottomN n i.val + j.val) % (Y + 1) = bottomN n i.val + j.val :=
              Nat.mod_eq_of_lt (by omega)
            have hi_lt : ((bottomN n i.val + j.val) % (Y + 1) - 1) / (3 * n + 1) < m := by
              rw [hmodY, hdiv]; exact i.isLt
            have hj_lt : ((bottomN n i.val + j.val) % (Y + 1) - 1) % (3 * n + 1) < 3 * n + 1 := by
              rw [hmodY, hrem]; exact j.isLt
            have hidx' := hidx_eq j ⟨((bottomN n i.val + j.val) % (Y + 1) - 1) / (3 * n + 1), hi_lt⟩
              ⟨((bottomN n i.val + j.val) % (Y + 1) - 1) % (3 * n + 1), hj_lt⟩
              (by dsimp; rw [hmodY, hdiv]) (by dsimp; rw [hmodY, hrem])
            have hi_lt' : (bottomN n i.val + j.val - 1) / (3 * n + 1) < m := by
              rw [hdiv]; exact i.isLt
            have hj_lt' : (bottomN n i.val + j.val - 1) % (3 * n + 1) < 3 * n + 1 := by
              rw [hrem]; exact j.isLt
            dsimp only [toTarget, fromTarget]
            fin_cases a
            · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte, gridRaw, Fin.ofNat,
                Nat.mod_eq_of_lt (by omega : 4 < 5), hmodY,
                show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 0 by decide,
                show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 3 by decide,
                hy0, hyY, dif_pos hi_lt', dif_pos hj_lt']
              convert hidx'.2.2.1 using 2 <;> exact Fin.ext (by dsimp; rw [hmodY])
            · simp only [Fin.mk_one, Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, gridRaw, Fin.ofNat,
                Nat.mod_eq_of_lt (by omega : 3 < 5), hmodY,
                show (3 : Nat) ≠ 2 by decide, show (3 : Nat) ≠ 0 by decide,
                show (3 : Nat) ≠ 1 by decide, hy0, hyY, dif_pos hi_lt', dif_pos hj_lt']
              convert hidx'.2.2.2 using 2 <;> exact Fin.ext (by dsimp; rw [hmodY]) }
  have hcard_ok : massN n m word t = Fintype.card OkType := by
    unfold massN; rw [← Fintype.card_subtype]
  haveI hfinHole : ∀ i : Fin m,
      Fintype (HolePair n ((t.val : ZMod (2 * n)) - ((word i).val : ZMod (2 * n)))) :=
    fun _ => inferInstance
  letI : Fintype Target :=
    @instFintypeProd _ _ inferInstance (@Pi.instFintype _ _ _ _ hfinHole)
  rw [hcard_ok, Fintype.card_congr hbij]
  simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_midPair, Fintype.card_pi]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  convert card_holePair n hn _

-- =====================================================================
-- Section 4: DFT convolution formula and strict triangle inequality
-- =====================================================================

private def ωpow {n : Nat} (k : ZMod (2 * n)) : ℂ :=
  (omegaRoot (2 * n)) ^ k.val

private lemma ωpow_zero {n : Nat} (hn : 1 ≤ n) : ωpow (0 : ZMod (2 * n)) = 1 := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  simp [ωpow]

private lemma ωpow_add {n : Nat} (hn : 1 ≤ n) (a b : ZMod (2 * n)) :
    ωpow (a + b) = ωpow a * ωpow b := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  unfold ωpow
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) (2 * n)
  conv_rhs => rw [← hdiv, pow_add, pow_mul, omegaRoot_pow_p n hn, one_pow, one_mul]

private lemma ωpow_neg {n : Nat} (hn : 1 ≤ n) (a : ZMod (2 * n)) :
    ωpow (-a) = (ωpow a)⁻¹ := by
  have h : ωpow a * ωpow (-a) = 1 := by
    rw [← ωpow_add hn, add_neg_cancel, ωpow_zero hn]
  exact eq_inv_of_mul_eq_one_right h

private lemma ωpow_sub {n : Nat} (hn : 1 ≤ n) (a b : ZMod (2 * n)) :
    ωpow (a - b) = ωpow a * (ωpow b)⁻¹ := by
  rw [sub_eq_add_neg, ωpow_add hn, ωpow_neg hn]

private lemma ωpow_norm {n : Nat} (hn : 1 ≤ n) (a : ZMod (2 * n)) :
    ‖ωpow a‖ = 1 := by
  unfold ωpow omegaRoot
  rw [← Complex.exp_nat_mul]
  have harg : (a.val : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : Nat) : ℂ)) =
      (((a.val : ℝ) * (2 * Real.pi) / (2 * n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ωpow_conj {n : Nat} (hn : 1 ≤ n) (a : ZMod (2 * n)) :
    starRingEnd ℂ (ωpow a) = (ωpow a)⁻¹ := by
  have hnorm : ‖ωpow a‖ = 1 := ωpow_norm hn a
  have hmul : ωpow a * starRingEnd ℂ (ωpow a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact eq_inv_of_mul_eq_one_right hmul

private lemma ωpow_eq_one_iff {n : Nat} (hn : 1 ≤ n) (a : ZMod (2 * n)) :
    ωpow a = 1 ↔ a = 0 := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · intro h
    unfold ωpow omegaRoot at h
    rw [← Complex.exp_nat_mul] at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have him := congrArg Complex.im hm
    have harg : (a.val : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : Nat) : ℂ)) =
        (((a.val : ℝ) * (2 * Real.pi) / (2 * n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.mul_I_im, Complex.ofReal_re] at him
    have hrhs : (m * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    rw [hrhs] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hn0 : (2 * n : ℝ) ≠ 0 := by positivity
    have hdiv : (a.val : ℝ) / (2 * n : ℝ) = (m : ℝ) := by
      have : (a.val : ℝ) / (2 * n : ℝ) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
        rw [← him]; ring
      exact mul_right_cancel₀ hpi this
    have halt : a.val < 2 * n := ZMod.val_lt a
    have hlt1 : (a.val : ℝ) / (2 * n : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast halt
    have hge0 : (0 : ℝ) ≤ (a.val : ℝ) / (2 * n : ℝ) := by positivity
    have hm0 : m = 0 := by
      have h1 : (0 : ℝ) ≤ (m : ℝ) := by linarith
      have h2 : (m : ℝ) < 1 := by linarith
      have h1' : (0 : Int) ≤ m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
    rw [hm0, Int.cast_zero] at hdiv
    have ha0 : (a.val : ℝ) = 0 := (div_eq_zero_iff.1 hdiv).resolve_right hn0
    have ha0' : a.val = 0 := by exact_mod_cast ha0
    exact (ZMod.val_eq_zero a).1 ha0'
  · intro h; rw [h]; exact ωpow_zero hn

private lemma ωpow_orthog {n : Nat} [NeZero (2 * n)] (hn : 1 ≤ n) (k : ZMod (2 * n)) :
    ∑ t : ZMod (2 * n), ωpow (k * t) = if k = 0 then ((2 * n : Nat) : ℂ) else 0 := by
  by_cases hk : k = 0
  · rw [if_pos hk, hk]
    simp only [zero_mul, ωpow_zero hn, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · rw [if_neg hk]
    have hne : ωpow k ≠ 1 := fun h => hk ((ωpow_eq_one_iff hn k).1 h)
    have hmul : (ωpow k - 1) * ∑ t : ZMod (2 * n), ωpow (k * t) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ZMod (2 * n), (ωpow k - 1) * ωpow (k * t) = ωpow (k * (t + 1)) - ωpow (k * t) := by
        intro t
        rw [mul_add, mul_one, ωpow_add hn]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hshift : ∑ t : ZMod (2 * n), ωpow (k * (t + 1)) = ∑ t : ZMod (2 * n), ωpow (k * t) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n))) (fun t => ωpow (k * t))
      rw [hshift, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne)

private lemma ωpow_prod_sum {n m : Nat} (hn : 1 ≤ n) (f : Fin m → ZMod (2 * n)) :
    ∏ i : Fin m, ωpow (f i) = ωpow (∑ i : Fin m, f i) := by
  induction m with
  | zero => simp [ωpow_zero hn]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih, ωpow_add hn]

private lemma ωpow_n_mul {n : Nat} [NeZero (2 * n)] (hn : 1 ≤ n) (t : ZMod (2 * n)) :
    ωpow ((n : ZMod (2 * n)) * t) = (-1 : ℂ) ^ t.val := by
  have h1 : (n : ZMod (2 * n)) * t = ((n * t.val : Nat) : ZMod (2 * n)) := by
    simp
  rw [h1]
  unfold ωpow
  have hval : (((n * t.val : Nat) : ZMod (2 * n))).val = (n * t.val) % (2 * n) :=
    ZMod.val_natCast (2 * n) (n * t.val)
  rw [hval]
  have hdiv := Nat.div_add_mod (n * t.val) (2 * n)
  have hpow : (omegaRoot (2 * n)) ^ (n * t.val) = (omegaRoot (2 * n)) ^ ((n * t.val) % (2 * n)) := by
    conv_lhs => rw [← hdiv, pow_add, pow_mul, omegaRoot_pow_p n hn, one_pow, one_mul]
  rw [← hpow, pow_mul, omegaRoot_pow_n n hn]

private lemma autoA_dft {n : Nat} [NeZero (2 * n)] (hn : 1 ≤ n) (ξ : ZMod (2 * n)) :
    ∑ u : ZMod (2 * n), (autoA n u : ℂ) * ωpow (ξ * u) =
    (-1 : ℂ) ^ ξ.val * ((‖chat n ξ‖ ^ 2 : ℝ) : ℂ) := by
  unfold autoA
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ rR : Fin n, ∑ u : ZMod (2 * n), ∑ rL : Fin n,
      (if (rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u
       then (stripCount n rR.val : ℂ) * (stripCount n rL.val : ℂ) else 0) * ωpow (ξ * u)) =
      ∑ rR : Fin n, ∑ rL : Fin n,
        (stripCount n rR.val : ℂ) * (stripCount n rL.val : ℂ) *
          ωpow (ξ * ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) - (n : ZMod (2 * n)))) := by
    apply Finset.sum_congr rfl; intro rR _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro rL _
    let u0 : ZMod (2 * n) := (rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) - (n : ZMod (2 * n))
    have hiff : ∀ u : ZMod (2 * n),
        ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u) ↔ u = u0 := by
      intro u; dsimp only [u0]
      constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    simp_rw [hiff]
    rw [Finset.sum_eq_single u0]
    · simp [u0]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ u0) h
  rw [hswap]
  have hfactor : ∀ (rR rL : Fin n),
      ωpow (ξ * ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) - (n : ZMod (2 * n)))) =
      (-1 : ℂ) ^ ξ.val * ((omegaRoot (2 * n)) ^ (ξ.val * rR.val) *
        starRingEnd ℂ ((omegaRoot (2 * n)) ^ (ξ.val * rL.val))) := by
    intro rR rL
    have h1 : ξ * ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) - (n : ZMod (2 * n))) =
        (ξ * (rR.val : ZMod (2 * n))) - (ξ * (rL.val : ZMod (2 * n))) - ((n : ZMod (2 * n)) * ξ) := by ring
    rw [h1, ωpow_sub hn, ωpow_sub hn, ωpow_n_mul hn ξ]
    have hneg1 : ((-1 : ℂ) ^ ξ.val)⁻¹ = (-1 : ℂ) ^ ξ.val := by
      rw [← inv_pow, inv_neg, inv_one]
    have hpow_eq : ∀ r : Fin n, ωpow (ξ * (r.val : ZMod (2 * n))) = (omegaRoot (2 * n)) ^ (ξ.val * r.val) := by
      intro r
      have heq : ξ * (r.val : ZMod (2 * n)) = ((ξ.val * r.val : Nat) : ZMod (2 * n)) := by
        simp [ZMod.natCast_zmod_val]
      rw [heq]
      unfold ωpow
      rw [ZMod.val_natCast]
      have hdiv := Nat.div_add_mod (ξ.val * r.val) (2 * n)
      conv_rhs => rw [← hdiv, pow_add, pow_mul, omegaRoot_pow_p n hn, one_pow, one_mul]
    rw [hneg1, ← ωpow_conj hn, hpow_eq rR, hpow_eq rL]
    ring
  simp_rw [hfactor]
  have hchat_mul : (-1 : ℂ) ^ ξ.val * ((‖chat n ξ‖ : ℂ) ^ 2) =
      (-1 : ℂ) ^ ξ.val * (chat n ξ * starRingEnd ℂ (chat n ξ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hchat_mul]
  unfold chat
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro rR _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro rL _
  rw [map_mul, Complex.conj_natCast]
  ring

private lemma autoA_idft {n : Nat} [NeZero (2 * n)] (hn : 1 ≤ n) (u : ZMod (2 * n)) :
    ((2 * n : Nat) : ℂ) * (autoA n u : ℂ) =
    ∑ ξ : ZMod (2 * n), (-1 : ℂ) ^ ξ.val * ((‖chat n ξ‖ ^ 2 : ℝ) : ℂ) * ωpow (-(ξ * u)) := by
  simp_rw [← autoA_dft hn, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ v : ZMod (2 * n),
      (∑ ξ : ZMod (2 * n), (autoA n v : ℂ) * ωpow (ξ * v) * ωpow (-(ξ * u))) =
      if v = u then ((2 * n : Nat) : ℂ) * (autoA n v : ℂ) else 0 := by
    intro v
    have hterm : ∀ ξ : ZMod (2 * n),
        (autoA n v : ℂ) * ωpow (ξ * v) * ωpow (-(ξ * u)) =
        (autoA n v : ℂ) * ωpow ((v - u) * ξ) := by
      intro ξ
      rw [mul_assoc, ← ωpow_add hn]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, ωpow_orthog hn (v - u)]
    by_cases hv : v = u
    · rw [if_pos hv, if_pos (sub_eq_zero.2 hv)]; ring
    · rw [if_neg hv, if_neg (sub_ne_zero.2 hv), mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ u]
  rw [if_pos (Finset.mem_univ u)]

private lemma neg_one_pow_zmod_sum {n m : Nat} [NeZero (2 * n)] (hn : 1 ≤ n)
    (ξ : Fin m → ZMod (2 * n)) (freq : ZMod (2 * n)) (hsum : ∑ i : Fin m, ξ i = freq) :
    ∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val = (-1 : ℂ) ^ freq.val := by
  have h1 : ∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val = ∏ i : Fin m, ωpow ((n : ZMod (2 * n)) * ξ i) := by
    apply Finset.prod_congr rfl; intro i _; exact (ωpow_n_mul hn (ξ i)).symm
  rw [h1, ωpow_prod_sum hn, ← Finset.mul_sum, hsum, ωpow_n_mul hn]

private lemma dft_conv_formula {n m : Nat} [NeZero (2 * n)] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (freq : ZMod (2 * n)) (word : Fin m → ZMod (2 * n)) :
    (((2 * n : Nat) : ℂ) ^ (m - 1)) *
      (∑ t : ZMod (2 * n), ωpow (freq * t) * ∏ i : Fin m, (autoA n (t - word i) : ℂ)) =
    (-1 : ℂ) ^ freq.val *
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → ZMod (2 * n) => ∑ i : Fin m, ξ i = freq),
        (((∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ)) * ωpow (∑ i : Fin m, ξ i * word i) := by
  have hp0 : ((2 * n : Nat) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  apply mul_left_cancel₀ hp0
  have hpow : ((2 * n : Nat) : ℂ) * ((2 * n : Nat) : ℂ) ^ (m - 1) = ((2 * n : Nat) : ℂ) ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  rw [← mul_assoc, hpow, Finset.mul_sum]
  have hLHS : ∀ t : ZMod (2 * n),
      ((2 * n : Nat) : ℂ) ^ m * (ωpow (freq * t) * ∏ i : Fin m, (autoA n (t - word i) : ℂ)) =
      ωpow (freq * t) * ∏ i : Fin m,
        (∑ ξ : ZMod (2 * n), (-1 : ℂ) ^ ξ.val * ((‖chat n ξ‖ ^ 2 : ℝ) : ℂ) * ωpow (-(ξ * (t - word i)))) := by
    intro t
    have hprod : ((2 * n : Nat) : ℂ) ^ m * ∏ i : Fin m, (autoA n (t - word i) : ℂ) =
        ∏ i : Fin m, (((2 * n : Nat) : ℂ) * (autoA n (t - word i) : ℂ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have : ((2 * n : Nat) : ℂ) ^ m * (ωpow (freq * t) * ∏ i : Fin m, (autoA n (t - word i) : ℂ)) =
        ωpow (freq * t) * (((2 * n : Nat) : ℂ) ^ m * ∏ i : Fin m, (autoA n (t - word i) : ℂ)) := by ring
    rw [this, hprod]
    congr 1
    apply Finset.prod_congr rfl; intro i _
    exact autoA_idft hn (t - word i)
  simp_rw [hLHS, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ ξ : Fin m → ZMod (2 * n),
      (∑ t : ZMod (2 * n), ωpow (freq * t) *
        ∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val * ((‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ) * ωpow (-(ξ i * (t - word i)))) =
      if ∑ i : Fin m, ξ i = freq then
        ((2 * n : Nat) : ℂ) * ((-1 : ℂ) ^ freq.val *
          (((∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ)) * ωpow (∑ i : Fin m, ξ i * word i))
      else 0 := by
    intro ξ
    have hterm : ∀ t : ZMod (2 * n),
        ωpow (freq * t) *
          (∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val * ((‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ) * ωpow (-(ξ i * (t - word i)))) =
        ((∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val) * ((∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ) *
          ωpow (∑ i : Fin m, ξ i * word i)) * ωpow ((freq - ∑ i : Fin m, ξ i) * t) := by
      intro t
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ωpow_prod_sum hn]
      have harg : (∑ i : Fin m, -(ξ i * (t - word i))) =
          (∑ i : Fin m, ξ i * word i) - (∑ i : Fin m, ξ i) * t := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hcomb : ωpow (freq * t) * ωpow (∑ i : Fin m, -(ξ i * (t - word i))) =
          ωpow (∑ i : Fin m, ξ i * word i) * ωpow ((freq - ∑ i : Fin m, ξ i) * t) := by
        rw [harg, ← ωpow_add hn, ← ωpow_add hn]
        congr 1; ring
      have hcast : (∏ i : Fin m, ((‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ)) = ((∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast]
      linear_combination (∏ i : Fin m, (-1 : ℂ) ^ (ξ i).val) *
        ((∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2 : ℝ) : ℂ) * hcomb
    simp_rw [hterm, ← Finset.mul_sum, ωpow_orthog hn (freq - ∑ i : Fin m, ξ i)]
    by_cases hsum : ∑ i : Fin m, ξ i = freq
    · rw [if_pos hsum, if_pos (sub_eq_zero.2 hsum.symm), neg_one_pow_zmod_sum hn ξ freq hsum]
      ring
    · have hne : freq - ∑ i : Fin m, ξ i ≠ 0 := sub_ne_zero.2 (Ne.symm hsum)
      rw [if_neg hsum, if_neg hne, mul_zero]
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma norm_sum_eq_sum_iff {ι : Type*} (s : Finset ι) (r : ι → ℝ) (z : ι → ℂ)
    (hr : ∀ i ∈ s, 0 < r i) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∑ i ∈ s, (r i : ℂ) * z i‖ = ∑ i ∈ s, r i ↔
    ∀ i ∈ s, ∀ j ∈ s, z i = z j := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg (fun i hi => (hr i hi).le)
  have hsq_diff : (∑ i ∈ s, r i) ^ 2 - ‖∑ i ∈ s, (r i : ℂ) * z i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, r i * r j * ‖z i - z j‖ ^ 2 := by
    have hnorm_sq : ‖∑ i ∈ s, (r i : ℂ) * z i‖ ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, r i * r j * (z i * starRingEnd ℂ (z j)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          ← Complex.mul_conj, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul, Complex.conj_ofReal]
      have hrew : (r i : ℂ) * z i * ((r j : ℂ) * starRingEnd ℂ (z j)) =
          ((r i * r j : ℝ) : ℂ) * (z i * starRingEnd ℂ (z j)) := by push_cast; ring
      rw [hrew, Complex.re_ofReal_mul]
    have htot_sq : (∑ i ∈ s, r i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, r i * r j := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hpair : ∀ i ∈ s, ∀ j ∈ s, ‖z i - z j‖ ^ 2 = 2 - 2 * (z i * starRingEnd ℂ (z j)).re := by
      intro i hi j hj
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          ← Complex.mul_conj, map_sub]
      have hexp : (z i - z j) * (starRingEnd ℂ (z i) - starRingEnd ℂ (z j)) =
          z i * starRingEnd ℂ (z i) + z j * starRingEnd ℂ (z j) -
            (z i * starRingEnd ℂ (z j) + starRingEnd ℂ (z i * starRingEnd ℂ (z j))) := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      rw [hexp, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          hz i hi, hz j hj]
      simp only [one_pow, Complex.ofReal_one, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.conj_re]
      ring
    rw [htot_sq, hnorm_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    rw [hpair i hi j hj]
    ring
  constructor
  · intro heq i hi j hj
    have hzero : ∑ a ∈ s, ∑ b ∈ s, r a * r b * ‖z a - z b‖ ^ 2 = 0 := by
      rw [heq, sub_self] at hsq_diff; linarith
    have hnonneg : ∀ a ∈ s, 0 ≤ ∑ b ∈ s, r a * r b * ‖z a - z b‖ ^ 2 := fun a ha =>
      Finset.sum_nonneg (fun b hb => mul_nonneg (mul_nonneg (hr a ha).le (hr b hb).le) (sq_nonneg _))
    have hi0 : ∑ b ∈ s, r i * r b * ‖z i - z b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero i hi
    have hij0 : r i * r j * ‖z i - z j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
        mul_nonneg (mul_nonneg (hr i hi).le (hr b hb).le) (sq_nonneg _))).1 hi0 j hj
    have hrpos : 0 < r i * r j := mul_pos (hr i hi) (hr j hj)
    have hnorm0 : ‖z i - z j‖ ^ 2 = 0 := (mul_eq_zero.1 hij0).resolve_left (ne_of_gt hrpos)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  · intro hall
    have hzero : ∑ i ∈ s, ∑ j ∈ s, r i * r j * ‖z i - z j‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      apply Finset.sum_eq_zero; intro j hj
      rw [hall i hi j hj, sub_self, norm_zero, zero_pow (by decide), mul_zero]
    rw [hzero, mul_zero, sub_eq_zero] at hsq_diff
    have hle : 0 ≤ ‖∑ i ∈ s, (r i : ℂ) * z i‖ := norm_nonneg _
    nlinarith

private lemma sum_eq_add_two {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a b : α) (hab : a ≠ b) (f : α → β) (h0 : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : α, f c = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.sum_eq_single b]
  · intro c hc hcb
    exact h0 c (Finset.mem_erase.1 hc).1 hcb
  · intro hb
    exact absurd (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩) hb

private lemma zmod_val_of_lt {p : Nat} [NeZero p] (k : Nat) (hk : k < p) :
    ((k : Nat) : ZMod p).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma main_2507 (k l : Nat) :
    let m := l + 2
    let n := k + 1
    let p := 2 * n
    let delta := fun (word : Fin m → Fin p) =>
      (∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m word t : Int)).natAbs
    let total := fun (word : Fin m → Fin p) => ∑ t : Fin p, massN n m word t
    let zero : Fin m → Fin p := fun _ => Fin.ofNat p 0
    0 < delta zero ∧ ∀ word, total word ≤ total zero ∧ delta word ≤ delta zero ∧
      (delta word = delta zero ↔
        (if n = 2 ∧ m = 2 then ∀ i j, (word i).val % 2 = (word j).val % 2
         else ∀ i j, word i = word j)) := by
  intro m n p delta total zero
  have hn : 1 ≤ n := by omega
  have hm : 2 ≤ m := by omega
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let toZ : Fin p → ZMod (2 * n) := fun x => (x.val : ZMod (2 * n))
  let eZ : Fin p ≃ ZMod (2 * n) :=
    { toFun := toZ
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun x => Fin.ext (by
        change (x.val : ZMod (2 * n)).val = x.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt])
      right_inv := fun z => by
        change (z.val : ZMod (2 * n)) = z
        exact ZMod.natCast_zmod_val z }
  have htoZ_zero : ∀ i : Fin m, toZ (zero i) = 0 := by
    intro i; simp [toZ, zero, Fin.ofNat]
  -- Define active frequency sets
  let Active (freq : ZMod (2 * n)) : Finset (Fin m → ZMod (2 * n)) :=
    Finset.univ.filter (fun ξ : Fin m → ZMod (2 * n) =>
      (∑ i : Fin m, ξ i = freq) ∧ ∀ i : Fin m, chat n (ξ i) ≠ 0)
  let weight (ξ : Fin m → ZMod (2 * n)) : ℝ := ∏ i : Fin m, ‖chat n (ξ i)‖ ^ 2
  have hweight_pos : ∀ (freq : ZMod (2 * n)) (ξ : Fin m → ZMod (2 * n)),
      ξ ∈ Active freq → 0 < weight ξ := by
    intro freq ξ hξ
    have hne := (Finset.mem_filter.1 hξ).2.2
    exact Finset.prod_pos (fun i _ => sq_pos_of_pos (norm_pos_iff.2 (hne i)))
  have hweight_zero_out : ∀ (freq : ZMod (2 * n)) (ξ : Fin m → ZMod (2 * n)),
      ∑ i : Fin m, ξ i = freq → ξ ∉ Active freq → weight ξ = 0 := by
    intro freq ξ hsum hnot
    have hex : ∃ i : Fin m, chat n (ξ i) = 0 := by
      by_contra hall; push_neg at hall
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsum, hall⟩)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero, zero_pow (by decide)])
  -- Helper: relate sum over Active freq to dft_conv_formula
  have hconv_active : ∀ (freq : ZMod (2 * n)) (word : Fin m → Fin p),
      (((2 * n : Nat) : ℂ) ^ (m - 1)) *
        (∑ t : ZMod (2 * n), ωpow (freq * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ)) =
      (-1 : ℂ) ^ freq.val *
        ∑ ξ ∈ Active freq, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i)) := by
    intro freq word
    rw [dft_conv_formula hn (by omega) freq (fun i => toZ (word i))]
    congr 1
    symm
    apply Finset.sum_subset
    · intro ξ hξ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hξ).2.1⟩
    · intro ξ hξ hnot
      have hsum := (Finset.mem_filter.1 hξ).2
      rw [hweight_zero_out freq ξ hsum hnot, Complex.ofReal_zero, zero_mul]
  -- Relate total word to freq = 0
  have htotal_eq : ∀ word : Fin m → Fin p,
      ((2 * n : ℝ) ^ (m - 1)) * (total word : ℝ) =
      (3 : ℝ) ^ (m + 1) *
        ‖∑ ξ ∈ Active 0, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ := by
    intro word
    have hsum_t : (total word : ℂ) = (3 : ℂ) ^ (m + 1) *
        ∑ t : ZMod (2 * n), ωpow ((0 : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ) := by
      unfold total
      simp_rw [massN_eq_prod n m hn word]
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp eZ.symm]
      apply Finset.sum_congr rfl; intro t _
      simp only [zero_mul, ωpow_zero hn, one_mul]
      apply Finset.prod_congr rfl; intro i _
      have he : ((eZ.symm t).val : ZMod (2 * n)) = t := ZMod.natCast_zmod_val t
      rw [he]
    have h1 := congrArg (fun x : ℂ => ((2 * n : Nat) : ℂ) ^ (m - 1) * x) hsum_t
    rw [show ((2 * n : Nat) : ℂ) ^ (m - 1) * ((3 : ℂ) ^ (m + 1) *
        ∑ t : ZMod (2 * n), ωpow ((0 : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ)) =
        (3 : ℂ) ^ (m + 1) * (((2 * n : Nat) : ℂ) ^ (m - 1) *
        ∑ t : ZMod (2 * n), ωpow ((0 : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ)) by ring,
        hconv_active 0 word] at h1
    have hnorm := congrArg norm h1
    have hLHS_norm : ‖((2 * n : Nat) : ℂ) ^ (m - 1) * (total word : ℂ)‖ =
        (2 * n : ℝ) ^ (m - 1) * (total word : ℝ) := by
      have hcast : ((2 * n : Nat) : ℂ) ^ (m - 1) * (total word : ℂ) =
          (((2 * n : ℝ) ^ (m - 1) * (total word : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hRHS_norm : ‖(3 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ (0 : ZMod (2 * n)).val *
        ∑ ξ ∈ Active 0, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i)))‖ =
        (3 : ℝ) ^ (m + 1) *
          ‖∑ ξ ∈ Active 0, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      rw [h3]
    rw [hLHS_norm, hRHS_norm] at hnorm
    exact hnorm
  -- Relate delta word to freq = n
  have hdelta_eq : ∀ word : Fin m → Fin p,
      ((2 * n : ℝ) ^ (m - 1)) * (delta word : ℝ) =
      (3 : ℝ) ^ (m + 1) *
        ‖∑ ξ ∈ Active (n : ZMod (2 * n)), (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ := by
    intro word
    let S_int : Int := ∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m word t : Int)
    have hS_eq : (S_int : ℂ) = (3 : ℂ) ^ (m + 1) *
        ∑ t : ZMod (2 * n), ωpow ((n : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ) := by
      dsimp only [S_int]
      simp_rw [massN_eq_prod n m hn word]
      push_cast
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp eZ.symm]
      apply Finset.sum_congr rfl; intro t _
      have htv : (eZ.symm t).val = t.val := rfl
      rw [htv, ZMod.natCast_zmod_val, ωpow_n_mul hn t]
      ring
    have h1 := congrArg (fun x : ℂ => ((2 * n : Nat) : ℂ) ^ (m - 1) * x) hS_eq
    rw [show ((2 * n : Nat) : ℂ) ^ (m - 1) * ((3 : ℂ) ^ (m + 1) *
        ∑ t : ZMod (2 * n), ωpow ((n : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ)) =
        (3 : ℂ) ^ (m + 1) * (((2 * n : Nat) : ℂ) ^ (m - 1) *
        ∑ t : ZMod (2 * n), ωpow ((n : ZMod (2 * n)) * t) * ∏ i : Fin m, (autoA n (t - toZ (word i)) : ℂ)) by ring,
        hconv_active (n : ZMod (2 * n)) word] at h1
    have hnorm := congrArg norm h1
    have hLHS_norm : ‖((2 * n : Nat) : ℂ) ^ (m - 1) * (S_int : ℂ)‖ =
        (2 * n : ℝ) ^ (m - 1) * (delta word : ℝ) := by
      rw [norm_mul, norm_pow]
      have hp_norm : ‖((2 * n : Nat) : ℂ)‖ = (2 * n : ℝ) := by
        rw [show ((2 * n : Nat) : ℂ) = ((2 * n : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hS_norm : ‖(S_int : ℂ)‖ = (delta word : ℝ) := by
        rw [show (S_int : ℂ) = ((S_int : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
        change |(S_int : ℝ)| = (S_int.natAbs : ℝ)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      rw [hp_norm, hS_norm]
    have hRHS_norm : ‖(3 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ ((n : ZMod (2 * n))).val *
        ∑ ξ ∈ Active (n : ZMod (2 * n)), (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i)))‖ =
        (3 : ℝ) ^ (m + 1) *
          ‖∑ ξ ∈ Active (n : ZMod (2 * n)), (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have h3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      rw [h3]
    rw [hLHS_norm, hRHS_norm] at hnorm
    exact hnorm
  -- Evaluate RHS at word = zero
  have hzero_norm : ∀ freq : ZMod (2 * n),
      ‖∑ ξ ∈ Active freq, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (zero i))‖ =
      ∑ ξ ∈ Active freq, weight ξ := by
    intro freq
    have hterm : ∀ ξ ∈ Active freq,
        (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (zero i)) = (weight ξ : ℂ) := by
      intro ξ _; simp [htoZ_zero, ωpow_zero hn]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun ξ hξ => (hweight_pos freq ξ hξ).le))]
  -- Prove Active (n : ZMod (2*n)) is nonempty
  have hActive_n_nonempty : (Active (n : ZMod (2 * n))).Nonempty := by
    by_cases heven : n % 2 = 0
    · let ξ : Fin m → ZMod (2 * n) := fun i =>
        if i.val = 0 then 1 else if i.val = 1 then ((n - 1 : Nat) : ZMod (2 * n)) else 0
      refine ⟨ξ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have h0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        rw [sum_eq_add_two ⟨0, by omega⟩ ⟨1, by omega⟩ h0]
        · simp only [ξ, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
          have : (1 : ZMod (2 * n)) + ((n - 1 : Nat) : ZMod (2 * n)) = ((1 + (n - 1) : Nat) : ZMod (2 * n)) := by
            push_cast; rfl
          rw [this, show 1 + (n - 1) = n by omega]
        · intro i hi0 hi1
          have h0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have h1' : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
          simp only [ξ, h0', h1', ↓reduceIte]
      · intro i
        rw [ne_eq, chat_zero_iff n hn]
        rintro ⟨_, hval⟩
        dsimp only [ξ] at hval
        split_ifs at hval
        · have : (1 : ZMod (2 * n)).val = 1 := zmod_val_of_lt 1 (by omega)
          omega
        · have : ((n - 1 : Nat) : ZMod (2 * n)).val = n - 1 := zmod_val_of_lt (n - 1) (by omega)
          omega
        · simp at hval
    · let ξ : Fin m → ZMod (2 * n) := fun i => if i.val = 0 then (n : ZMod (2 * n)) else 0
      refine ⟨ξ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [ξ]
        · intro i _ hi0
          have h0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          simp only [ξ, h0', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i
        rw [ne_eq, chat_zero_iff n hn]
        rintro ⟨h, _⟩; exact heven h
  have hp_pow_pos : (0 : ℝ) < (2 * n : ℝ) ^ (m - 1) := by positivity
  have h3_pow_pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  -- Goal 1: 0 < delta zero
  have hdelta_zero_pos : 0 < delta zero := by
    have hsum_pos : 0 < ∑ ξ ∈ Active (n : ZMod (2 * n)), weight ξ :=
      Finset.sum_pos (hweight_pos _) hActive_n_nonempty
    have heq := hdelta_eq zero
    rw [hzero_norm] at heq
    have hreal_pos : (0 : ℝ) < (delta zero : ℝ) := by nlinarith
    exact_mod_cast hreal_pos
  refine ⟨hdelta_zero_pos, fun word => ⟨?_, ?_, ?_⟩⟩
  · -- Goal 2: total word ≤ total zero
    have h1 := htotal_eq word
    have h0 := htotal_eq zero
    rw [hzero_norm] at h0
    have htri : ‖∑ ξ ∈ Active 0, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ ≤
        ∑ ξ ∈ Active 0, weight ξ := by
      calc ‖∑ ξ ∈ Active 0, (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖
          ≤ ∑ ξ ∈ Active 0, ‖(weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ :=
            norm_sum_le _ _
        _ = ∑ ξ ∈ Active 0, weight ξ := by
            apply Finset.sum_congr rfl; intro ξ hξ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight_pos 0 ξ hξ).le,
                ωpow_norm hn, mul_one]
    have hreal_le : (total word : ℝ) ≤ (total zero : ℝ) := by nlinarith
    exact_mod_cast hreal_le
  · -- Goal 3: delta word ≤ delta zero
    have h1 := hdelta_eq word
    have h0 := hdelta_eq zero
    rw [hzero_norm] at h0
    have htri : ‖∑ ξ ∈ Active (n : ZMod (2 * n)),
          (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ ≤
        ∑ ξ ∈ Active (n : ZMod (2 * n)), weight ξ := by
      calc ‖∑ ξ ∈ Active (n : ZMod (2 * n)),
              (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖
          ≤ ∑ ξ ∈ Active (n : ZMod (2 * n)),
              ‖(weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ := norm_sum_le _ _
        _ = ∑ ξ ∈ Active (n : ZMod (2 * n)), weight ξ := by
            apply Finset.sum_congr rfl; intro ξ hξ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hweight_pos _ ξ hξ).le,
                ωpow_norm hn, mul_one]
    have hreal_le : (delta word : ℝ) ≤ (delta zero : ℝ) := by nlinarith
    exact_mod_cast hreal_le
  · -- Goal 4: equality characterization
    have heq_iff_phase : delta word = delta zero ↔
        ∀ ξ1 ∈ Active (n : ZMod (2 * n)), ∀ ξ2 ∈ Active (n : ZMod (2 * n)),
          ∑ i : Fin m, ξ1 i * toZ (word i) = ∑ i : Fin m, ξ2 i * toZ (word i) := by
      have h1 := hdelta_eq word
      have h0 := hdelta_eq zero
      rw [hzero_norm] at h0
      have hnorm_iff : delta word = delta zero ↔
          ‖∑ ξ ∈ Active (n : ZMod (2 * n)),
              (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ =
          ∑ ξ ∈ Active (n : ZMod (2 * n)), weight ξ := by
        constructor
        · intro heq
          have hreal : (delta word : ℝ) = (delta zero : ℝ) := by exact_mod_cast heq
          rw [hreal] at h1
          have : (3 : ℝ) ^ (m + 1) * ‖∑ ξ ∈ Active (n : ZMod (2 * n)),
              (weight ξ : ℂ) * ωpow (∑ i : Fin m, ξ i * toZ (word i))‖ =
              (3 : ℝ) ^ (m + 1) * ∑ ξ ∈ Active (n : ZMod (2 * n)), weight ξ := by linarith
          exact mul_left_cancel₀ (ne_of_gt h3_pow_pos) this
        · intro heq
          rw [heq, ← h0] at h1
          have hreal : (delta word : ℝ) = (delta zero : ℝ) :=
            mul_left_cancel₀ (ne_of_gt hp_pow_pos) h1
          exact_mod_cast hreal
      rw [hnorm_iff, norm_sum_eq_sum_iff (Active (n : ZMod (2 * n))) weight
            (fun ξ => ωpow (∑ i : Fin m, ξ i * toZ (word i)))
            (hweight_pos _) (fun ξ _ => ωpow_norm hn _)]
      constructor
      · intro h ξ1 h1 ξ2 h2
        have hω := h ξ1 h1 ξ2 h2
        have hsub : ωpow ((∑ i : Fin m, ξ1 i * toZ (word i)) - (∑ i : Fin m, ξ2 i * toZ (word i))) = 1 := by
          rw [ωpow_sub hn, hω, mul_inv_cancel₀]
          intro hz; have := ωpow_norm hn (∑ i : Fin m, ξ2 i * toZ (word i)); rw [hz, norm_zero] at this; norm_num at this
        exact sub_eq_zero.1 ((ωpow_eq_one_iff hn _).1 hsub)
      · intro h ξ1 h1 ξ2 h2; rw [h ξ1 h1 ξ2 h2]
    rw [heq_iff_phase]
    -- Helper: if all word i are equal, every ξ in Active n gives the same dot product
    have hconst_word : (∀ i j : Fin m, word i = word j) →
        ∀ ξ1 ∈ Active (n : ZMod (2 * n)), ∀ ξ2 ∈ Active (n : ZMod (2 * n)),
          ∑ i : Fin m, ξ1 i * toZ (word i) = ∑ i : Fin m, ξ2 i * toZ (word i) := by
      intro hall ξ1 h1 ξ2 h2
      have h0 : Fin m := ⟨0, by omega⟩
      have hrew1 : ∑ i : Fin m, ξ1 i * toZ (word i) = (∑ i : Fin m, ξ1 i) * toZ (word h0) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [hall i h0]
      have hrew2 : ∑ i : Fin m, ξ2 i * toZ (word i) = (∑ i : Fin m, ξ2 i) * toZ (word h0) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [hall i h0]
      rw [hrew1, hrew2, (Finset.mem_filter.1 h1).2.1, (Finset.mem_filter.1 h2).2.1]
    split_ifs with h22
    · -- Special case n = 2 ∧ m = 2 (p = 4)
      rcases h22 with ⟨hn2, hm2⟩
      constructor
      · intro hall i j
        have hi0 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          have hv : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
          rcases hv with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hj0 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
          have hv : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
          rcases hv with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        let ξ1 : Fin m → ZMod (2 * n) := fun _ => 1
        let ξ2 : Fin m → ZMod (2 * n) := fun _ => 3
        have hξ1 : ξ1 ∈ Active (n : ZMod (2 * n)) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hm2]
            exact congrArg (Nat.cast : Nat → ZMod (2 * n)) hn2.symm
          · intro idx
            rw [ne_eq, chat_zero_iff n hn]
            rintro ⟨_, hv⟩
            have h1v : (1 : ZMod (2 * n)).val = 1 := by
              change ((1 : Nat) : ZMod (2 * n)).val = 1
              exact zmod_val_of_lt 1 (by omega)
            dsimp only [ξ1] at hv; omega
        have hξ2 : ξ2 ∈ Active (n : ZMod (2 * n)) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm2]
            have h23 : ((2 : Nat) : ZMod (2 * n)) * 3 = ((6 : Nat) : ZMod (2 * n)) := by push_cast; norm_num
            rw [h23]
            exact (ZMod.natCast_eq_natCast_iff 6 n (2 * n)).2 (by rw [Nat.ModEq, hn2])
          · intro idx
            rw [ne_eq, chat_zero_iff n hn]
            rintro ⟨_, hv⟩
            have h3v : (3 : ZMod (2 * n)).val = 3 := by
              change ((3 : Nat) : ZMod (2 * n)).val = 3
              exact zmod_val_of_lt 3 (by omega)
            dsimp only [ξ2] at hv; omega
        have heq := hall ξ1 hξ1 ξ2 hξ2
        have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        have hsum_m : ∀ f : Fin m → ZMod (2 * n), ∑ idx : Fin m, f idx = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro f
          refine sum_eq_add_two (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) h01 f ?_
          intro idx h0 h1
          have : idx.val < 2 := by have := idx.isLt; omega
          have : idx.val ≠ 0 := fun h => h0 (Fin.ext h)
          have : idx.val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        rw [hsum_m, hsum_m] at heq
        dsimp only [ξ1, ξ2] at heq
        have h2w : (2 : ZMod (2 * n)) * (toZ (word ⟨0, by omega⟩) + toZ (word ⟨1, by omega⟩)) = 0 := by
          linear_combination -heq
        have hval0 : ((2 * ((word ⟨0, by omega⟩).val + (word ⟨1, by omega⟩).val) : Nat) : ZMod (2 * n)) = 0 := by
          push_cast; simpa [toZ] using h2w
        have hdvd : (2 * n) ∣ (2 * ((word ⟨0, by omega⟩).val + (word ⟨1, by omega⟩).val)) :=
          (ZMod.natCast_eq_zero_iff _ _).1 hval0
        have hpar : (word ⟨0, by omega⟩).val % 2 = (word ⟨1, by omega⟩).val % 2 := by
          rcases hdvd with ⟨q, hq⟩; rw [hn2] at hq; omega
        rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl <;> omega
      · intro hpar ξ1 h1 ξ2 h2
        have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by intro h; simp at h
        have hsum_m : ∀ f : Fin m → ZMod (2 * n), ∑ idx : Fin m, f idx = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
          intro f
          refine sum_eq_add_two (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) h01 f ?_
          intro idx h0 h1
          have : idx.val < 2 := by have := idx.isLt; omega
          have : idx.val ≠ 0 := fun h => h0 (Fin.ext h)
          have : idx.val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        have hactive_odd : ∀ ξ ∈ Active (n : ZMod (2 * n)),
            ξ ⟨0, by omega⟩ = ξ ⟨1, by omega⟩ ∧ (ξ ⟨0, by omega⟩ = 1 ∨ ξ ⟨0, by omega⟩ = 3) := by
          intro ξ hξ
          have hs := (Finset.mem_filter.1 hξ).2.1
          rw [hsum_m] at hs
          have hne0 := (Finset.mem_filter.1 hξ).2.2 ⟨0, by omega⟩
          have hne1 := (Finset.mem_filter.1 hξ).2.2 ⟨1, by omega⟩
          rw [ne_eq, chat_zero_iff n hn] at hne0 hne1
          have hv0_ne : (ξ ⟨0, by omega⟩).val ≠ 2 := fun h => hne0 ⟨by omega, by omega⟩
          have hv1_ne : (ξ ⟨1, by omega⟩).val ≠ 2 := fun h => hne1 ⟨by omega, by omega⟩
          have hv0_lt : (ξ ⟨0, by omega⟩).val < 4 := by have := ZMod.val_lt (ξ ⟨0, by omega⟩); omega
          have hv1_lt : (ξ ⟨1, by omega⟩).val < 4 := by have := ZMod.val_lt (ξ ⟨1, by omega⟩); omega
          have hsum_val : ((ξ ⟨0, by omega⟩).val + (ξ ⟨1, by omega⟩).val) % (2 * n) = n % (2 * n) := by
            have hv := congrArg ZMod.val hs
            rw [ZMod.val_add, ZMod.val_natCast] at hv
            exact hv
          have hcases : ((ξ ⟨0, by omega⟩).val = 1 ∧ (ξ ⟨1, by omega⟩).val = 1) ∨
              ((ξ ⟨0, by omega⟩).val = 3 ∧ (ξ ⟨1, by omega⟩).val = 3) := by
            have hsum_val' : ((ξ ⟨0, by omega⟩).val + (ξ ⟨1, by omega⟩).val) % 4 = 2 := by
              generalize (ξ ⟨0, by omega⟩).val = a at hsum_val
              generalize (ξ ⟨1, by omega⟩).val = b at hsum_val
              rw [hn2] at hsum_val
              exact hsum_val
            omega
          rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have e0 : ξ ⟨0, by omega⟩ = 1 := by
              rw [← ZMod.natCast_zmod_val (ξ ⟨0, by omega⟩), ha]; simp
            have e1 : ξ ⟨1, by omega⟩ = 1 := by
              rw [← ZMod.natCast_zmod_val (ξ ⟨1, by omega⟩), hb]; simp
            exact ⟨e0.trans e1.symm, Or.inl e0⟩
          · have e0 : ξ ⟨0, by omega⟩ = 3 := by
              rw [← ZMod.natCast_zmod_val (ξ ⟨0, by omega⟩), ha]; simp
            have e1 : ξ ⟨1, by omega⟩ = 3 := by
              rw [← ZMod.natCast_zmod_val (ξ ⟨1, by omega⟩), hb]; simp
            exact ⟨e0.trans e1.symm, Or.inr e0⟩
        obtain ⟨heq1, hc1⟩ := hactive_odd ξ1 h1
        obtain ⟨heq2, hc2⟩ := hactive_odd ξ2 h2
        rw [hsum_m, hsum_m, ← heq1, ← heq2]
        have h2w : (2 : ZMod (2 * n)) * (toZ (word ⟨0, by omega⟩) + toZ (word ⟨1, by omega⟩)) = 0 := by
          have hp01 := hpar ⟨0, by omega⟩ ⟨1, by omega⟩
          have hdvd : (2 * n) ∣ (2 * ((word ⟨0, by omega⟩).val + (word ⟨1, by omega⟩).val)) := by
            have : 2 ∣ ((word ⟨0, by omega⟩).val + (word ⟨1, by omega⟩).val) := by omega
            rcases this with ⟨q, hq⟩
            exact ⟨q, by rw [hn2]; omega⟩
          have h0 : ((2 * ((word ⟨0, by omega⟩).val + (word ⟨1, by omega⟩).val) : Nat) : ZMod (2 * n)) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 hdvd
          push_cast at h0
          simpa [toZ] using h0
        rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2' <;> rw [h1', h2'] <;>
          first | rfl | linear_combination h2w | linear_combination -h2w
    · -- General case: ¬(n = 2 ∧ m = 2)
      constructor
      · intro hall i j
        by_cases hij : i = j
        · rw [hij]
        · -- Construct ξ1, ξ2 ∈ Active n with ξ1 i = ξ2 i + 1, ξ1 j = ξ2 j - 1, equal elsewhere
          have hpair_ex : ∃ ξ1 ξ2 : Fin m → ZMod (2 * n),
              ξ1 ∈ Active (n : ZMod (2 * n)) ∧ ξ2 ∈ Active (n : ZMod (2 * n)) ∧
              ξ1 i - ξ2 i = 1 ∧ ξ1 j - ξ2 j = -1 ∧ ∀ r : Fin m, r ≠ i → r ≠ j → ξ1 r = ξ2 r := by
            by_cases hodd : n % 2 = 1
            · let ξ1 : Fin m → ZMod (2 * n) := fun r =>
                if r = i then 1 else if r = j then ((n - 1 : Nat) : ZMod (2 * n)) else 0
              let ξ2 : Fin m → ZMod (2 * n) := fun r =>
                if r = j then (n : ZMod (2 * n)) else 0
              refine ⟨ξ1, ξ2, ?_, ?_, ?_, ?_, ?_⟩
              · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                  rw [ne_eq, chat_zero_iff n hn]; rintro ⟨h, _⟩; omega⟩
                rw [sum_eq_add_two i j hij]
                · simp only [ξ1, eq_self, ↓reduceIte, Ne.symm hij]
                  have : (1 : ZMod (2 * n)) + ((n - 1 : Nat) : ZMod (2 * n)) = ((1 + (n - 1) : Nat) : ZMod (2 * n)) := by
                    push_cast; rfl
                  rw [this, show 1 + (n - 1) = n by omega]
                · intro r hri hrj; simp [ξ1, hri, hrj]
              · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                  rw [ne_eq, chat_zero_iff n hn]; rintro ⟨h, _⟩; omega⟩
                rw [Finset.sum_eq_single j]
                · simp [ξ2]
                · intro r _ hrj; simp [ξ2, hrj]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [ξ1, ξ2, hij]
              · simp only [ξ1, ξ2, eq_self, Ne.symm hij, ↓reduceIte]
                have : (1 : ZMod (2 * n)) + ((n - 1 : Nat) : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
                  have h1 : (1 : ZMod (2 * n)) + ((n - 1 : Nat) : ZMod (2 * n)) = ((1 + (n - 1) : Nat) : ZMod (2 * n)) := by
                    push_cast; rfl
                  rw [h1, show 1 + (n - 1) = n by omega]
                linear_combination this
              · intro r hri hrj; simp [ξ1, ξ2, hri, hrj]
            · -- n is even, so n ≥ 2
              have heven : n % 2 = 0 := by omega
              by_cases hn4 : 4 ≤ n
              · let ξ1 : Fin m → ZMod (2 * n) := fun r =>
                  if r = i then 2 else if r = j then ((n - 2 : Nat) : ZMod (2 * n)) else 0
                let ξ2 : Fin m → ZMod (2 * n) := fun r =>
                  if r = i then 1 else if r = j then ((n - 1 : Nat) : ZMod (2 * n)) else 0
                refine ⟨ξ1, ξ2, ?_, ?_, ?_, ?_, ?_⟩
                · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                    rw [ne_eq, chat_zero_iff n hn]; rintro ⟨_, hv⟩
                    dsimp only [ξ1] at hv; split_ifs at hv
                    · have : (2 : ZMod (2 * n)).val = 2 := by
                        change ((2 : Nat) : ZMod (2 * n)).val = 2
                        exact zmod_val_of_lt 2 (by omega)
                      omega
                    · have : ((n - 2 : Nat) : ZMod (2 * n)).val = n - 2 :=
                        zmod_val_of_lt (n - 2) (by omega)
                      omega
                    · simp at hv⟩
                  rw [sum_eq_add_two i j hij]
                  · simp only [ξ1, eq_self, ↓reduceIte, Ne.symm hij]
                    have : (2 : ZMod (2 * n)) + ((n - 2 : Nat) : ZMod (2 * n)) = ((2 + (n - 2) : Nat) : ZMod (2 * n)) := by
                      push_cast; rfl
                    rw [this, show 2 + (n - 2) = n by omega]
                  · intro r hri hrj; simp [ξ1, hri, hrj]
                · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                    rw [ne_eq, chat_zero_iff n hn]; rintro ⟨_, hv⟩
                    dsimp only [ξ2] at hv; split_ifs at hv
                    · have : (1 : ZMod (2 * n)).val = 1 := by
                        change ((1 : Nat) : ZMod (2 * n)).val = 1
                        exact zmod_val_of_lt 1 (by omega)
                      omega
                    · have : ((n - 1 : Nat) : ZMod (2 * n)).val = n - 1 :=
                        zmod_val_of_lt (n - 1) (by omega)
                      omega
                    · simp at hv⟩
                  rw [sum_eq_add_two i j hij]
                  · simp only [ξ2, eq_self, ↓reduceIte, Ne.symm hij]
                    have : (1 : ZMod (2 * n)) + ((n - 1 : Nat) : ZMod (2 * n)) = ((1 + (n - 1) : Nat) : ZMod (2 * n)) := by
                      push_cast; rfl
                    rw [this, show 1 + (n - 1) = n by omega]
                  · intro r hri hrj; simp [ξ2, hri, hrj]
                · simp [ξ1, ξ2]; norm_num
                · simp only [ξ1, ξ2, eq_self, Ne.symm hij, ↓reduceIte]
                  have : ((n - 2 : Nat) : ZMod (2 * n)) + 1 = ((n - 1 : Nat) : ZMod (2 * n)) := by
                    have h1 : ((n - 2 : Nat) : ZMod (2 * n)) + 1 = ((n - 2 + 1 : Nat) : ZMod (2 * n)) := by
                      push_cast; rfl
                    rw [h1, show n - 2 + 1 = n - 1 by omega]
                  linear_combination this
                · intro r hri hrj; simp [ξ1, ξ2, hri, hrj]
              · -- n = 2 and m ≥ 3
                have hn2 : n = 2 := by omega
                have hm3 : 3 ≤ m := by omega
                have hk_ex : ∃ r0 : Fin m, r0 ≠ i ∧ r0 ≠ j := by
                  have hcard : (Finset.univ.erase i |>.erase j).card ≥ 1 := by
                    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩
                    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i),
                        Finset.card_univ, Fintype.card_fin]
                    omega
                  obtain ⟨r0, hr0⟩ := Finset.card_pos.1 hcard
                  rw [Finset.mem_erase, Finset.mem_erase] at hr0
                  exact ⟨r0, hr0.2.1, hr0.1⟩
                obtain ⟨r0, hr0i, hr0j⟩ := hk_ex
                let ξ1 : Fin m → ZMod (2 * n) := fun r => if r = i ∨ r = r0 then 1 else 0
                let ξ2 : Fin m → ZMod (2 * n) := fun r => if r = j ∨ r = r0 then 1 else 0
                refine ⟨ξ1, ξ2, ?_, ?_, ?_, ?_, ?_⟩
                · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                    rw [ne_eq, chat_zero_iff n hn]; rintro ⟨_, hv⟩
                    dsimp only [ξ1] at hv; split_ifs at hv
                    · have : (1 : ZMod (2 * n)).val = 1 := by
                        change ((1 : Nat) : ZMod (2 * n)).val = 1
                        exact zmod_val_of_lt 1 (by omega)
                      omega
                    · simp at hv⟩
                  rw [sum_eq_add_two i r0 (Ne.symm hr0i)]
                  · simp only [ξ1, eq_self, true_or, or_true, ↓reduceIte]
                    have h11 : (1 : ZMod (2 * n)) + 1 = ((2 : Nat) : ZMod (2 * n)) := by push_cast; norm_num
                    rw [h11]
                    exact congrArg (Nat.cast : Nat → ZMod (2 * n)) hn2.symm
                  · intro r hri hrr; simp [ξ1, hri, hrr]
                · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun r => by
                    rw [ne_eq, chat_zero_iff n hn]; rintro ⟨_, hv⟩
                    dsimp only [ξ2] at hv; split_ifs at hv
                    · have : (1 : ZMod (2 * n)).val = 1 := by
                        change ((1 : Nat) : ZMod (2 * n)).val = 1
                        exact zmod_val_of_lt 1 (by omega)
                      omega
                    · simp at hv⟩
                  rw [sum_eq_add_two j r0 (Ne.symm hr0j)]
                  · simp only [ξ2, eq_self, true_or, or_true, ↓reduceIte]
                    have h11 : (1 : ZMod (2 * n)) + 1 = ((2 : Nat) : ZMod (2 * n)) := by push_cast; norm_num
                    rw [h11]
                    exact congrArg (Nat.cast : Nat → ZMod (2 * n)) hn2.symm
                  · intro r hrj hrr; simp [ξ2, hrj, hrr]
                · simp [ξ1, ξ2, hij, Ne.symm hr0i]
                · simp [ξ1, ξ2, Ne.symm hij, Ne.symm hr0j]
                · intro r hri hrj; simp [ξ1, ξ2, hri, hrj]
          obtain ⟨ξ1, ξ2, h1, h2, hdi, hdj, hrest⟩ := hpair_ex
          have heq := hall ξ1 h1 ξ2 h2
          have hsub0 : ∑ r : Fin m, (ξ1 r - ξ2 r) * toZ (word r) = 0 := by
            have : ∑ r : Fin m, (ξ1 r - ξ2 r) * toZ (word r) =
                (∑ r : Fin m, ξ1 r * toZ (word r)) - (∑ r : Fin m, ξ2 r * toZ (word r)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro r _; ring
            rw [this, heq, sub_self]
          rw [sum_eq_add_two i j hij] at hsub0
          · rw [hdi, hdj] at hsub0
            have hz : toZ (word i) = toZ (word j) := by linear_combination hsub0
            exact eZ.injective hz
          · intro r hri hrj; rw [hrest r hri hrj, sub_self, zero_mul]
      · exact hconst_word


-- Section 5: Polynomial engine
private lemma poly_sum_coeff {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) (k : Nat) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_eval_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma poly_eval_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    P.eval 0 = P.coeff 0 := by
  exact Polynomial.coeff_zero_eq_eval_zero P |>.symm

private lemma poly_coeff_mul_X_ite {R : Type*} [CommRing R] (P : Polynomial R) (k : Nat) :
    (P * X).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [Polynomial.coeff_mul_X]

private lemma poly_coeff_comp_neg_X (P : Polynomial ℝ) (k : Nat) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hpow : (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [show (-X : Polynomial ℝ) = C (-1 : ℝ) * X by simp, mul_pow, ← map_pow]
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs with hkn
    · subst hkn; ring
    · ring

private lemma sum_range_two_mul {R : Type*} [AddCommMonoid R] (f : Nat → R) (m : Nat) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private lemma natDegree_one_add_C_mul_X (r : ℝ) (hr : r ≠ 0) :
    (1 + C r * X : Polynomial ℝ).natDegree = 1 := by
  have hle : (1 + C r * X : Polynomial ℝ).natDegree ≤ 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    rw [if_neg (by omega), if_neg (by omega)]; ring
  have hge : 1 ≤ (1 + C r * X : Polynomial ℝ).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    simpa using hr
  omega


private def Pn (n : Nat) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * ((X ^ 2 + X + 1) ^ (3 * n) - (X ^ 2 - X + 1) ^ (3 * n))

private def Qn (n : Nat) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (3 * n), C ((Pn n).coeff (2 * j + 1)) * X ^ j

private def Cn (n : Nat) : Polynomial ℝ :=
  ∑ r ∈ Finset.range n, C (stripCount n r : ℝ) * X ^ r

private lemma quad_pow_palindromic (c : ℝ) (m : Nat) :
    (∀ j > 2 * m, ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ m).coeff j = 0) ∧
    (∀ j ≤ 2 * m, ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ m).coeff (2 * m - j) =
      ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ m).coeff j) := by
  induction m with
  | zero =>
    constructor
    · intro j hj; simp [Polynomial.coeff_one, show j ≠ 0 by omega]
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simp
  | succ m ih =>
    obtain ⟨hhi, hpal⟩ := ih
    set P : Polynomial ℝ := (X ^ 2 + C c * X + 1) ^ m
    have hstep : (X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ (m + 1) =
        P * X ^ 2 + C c * (P * X) + P := by
      rw [pow_succ]; ring
    have hcoeff : ∀ k : Nat, ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ (m + 1)).coeff k =
        (if 2 ≤ k then P.coeff (k - 2) else 0) +
        c * (if 1 ≤ k then P.coeff (k - 1) else 0) + P.coeff k := by
      intro k
      rw [hstep, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow', poly_coeff_mul_X_ite]
    constructor
    · intro j hj
      rw [hcoeff j]
      have h1 : (if 2 ≤ j then P.coeff (j - 2) else 0) = 0 := by
        split_ifs with h
        · exact hhi (j - 2) (by omega)
        · rfl
      have h2 : (if 1 ≤ j then P.coeff (j - 1) else 0) = 0 := by
        split_ifs with h
        · exact hhi (j - 1) (by omega)
        · rfl
      have h3 : P.coeff j = 0 := hhi j (by omega)
      rw [h1, h2, h3]; ring
    · intro j hj
      rw [hcoeff (2 * (m + 1) - j), hcoeff j]
      have hA : (if 2 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 2) else 0) = P.coeff j := by
        by_cases h : j ≤ 2 * m
        · rw [if_pos (by omega)]
          have heq : 2 * (m + 1) - j - 2 = 2 * m - j := by omega
          rw [heq, hpal j h]
        · rw [if_neg (by omega), hhi j (by omega)]
      have hB : (if 1 ≤ 2 * (m + 1) - j then P.coeff (2 * (m + 1) - j - 1) else 0) =
          (if 1 ≤ j then P.coeff (j - 1) else 0) := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [if_pos (by omega), if_neg (by omega)]
          exact hhi (2 * (m + 1) - 0 - 1) (by omega)
        · by_cases hjtop : j = 2 * (m + 1)
          · subst hjtop
            rw [if_neg (by omega), if_pos (by omega)]
            exact (hhi (2 * (m + 1) - 1) (by omega)).symm
          · rw [if_pos (by omega), if_pos (by omega)]
            have heq : 2 * (m + 1) - j - 1 = 2 * m - (j - 1) := by omega
            rw [heq, hpal (j - 1) (by omega)]
      have hC : P.coeff (2 * (m + 1) - j) = (if 2 ≤ j then P.coeff (j - 2) else 0) := by
        by_cases h : 2 ≤ j
        · rw [if_pos h]
          have heq : 2 * (m + 1) - j = 2 * m - (j - 2) := by omega
          rw [heq, hpal (j - 2) (by omega)]
        · rw [if_neg h]
          exact hhi (2 * (m + 1) - j) (by omega)
      rw [hA, hB, hC]; ring

private lemma quad_pow_coeff_zero_one (c : ℝ) (m : Nat) :
    ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ m).coeff 0 = 1 ∧
    ((X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ m).coeff 1 = (m : ℝ) * c := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    obtain ⟨h0, h1⟩ := ih
    set P : Polynomial ℝ := (X ^ 2 + C c * X + 1) ^ m
    have hstep : (X ^ 2 + C c * X + 1 : Polynomial ℝ) ^ (m + 1) =
        P * X ^ 2 + C c * (P * X) + P := by
      rw [pow_succ]; ring
    constructor
    · rw [hstep, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow', poly_coeff_mul_X_ite]
      simp [h0]
    · rw [hstep, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow', poly_coeff_mul_X_ite]
      simp [h0, h1]; ring

private lemma Pn_coeff_props (n : Nat) :
    (∀ j ≥ 6 * n, (Pn n).coeff j = 0) ∧
    (∀ j, (Pn n).coeff (2 * j) = 0) ∧
    (∀ j ≤ 6 * n, (Pn n).coeff (6 * n - j) = (Pn n).coeff j) ∧
    (Pn n).coeff 1 = (3 * n : ℝ) := by
  have hp1 : (X ^ 2 + X + 1 : Polynomial ℝ) = X ^ 2 + C (1 : ℝ) * X + 1 := by simp
  have hm1 : (X ^ 2 - X + 1 : Polynomial ℝ) = X ^ 2 + C (-1 : ℝ) * X + 1 := by
    simp [sub_eq_add_neg]
  have hpal1 := quad_pow_palindromic (1 : ℝ) (3 * n)
  have hpalm := quad_pow_palindromic (-1 : ℝ) (3 * n)
  have h01_1 := quad_pow_coeff_zero_one (1 : ℝ) (3 * n)
  have h01_m := quad_pow_coeff_zero_one (-1 : ℝ) (3 * n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold Pn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hp1, hm1]
    by_cases hgt : j > 2 * (3 * n)
    · rw [hpal1.1 j hgt, hpalm.1 j hgt]; ring
    · have hjeq : j = 2 * (3 * n) := by omega
      subst hjeq
      have h1 := hpal1.2 0 (by omega)
      have hm := hpalm.2 0 (by omega)
      simp only [Nat.sub_zero] at h1 hm
      rw [h1, hm, h01_1.1, h01_m.1]; ring
  · intro j
    have hcomp : (Pn n).comp (-X) = -(Pn n) := by
      unfold Pn
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
        Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      have hsq : (-X : Polynomial ℝ) ^ 2 = X ^ 2 := by ring
      rw [hsq]
      ring
    have h1 := congrArg (fun P : Polynomial ℝ => P.coeff (2 * j)) hcomp
    rw [poly_coeff_comp_neg_X, Polynomial.coeff_neg] at h1
    have hev : (-1 : ℝ) ^ (2 * j) = 1 := by simp [pow_mul]
    rw [hev, one_mul] at h1
    linarith
  · intro j hj
    unfold Pn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      hp1, hm1]
    have heq : 6 * n - j = 2 * (3 * n) - j := by omega
    rw [heq, hpal1.2 j (by omega), hpalm.2 j (by omega)]
  · unfold Pn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hp1, hm1, h01_1.2, h01_m.2]
    push_cast; ring

private lemma eval_map_ofReal (P : Polynomial ℝ) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((P.eval r : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma eval_map_conj (P : Polynomial ℝ) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ ((P.map (algebraMap ℝ ℂ)).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma Pn_eval_eq_X_mul_Qn (n : Nat) (z : ℂ) :
    ((Pn n).map (algebraMap ℝ ℂ)).eval z = z * ((Qn n).map (algebraMap ℝ ℂ)).eval (z ^ 2) := by
  have hprops := Pn_coeff_props n
  have hPn_sum : Pn n = ∑ k ∈ Finset.range (6 * n), C ((Pn n).coeff k) * X ^ k := by
    ext k
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (6 * n)) k]
    split_ifs with hk
    · rfl
    · exact hprops.1 k (by simp at hk; omega)
  have hsplit : (∑ k ∈ Finset.range (6 * n), (((Pn n).coeff k : ℝ) : ℂ) * z ^ k) =
      ∑ j ∈ Finset.range (3 * n), (((Pn n).coeff (2 * j + 1) : ℝ) : ℂ) * z ^ (2 * j + 1) := by
    have h2 : 6 * n = 2 * (3 * n) := by ring
    rw [h2, sum_range_two_mul]
    simp only [hprops.2, Complex.ofReal_zero, zero_mul, zero_add]
  have hLHS : ((Pn n).map (algebraMap ℝ ℂ)).eval z =
      ∑ k ∈ Finset.range (6 * n), (((Pn n).coeff k : ℝ) : ℂ) * z ^ k := by
    conv_lhs => rw [hPn_sum]
    rw [Polynomial.map_sum, poly_eval_sum]
    apply Finset.sum_congr rfl; intro k _; simp
  have hRHS : ((Qn n).map (algebraMap ℝ ℂ)).eval (z ^ 2) =
      ∑ j ∈ Finset.range (3 * n), (((Pn n).coeff (2 * j + 1) : ℝ) : ℂ) * (z ^ 2) ^ j := by
    unfold Qn
    rw [Polynomial.map_sum, poly_eval_sum]
    apply Finset.sum_congr rfl; intro j _; simp
  rw [hLHS, hsplit, hRHS, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [pow_succ, pow_mul]; ring

private lemma poly_eq_of_eval_ne_zero (P Q : Polynomial ℂ)
    (h : ∀ z : ℂ, z ≠ 0 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hd : P - Q ≠ 0 := sub_ne_zero.2 hne
  let S : Finset ℂ := (Finset.range ((P - Q).roots.card + 1)).image (fun k : Nat => ((k + 1 : Nat) : ℂ))
  have hScard : S.card = (P - Q).roots.card + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have : (a + 1 : Nat) = b + 1 := Nat.cast_injective hab
      omega
  have hsub : S ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hd, Polynomial.IsRoot.def, Polynomial.eval_sub]
    simp only [S, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨k, _, rfl⟩
    have hnz : ((k + 1 : Nat) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [h _ hnz, sub_self]
  have hle : S.card ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  omega

private lemma Qn_coeff_stripCount (n : Nat) (hn : 1 ≤ n) (r : Nat) (hr : r < n) :
    (Qn n).coeff (3 * r + 1) = (stripCount n r : ℝ) := by
  let Qpoly : Polynomial ℂ :=
    ∑ g : StripStart (3 * n),
      if step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1
      then X ^ ((stripDeltaF (3 * n) g.val + (3 * (n : Int) - 1)).toNat) else 0
  have hagree : ∀ z : ℂ, z ≠ 0 → Qpoly.eval z = ((Pn n).map (algebraMap ℝ ℂ)).eval z := by
    intro z hz
    have hPQ := (PQ_sum_closed (3 * n) z hz).2
    have hQpoly : Qpoly.eval z = z ^ (3 * n - 1) * Q_sum (3 * n) z := by
      unfold Qpoly Q_sum
      rw [poly_eval_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _
      split_ifs with hst
      · rw [Polynomial.eval_pow, Polynomial.eval_X]
        have hp := stripStart_props g
        dsimp only at hp
        rw [hst] at hp
        have hlo : 1 ≤ stripDeltaF (3 * n) g.val + (3 * (n : Int) - 1) := by
          have := hp.2.2.2.2.1; push_cast at this; omega
        have hcast : (((stripDeltaF (3 * n) g.val + (3 * (n : Int) - 1)).toNat : Nat) : Int) =
            stripDeltaF (3 * n) g.val + ((3 * n - 1 : Nat) : Int) := by omega
        rw [← zpow_natCast, hcast, zpow_add₀ hz, zpow_natCast, mul_comm]
      · simp
    rw [hQpoly, hPQ]
    unfold Pn
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 : z * (z + z⁻¹ + 1) = z ^ 2 + z + 1 := by field_simp [hz]; ring
    have h2 : z * (z + z⁻¹ - 1) = z ^ 2 - z + 1 := by field_simp [hz]; ring
    have hpow1 : z ^ (3 * n) * (z + z⁻¹ + 1) ^ (3 * n) = (z ^ 2 + z + 1) ^ (3 * n) := by
      rw [← mul_pow, h1]
    have hpow2 : z ^ (3 * n) * (z + z⁻¹ - 1) ^ (3 * n) = (z ^ 2 - z + 1) ^ (3 * n) := by
      rw [← mul_pow, h2]
    have hzn : z ^ (3 * n - 1) * z = z ^ (3 * n) := by
      rw [← pow_succ]; congr 1; omega
    have hdiv : (algebraMap ℝ ℂ) (1 / 2 : ℝ) = (2 : ℂ)⁻¹ := by simp
    rw [hdiv]
    calc
      z ^ (3 * n - 1) * (z * ((z + z⁻¹ + 1) ^ (3 * n) - (z + z⁻¹ - 1) ^ (3 * n)) / 2)
          = (2 : ℂ)⁻¹ * (z ^ (3 * n - 1) * z * (z + z⁻¹ + 1) ^ (3 * n) -
              z ^ (3 * n - 1) * z * (z + z⁻¹ - 1) ^ (3 * n)) := by ring
      _ = (2 : ℂ)⁻¹ * ((z ^ 2 + z + 1) ^ (3 * n) - (z ^ 2 - z + 1) ^ (3 * n)) := by
            rw [hzn, hpow1, hpow2]
  have hpeq : Qpoly = (Pn n).map (algebraMap ℝ ℂ) := poly_eq_of_eval_ne_zero _ _ hagree
  have hcoeff := congrArg (fun P : Polynomial ℂ => P.coeff (6 * r + 3)) hpeq
  rw [Polynomial.coeff_map] at hcoeff
  have hQn_coeff : (Qn n).coeff (3 * r + 1) = (Pn n).coeff (6 * r + 3) := by
    unfold Qn
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (3 * n)) (3 * r + 1)]
    rw [if_pos (Finset.mem_range.2 (by omega))]
    congr 1; omega
  have hQpoly_coeff : Qpoly.coeff (6 * r + 3) = (stripCount n r : ℂ) := by
    unfold Qpoly
    rw [poly_sum_coeff]
    have hterm : ∀ g : StripStart (3 * n),
        (if step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1
          then (X : Polynomial ℂ) ^ ((stripDeltaF (3 * n) g.val + (3 * (n : Int) - 1)).toNat) else 0).coeff (6 * r + 3) =
        if (g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1) ∧
            stripDeltaF (3 * n) g.val = -(3 * (n : Int)) + 4 + 6 * (r : Int)
        then (1 : ℂ) else 0 := by
      intro g
      by_cases hst : step3 (g.val 1 (Fin.last (3 * n))) (g.val 0 (Fin.last (3 * n))) = -1
      · by_cases hgood : (g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1) ∧
            stripDeltaF (3 * n) g.val = -(3 * (n : Int)) + 4 + 6 * (r : Int)
        · rw [if_pos hst, if_pos hgood, Polynomial.coeff_X_pow]
          have hcalc : -(3 * (n : Int)) + 4 + 6 * (r : Int) + (3 * (n : Int) - 1) =
              ((6 * r + 3 : Nat) : Int) := by push_cast; ring
          rw [hgood.2, hcalc, Int.toNat_natCast, if_pos rfl]
        · simp only [hst, hgood, ↓reduceIte, Polynomial.coeff_X_pow]
          split_ifs with heq
          · exfalso; apply hgood
            have hp := stripStart_props g; dsimp only at hp; rw [hst] at hp
            have hlo : 1 ≤ stripDeltaF (3 * n) g.val + (3 * (n : Int) - 1) := by
              have := hp.2.2.2.2.1; push_cast at this; omega
            have hdel : stripDeltaF (3 * n) g.val = -(3 * (n : Int)) + 4 + 6 * (r : Int) := by omega
            exact ⟨(stripGood_iff_mod3 n g).2 ⟨hst, by omega⟩, hdel⟩
          · rfl
      · by_cases hgood : (g.val 0 (Fin.last (3 * n)) = 0 ∧ g.val 1 (Fin.last (3 * n)) = 1) ∧
            stripDeltaF (3 * n) g.val = -(3 * (n : Int)) + 4 + 6 * (r : Int)
        · exfalso
          exact hst ((stripGood_iff_mod3 n g).1 hgood.1).1
        · simp only [hst, hgood, ↓reduceIte, Polynomial.coeff_zero]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    unfold stripCount
    refine Finset.card_bij (fun g hg => ⟨g, (Finset.mem_filter.1 hg).2.1⟩) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg.2
    · intro g1 _ g2 _ h
      exact congrArg Subtype.val h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨g.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, g.property, hg⟩, rfl⟩
  rw [hQpoly_coeff] at hcoeff
  have hreal := congrArg Complex.re hcoeff
  change ((stripCount n r : ℂ)).re = (((Pn n).coeff (6 * r + 3) : ℝ) : ℂ).re at hreal
  simp only [Complex.natCast_re, Complex.ofReal_re] at hreal
  rw [hQn_coeff, ← hreal]

private lemma stripCount_symm (n : Nat) (hn : 1 ≤ n) (r : Nat) (hr : r < n) :
    stripCount n (n - 1 - r) = stripCount n r := by
  have h1 := Qn_coeff_stripCount n hn r hr
  have h2 := Qn_coeff_stripCount n hn (n - 1 - r) (by omega)
  have hq : ∀ s < n, (Qn n).coeff (3 * s + 1) = (Pn n).coeff (6 * s + 3) := by
    intro s hs
    unfold Qn
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (3 * n)) (3 * s + 1)]
    rw [if_pos (Finset.mem_range.2 (by omega))]
    congr 1; omega
  rw [hq r hr] at h1
  rw [hq (n - 1 - r) (by omega)] at h2
  have hpal := (Pn_coeff_props n).2.2.1 (6 * r + 3) (by omega)
  have heq : 6 * (n - 1 - r) + 3 = 6 * n - (6 * r + 3) := by omega
  rw [heq, hpal] at h2
  have hR : (stripCount n (n - 1 - r) : ℝ) = (stripCount n r : ℝ) := by linarith
  exact Nat.cast_injective hR

private lemma Qn_neg_roots (n : Nat) (hn : 1 ≤ n) (t : ℂ)
    (ht : ((Qn n).map (algebraMap ℝ ℂ)).eval t = 0) :
    t.im = 0 ∧ t.re < 0 := by
  have ht0 : t ≠ 0 := by
    intro h0; subst h0
    have hev : ((Qn n).map (algebraMap ℝ ℂ)).eval 0 = ((3 * n : ℝ) : ℂ) := by
      have h0c : ((Qn n).map (algebraMap ℝ ℂ)).eval 0 = ((Qn n).coeff 0 : ℂ) := by
        rw [poly_eval_zero, Polynomial.coeff_map]; rfl
      rw [h0c]
      have hq0 : (Qn n).coeff 0 = (Pn n).coeff 1 := by
        unfold Qn
        rw [poly_sum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range (3 * n)) 0]
        rw [if_pos (Finset.mem_range.2 (by omega))]
      rw [hq0, (Pn_coeff_props n).2.2.2]
    rw [hev] at ht
    have : (3 * n : ℝ) = 0 := Complex.ofReal_eq_zero.1 ht
    have : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    linarith
  have hsq_deg : (X ^ 2 - C t : Polynomial ℂ).degree ≠ 0 := by
    intro h
    have hnd : (X ^ 2 - C t : Polynomial ℂ).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some (show (X ^ 2 - C t : Polynomial ℂ).degree = ↑(0 : Nat) from h)
    have hnd2 : (X ^ 2 - C t : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ 2 - C t : Polynomial ℂ) hsq_deg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  have hPn0 : ((Pn n).map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [Pn_eval_eq_X_mul_Qn, hz, ht, mul_zero]
  unfold Pn at hPn0
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hPn0
  have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hpow_eq : (z ^ 2 + z + 1) ^ (3 * n) = (z ^ 2 - z + 1) ^ (3 * n) := by
    rcases mul_eq_zero.1 hPn0 with h1 | h2
    · exact absurd h1 hhalf
    · exact sub_eq_zero.1 h2
  have hns_pow : (Complex.normSq (z ^ 2 + z + 1)) ^ (3 * n) =
      (Complex.normSq (z ^ 2 - z + 1)) ^ (3 * n) := by
    rw [← map_pow, ← map_pow, hpow_eq]
  have hns : Complex.normSq (z ^ 2 + z + 1) = Complex.normSq (z ^ 2 - z + 1) := by
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (show 3 * n ≠ 0 by omega)).1 hns_pow
  have hdiff : Complex.normSq (z ^ 2 + z + 1) - Complex.normSq (z ^ 2 - z + 1) =
      4 * z.re * (z.re ^ 2 + z.im ^ 2 + 1) := by
    simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im]
    ring
  have hre0 : z.re = 0 := by
    have h0 : 4 * z.re * (z.re ^ 2 + z.im ^ 2 + 1) = 0 := by linarith
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 + 1 := by nlinarith
    nlinarith
  have htim : t.im = 0 := by
    rw [← hz]; simp [pow_two, Complex.mul_im, hre0]
  have htre : t.re = -(z.im ^ 2) := by
    rw [← hz]; simp [pow_two, Complex.mul_re, hre0]
  have hzim : z.im ≠ 0 := by
    intro h0
    apply ht0
    apply Complex.ext
    · rw [htre, h0]; simp
    · rw [htim]; simp
  exact ⟨htim, by rw [htre]; nlinarith [sq_pos_of_ne_zero hzim]⟩


-- =====================================================================
-- Section 3: Root factorization and 3-section preservation of negative roots
-- =====================================================================

private lemma eval_list_prod {R : Type*} [CommRing R] (L : List (Polynomial R)) (z : R) :
    L.prod.eval z = (L.map (fun P => P.eval z)).prod := by
  induction L with
  | nil => simp
  | cons P L ih => simp [ih]

private lemma factor_complex (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ (c : ℂ) (L : List ℂ), c ≠ 0 ∧ (∀ r ∈ L, P.eval r = 0) ∧
      P = C c * (L.map (fun r => X - C r)).prod := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    refine ⟨P.coeff 0, [], ?_, fun _ h => by simp at h, ?_⟩
    · intro h0
      apply hP
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    · simp only [List.map_nil, List.prod_nil, mul_one]; exact Polynomial.eq_C_of_natDegree_eq_zero hn
  | succ d ih =>
    have hdeg : P.degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_of_degree_eq_some (show P.degree = ↑(0 : Nat) from h0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have hQ0 : Q ≠ 0 := by
      intro h0; subst h0; simp at hPQ; exact hP hPQ
    have hQdeg : Q.natDegree = d := by
      have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0
      rw [← hPQ, hn, Polynomial.natDegree_X_sub_C] at hmul
      omega
    obtain ⟨c, L, hc, hL, hQeq⟩ := ih Q hQ0 hQdeg
    refine ⟨c, r :: L, hc, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxL
      · exact hr
      · rw [hPQ, Polynomial.eval_mul, hL x hxL, mul_zero]
    · simp only [List.map_cons, List.prod_cons]
      rw [hPQ, hQeq]; ring

private lemma log_deriv_prod (c : ℂ) (hc : c ≠ 0) (L : List ℂ) (z : ℂ)
    (hz : ∀ r ∈ L, z ≠ r) :
    let P := C c * (L.map (fun r => X - C r)).prod
    P.eval z ≠ 0 ∧ (Polynomial.derivative P).eval z / P.eval z =
      (L.map (fun r => (z - r)⁻¹)).sum := by
  induction L with
  | nil =>
    simp [hc]
  | cons r L ih =>
    have hzL : ∀ r' ∈ L, z ≠ r' := fun r' hr' => hz r' (List.mem_cons_of_mem r hr')
    have hzr : z - r ≠ 0 := sub_ne_zero.2 (hz r (List.mem_cons_self))
    obtain ⟨hP0, hlog⟩ := ih hzL
    set Q : Polynomial ℂ := C c * (L.map (fun r => X - C r)).prod
    have hPeq : C c * ((r :: L).map (fun r => X - C r)).prod = (X - C r) * Q := by
      simp only [List.map_cons, List.prod_cons, Q]; ring
    have hev : ((X - C r) * Q).eval z = (z - r) * Q.eval z := by simp
    have hne : ((X - C r) * Q).eval z ≠ 0 := by
      rw [hev]; exact mul_ne_zero hzr hP0
    have hder : (Polynomial.derivative ((X - C r) * Q)).eval z =
        Q.eval z + (z - r) * (Polynomial.derivative Q).eval z := by
      rw [Polynomial.derivative_mul]
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    refine ⟨by rw [hPeq]; exact hne, ?_⟩
    rw [hPeq, hder, hev, List.map_cons, List.sum_cons, ← hlog]
    field_simp [hzr, hP0]

private lemma factor_neg_roots (P : Polynomial ℝ) (h0 : 0 < P.eval 0)
    (hroots : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) :
    ∃ L : List ℝ, L.length = P.natDegree ∧ (∀ r ∈ L, 0 < r) ∧
      P = C (P.eval 0) * (L.map (fun r => 1 + C r * X)).prod := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    refine ⟨[], rfl, fun _ h => by simp at h, ?_⟩
    have hPeq := Polynomial.eq_C_of_natDegree_eq_zero hn
    have h0eq : P.eval 0 = P.coeff 0 := by rw [poly_eval_zero]
    rw [h0eq]; simpa using hPeq
  | succ d ih =>
    have hdegC : (P.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      intro hdeg0
      have hnd : (P.map (algebraMap ℝ ℂ)).natDegree = 0 :=
        Polynomial.natDegree_eq_of_degree_eq_some (show (P.map (algebraMap ℝ ℂ)).degree = ↑(0 : Nat) from hdeg0)
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hnd
      omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℝ ℂ)) hdegC
    obtain ⟨hzim, hzre⟩ := hroots z hz
    set s : ℝ := -z.re
    have hs : 0 < s := by dsimp only [s]; linarith
    have hz_eq : z = ((-s : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [s]
      · simp [hzim]
    have hrootR : P.IsRoot (-s) := by
      rw [Polynomial.IsRoot.def]
      have h1 := hz
      rw [Polynomial.IsRoot.def, hz_eq, eval_map_ofReal] at h1
      exact Complex.ofReal_eq_zero.1 h1
    obtain ⟨Q0, hPQ0⟩ := Polynomial.dvd_iff_isRoot.2 hrootR
    set Q : Polynomial ℝ := C s * Q0
    have hPQ : P = (1 + C s⁻¹ * X) * Q := by
      have hlin : (X - C (-s) : Polynomial ℝ) = (1 + C s⁻¹ * X) * C s := by
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ (ne_of_gt hs)
        calc
          X - C (-s) = C s + C (s⁻¹ * s) * X := by rw [hss]; simp [sub_eq_add_neg]; ring
          _ = (1 + C s⁻¹ * X) * C s := by rw [map_mul]; ring
      rw [hPQ0, hlin]; dsimp only [Q]; ring
    have hQ0val : Q.eval 0 = P.eval 0 := by
      have := congrArg (fun F : Polynomial ℝ => F.eval 0) hPQ
      simp at this; exact this.symm
    have hQne : Q ≠ 0 := by
      intro h0'; rw [h0', Polynomial.eval_zero] at hQ0val; linarith
    have hlin_deg : (1 + C s⁻¹ * X : Polynomial ℝ).natDegree = 1 :=
      natDegree_one_add_C_mul_X s⁻¹ (inv_ne_zero (ne_of_gt hs))
    have hlin_ne : (1 + C s⁻¹ * X : Polynomial ℝ) ≠ 0 := by
      intro h0'; rw [h0', Polynomial.natDegree_zero] at hlin_deg; omega
    have hQdeg : Q.natDegree = d := by
      have hmul := Polynomial.natDegree_mul hlin_ne hQne
      rw [← hPQ, hn, hlin_deg] at hmul
      omega
    have hQroots : ∀ w : ℂ, (Q.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 ∧ w.re < 0 := by
      intro w hw
      apply hroots w
      rw [hPQ, Polynomial.map_mul, Polynomial.eval_mul, hw, mul_zero]
    obtain ⟨L, hLlen, hLpos, hQeq⟩ := ih Q (by linarith) hQroots hQdeg
    refine ⟨s⁻¹ :: L, by simp [hLlen, hn], ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hrL
      · exact inv_pos.2 hs
      · exact hLpos r hrL
    · simp only [List.map_cons, List.prod_cons]
      conv_lhs => rw [hPQ, hQeq, hQ0val]
      ring

private lemma list_prod_pos_coeffs (L : List ℝ) (hL : ∀ r ∈ L, 0 < r) :
    let P := (L.map (fun r => 1 + C r * X)).prod
    (∀ j ≤ L.length, 0 < P.coeff j) ∧ (∀ j > L.length, P.coeff j = 0) := by
  induction L with
  | nil =>
    constructor
    · intro j hj; simp at hj; subst hj; simp
    · intro j hj; simp [Polynomial.coeff_one, show j ≠ 0 by omega]
  | cons r L ih =>
    have hr : 0 < r := hL r (List.mem_cons_self)
    obtain ⟨hpos, hzero⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem r hx))
    set Q : Polynomial ℝ := (L.map (fun x => 1 + C x * X)).prod
    have hP : ((r :: L).map (fun x => 1 + C x * X)).prod = Q + C r * (X * Q) := by
      simp only [List.map_cons, List.prod_cons, Q]; ring
    have hcoeff : ∀ j, (((r :: L).map (fun x => 1 + C x * X)).prod).coeff j =
        Q.coeff j + r * (if 1 ≤ j then Q.coeff (j - 1) else 0) := by
      intro j
      rw [hP, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j => simp
    constructor
    · intro j hj
      rw [hcoeff j]
      simp only [List.length_cons] at hj
      by_cases hj0 : j = 0
      · subst hj0; simp [hpos 0 (by omega)]
      · rw [if_pos (by omega)]
        by_cases hjtop : j ≤ L.length
        · have h1 := hpos j hjtop
          have h2 := hpos (j - 1) (by omega)
          nlinarith
        · have h1 : Q.coeff j = 0 := hzero j (by omega)
          have h2 := hpos (j - 1) (by omega)
          rw [h1]; nlinarith
    · intro j hj
      rw [hcoeff j]
      simp only [List.length_cons] at hj
      rw [if_pos (by omega), hzero j (by omega), hzero (j - 1) (by omega)]; ring

-- 3-section construction and interlacing invariant
private def sec3 : List ℝ → Polynomial ℝ × Polynomial ℝ × Polynomial ℝ
  | [] => (1, 0, 0)
  | r :: L =>
    let (p0, p1, p2) := sec3 L
    (p0 + C r * X * p2, p1 + C r * p0, p2 + C r * p1)

private lemma sec3_coeffs (L : List ℝ) :
    let P := (L.map (fun r => 1 + C r * X)).prod
    let s := sec3 L
    ∀ k : Nat, s.1.coeff k = P.coeff (3 * k) ∧
      s.2.1.coeff k = P.coeff (3 * k + 1) ∧
      s.2.2.coeff k = P.coeff (3 * k + 2) := by
  induction L with
  | nil =>
    dsimp only; intro k
    simp only [List.map_nil, List.prod_nil, sec3, Polynomial.coeff_one, Polynomial.coeff_zero]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> first | rfl | omega
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
  | cons r L ih =>
    set P := (L.map (fun x => 1 + C x * X)).prod
    have hstep : ((r :: L).map (fun x => 1 + C x * X)).prod = P + C r * (X * P) := by
      simp only [List.map_cons, List.prod_cons, P]; ring
    have hPc : ∀ j : Nat, (((r :: L).map (fun x => 1 + C x * X)).prod).coeff j =
        P.coeff j + r * (if 1 ≤ j then P.coeff (j - 1) else 0) := by
      intro j
      rw [hstep, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j => simp
    dsimp only; intro k
    dsimp only [sec3]
    rw [hPc (3 * k), hPc (3 * k + 1), hPc (3 * k + 2)]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp [(ih 0).1]
      | succ k =>
        simp only [Polynomial.coeff_X_mul, show 1 ≤ 3 * (k + 1) by omega, ↓reduceIte]
        have h1 := (ih (k + 1)).1
        have h2 := (ih k).2.2
        have heq : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
        rw [h1, h2, heq]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, if_pos (by omega)]
      have h1 := (ih k).2.1
      have h2 := (ih k).1
      have heq : 3 * k + 1 - 1 = 3 * k := by omega
      rw [h1, h2, heq]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, if_pos (by omega)]
      have h1 := (ih k).2.2
      have h2 := (ih k).2.1
      have heq : 3 * k + 2 - 1 = 3 * k + 1 := by omega
      rw [h1, h2, heq]

private def imCross (a b : ℂ) : ℝ := a.im * b.re - a.re * b.im

private lemma sec3_imCross (L : List ℝ) (hL : ∀ r ∈ L, 0 < r) (u : ℂ) (hu : 0 < u.im) :
    let s := sec3 L
    let a0 := (s.1.map (algebraMap ℝ ℂ)).eval u
    let a1 := (s.2.1.map (algebraMap ℝ ℂ)).eval u
    let a2 := (s.2.2.map (algebraMap ℝ ℂ)).eval u
    0 ≤ imCross a0 a1 ∧
    0 ≤ imCross a1 a2 ∧
    0 ≤ imCross a0 a2 ∧
    0 ≤ imCross (u * a2) a0 ∧
    0 ≤ imCross (u * a1) a0 ∧
    0 ≤ imCross (u * a2) a1 ∧
    (2 ≤ L.length → 0 < imCross (u * a2) a0) ∧
    (3 ≤ L.length → 0 < imCross a0 a1) := by
  induction L with
  | nil =>
    simp only [sec3, Polynomial.map_one, Polynomial.map_zero, Polynomial.eval_one,
      Polynomial.eval_zero, mul_zero, imCross, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im, List.length_nil]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun h => by omega, fun h => by omega⟩
  | cons r L ih =>
    have hr : 0 < r := hL r (List.mem_cons_self)
    obtain ⟨h01, h12, h02, hu20, hu10, hu21, hstrict2, hstrict3⟩ :=
      ih (fun x hx => hL x (List.mem_cons_of_mem r hx))
    set a0 := ((sec3 L).1.map (algebraMap ℝ ℂ)).eval u
    set a1 := ((sec3 L).2.1.map (algebraMap ℝ ℂ)).eval u
    set a2 := ((sec3 L).2.2.map (algebraMap ℝ ℂ)).eval u
    set a0' := a0 + (r : ℂ) * u * a2
    set a1' := a1 + (r : ℂ) * a0
    set a2' := a2 + (r : ℂ) * a1
    have hev0 : (((sec3 (r :: L)).1).map (algebraMap ℝ ℂ)).eval u = a0' := by
      simp [sec3, a0', a0, a2]
    have hev1 : (((sec3 (r :: L)).2.1).map (algebraMap ℝ ℂ)).eval u = a1' := by
      simp [sec3, a1', a1, a0]
    have hev2 : (((sec3 (r :: L)).2.2).map (algebraMap ℝ ℂ)).eval u = a2' := by
      simp [sec3, a2', a2, a1]
    dsimp only; rw [hev0, hev1, hev2]
    have id01 : imCross a0' a1' =
        imCross a0 a1 + r * imCross (u * a2) a1 + r ^ 2 * imCross (u * a2) a0 := by
      simp only [imCross, a0', a1', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have id12 : imCross a1' a2' =
        imCross a1 a2 + r * imCross a0 a2 + r ^ 2 * imCross a0 a1 := by
      simp only [imCross, a1', a2', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have id02 : imCross a0' a2' =
        imCross a0 a2 + r * imCross a0 a1 + r * u.im * (a2.re ^ 2 + a2.im ^ 2) +
        r ^ 2 * imCross (u * a2) a1 := by
      simp only [imCross, a0', a2', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have idu20 : imCross (u * a2') a0' =
        imCross (u * a2) a0 + r * imCross (u * a1) a0 +
        r ^ 2 * (u.re ^ 2 + u.im ^ 2) * imCross a1 a2 := by
      simp only [imCross, a0', a2', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have idu10 : imCross (u * a1') a0' =
        imCross (u * a1) a0 + r * (u.re ^ 2 + u.im ^ 2) * imCross a1 a2 +
        r * u.im * (a0.re ^ 2 + a0.im ^ 2) +
        r ^ 2 * (u.re ^ 2 + u.im ^ 2) * imCross a0 a2 := by
      simp only [imCross, a0', a1', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have idu21 : imCross (u * a2') a1' =
        imCross (u * a2) a1 + r * imCross (u * a2) a0 +
        r * u.im * (a1.re ^ 2 + a1.im ^ 2) +
        r ^ 2 * imCross (u * a1) a0 := by
      simp only [imCross, a1', a2', Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hnn01 : 0 ≤ imCross a0' a1' := by rw [id01]; positivity
    have hnn12 : 0 ≤ imCross a1' a2' := by rw [id12]; positivity
    have hnn02 : 0 ≤ imCross a0' a2' := by rw [id02]; positivity
    have hnnu20 : 0 ≤ imCross (u * a2') a0' := by rw [idu20]; positivity
    have hnnu10 : 0 ≤ imCross (u * a1') a0' := by rw [idu10]; positivity
    have hnnu21 : 0 ≤ imCross (u * a2') a1' := by rw [idu21]; positivity
    refine ⟨hnn01, hnn12, hnn02, hnnu20, hnnu10, hnnu21, ?_, ?_⟩
    · intro hlen
      simp only [List.length_cons] at hlen
      by_cases hL2 : 2 ≤ L.length
      · have hs := hstrict2 hL2
        rw [idu20]; positivity
      · have hL1 : L.length = 1 := by omega
        rcases L with _ | ⟨r1, L'⟩
        · simp at hL1
        · cases L' with
          | nil =>
            have hr1 : 0 < r1 := hL r1 (List.mem_cons_of_mem r (List.mem_cons_self))
            have ha0 : a0 = 1 := by simp [a0, sec3]
            have ha1 : a1 = (r1 : ℂ) := by simp [a1, sec3]
            have ha2 : a2 = 0 := by simp [a2, sec3]
            have hval : imCross (u * a2') a0' = r * r1 * u.im := by
              simp only [imCross, a0', a2', ha0, ha1, ha2, Complex.add_re, Complex.add_im,
                Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
              ring
            rw [hval]; positivity
          | cons _ _ => simp at hL1
    · intro hlen
      simp only [List.length_cons] at hlen
      have hs := hstrict2 (by omega)
      rw [id01]; nlinarith [sq_pos_of_pos hr]

private lemma Cn_props (n : Nat) (hn : 2 ≤ n) :
    (Cn n).natDegree = n - 1 ∧
    0 < (Cn n).eval 0 ∧
    (∀ r, 0 ≤ (Cn n).coeff r) ∧
    (∀ u : ℂ, ((Cn n).map (algebraMap ℝ ℂ)).eval u = 0 → u.im = 0 ∧ u.re < 0) := by
  have hQ0 : 0 < (Qn n).eval 0 := by
    rw [poly_eval_zero]
    have hq0 : (Qn n).coeff 0 = (Pn n).coeff 1 := by
      unfold Qn
      rw [poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (3 * n)) 0, if_pos (Finset.mem_range.2 (by omega))]
    rw [hq0, (Pn_coeff_props n).2.2.2]
    positivity
  have hQdeg : (Qn n).natDegree = 3 * n - 1 := by
    have htop : (Qn n).coeff (3 * n - 1) = (3 * n : ℝ) := by
      unfold Qn
      rw [poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (3 * n)) (3 * n - 1),
        if_pos (Finset.mem_range.2 (by omega))]
      have hpal := (Pn_coeff_props n).2.2.1 1 (by omega)
      have heq : 2 * (3 * n - 1) + 1 = 6 * n - 1 := by omega
      rw [heq, hpal, (Pn_coeff_props n).2.2.2]
    have hle : (Qn n).natDegree ≤ 3 * n - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
      unfold Qn
      rw [poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (3 * n)) m, if_neg (by simp; omega)]
    have hge : 3 * n - 1 ≤ (Qn n).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [htop]; positivity
    omega
  obtain ⟨L, hLlen, hLpos, hQfac⟩ := factor_neg_roots (Qn n) hQ0 (Qn_neg_roots n (by omega))
  set c0 := (Qn n).eval 0
  have hCn_eq : Cn n = C c0 * (sec3 L).2.1 := by
    ext r
    rw [Polynomial.coeff_C_mul, (sec3_coeffs L r).2.1]
    have hQr : (Qn n).coeff (3 * r + 1) = c0 * ((L.map (fun x => 1 + C x * X)).prod).coeff (3 * r + 1) := by
      conv_lhs => rw [hQfac]
      rw [Polynomial.coeff_C_mul]
    rw [← hQr]
    unfold Cn
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range n) r]
    split_ifs with hr
    · rw [Finset.mem_range] at hr
      exact (Qn_coeff_stripCount n (by omega) r hr).symm
    · rw [Finset.mem_range] at hr
      unfold Qn
      rw [poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (3 * n)) (3 * r + 1), if_neg (by simp; omega)]
  have hpos_all := list_prod_pos_coeffs L hLpos
  have hC0 : 0 < (Cn n).eval 0 := by
    rw [poly_eval_zero, hCn_eq, Polynomial.coeff_C_mul, (sec3_coeffs L 0).2.1]
    have h1 := hpos_all.1 1 (by omega)
    nlinarith
  have hCtop : 0 < (Cn n).coeff (n - 1) := by
    rw [hCn_eq, Polynomial.coeff_C_mul, (sec3_coeffs L (n - 1)).2.1]
    have h1 := hpos_all.1 (3 * (n - 1) + 1) (by omega)
    nlinarith
  have hCdeg : (Cn n).natDegree = n - 1 := by
    have hle : (Cn n).natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun r hr => ?_
      unfold Cn
      rw [poly_sum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range n) r, if_neg (by simp; omega)]
    have hge : n - 1 ≤ (Cn n).natDegree := Polynomial.le_natDegree_of_ne_zero (ne_of_gt hCtop)
    omega
  have hCnn : ∀ r, 0 ≤ (Cn n).coeff r := by
    intro r
    unfold Cn
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range n) r]
    split_ifs <;> positivity
  refine ⟨hCdeg, hC0, hCnn, ?_⟩
  intro u hu
  have him0 : u.im = 0 := by
    by_contra him
    have hpos_im : ∀ w : ℂ, 0 < w.im → ((Cn n).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
      intro w hw
      have hsc := (sec3_imCross L hLpos w hw).2.2.2.2.2.2.2 (by omega)
      intro hev0
      rw [hCn_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hev0
      have hc0ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hQ0)
      rcases mul_eq_zero.1 hev0 with h1 | h2
      · exact hc0ne h1
      · simp only [imCross, h2, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero] at hsc
        linarith
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hconj : ((Cn n).map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ u) = 0 := by
        rw [eval_map_conj, hu, map_zero]
      exact hpos_im (starRingEnd ℂ u) (by simp; linarith) hconj
    · exact hpos_im u hgt hu
  refine ⟨him0, ?_⟩
  by_contra hge
  push_neg at hge
  have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [him0])
  rw [hu_eq, eval_map_ofReal] at hu
  have hR : (Cn n).eval u.re = 0 := Complex.ofReal_eq_zero.1 hu
  have hval : (Cn n).eval u.re = ∑ r ∈ Finset.range n, (stripCount n r : ℝ) * u.re ^ r := by
    unfold Cn; rw [poly_eval_sum]; apply Finset.sum_congr rfl; intro r _; simp
  have hpos_sum : 0 < ∑ r ∈ Finset.range n, (stripCount n r : ℝ) * u.re ^ r := by
    have h0mem : (0 : Nat) ∈ Finset.range n := Finset.mem_range.2 (by omega)
    have h0term : 0 < (stripCount n 0 : ℝ) * u.re ^ 0 := by
      have hsc0 : (stripCount n 0 : ℝ) = (Cn n).eval 0 := by
        rw [poly_eval_zero]
        unfold Cn
        rw [poly_sum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range n) 0, if_pos h0mem]
      rw [pow_zero, mul_one, hsc0]; exact hC0
    have hall : ∀ r ∈ Finset.range n, 0 ≤ (stripCount n r : ℝ) * u.re ^ r := by
      intro r _; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hge r)
    exact lt_of_lt_of_le h0term (Finset.single_le_sum hall h0mem)
  linarith

-- =====================================================================
-- Section 4: Malo theorem (Hadamard product preserves negative real roots)
-- =====================================================================

private def applyDerivPoly {R : Type*} [CommRing R] (Q P : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (Q.natDegree + 1), C (Q.coeff k) * (Polynomial.derivative^[k] P)

private lemma applyDerivPoly_eq_sum {R : Type*} [CommRing R] (Q P : Polynomial R)
    (N : Nat) (hN : Q.natDegree < N) :
    applyDerivPoly Q P = ∑ k ∈ Finset.range N, C (Q.coeff k) * (Polynomial.derivative^[k] P) := by
  unfold applyDerivPoly
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]

private lemma applyDerivPoly_C {R : Type*} [CommRing R] (c : R) (P : Polynomial R) :
    applyDerivPoly (C c) P = C c * P := by
  unfold applyDerivPoly
  simp [Polynomial.natDegree_C]

private lemma applyDerivPoly_step {R : Type*} [CommRing R] (r : R) (Q P : Polynomial R) :
    applyDerivPoly ((1 + C r * X) * Q) P =
      applyDerivPoly Q P + C r * Polynomial.derivative (applyDerivPoly Q P) := by
  let N := Q.natDegree + 3
  have h1 : ((1 + C r * X) * Q).natDegree < N := by
    by_cases hQ : Q = 0
    · subst hQ; simp [N]
    · by_cases hL : (1 + C r * X : Polynomial R) = 0
      · rw [hL, zero_mul]; simp [N]
      · have hdeg := Polynomial.natDegree_mul_le (p := 1 + C r * X) (q := Q)
        have hlin : (1 + C r * X : Polynomial R).natDegree ≤ 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
          rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          rw [if_neg (by omega), if_neg (by omega)]; ring
        omega
  rw [applyDerivPoly_eq_sum ((1 + C r * X) * Q) P N h1]
  rw [applyDerivPoly_eq_sum Q P N (by omega)]
  have hmul_eq : (1 + C r * X) * Q = Q + C r * (X * Q) := by ring
  have hcoeff : ∀ k, ((1 + C r * X) * Q).coeff k =
      Q.coeff k + r * (if 1 ≤ k then Q.coeff (k - 1) else 0) := by
    intro k
    rw [hmul_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp
  have hder_sum : Polynomial.derivative (∑ k ∈ Finset.range N, C (Q.coeff k) * Polynomial.derivative^[k] P) =
      ∑ k ∈ Finset.range N, C (Q.coeff k) * Polynomial.derivative^[k + 1] P := by
    rw [map_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']
  rw [hder_sum, Finset.mul_sum]
  have hshift : (∑ k ∈ Finset.range N, C r * (C (Q.coeff k) * Polynomial.derivative^[k + 1] P)) =
      ∑ k ∈ Finset.range N, C (r * (if 1 ≤ k then Q.coeff (k - 1) else 0)) * Polynomial.derivative^[k] P := by
    have hNpos : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNpos, Finset.sum_range_succ]
    conv_rhs => rw [hNpos, Finset.sum_range_succ']
    have htop0 : Q.coeff (N - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [htop0, map_zero, zero_mul, mul_zero, add_zero]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, map_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro k _
    simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul, mul_assoc]
  rw [hshift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [hcoeff k, map_add, add_mul]

private lemma iter_deriv_X_pow {R : Type*} [CommRing R] (d k : Nat) (hk : k ≤ d) :
    Polynomial.derivative^[k] (X ^ d : Polynomial R) =
      C ((d.descFactorial k : Nat) : R) * X ^ (d - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hsub : d - k - 1 = d - (k + 1) := by omega
    rw [hsub, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, map_mul]
    ring

private lemma iter_deriv_eval_zero {R : Type*} [CommRing R] (P : Polynomial R) (k : Nat) :
    (Polynomial.derivative^[k] P).eval 0 = (k.factorial : R) * P.coeff k := by
  have hgen : ∀ (k j : Nat), (Polynomial.derivative^[k] P).coeff j =
      (((j + k).descFactorial k : Nat) : R) * P.coeff (j + k) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (j + 1)]
      have heq1 : j + 1 + k = j + (k + 1) := by omega
      have hdesc : (j + (k + 1)).descFactorial (k + 1) = (j + 1) * (j + 1 + k).descFactorial k := by
        have h1 : (j + (k + 1)).descFactorial (k + 1) =
            (j + 1) * (j + (k + 1)).descFactorial k := by
          rw [Nat.descFactorial_succ]; congr 1; omega
        rw [h1, heq1]
      rw [hdesc, heq1]; push_cast; ring
  rw [poly_eval_zero, hgen k 0, zero_add, Nat.descFactorial_self]

private lemma step_nonpos_roots (P : Polynomial ℝ) (hP : P ≠ 0)
    (hnn : ∀ k, 0 ≤ P.coeff k)
    (hroots : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re ≤ 0)
    (r : ℝ) (hr : 0 < r) :
    let Q := P + C r * Polynomial.derivative P
    Q ≠ 0 ∧ (∀ k, 0 ≤ Q.coeff k) ∧
    (∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re ≤ 0) := by
  let Q := P + C r * Polynomial.derivative P
  have hQnn : ∀ k, 0 ≤ Q.coeff k := by
    intro k
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    exact add_nonneg (hnn k) (mul_nonneg (le_of_lt hr) (mul_nonneg (hnn (k + 1)) (by positivity)))
  have hQne : Q ≠ 0 := by
    intro h0
    have hlead : Q.coeff P.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp only [Q] at hlead
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 1),
      zero_mul, mul_zero, add_zero] at hlead
    exact Polynomial.leadingCoeff_ne_zero.2 hP hlead
  refine ⟨hQne, hQnn, ?_⟩
  intro z hz
  have him0 : z.im = 0 := by
    by_contra him
    have hPC : P.map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0; exact hP (by simpa using h0)
    obtain ⟨c, L, hc, hLr, hPfac⟩ := factor_complex (P.map (algebraMap ℝ ℂ)) hPC
    have hz_not : ∀ w ∈ L, z ≠ w := by
      intro w hw hzw; subst hzw
      exact him (hroots z (hLr z hw)).1
    obtain ⟨hPz_ne, hlog⟩ := log_deriv_prod c hc L z hz_not
    rw [← hPfac] at hPz_ne hlog
    have hQz : (P.map (algebraMap ℝ ℂ)).eval z + (r : ℂ) * (Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval z = 0 := by
      simpa [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.derivative_map] using hz
    have hratio : (Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval z /
        (P.map (algebraMap ℝ ℂ)).eval z = -((r : ℂ)⁻¹) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
      rw [div_eq_iff hPz_ne]
      have h1 : (r : ℂ) * ((Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval z) =
          -((P.map (algebraMap ℝ ℂ)).eval z) := by linear_combination hQz
      calc
        (Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval z
            = (r : ℂ)⁻¹ * ((r : ℂ) * (Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval z) := by
                field_simp [hrC]
        _ = (r : ℂ)⁻¹ * -((P.map (algebraMap ℝ ℂ)).eval z) := by rw [h1]
        _ = -((r : ℂ)⁻¹) * (P.map (algebraMap ℝ ℂ)).eval z := by ring
    rw [hratio] at hlog
    have hsum_im : ((L.map (fun w => (z - w)⁻¹)).sum).im = 0 := by
      rw [← hlog]
      have : -((r : ℂ)⁻¹) = ((-r⁻¹ : ℝ) : ℂ) := by simp
      rw [this, Complex.ofReal_im]
    have hLne : L ≠ [] := by
      intro hnil; subst hnil; simp only [List.map_nil, List.sum_nil] at hlog
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
      exact inv_ne_zero hrC (neg_eq_zero.1 hlog)
    -- Every term (z - w)⁻¹ has imaginary part -z.im / normSq (z - w) of fixed strict sign
    have hterm_im : ∀ w ∈ L, ((z - w)⁻¹).im = -z.im / Complex.normSq (z - w) := by
      intro w hw
      have hwim := (hroots w (hLr w hw)).1
      rw [Complex.inv_im, Complex.sub_im, hwim, sub_zero]
    have hsum_eq : ((L.map (fun w => (z - w)⁻¹)).sum).im =
        (L.map (fun w => -z.im / Complex.normSq (z - w))).sum := by
      clear hsum_im hlog hPfac hPz_ne hQz hratio hLne
      induction L with
      | nil => simp
      | cons w L' ihL =>
        simp only [List.map_cons, List.sum_cons, Complex.add_im]
        rw [hterm_im w (List.mem_cons_self),
          ihL (fun x hx => hLr x (List.mem_cons_of_mem w hx))
            (fun x hx => hz_not x (List.mem_cons_of_mem w hx))
            (fun x hx => hterm_im x (List.mem_cons_of_mem w hx))]
    rw [hsum_eq] at hsum_im
    have hpos_den : ∀ w ∈ L, 0 < Complex.normSq (z - w) := fun w hw =>
      Complex.normSq_pos.2 (sub_ne_zero.2 (hz_not w hw))
    rcases lt_or_gt_of_ne him with hlt | hgt
    · -- All terms strictly positive
      have hpos_sum : 0 < (L.map (fun w => -z.im / Complex.normSq (z - w))).sum := by
        cases L with
        | nil => exact absurd rfl hLne
        | cons w L' =>
          simp only [List.map_cons, List.sum_cons]
          have hw0 : 0 < -z.im / Complex.normSq (z - w) :=
            div_pos (by linarith) (hpos_den w (List.mem_cons_self))
          have hrest : 0 ≤ (L'.map (fun x => -z.im / Complex.normSq (z - x))).sum :=
            List.sum_nonneg fun y hy => by
              rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
              exact le_of_lt (div_pos (by linarith) (hpos_den x (List.mem_cons_of_mem w hx)))
          linarith
      linarith
    · -- All terms strictly negative
      have hneg_sum : (L.map (fun w => -z.im / Complex.normSq (z - w))).sum < 0 := by
        cases L with
        | nil => exact absurd rfl hLne
        | cons w L' =>
          simp only [List.map_cons, List.sum_cons]
          have hw0 : -z.im / Complex.normSq (z - w) < 0 :=
            div_neg_of_neg_of_pos (by linarith) (hpos_den w (List.mem_cons_self))
          have hrest : (L'.map (fun x => -z.im / Complex.normSq (z - x))).sum ≤ 0 := by
            have : ∀ y ∈ L'.map (fun x => -z.im / Complex.normSq (z - x)), y ≤ 0 := by
              intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
              exact le_of_lt (div_neg_of_neg_of_pos (by linarith) (hpos_den x (List.mem_cons_of_mem w hx)))
            clear hw0 hsum_im hsum_eq hLne hpos_den hterm_im hlog hPfac hPz_ne hQz hratio hz_not hLr
            induction L' with
            | nil => simp
            | cons x t iht =>
              simp only [List.map_cons, List.sum_cons]
              have h1 := this _ (List.mem_cons_self)
              have h2 := iht (fun y hy => this y (List.mem_cons_of_mem _ hy))
              linarith
          linarith
      linarith
  refine ⟨him0, ?_⟩
  by_contra hgt
  push_neg at hgt
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
  rw [hz_eq, eval_map_ofReal] at hz
  have hR : Q.eval z.re = 0 := Complex.ofReal_eq_zero.1 hz
  have hval : Q.eval z.re = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * z.re ^ k := by
    rw [Polynomial.eval_eq_sum_range]
  have hpos_lead : 0 < Q.coeff Q.natDegree * z.re ^ Q.natDegree := by
    have hlc : 0 < Q.coeff Q.natDegree := lt_of_le_of_ne (hQnn Q.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hQne))
    exact mul_pos hlc (pow_pos hgt _)
  have hpos_sum : 0 < ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * z.re ^ k := by
    refine lt_of_lt_of_le hpos_lead (Finset.single_le_sum (fun k _ => mul_nonneg (hQnn k) (pow_nonneg (le_of_lt hgt) k)) ?_)
    exact Finset.mem_range.2 (by omega)
  linarith

private def expDivPoly (A : Polynomial ℝ) (d : Nat) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), C (A.coeff k / (k.factorial : ℝ)) * X ^ k

private lemma expDivPoly_neg_roots (A : Polynomial ℝ) (d : Nat)
    (hdeg : A.natDegree = d) (h0 : 0 < A.eval 0) (hnn : ∀ k, 0 ≤ A.coeff k)
    (hroots : ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) :
    let E := expDivPoly A d
    E.natDegree = d ∧ 0 < E.eval 0 ∧ (∀ k, 0 ≤ E.coeff k) ∧
    (∀ z : ℂ, (E.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) := by
  let Arev : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), C (A.coeff (d - j)) * X ^ j
  have hArev_coeff : ∀ j, Arev.coeff j = if j ≤ d then A.coeff (d - j) else 0 := by
    intro j
    dsimp only [Arev]
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (d + 1)) j]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hArev_0 : 0 < Arev.eval 0 := by
    rw [poly_eval_zero, hArev_coeff 0, if_pos (by omega), Nat.sub_zero]
    have hne : A.coeff d ≠ 0 := by rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.2 (by
      intro h0'; rw [h0', Polynomial.eval_zero] at h0; linarith)
    exact lt_of_le_of_ne (hnn d) hne.symm
  have hArev_roots : ∀ z : ℂ, (Arev.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h; subst h
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, eval_map_ofReal] at hz
      have := Complex.ofReal_eq_zero.1 hz
      linarith
    have hrec : z ^ d * ((A.map (algebraMap ℝ ℂ)).eval z⁻¹) = (Arev.map (algebraMap ℝ ℂ)).eval z := by
      have hA_eq : A = ∑ k ∈ Finset.range (d + 1), C (A.coeff k) * X ^ k := by
        rw [← hdeg]; exact Polynomial.as_sum_range_C_mul_X_pow A
      conv_lhs => rw [hA_eq]
      dsimp only [Arev]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      rw [← Finset.sum_range_reflect (fun j => ((algebraMap ℝ ℂ) (A.coeff (d - j))) * z ^ j) (d + 1)]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      have hsub : d + 1 - 1 - k = d - k := by omega
      have hsub2 : d - (d - k) = k := by omega
      rw [hsub, hsub2]
      have hpow : z ^ d * (z⁻¹) ^ k = z ^ (d - k) := by
        have h1 : z ^ d = z ^ (d - k) * z ^ k := by rw [← pow_add]; congr 1; omega
        rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
      have h2 : z ^ d * (((algebraMap ℝ ℂ) (A.coeff k)) * (z⁻¹) ^ k) =
          ((algebraMap ℝ ℂ) (A.coeff k)) * (z ^ d * (z⁻¹) ^ k) := by ring
      rw [h2, hpow]
    rw [hz] at hrec
    have hAz : (A.map (algebraMap ℝ ℂ)).eval z⁻¹ = 0 := by
      rcases mul_eq_zero.1 hrec with h1 | h2
      · exact absurd (eq_zero_of_pow_eq_zero h1) hz0
      · exact h2
    obtain ⟨him, hre⟩ := hroots z⁻¹ hAz
    have hinv_eq : z⁻¹ = (z⁻¹.re : ℂ) := Complex.ext rfl (by simp [him])
    have hz_inv : z = (z⁻¹)⁻¹ := (inv_inv z).symm
    rw [hz_inv, hinv_eq, ← Complex.ofReal_inv]
    exact ⟨by simp, by rw [Complex.ofReal_re]; exact inv_lt_zero.2 hre⟩
  obtain ⟨L, _, hLpos, hArev_fac⟩ := factor_neg_roots Arev hArev_0 hArev_roots
  -- Apply applyDerivPoly Arev to X^d
  have hstep_list : ∀ (M : List ℝ), (∀ r ∈ M, 0 < r) →
      let Q := applyDerivPoly ((M.map (fun r => 1 + C r * X)).prod) (X ^ d : Polynomial ℝ)
      Q ≠ 0 ∧ (∀ k, 0 ≤ Q.coeff k) ∧
      (∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re ≤ 0) := by
    intro M
    induction M with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil]
      have h1 : applyDerivPoly (1 : Polynomial ℝ) (X ^ d : Polynomial ℝ) = X ^ d := by
        simpa using applyDerivPoly_C (1 : ℝ) (X ^ d : Polynomial ℝ)
      rw [h1]
      refine ⟨pow_ne_zero d Polynomial.X_ne_zero, fun k => by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num, ?_⟩
      intro z hz
      simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X] at hz
      have hz0 := eq_zero_of_pow_eq_zero hz
      subst hz0; simp
    | cons r M ihM =>
      intro hMpos
      obtain ⟨hQne, hQnn, hQroots⟩ := ihM (fun x hx => hMpos x (List.mem_cons_of_mem r hx))
      simp only [List.map_cons, List.prod_cons]
      rw [applyDerivPoly_step]
      exact step_nonpos_roots _ hQne hQnn hQroots r (hMpos r (List.mem_cons_self))
  obtain ⟨hQne, hQnn, hQroots⟩ := hstep_list L hLpos
  -- Relate applyDerivPoly Arev (X^d) to C (d!) * expDivPoly A d
  have hArev_deg : Arev.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
    rw [hArev_coeff j, if_neg (by omega)]
  have happly_eq : applyDerivPoly Arev (X ^ d : Polynomial ℝ) =
      C (d.factorial : ℝ) * expDivPoly A d := by
    rw [applyDerivPoly_eq_sum Arev (X ^ d) (d + 1) (by omega)]
    unfold expDivPoly
    rw [Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun k => C (d.factorial : ℝ) * (C (A.coeff k / (k.factorial : ℝ)) * X ^ k)) (d + 1)]
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_range] at hj
    have hsub : d + 1 - 1 - j = d - j := by omega
    rw [hsub, hArev_coeff j, if_pos (by omega), iter_deriv_X_pow d j (by omega)]
    have hfact : ((d.descFactorial j : Nat) : ℝ) = (d.factorial : ℝ) / ((d - j).factorial : ℝ) := by
      have hf : d.descFactorial j * (d - j).factorial = d.factorial := by
        have hgen_f : ∀ m ≤ d, d.descFactorial m * (d - m).factorial = d.factorial := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [Nat.descFactorial_succ, mul_assoc]
            have hstep_f : (d - m) * (d - (m + 1)).factorial = (d - m).factorial := by
              have : d - m = (d - (m + 1)) + 1 := by omega
              conv_lhs => rw [this]
              rw [this, Nat.factorial_succ]
            have hre : (d - m) * d.descFactorial m * (d - (m + 1)).factorial =
                d.descFactorial m * ((d - m) * (d - (m + 1)).factorial) := by ring
            rw [← mul_assoc, hre, hstep_f]
            exact ihm (by omega)
        exact hgen_f j (by omega)
      have hnz : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [eq_div_iff hnz, ← Nat.cast_mul, hf]
    rw [hfact, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
    congr 2; ring
  have happly_fac : applyDerivPoly Arev (X ^ d : Polynomial ℝ) =
      C (Arev.eval 0) * applyDerivPoly ((L.map (fun r => 1 + C r * X)).prod) (X ^ d : Polynomial ℝ) := by
    conv_lhs => rw [hArev_fac]
    let M := (L.map (fun r => 1 + C r * X)).prod
    have hM : (C (Arev.eval 0) * M).natDegree ≤ M.natDegree := Polynomial.natDegree_C_mul_le _ _
    rw [applyDerivPoly_eq_sum (C (Arev.eval 0) * M) (X ^ d) (M.natDegree + 1) (by omega)]
    rw [applyDerivPoly_eq_sum M (X ^ d) (M.natDegree + 1) (by omega)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Polynomial.coeff_C_mul, map_mul, mul_assoc]
  have hE_coeff : ∀ k, (expDivPoly A d).coeff k = if k ≤ d then A.coeff k / (k.factorial : ℝ) else 0 := by
    intro k
    unfold expDivPoly
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (d + 1)) k]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hE0 : 0 < (expDivPoly A d).eval 0 := by
    rw [poly_eval_zero, hE_coeff 0, if_pos (by omega)]
    rw [Nat.factorial_zero, Nat.cast_one, div_one, ← poly_eval_zero]
    exact h0
  have hEtop : (expDivPoly A d).coeff d ≠ 0 := by
    rw [hE_coeff d, if_pos le_rfl]
    apply div_ne_zero
    · rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.2 (by
        intro h0'; rw [h0', Polynomial.eval_zero] at h0; linarith)
    · exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
  have hEdeg : (expDivPoly A d).natDegree = d := by
    have hle : (expDivPoly A d).natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hE_coeff k, if_neg (by omega)]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hEtop)
  have hEnn : ∀ k, 0 ≤ (expDivPoly A d).coeff k := by
    intro k
    rw [hE_coeff k]
    split_ifs
    · exact div_nonneg (hnn k) (Nat.cast_nonneg _)
    · exact le_rfl
  refine ⟨hEdeg, hE0, hEnn, ?_⟩
  intro z hz
  have hQ0 : ((applyDerivPoly ((L.map (fun r => 1 + C r * X)).prod) (X ^ d : Polynomial ℝ)).map (algebraMap ℝ ℂ)).eval z = 0 := by
    have h1 := congrArg (fun F : Polynomial ℝ => (F.map (algebraMap ℝ ℂ)).eval z) (happly_fac.symm.trans happly_eq)
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    rw [hz, mul_zero] at h1
    have hne : ((Arev.eval 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hArev_0)
    exact (mul_eq_zero.1 h1).resolve_left hne
  obtain ⟨him, hre⟩ := hQroots z hQ0
  refine ⟨him, lt_of_le_of_ne hre ?_⟩
  intro hre0
  have hz0 : z = 0 := Complex.ext hre0 him
  subst hz0
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, eval_map_ofReal] at hz
  have := Complex.ofReal_eq_zero.1 hz
  linarith

private def inS (z : ℂ) : Prop := z.im < 0 ∨ (z.im = 0 ∧ z.re < 0)

private lemma step_S_roots (P : Polynomial ℂ) (hP : P ≠ 0)
    (hroots : ∀ r : ℂ, P.eval r = 0 → inS r)
    (lam : ℂ) (hlam : 0 < lam.im) :
    let Q := P + C lam * Polynomial.derivative P
    Q ≠ 0 ∧ (∀ z : ℂ, Q.eval z = 0 → inS z) := by
  let Q := P + C lam * Polynomial.derivative P
  have hQne : Q ≠ 0 := by
    intro h0
    have hlead : Q.coeff P.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp only [Q] at hlead
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 1),
      zero_mul, mul_zero, add_zero] at hlead
    exact Polynomial.leadingCoeff_ne_zero.2 hP hlead
  refine ⟨hQne, ?_⟩
  intro z hz
  by_contra hnotS
  have hz_im : 0 ≤ z.im := by
    by_contra hlt; push_neg at hlt; exact hnotS (Or.inl hlt)
  obtain ⟨c, L, hc, hLr, hPfac⟩ := factor_complex P hP
  have hz_not : ∀ r ∈ L, z ≠ r := by
    intro r hr hzr; subst hzr
    exact hnotS (hroots z (hLr z hr))
  obtain ⟨hPz_ne, hlog⟩ := log_deriv_prod c hc L z hz_not
  rw [← hPfac] at hPz_ne hlog
  have hQz : P.eval z + lam * (Polynomial.derivative P).eval z = 0 := by
    simpa [Q] using hz
  have hlam0 : lam ≠ 0 := by intro h0; rw [h0] at hlam; simp at hlam
  have hratio : (Polynomial.derivative P).eval z / P.eval z = -(lam⁻¹) := by
    rw [div_eq_iff hPz_ne]
    have h1 : lam * (Polynomial.derivative P).eval z = -(P.eval z) := by linear_combination hQz
    calc
      (Polynomial.derivative P).eval z = lam⁻¹ * (lam * (Polynomial.derivative P).eval z) := by
        field_simp [hlam0]
      _ = lam⁻¹ * -(P.eval z) := by rw [h1]
      _ = -(lam⁻¹) * P.eval z := by ring
  rw [hratio] at hlog
  -- Im(-(lam⁻¹)) = lam.im / normSq lam > 0
  have hLHS_pos : 0 < (-(lam⁻¹)).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hlam (Complex.normSq_pos.2 hlam0)
  -- Im((z - r)⁻¹) = -(z.im - r.im) / normSq(z - r) ≤ 0 for all r ∈ L
  have hRHS_nonpos : ((L.map (fun r => (z - r)⁻¹)).sum).im ≤ 0 := by
    have hall : ∀ r ∈ L, ((z - r)⁻¹).im ≤ 0 := by
      intro r hr
      have hrS := hroots r (hLr r hr)
      have hrim : r.im ≤ 0 := by rcases hrS with h1 | ⟨h1, _⟩ <;> linarith
      rw [Complex.inv_im, Complex.sub_im]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    clear hlog hPfac hPz_ne hQz hratio hz_not hLr hLHS_pos
    induction L with
    | nil => simp
    | cons r t iht =>
      simp only [List.map_cons, List.sum_cons, Complex.add_im]
      have h1 := hall r (List.mem_cons_self)
      have h2 := iht (fun x hx => hall x (List.mem_cons_of_mem r hx))
      linarith
  rw [hlog] at hLHS_pos
  linarith

private def hadamard (A B : Polynomial ℝ) (d : Nat) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), C (A.coeff k * B.coeff k) * X ^ k

private lemma malo_neg_roots (A B : Polynomial ℝ) (d : Nat)
    (hAdeg : A.natDegree = d) (hA0 : 0 < A.eval 0) (hAnn : ∀ k, 0 ≤ A.coeff k)
    (hAroots : ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0)
    (hBdeg : B.natDegree = d) (hB0 : 0 < B.eval 0) (hBnn : ∀ k, 0 ≤ B.coeff k)
    (hBroots : ∀ z : ℂ, (B.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) :
    let H := hadamard A B d
    H.natDegree = d ∧ 0 < H.eval 0 ∧ (∀ k, 0 ≤ H.coeff k) ∧
    (∀ z : ℂ, (H.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) := by
  let H := hadamard A B d
  have hHcoeff : ∀ k, H.coeff k = if k ≤ d then A.coeff k * B.coeff k else 0 := by
    intro k
    dsimp only [H, hadamard]
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (d + 1)) k]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hH0 : 0 < H.eval 0 := by
    rw [poly_eval_zero, hHcoeff 0, if_pos (by omega)]
    rw [← poly_eval_zero, ← poly_eval_zero]
    exact mul_pos hA0 hB0
  have hHtop : H.coeff d ≠ 0 := by
    rw [hHcoeff d, if_pos le_rfl]
    apply mul_ne_zero
    · rw [← hAdeg]; exact Polynomial.leadingCoeff_ne_zero.2 (by
        intro h0; rw [h0, Polynomial.eval_zero] at hA0; linarith)
    · rw [← hBdeg]; exact Polynomial.leadingCoeff_ne_zero.2 (by
        intro h0; rw [h0, Polynomial.eval_zero] at hB0; linarith)
  have hHdeg : H.natDegree = d := by
    have hle : H.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hHcoeff k, if_neg (by omega)]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hHtop)
  have hHnn : ∀ k, 0 ≤ H.coeff k := by
    intro k
    rw [hHcoeff k]
    split_ifs
    · exact mul_nonneg (hAnn k) (hBnn k)
    · exact le_rfl
  obtain ⟨hEdeg, hE0, hEnn, hEroots⟩ := expDivPoly_neg_roots A d hAdeg hA0 hAnn hAroots
  obtain ⟨L, hLlen, hLpos, hBfac⟩ := factor_neg_roots B hB0 hBroots
  set E := expDivPoly A d
  have hpos_im : ∀ y : ℂ, 0 < y.im → (H.map (algebraMap ℝ ℂ)).eval y ≠ 0 := by
    intro y hy
    let EC : Polynomial ℂ := E.map (algebraMap ℝ ℂ)
    have hECne : EC ≠ 0 := by
      intro h0; have hE0' : E = 0 := by simpa [EC] using h0
      rw [hE0', Polynomial.eval_zero] at hE0; linarith
    have hECroots : ∀ r : ℂ, EC.eval r = 0 → inS r := fun r hr => Or.inr (hEroots r hr)
    let linC : ℝ → Polynomial ℂ := fun r => 1 + C ((r : ℂ) * y) * X
    let By0 : Polynomial ℂ := (L.map linC).prod
    have hS_By0 : ∀ (M : List ℝ), (∀ r ∈ M, 0 < r) →
        applyDerivPoly ((M.map linC).prod) EC ≠ 0 ∧
        (∀ z : ℂ, (applyDerivPoly ((M.map linC).prod) EC).eval z = 0 → inS z) := by
      intro M
      induction M with
      | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil]
        have h1 : applyDerivPoly (1 : Polynomial ℂ) EC = EC := by
          simpa using applyDerivPoly_C (1 : ℂ) EC
        rw [h1]
        exact ⟨hECne, hECroots⟩
      | cons r M ihM =>
        intro hMpos
        obtain ⟨hQne, hQroots⟩ := ihM (fun x hx => hMpos x (List.mem_cons_of_mem r hx))
        simp only [List.map_cons, List.prod_cons, linC]
        rw [applyDerivPoly_step]
        have hrim : 0 < ((r : ℂ) * y).im := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos (hMpos r (List.mem_cons_self)) hy
        exact step_S_roots _ hQne hQroots ((r : ℂ) * y) hrim
    obtain ⟨_, hQroots⟩ := hS_By0 L hLpos
    have hnot0 : (applyDerivPoly By0 EC).eval 0 ≠ 0 := by
      intro h0
      have h0S := hQroots 0 h0
      unfold inS at h0S
      simp at h0S
    have hBy_coeff : ∀ (M : List ℝ) (k : Nat),
        ((M.map linC).prod).coeff k =
          ((((M.map (fun r => 1 + C r * X)).prod).coeff k : ℝ) : ℂ) * y ^ k := by
      intro M
      induction M with
      | nil =>
        intro k
        simp only [List.map_nil, List.prod_nil]
        cases k with
        | zero => simp
        | succ k => simp [Polynomial.coeff_one]
      | cons r M ihM =>
        intro k
        set PM : Polynomial ℂ := (M.map linC).prod
        set PMR : Polynomial ℝ := (M.map (fun x => 1 + C x * X)).prod
        have h1 : ((r :: M).map linC).prod =
            PM + C ((r : ℂ) * y) * (X * PM) := by
          simp only [List.map_cons, List.prod_cons, linC, PM]; ring
        have h2 : ((r :: M).map (fun x => 1 + C x * X)).prod =
            PMR + C r * (X * PMR) := by
          simp only [List.map_cons, List.prod_cons, PMR]; ring
        rw [h1, h2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_add,
          Polynomial.coeff_C_mul]
        cases k with
        | zero => simp [ihM 0]
        | succ k =>
          simp only [Polynomial.coeff_X_mul, ihM (k + 1), ihM k, Complex.ofReal_add,
            Complex.ofReal_mul, pow_succ]
          ring
    have hBy0_deg : By0.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hBy_coeff L k]
      have h0 : ((L.map (fun r => 1 + C r * X)).prod).coeff k = 0 := by
        have hB0ne : B.eval 0 ≠ 0 := ne_of_gt hB0
        have hBk : B.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hBfac, Polynomial.coeff_C_mul] at hBk
        exact (mul_eq_zero.1 hBk).resolve_left hB0ne
      rw [h0]; simp
    have heval0 : ((B.eval 0 : ℝ) : ℂ) * (applyDerivPoly By0 EC).eval 0 =
        (H.map (algebraMap ℝ ℂ)).eval y := by
      rw [applyDerivPoly_eq_sum By0 EC (d + 1) (by omega)]
      rw [poly_eval_sum, Finset.mul_sum]
      have hHsum : (H.map (algebraMap ℝ ℂ)).eval y =
          ∑ k ∈ Finset.range (d + 1), ((A.coeff k * B.coeff k : ℝ) : ℂ) * y ^ k := by
        dsimp only [H, hadamard]
        rw [Polynomial.map_sum, poly_eval_sum]; apply Finset.sum_congr rfl; intro k _; simp
      rw [hHsum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, iter_deriv_eval_zero, hBy_coeff L k]
      have hECk : EC.coeff k = ((A.coeff k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        dsimp only [EC, E, expDivPoly]
        rw [Polynomial.coeff_map, poly_sum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range (d + 1)) k, if_pos (Finset.mem_range.2 hk)]
        rfl
      have hBk : B.coeff k = B.eval 0 * ((L.map (fun r => 1 + C r * X)).prod).coeff k := by
        conv_lhs => rw [hBfac]
        rw [Polynomial.coeff_C_mul]
      have hfact_ne : (k.factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      rw [hECk, hBk]
      push_cast
      field_simp [hfact_ne]
    rw [← heval0]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hB0)) hnot0
  refine ⟨hHdeg, hH0, hHnn, ?_⟩
  intro z hz
  have him0 : z.im = 0 := by
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hconj : (H.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
        rw [eval_map_conj, hz, map_zero]
      exact hpos_im (starRingEnd ℂ z) (by simp; linarith) hconj
    · exact hpos_im z hgt hz
  refine ⟨him0, ?_⟩
  by_contra hge
  push_neg at hge
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
  rw [hz_eq, eval_map_ofReal] at hz
  have hR : H.eval z.re = 0 := Complex.ofReal_eq_zero.1 hz
  have hval : H.eval z.re = ∑ k ∈ Finset.range (d + 1), H.coeff k * z.re ^ k := by
    rw [← hHdeg, Polynomial.eval_eq_sum_range]
  have hpos_sum : 0 < ∑ k ∈ Finset.range (d + 1), H.coeff k * z.re ^ k := by
    have h0term : 0 < H.coeff 0 * z.re ^ 0 := by
      rw [pow_zero, mul_one, ← poly_eval_zero]; exact hH0
    exact lt_of_lt_of_le h0term (Finset.single_le_sum
      (fun k _ => mul_nonneg (hHnn k) (pow_nonneg hge k)) (Finset.mem_range.2 (by omega)))
  linarith

private lemma pow_coeff_neg_roots (A : Polynomial ℝ) (d m : Nat) (hm : 1 ≤ m)
    (hdeg : A.natDegree = d) (h0 : 0 < A.eval 0) (hnn : ∀ k, 0 ≤ A.coeff k)
    (hroots : ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) :
    let Am := ∑ k ∈ Finset.range (d + 1), C ((A.coeff k) ^ m) * X ^ k
    Am.natDegree = d ∧ 0 < Am.eval 0 ∧ (∀ k, 0 ≤ Am.coeff k) ∧
    (∀ z : ℂ, (Am.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have heq : (∑ k ∈ Finset.range (d + 1), C ((A.coeff k) ^ 1) * X ^ k) = A := by
        simp only [pow_one]; rw [← hdeg]; exact (Polynomial.as_sum_range_C_mul_X_pow A).symm
      rw [heq]
      exact ⟨hdeg, h0, hnn, hroots⟩
    | succ m =>
      obtain ⟨hMdeg, hM0, hMnn, hMroots⟩ := ih (by omega)
      set Am := ∑ k ∈ Finset.range (d + 1), C ((A.coeff k) ^ (m + 1)) * X ^ k
      have heq : (∑ k ∈ Finset.range (d + 1), C ((A.coeff k) ^ (m + 2)) * X ^ k) =
          hadamard Am A d := by
        unfold hadamard
        apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk
        have hAmk : Am.coeff k = (A.coeff k) ^ (m + 1) := by
          dsimp only [Am]
          rw [poly_sum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq (Finset.range (d + 1)) k, if_pos (Finset.mem_range.2 hk)]
        rw [hAmk, pow_succ]
      rw [heq]
      exact malo_neg_roots Am A d hMdeg hM0 hMnn hMroots hdeg h0 hnn hroots


-- =====================================================================
-- Section 6: Exact recovery margin theorem for L-lib-2648
-- =====================================================================

private lemma autoA_zero (n : Nat) (hn : 1 ≤ n) :
    autoA n (0 : ZMod (2 * n)) = 0 := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  unfold autoA
  apply Finset.sum_eq_zero; intro rR _
  apply Finset.sum_eq_zero; intro rL _
  rw [add_zero, if_neg]
  intro heq
  have h1 : (((rR.val : Int) - (rL.val : Int) : Int) : ZMod (2 * n)) = (((n : Nat) : Int) : ZMod (2 * n)) := by
    push_cast; exact heq
  have hdvd : ((2 * n : Nat) : Int) ∣ ((rR.val : Int) - (rL.val : Int) - (n : Int)) := by
    have hsub : ((((rR.val : Int) - (rL.val : Int) - (n : Int)) : Int) : ZMod (2 * n)) = 0 := by
      push_cast; rw [sub_eq_zero]; exact heq
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hsub
  rcases hdvd with ⟨q, hq⟩
  have hR := rR.isLt; have hL := rL.isLt
  have hlo : -((2 * n : Nat) : Int) < (rR.val : Int) - (rL.val : Int) - (n : Int) := by push_cast; omega
  have hhi : (rR.val : Int) - (rL.val : Int) - (n : Int) < 0 := by push_cast; omega
  have hq_lo : -1 < q := by nlinarith
  have hq_hi : q < 0 := by nlinarith
  omega

private lemma autoA_neg (n : Nat) (u : ZMod (2 * n)) :
    autoA n (-u) = autoA n u := by
  unfold autoA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro rL _
  apply Finset.sum_congr rfl; intro rR _
  have h2n : ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) = 0 := by
    have : ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) = ((2 * n : Nat) : ZMod (2 * n)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]
  have hnegn : -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) :=
    neg_eq_iff_add_eq_zero.2 h2n
  have hiff : ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + -u) ↔
      ((rL.val : ZMod (2 * n)) - (rR.val : ZMod (2 * n)) = (n : ZMod (2 * n)) + u) := by
    constructor <;> intro h
    · have h1 := congrArg Neg.neg h
      simp only [neg_sub, neg_add, hnegn, neg_neg] at h1
      exact h1
    · have h1 := congrArg Neg.neg h
      simp only [neg_sub, neg_add, hnegn] at h1
      exact h1
  simp only [hiff, mul_comm]

private lemma autoA_eq_Cn_sq_coeff (k i : Nat) (hi : i < 2 * k + 1) :
    let n := k + 1
    (autoA n ((i + 1 : Nat) : ZMod (2 * n)) : ℝ) = ((Cn n) ^ 2).coeff i := by
  intro n
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have hCn_coeff : ∀ r : Nat, (Cn n).coeff r = if r < n then (stripCount n r : ℝ) else 0 := by
    intro r; unfold Cn; rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range n) r]; simp only [Finset.mem_range]
  have hiff_z : ∀ (rR rL : Fin n),
      ((rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) =
        (n : ZMod (2 * n)) + ((i + 1 : Nat) : ZMod (2 * n))) ↔
      rR.val + (k - rL.val) = i := by
    intro rR rL
    have hR := rR.isLt; have hL := rL.isLt
    have h2n_eq : ((n : ZMod (2 * n)) + ((i + 1 : Nat) : ZMod (2 * n))) =
        (i : ZMod (2 * n)) - (k : ZMod (2 * n)) := by
      have hdiff : ((n : Int) + (i + 1 : Int)) - ((i : Int) - (k : Int)) = ((2 * n : Nat) : Int) := by
        dsimp only [n]; push_cast; ring
      have hz : ((((n : Int) + (i + 1 : Int) - ((i : Int) - (k : Int))) : Int) : ZMod (2 * n)) = 0 := by
        rw [hdiff]; exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.2 dvd_rfl
      push_cast at hz ⊢
      exact sub_eq_zero.1 hz
    rw [h2n_eq]
    constructor
    · intro heq
      have hz : ((((rR.val : Int) - (rL.val : Int) - ((i : Int) - (k : Int))) : Int) : ZMod (2 * n)) = 0 := by
        push_cast; rw [sub_eq_zero]; exact heq
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
      have hlo : -((2 * n : Nat) : Int) < (rR.val : Int) - (rL.val : Int) - ((i : Int) - (k : Int)) := by
        dsimp only [n] at hR hL ⊢; push_cast; omega
      have hhi : (rR.val : Int) - (rL.val : Int) - ((i : Int) - (k : Int)) < ((2 * n : Nat) : Int) := by
        dsimp only [n] at hR hL ⊢; push_cast; omega
      have hq0 : q = 0 := by
        have hq1 : -1 < q := by nlinarith
        have hq2 : q < 1 := by nlinarith
        omega
      rw [hq0, mul_zero] at hq
      dsimp only [n] at hL; omega
    · intro hsum
      have heqI : ((rR.val : Int) - (rL.val : Int)) = ((i : Int) - (k : Int)) := by
        dsimp only [n] at hL; omega
      have := congrArg (Int.cast : Int → ZMod (2 * n)) heqI
      push_cast at this; exact this
  unfold autoA
  have hre : (∑ rR : Fin n, ∑ rL : Fin n,
      if (rR.val : ZMod (2 * n)) - (rL.val : ZMod (2 * n)) =
        (n : ZMod (2 * n)) + ((i + 1 : Nat) : ZMod (2 * n))
      then stripCount n rR.val * stripCount n rL.val else 0) =
      ∑ rR : Fin n, ∑ r2 : Fin n,
        if rR.val + r2.val = i then stripCount n rR.val * stripCount n r2.val else 0 := by
    apply Finset.sum_congr rfl; intro rR _
    refine Finset.sum_bij (fun rL _ => (⟨k - rL.val, by have := rL.isLt; dsimp only [n] at this ⊢; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have ha := a.isLt; have hb := b.isLt; dsimp only [n] at ha hb
      have hval := congrArg Fin.val hab; dsimp at hval
      exact Fin.ext (by omega)
    · intro r2 _
      have hr2 := r2.isLt; dsimp only [n] at hr2
      refine ⟨⟨k - r2.val, by dsimp only [n]; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro rL _
      have hrL := rL.isLt
      have hsym := stripCount_symm n (by omega) rL.val hrL
      have hsub : n - 1 - rL.val = k - rL.val := by dsimp only [n]; omega
      rw [hsub] at hsym
      simp only [hiff_z rR rL, hsym]
  rw [hre]
  rw [pow_two, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Cn n).coeff a * (Cn n).coeff b) i]
  push_cast
  have hinner : ∀ rR : Fin n,
      (∑ r2 : Fin n, if rR.val + r2.val = i then (stripCount n rR.val : ℝ) * (stripCount n r2.val : ℝ) else 0) =
      if rR.val ≤ i ∧ i - rR.val < n then (stripCount n rR.val : ℝ) * (stripCount n (i - rR.val) : ℝ) else 0 := by
    intro rR
    by_cases hc : rR.val ≤ i ∧ i - rR.val < n
    · rw [if_pos hc]
      let target : Fin n := ⟨i - rR.val, hc.2⟩
      rw [Finset.sum_eq_single target]
      · simp [target, show rR.val + (i - rR.val) = i by omega]
      · intro r2 _ hne
        rw [if_neg]; intro heq; apply hne; exact Fin.ext (by dsimp [target]; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      apply Finset.sum_eq_zero; intro r2 _
      rw [if_neg]; intro heq; apply hc; have := r2.isLt; omega
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun rR => if rR ≤ i ∧ i - rR < n then
      (stripCount n rR : ℝ) * (stripCount n (i - rR) : ℝ) else 0)]
  rw [← Finset.sum_filter]
  have hRHS : (∑ a ∈ Finset.range (i + 1), (Cn n).coeff a * (Cn n).coeff (i - a)) =
      ∑ a ∈ (Finset.range (i + 1)).filter (fun a => a < n ∧ i - a < n),
        (stripCount n a : ℝ) * (stripCount n (i - a) : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    rw [hCn_coeff a, hCn_coeff (i - a)]
    by_cases h1 : a < n <;> by_cases h2 : i - a < n <;> simp [h1, h2]
  rw [hRHS]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega

-- Cyclic shift operator and polynomial contraction on ZMod p → ℝ
private def shiftZ (p : Nat) [NeZero p] (x : ZMod p → ℝ) : ZMod p → ℝ :=
  fun j => x (j + 1)

private lemma shiftZ_iter (p : Nat) [NeZero p] (x : ZMod p → ℝ) (i : Nat) (j : ZMod p) :
    ((shiftZ p)^[i] x) j = x (j + (i : ZMod p)) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', shiftZ, ih]
    push_cast; ring_nf

private def applyShiftPoly (p : Nat) [NeZero p] (Q : Polynomial ℝ) (x : ZMod p → ℝ) : ZMod p → ℝ :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i) • ((shiftZ p)^[i] x)

private lemma applyShiftPoly_eq_sum (p : Nat) [NeZero p] (Q : Polynomial ℝ) (x : ZMod p → ℝ)
    (N : Nat) (hN : Q.natDegree < N) :
    applyShiftPoly p Q x = ∑ i ∈ Finset.range N, (Q.coeff i) • ((shiftZ p)^[i] x) := by
  unfold applyShiftPoly
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
  rw [Finset.mem_range] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

private lemma applyShiftPoly_C (p : Nat) [NeZero p] (c : ℝ) (x : ZMod p → ℝ) :
    applyShiftPoly p (C c) x = c • x := by
  unfold applyShiftPoly; simp [Polynomial.natDegree_C]

private lemma applyShiftPoly_step (p : Nat) [NeZero p] (r : ℝ) (Q : Polynomial ℝ) (x : ZMod p → ℝ) :
    applyShiftPoly p ((1 + C r * X) * Q) x =
      applyShiftPoly p Q x + r • shiftZ p (applyShiftPoly p Q x) := by
  let N := Q.natDegree + 3
  have h1 : ((1 + C r * X) * Q).natDegree < N := by
    by_cases hQ : Q = 0
    · subst hQ; simp [N]
    · have hdeg := Polynomial.natDegree_mul_le (p := 1 + C r * X) (q := Q)
      have hlin : (1 + C r * X : Polynomial ℝ).natDegree ≤ 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
        rw [if_neg (by omega), if_neg (by omega)]; ring
      omega
  rw [applyShiftPoly_eq_sum p ((1 + C r * X) * Q) x N h1]
  rw [applyShiftPoly_eq_sum p Q x N (by omega)]
  have hmul_eq : (1 + C r * X) * Q = Q + C r * (X * Q) := by ring
  have hcoeff : ∀ k, ((1 + C r * X) * Q).coeff k =
      Q.coeff k + r * (if 1 ≤ k then Q.coeff (k - 1) else 0) := by
    intro k
    rw [hmul_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp
  funext j
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftZ]
  have hshift_sum : r * (∑ i ∈ Finset.range N, Q.coeff i * ((shiftZ p)^[i] x) (j + 1)) =
      ∑ i ∈ Finset.range N, (r * (if 1 ≤ i then Q.coeff (i - 1) else 0)) * ((shiftZ p)^[i] x) j := by
    rw [Finset.mul_sum]
    have hNpos : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNpos, Finset.sum_range_succ]
    conv_rhs => rw [hNpos, Finset.sum_range_succ']
    have htop0 : Q.coeff (N - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [htop0, zero_mul, mul_zero, add_zero]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro k _
    simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [shiftZ_iter, shiftZ_iter]; push_cast; ring_nf
  rw [hshift_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [hcoeff k]; ring

private lemma exists_argmax_norm {α : Type*} [Fintype α] [Nonempty α] (y : α → ℝ) :
    ∃ a : α, |y a| = ‖y‖ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun b => ‖y b‖₊)
  refine ⟨a, ?_⟩
  rw [Pi.norm_def, ha]
  simp [Real.norm_eq_abs]

private lemma shiftZ_step_lower (p : Nat) [NeZero p] (r : ℝ) (hr : 0 < r) (y : ZMod p → ℝ) :
    |1 - r| * ‖y‖ ≤ ‖y + r • shiftZ p y‖ := by
  obtain ⟨j0, hj0⟩ := exists_argmax_norm y
  have hle_y : ∀ j : ZMod p, |y j| ≤ ‖y‖ := fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm y j
  by_cases hr1 : r ≤ 1
  · rw [abs_of_nonneg (by linarith)]
    have h1 : (1 - r) * ‖y‖ = |y j0| - r * ‖y‖ := by rw [hj0]; ring
    have h2 : |y j0| - r * ‖y‖ ≤ |y j0| - r * |y (j0 + 1)| := by
      have := hle_y (j0 + 1); nlinarith
    have h3 : |y j0| - r * |y (j0 + 1)| ≤ |y j0 + r * y (j0 + 1)| := by
      have htri := abs_sub_abs_le_abs_add (y j0) (r * y (j0 + 1))
      rw [abs_mul, abs_of_pos hr] at htri
      linarith
    have h4 : |y j0 + r * y (j0 + 1)| ≤ ‖y + r • shiftZ p y‖ := by
      simpa [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, shiftZ] using
        norm_le_pi_norm (y + r • shiftZ p y) j0
    linarith
  · push_neg at hr1
    rw [abs_of_neg (by linarith)]
    have h1 : -(1 - r) * ‖y‖ = r * |y j0| - ‖y‖ := by rw [hj0]; ring
    have h2 : r * |y j0| - ‖y‖ ≤ r * |y j0| - |y (j0 - 1)| := by
      have := hle_y (j0 - 1); linarith
    have h3 : r * |y j0| - |y (j0 - 1)| ≤ |y (j0 - 1) + r * y j0| := by
      have htri := abs_sub_abs_le_abs_add (r * y j0) (y (j0 - 1))
      rw [abs_mul, abs_of_pos hr, add_comm] at htri
      linarith
    have h4 : |y (j0 - 1) + r * y j0| ≤ ‖y + r • shiftZ p y‖ := by
      have := norm_le_pi_norm (y + r • shiftZ p y) (j0 - 1)
      simpa [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, shiftZ, sub_add_cancel] using this
    linarith

private lemma applyShiftPoly_neg_roots_lower (p : Nat) [NeZero p] (Q : Polynomial ℝ)
    (h0 : 0 < Q.eval 0)
    (hroots : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 ∧ z.re < 0)
    (x : ZMod p → ℝ) :
    |Q.eval (-1)| * ‖x‖ ≤ ‖applyShiftPoly p Q x‖ := by
  obtain ⟨L, _, hLpos, hQfac⟩ := factor_neg_roots Q h0 hroots
  have hlist : ∀ (M : List ℝ), (∀ r ∈ M, 0 < r) →
      let PM := (M.map (fun r => 1 + C r * X)).prod
      |PM.eval (-1)| * ‖x‖ ≤ ‖applyShiftPoly p PM x‖ := by
    intro M
    induction M with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, Polynomial.eval_one, abs_one, one_mul]
      have h1 : applyShiftPoly p (1 : Polynomial ℝ) x = x := by
        simpa using applyShiftPoly_C p 1 x
      rw [h1]
    | cons r M ihM =>
      intro hMpos
      have hr := hMpos r List.mem_cons_self
      have ih := ihM (fun s hs => hMpos s (List.mem_cons_of_mem r hs))
      dsimp only at ih ⊢
      simp only [List.map_cons, List.prod_cons]
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_neg_one, ← sub_eq_add_neg, abs_mul, mul_assoc]
      rw [applyShiftPoly_step]
      have hstep := shiftZ_step_lower p r hr (applyShiftPoly p (M.map (fun s => 1 + C s * X)).prod x)
      have hmul : |1 - r| * (|(M.map (fun s => 1 + C s * X)).prod.eval (-1)| * ‖x‖) ≤
          |1 - r| * ‖applyShiftPoly p (M.map (fun s => 1 + C s * X)).prod x‖ :=
        mul_le_mul_of_nonneg_left ih (abs_nonneg _)
      linarith
  have hM := hlist L hLpos
  dsimp only at hM
  conv_lhs => rw [hQfac]
  conv_rhs => rw [hQfac]
  rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos h0, mul_assoc]
  have hscale_poly : applyShiftPoly p (C (Q.eval 0) * (L.map (fun r => 1 + C r * X)).prod) x =
      (Q.eval 0) • applyShiftPoly p (L.map (fun r => 1 + C r * X)).prod x := by
    let PM := (L.map (fun r => 1 + C r * X)).prod
    have hdeg : (C (Q.eval 0) * PM).natDegree ≤ PM.natDegree := Polynomial.natDegree_C_mul_le _ _
    rw [applyShiftPoly_eq_sum p (C (Q.eval 0) * PM) x (PM.natDegree + 1) (by omega)]
    rw [applyShiftPoly_eq_sum p PM x (PM.natDegree + 1) (by omega)]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.coeff_C_mul, mul_smul]
  rw [hscale_poly, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_left hM (le_of_lt h0)

-- Main 2648 helpers using massN
private noncomputable def scaleN (n m : Nat) [NeZero m] [NeZero (2 * n)] : ℝ :=
  ∑ t : Fin (2 * n), (massN n m (fun _ => Fin.ofNat (2 * n) 0) t : ℝ)

private noncomputable def readingN (n m : Nat) [NeZero m] [NeZero (2 * n)]
    (x : Fin (2 * n) → ℝ) (w : Fin m → Fin (2 * n)) : ℝ :=
  (∑ t : Fin (2 * n), x t * (massN n m w t : ℝ)) / scaleN n m

private def admissibleN (p : Nat) (x : Fin p → ℝ) : Prop :=
  (∑ t : Fin p, x t) = 0 ∧ ‖x‖ = 1

private def parityN (p : Nat) (t : Fin p) : ℝ := (-1 : ℝ) ^ t.val

private noncomputable def PN (n m : Nat) [NeZero m] [NeZero (2 * n)] : ℝ :=
  ‖fun w : Fin m → Fin (2 * n) => readingN n m (parityN (2 * n)) w‖

private lemma hmass_prod_N (n m : Nat) [NeZero m] (hn : 1 ≤ n)
    (w : Fin m → Fin (2 * n)) (t : Fin (2 * n)) :
    (massN n m w t : ℝ) = (3 : ℝ) ^ (m + 1) *
      ∏ i : Fin m, (autoA n ((t.val : ZMod (2 * n)) - ((w i).val : ZMod (2 * n))) : ℝ) := by
  have hm := massN_eq_prod n m hn w t
  have hmR : (massN n m w t : ℝ) = ((3 ^ (m + 1) * ∏ i : Fin m,
      autoA n ((t.val : ZMod (2 * n)) - ((w i).val : ZMod (2 * n))) : Nat) : ℝ) := by
    exact_mod_cast hm
  rw [hmR]; push_cast; rfl

private lemma hmass_const_N (n m : Nat) [NeZero m] (hn : 1 ≤ n) (j t : Fin (2 * n)) :
    (massN n m (fun _ => j) t : ℝ) = (3 : ℝ) ^ (m + 1) *
      (autoA n ((t.val : ZMod (2 * n)) - (j.val : ZMod (2 * n))) : ℝ) ^ m := by
  rw [hmass_prod_N n m hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma hmass_zero_N (n m : Nat) [NeZero m] [NeZero (2 * n)] (hn : 1 ≤ n) (t : Fin (2 * n)) :
    (massN n m (fun _ => Fin.ofNat (2 * n) 0) t : ℝ) =
      (3 : ℝ) ^ (m + 1) * (autoA n (t.val : ZMod (2 * n)) : ℝ) ^ m := by
  have h := hmass_const_N n m hn (Fin.ofNat (2 * n) 0) t
  have hz : ((Fin.ofNat (2 * n) 0 : Fin (2 * n)).val : ZMod (2 * n)) = 0 := by simp [Fin.ofNat]
  simpa [hz] using h

private lemma hdelta_eq_N (n m : Nat) [NeZero m] (w : Fin m → Fin (2 * n)) :
    |∑ t : Fin (2 * n), parityN (2 * n) t * (massN n m w t : ℝ)| =
    (((∑ t : Fin (2 * n), ((-1 : Int) ^ t.val) * (massN n m w t : Int)).natAbs : Nat) : ℝ) := by
  have hcast : (∑ t : Fin (2 * n), parityN (2 * n) t * (massN n m w t : ℝ)) =
      ((∑ t : Fin (2 * n), ((-1 : Int) ^ t.val) * (massN n m w t : Int) : Int) : ℝ) := by
    dsimp only [parityN]; push_cast; rfl
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma hscale_pos_N (k length : Nat) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    0 < scaleN n m := by
  intro n m
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have h2507 := main_2507 k length
  let zero : Fin m → Fin (2 * n) := fun _ => Fin.ofNat (2 * n) 0
  have hpos_d : 0 < ((∑ t : Fin (2 * n), ((-1 : Int) ^ t.val) * (massN n m zero t : Int)).natAbs : ℝ) :=
    Nat.cast_pos.2 h2507.1
  rw [← hdelta_eq_N n m zero] at hpos_d
  have hle : |∑ t : Fin (2 * n), parityN (2 * n) t * (massN n m zero t : ℝ)| ≤ scaleN n m := by
    calc
      |∑ t : Fin (2 * n), parityN (2 * n) t * (massN n m zero t : ℝ)|
          ≤ ∑ t : Fin (2 * n), |parityN (2 * n) t * (massN n m zero t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin (2 * n), (massN n m zero t : ℝ) := by
          apply Finset.sum_congr rfl; intro t _
          rw [abs_mul, show |parityN (2 * n) t| = 1 by dsimp [parityN]; rw [abs_pow, abs_neg, abs_one, one_pow],
            one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

private lemma hread_par_abs_N (k length : Nat) (w : Fin (length + 2) → Fin (2 * (k + 1))) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    |readingN n m (parityN (2 * n)) w| =
    (((∑ t : Fin (2 * n), ((-1 : Int) ^ t.val) * (massN n m w t : Int)).natAbs : Nat) : ℝ) / scaleN n m := by
  intro n m
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have hscale_pos := hscale_pos_N k length
  dsimp only [readingN]
  rw [abs_div, abs_of_pos hscale_pos, hdelta_eq_N n m w]

private lemma hP_eq_N (k length : Nat) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    PN n m = |readingN n m (parityN (2 * n)) (fun _ => Fin.ofNat (2 * n) 0)| := by
  intro n m
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have h2507 := main_2507 k length
  have hscale_pos := hscale_pos_N k length
  let zero : Fin m → Fin (2 * n) := fun _ => Fin.ofNat (2 * n) 0
  have hle : PN n m ≤ |readingN n m (parityN (2 * n)) zero| := by
    dsimp only [PN]
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro w
    rw [Real.norm_eq_abs, hread_par_abs_N k length w, hread_par_abs_N k length zero]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h2507.2 w).2.1) (le_of_lt hscale_pos)
  have hge : |readingN n m (parityN (2 * n)) zero| ≤ PN n m := by
    simpa [Real.norm_eq_abs, PN] using
      norm_le_pi_norm (fun w : Fin m → Fin (2 * n) => readingN n m (parityN (2 * n)) w) zero
  linarith

private lemma hP_pos_N (k length : Nat) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    0 < PN n m := by
  intro n m
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have h2507 := main_2507 k length
  have hscale_pos := hscale_pos_N k length
  rw [hP_eq_N k length, hread_par_abs_N k length]
  exact div_pos (Nat.cast_pos.2 h2507.1) hscale_pos

private lemma hread_abs_le_norm_N (k length : Nat)
    (x : Fin (2 * (k + 1)) → ℝ) (w : Fin (length + 2) → Fin (2 * (k + 1))) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    |readingN n m x w| ≤ ‖x‖ := by
  intro n m
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have h2507 := main_2507 k length
  have hscale_pos := hscale_pos_N k length
  dsimp only [readingN]
  rw [abs_div, abs_of_pos hscale_pos, div_le_iff₀ hscale_pos]
  have htot : (∑ t : Fin (2 * n), (massN n m w t : ℝ)) ≤ scaleN n m := by
    have hnat : (∑ t : Fin (2 * n), massN n m w t) ≤
        ∑ t : Fin (2 * n), massN n m (fun _ => Fin.ofNat (2 * n) 0) t := (h2507.2 w).1
    dsimp only [scaleN]
    exact_mod_cast hnat
  calc
    |∑ t : Fin (2 * n), x t * (massN n m w t : ℝ)|
        ≤ ∑ t : Fin (2 * n), |x t * (massN n m w t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin (2 * n), |x t| * (massN n m w t : ℝ) := by
        apply Finset.sum_congr rfl; intro t _
        rw [abs_mul, abs_of_nonneg (a := (massN n m w t : ℝ)) (Nat.cast_nonneg _)]
    _ ≤ ∑ t : Fin (2 * n), ‖x‖ * (massN n m w t : ℝ) := by
        apply Finset.sum_le_sum; intro t _
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x t)
          (Nat.cast_nonneg _)
    _ = ‖x‖ * ∑ t : Fin (2 * n), (massN n m w t : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ‖x‖ * scaleN n m := mul_le_mul_of_nonneg_left htot (norm_nonneg x)

private noncomputable def F_linN (n m : Nat) [NeZero m] [NeZero (2 * n)] :
    (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) :=
  { toFun := fun x j => readingN n m x (fun _ => j)
    map_add' := fun x y => by
      funext j; dsimp only [readingN, Pi.add_apply]; rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro t _; ring
    map_smul' := fun c x => by
      funext j; dsimp only [readingN, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← mul_div_assoc, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro t _; ring }

private lemma F_linN_apply (n m : Nat) [NeZero m] [NeZero (2 * n)]
    (x : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
    F_linN n m x j = readingN n m x (fun _ => j) := rfl

private lemma hF_lower_N (k length : Nat) (hk : 1 ≤ k) :
    let n := k + 1
    let m := length + 2
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero (2 * n) := ⟨by omega⟩
    ∀ x : Fin (2 * n) → ℝ, PN n m * ‖x‖ ≤ ‖F_linN n m x‖ := by
  intro n m x
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let p := 2 * n
  haveI : NeZero p := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hscale_pos := hscale_pos_N k length
  have hP_eq := hP_eq_N k length
  let zero : Fin m → Fin p := fun _ => Fin.ofNat p 0
  obtain ⟨hCdeg, hC0, hCnn, hCroots⟩ := Cn_props n hn2
  set A : Polynomial ℝ := (Cn n) ^ 2
  have hCne : Cn n ≠ 0 := by intro h0; rw [h0, Polynomial.eval_zero] at hC0; linarith
  have hAdeg : A.natDegree = 2 * k := by
    dsimp only [A]; rw [pow_two, Polynomial.natDegree_mul hCne hCne, hCdeg]; omega
  have hA0 : 0 < A.eval 0 := by
    dsimp only [A]; rw [Polynomial.eval_pow]; exact pow_pos hC0 2
  have hAnn : ∀ i, 0 ≤ A.coeff i := by
    intro i; dsimp only [A]; rw [pow_two, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hCnn q.1) (hCnn q.2)
  have hAroots : ∀ w : ℂ, (A.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 ∧ w.re < 0 := by
    intro w hw; dsimp only [A] at hw; rw [Polynomial.map_pow, Polynomial.eval_pow] at hw
    exact hCroots w (eq_zero_of_pow_eq_zero hw)
  set Am : Polynomial ℝ := ∑ i ∈ Finset.range (2 * k + 1), C ((A.coeff i) ^ m) * X ^ i
  obtain ⟨hAm_deg, hAm_0, hAm_nn, hAm_roots⟩ :=
    pow_coeff_neg_roots A (2 * k) m (by omega) hAdeg hA0 hAnn hAroots
  change Am.natDegree = 2 * k at hAm_deg
  change 0 < Am.eval 0 at hAm_0
  have hAm_coeff : ∀ i, Am.coeff i = if i < 2 * k + 1 then (A.coeff i) ^ m else 0 := by
    intro i; dsimp only [Am]; rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (2 * k + 1)) i]; simp only [Finset.mem_range]
  let xZ : ZMod p → ℝ := fun u => x ⟨u.val, u.val_lt⟩
  have hxZ_norm : ‖xZ‖ = ‖x‖ := by
    have h1 : ‖xZ‖ ≤ ‖x‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro u; simpa [Real.norm_eq_abs, xZ] using norm_le_pi_norm x ⟨u.val, u.val_lt⟩
    have h2 : ‖x‖ ≤ ‖xZ‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg xZ)]
      intro t
      have hval : ((t.val : ZMod p)).val = t.val := zmod_val_of_lt t.val t.isLt
      have h := norm_le_pi_norm xZ (t.val : ZMod p)
      have hfin : (⟨((t.val : ZMod p)).val, ((t.val : ZMod p)).val_lt⟩ : Fin p) = t := Fin.ext hval
      have h' : |x ⟨((t.val : ZMod p)).val, ((t.val : ZMod p)).val_lt⟩| ≤ ‖xZ‖ := by
        simpa [Real.norm_eq_abs, xZ] using h
      rw [hfin] at h'
      simpa [Real.norm_eq_abs] using h'
    linarith
  have hshift_eq : ∀ u : ZMod p,
      applyShiftPoly p Am xZ (u + 1) = (scaleN n m / (3 : ℝ) ^ (m + 1)) * F_linN n m x ⟨u.val, u.val_lt⟩ := by
    intro u
    rw [applyShiftPoly_eq_sum p Am xZ (2 * k + 1) (by omega)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, shiftZ_iter]
    have hRHS : (scaleN n m / (3 : ℝ) ^ (m + 1)) * F_linN n m x ⟨u.val, u.val_lt⟩ =
        ∑ t : Fin p, x t * (autoA n ((t.val : ZMod (2 * n)) - (u.val : ZMod (2 * n))) : ℝ) ^ m := by
      rw [F_linN_apply]; dsimp only [readingN]
      have h3pos : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hsc : scaleN n m ≠ 0 := ne_of_gt hscale_pos
      have hcancel : (scaleN n m / (3 : ℝ) ^ (m + 1)) *
          ((∑ t : Fin p, x t * (massN n m (fun _ => ⟨u.val, u.val_lt⟩) t : ℝ)) / scaleN n m) =
          (∑ t : Fin p, x t * (massN n m (fun _ => ⟨u.val, u.val_lt⟩) t : ℝ)) / (3 : ℝ) ^ (m + 1) := by
        field_simp [hsc, h3pos]
      rw [hcancel, Finset.sum_div]
      apply Finset.sum_congr rfl; intro t _
      rw [hmass_const_N n m hn1]
      field_simp [h3pos]
    rw [hRHS]
    let eZ : Fin p ≃ ZMod p :=
      { toFun := fun t => (t.val : ZMod p)
        invFun := fun v => ⟨v.val, v.val_lt⟩
        left_inv := fun t => Fin.ext (zmod_val_of_lt t.val t.isLt)
        right_inv := fun v => ZMod.natCast_zmod_val v }
    rw [← Equiv.sum_comp eZ.symm]
    have hsum_v : (∑ v : ZMod p, x (eZ.symm v) * (autoA n (((eZ.symm v).val : ZMod (2 * n)) - (u.val : ZMod (2 * n))) : ℝ) ^ m) =
        ∑ v : ZMod p, xZ v * (autoA n (v - u) : ℝ) ^ m := by
      apply Finset.sum_congr rfl; intro v _
      have hv : ((eZ.symm v).val : ZMod (2 * n)) = v := ZMod.natCast_zmod_val v
      have hu : (u.val : ZMod (2 * n)) = u := ZMod.natCast_zmod_val u
      rw [hv, hu]; rfl
    rw [hsum_v]
    rw [← Finset.add_sum_erase Finset.univ (fun v : ZMod p => xZ v * (autoA n (v - u) : ℝ) ^ m) (Finset.mem_univ u)]
    rw [sub_self, autoA_zero n hn1, Nat.cast_zero, zero_pow (by omega), mul_zero, zero_add]
    refine Finset.sum_bij (fun i _ => u + 1 + (i : ZMod p)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 : ((i + 1 : Nat) : ZMod p) = 0 := by
        have : u + ((i + 1 : Nat) : ZMod p) = u + 0 := by push_cast; linear_combination heq
        exact add_left_cancel this
      have hv := zmod_val_of_lt (i + 1) (by omega : i + 1 < p)
      rw [h1, ZMod.val_zero] at hv; omega
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have h1 : (a : ZMod p) = (b : ZMod p) := by linear_combination hab
      have hva := zmod_val_of_lt a (by omega : a < p)
      have hvb := zmod_val_of_lt b (by omega : b < p)
      rw [h1] at hva; omega
    · intro v hv
      rw [Finset.mem_erase] at hv
      let d := (v - u).val
      have hd_lt : d < p := (v - u).val_lt
      have hd_ne0 : d ≠ 0 := by
        intro h0; apply hv.1
        have hvu0 : v - u = 0 := by
          rw [← ZMod.natCast_zmod_val (v - u)]
          change (d : ZMod p) = 0
          rw [h0]; simp
        exact sub_eq_zero.1 hvu0
      refine ⟨d - 1, Finset.mem_range.2 (by omega), ?_⟩
      have hd_eq : (1 : ZMod p) + ((d - 1 : Nat) : ZMod p) = (d : ZMod p) := by
        have : 1 + (d - 1) = d := by omega
        rw [← Nat.cast_one, ← Nat.cast_add, this]
      rw [add_assoc, hd_eq, show (d : ZMod p) = v - u from ZMod.natCast_zmod_val (v - u), add_sub_cancel]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hAm_coeff i, if_pos hi]
      have hsub : u + 1 + (i : ZMod p) - u = ((i + 1 : Nat) : ZMod (2 * n)) := by
        push_cast; ring
      rw [hsub]
      have ha := autoA_eq_Cn_sq_coeff k i hi
      dsimp only at ha
      rw [ha]; dsimp only [A]; ring
  have hnorm_eq : ‖applyShiftPoly p Am xZ‖ = (scaleN n m / (3 : ℝ) ^ (m + 1)) * ‖F_linN n m x‖ := by
    have hpos : 0 < scaleN n m / (3 : ℝ) ^ (m + 1) := div_pos hscale_pos (by positivity)
    have h1 : ‖applyShiftPoly p Am xZ‖ ≤ (scaleN n m / (3 : ℝ) ^ (m + 1)) * ‖F_linN n m x‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hpos) (norm_nonneg _))]
      intro v
      have hv : v = (v - 1) + 1 := by ring
      rw [hv, hshift_eq (v - 1), Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (F_linN n m x) ⟨(v - 1).val, (v - 1).val_lt⟩)
        (le_of_lt hpos)
    have h2 : (scaleN n m / (3 : ℝ) ^ (m + 1)) * ‖F_linN n m x‖ ≤ ‖applyShiftPoly p Am xZ‖ := by
      obtain ⟨j0, hj0⟩ := exists_argmax_norm (F_linN n m x)
      rw [← hj0]
      have hv : ((j0.val : ZMod p)).val = j0.val := zmod_val_of_lt j0.val j0.isLt
      have hfin : (⟨((j0.val : ZMod p)).val, ((j0.val : ZMod p)).val_lt⟩ : Fin p) = j0 := Fin.ext hv
      have h3 := norm_le_pi_norm (applyShiftPoly p Am xZ) ((j0.val : ZMod p) + 1)
      rw [hshift_eq (j0.val : ZMod p), hfin, Real.norm_eq_abs, abs_mul, abs_of_pos hpos] at h3
      exact h3
    linarith
  have hAm_neg1 : |Am.eval (-1)| = (scaleN n m / (3 : ℝ) ^ (m + 1)) * PN n m := by
    have hsum_neg : ∑ t : Fin p, parityN p t * (massN n m zero t : ℝ) =
        -((3 : ℝ) ^ (m + 1) * Am.eval (-1)) := by
      have hAm_ev : Am.eval (-1) = ∑ i ∈ Finset.range (2 * k + 1), Am.coeff i * (-1 : ℝ) ^ i := by
        rw [← hAm_deg, Polynomial.eval_eq_sum_range]
      rw [hAm_ev, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [← Finset.add_sum_erase Finset.univ (fun t : Fin p => parityN p t * (massN n m zero t : ℝ)) (Finset.mem_univ ⟨0, by omega⟩)]
      rw [hmass_zero_N n m hn1 ⟨0, by omega⟩, show ((⟨0, by omega⟩ : Fin p).val : ZMod (2 * n)) = 0 by simp,
        autoA_zero n hn1, Nat.cast_zero, zero_pow (by omega), mul_zero, mul_zero, zero_add]
      refine Finset.sum_bij (fun t _ => t.val - 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_erase] at ht
        have hlt := t.isLt
        have hne0 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
        exact Finset.mem_range.2 (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_erase] at ha hb
        have ha0 : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
        exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨⟨i + 1, by omega⟩,
          Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
          Nat.add_sub_cancel i 1⟩
      · intro t ht
        rw [Finset.mem_erase] at ht
        have hlt := t.isLt
        have hne0 : t.val ≠ 0 := fun h => ht.1 (Fin.ext h)
        set j := t.val - 1
        have hi : j < 2 * k + 1 := by omega
        rw [hmass_zero_N n m hn1 t, hAm_coeff j, if_pos hi]
        have ht_eq : t.val = j + 1 := by omega
        have ha := autoA_eq_Cn_sq_coeff k j hi
        dsimp only at ha
        dsimp only [parityN]
        rw [ht_eq, ha]
        dsimp only [A]
        rw [pow_succ]; ring
    have hP_abs : PN n m = |∑ t : Fin p, parityN p t * (massN n m zero t : ℝ)| / scaleN n m := by
      rw [hP_eq]; dsimp only [readingN]; rw [abs_div, abs_of_pos hscale_pos]
    rw [hP_abs, hsum_neg, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (m + 1))]
    have h3ne : (3 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hsc : scaleN n m ≠ 0 := ne_of_gt hscale_pos
    field_simp [h3ne, hsc]
  have hlow := applyShiftPoly_neg_roots_lower p Am hAm_0 hAm_roots xZ
  rw [hAm_neg1, hxZ_norm, hnorm_eq, mul_assoc] at hlow
  have hpos : 0 < scaleN n m / (3 : ℝ) ^ (m + 1) := div_pos hscale_pos (by positivity)
  exact le_of_mul_le_mul_left hlow hpos

private lemma main_2648_n1 (length : Nat) (menu : Finset (Fin (length + 2) → Fin (2 * 1))) :
    haveI : NeZero (length + 2) := ⟨by omega⟩
    haveI : NeZero (2 * 1) := ⟨by omega⟩
    (∀ x, admissibleN (2 * 1) x → ∃ w ∈ menu, PN 1 (length + 2) ≤ |readingN 1 (length + 2) x w|) ↔
      ∃ j : Fin (2 * 1), (fun _ : Fin (length + 2) => j) ∈ menu := by
  haveI : NeZero (length + 2) := ⟨by omega⟩
  haveI : NeZero (2 * 1) := ⟨by omega⟩
  let n := 1
  let m := length + 2
  let p := 2 * 1
  have hn1 : 1 ≤ n := le_rfl
  have hscale_pos : 0 < scaleN n m := hscale_pos_N 0 length
  have hP_eq : PN n m = |readingN n m (parityN p) (fun _ => Fin.ofNat p 0)| := hP_eq_N 0 length
  have ha0 : autoA n (0 : ZMod (2 * n)) = 0 := autoA_zero n hn1
  have hscale_eq : scaleN n m = (3 : ℝ) ^ (m + 1) * (autoA n (1 : ZMod (2 * n)) : ℝ) ^ m := by
    dsimp only [scaleN]
    have h01 : (Finset.univ : Finset (Fin p)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := t.isLt; have h01' : t.val = 0 ∨ t.val = 1 := by omega
      rcases h01' with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rw [h01, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    rw [hmass_zero_N n m hn1, hmass_zero_N n m hn1]
    simp [ha0, show m ≠ 0 by omega]
  have hread_const1 : ∀ (x : Fin p → ℝ) (j : Fin p),
      readingN n m x (fun _ => j) = x ⟨1 - j.val, by omega⟩ := by
    intro x j
    dsimp only [readingN]
    have h01 : (Finset.univ : Finset (Fin p)) = {j, ⟨1 - j.val, by omega⟩} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have ht := t.isLt; have hj := j.isLt
      by_cases h : t.val = j.val
      · left; exact Fin.ext h
      · right; exact Fin.ext (by dsimp; omega)
    have hne : j ≠ ⟨1 - j.val, by omega⟩ := by
      intro h
      have hj := j.isLt
      have hv : j.val = 1 - j.val := by simpa using congrArg Fin.val h
      omega
    rw [h01, Finset.sum_pair hne, hmass_const_N n m hn1, hmass_const_N n m hn1]
    rw [sub_self, ha0, Nat.cast_zero, zero_pow (by omega), mul_zero, mul_zero, zero_add]
    have hdiff1 : (((1 - j.val : Nat) : ZMod (2 * n)) - (j.val : ZMod (2 * n))) = (1 : ZMod (2 * n)) := by
      have hj := j.isLt
      have hj01 : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj01 with h | h
      · simp [h]
      · rw [h]; simp only [Nat.sub_self, Nat.cast_zero, zero_sub]
        have h2 : (1 : ZMod (2 * n)) + (1 : ZMod (2 * n)) = 0 := by
          have : (1 : ZMod (2 * n)) + (1 : ZMod (2 * n)) = ((2 * n : Nat) : ZMod (2 * n)) := by
            dsimp only [n]; norm_num
          rw [this, ZMod.natCast_self]
        exact neg_eq_iff_add_eq_zero.2 h2
    dsimp only at hdiff1 ⊢
    rw [hdiff1, ← hscale_eq, mul_div_cancel_right₀ _ (ne_of_gt hscale_pos)]
  have hread_nonconst1 : ∀ (x : Fin p → ℝ) (w : Fin m → Fin p),
      (¬ ∃ j : Fin p, w = fun _ => j) → readingN n m x w = 0 := by
    intro x w hnc
    dsimp only [readingN]
    have hsum0 : (∑ t : Fin p, x t * (massN n m w t : ℝ)) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      rw [hmass_prod_N n m hn1]
      have hex : ∃ i : Fin m, w i = t := by
        by_contra hall
        push_neg at hall
        apply hnc
        refine ⟨⟨1 - t.val, by omega⟩, ?_⟩
        funext i
        have hwi := hall i
        have ht := t.isLt; have hwi' := (w i).isLt
        exact Fin.ext (by
          have hne : (w i).val ≠ t.val := fun h => hwi (Fin.ext h)
          dsimp; omega)
      obtain ⟨i0, hi0⟩ := hex
      have hprod0 : (∏ i : Fin m, (autoA n ((t.val : ZMod (2 * n)) - ((w i).val : ZMod (2 * n))) : ℝ)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i0)
        rw [hi0, sub_self, ha0]; simp
      rw [hprod0, mul_zero, mul_zero]
    rw [hsum0, zero_div]
  have hP1 : PN n m = 1 := by
    rw [hP_eq]
    have hz := hread_const1 (parityN p) (Fin.ofNat p 0)
    rw [hz]; dsimp only [parityN]; rw [abs_pow, abs_neg, abs_one, one_pow]
  constructor
  · intro hall
    have hpar_adm : admissibleN p (parityN p) := by
      refine ⟨?_, ?_⟩
      · have h01 : (Finset.univ : Finset (Fin p)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have := t.isLt; have h01' : t.val = 0 ∨ t.val = 1 := by omega
          rcases h01' with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rw [h01, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
        simp [parityN]
      · have hle : ‖parityN p‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro t; rw [Real.norm_eq_abs]; dsimp [parityN]; rw [abs_pow, abs_neg, abs_one, one_pow]
        have hge : 1 ≤ ‖parityN p‖ := by
          have := norm_le_pi_norm (parityN p) ⟨0, by omega⟩
          simpa [Real.norm_eq_abs, parityN] using this
        linarith
    obtain ⟨w, hwmem, hwP⟩ := hall (parityN p) hpar_adm
    by_cases hc : ∃ j : Fin p, w = fun _ => j
    · rcases hc with ⟨j, rfl⟩; exact ⟨j, hwmem⟩
    · rw [hread_nonconst1 (parityN p) w hc, abs_zero, hP1] at hwP; linarith
  · rintro ⟨j, hjmem⟩ x ⟨hxsum, hxnorm⟩
    refine ⟨fun _ => j, hjmem, ?_⟩
    rw [hread_const1 x j, hP1]
    have h01 : (Finset.univ : Finset (Fin p)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := t.isLt; have h01' : t.val = 0 ∨ t.val = 1 := by omega
      rcases h01' with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rw [h01, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hxsum
    have hxeq : |x ⟨0, by omega⟩| = |x ⟨1, by omega⟩| := by
      have : x ⟨0, by omega⟩ = -(x ⟨1, by omega⟩) := by linarith
      rw [this, abs_neg]
    obtain ⟨t0, ht0⟩ := exists_argmax_norm x
    rw [hxnorm] at ht0
    have ht0_cases : t0 = ⟨0, by omega⟩ ∨ t0 = ⟨1, by omega⟩ := by
      have := t0.isLt; have : t0.val = 0 ∨ t0.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have h10 : |x ⟨0, by omega⟩| = 1 ∧ |x ⟨1, by omega⟩| = 1 := by
      rcases ht0_cases with rfl | rfl
      · exact ⟨ht0, by linarith⟩
      · exact ⟨by linarith, ht0⟩
    have hidx : (⟨1 - j.val, by omega⟩ : Fin p) = ⟨0, by omega⟩ ∨
        (⟨1 - j.val, by omega⟩ : Fin p) = ⟨1, by omega⟩ := by
      have := j.isLt; have : 1 - j.val = 0 ∨ 1 - j.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    rcases hidx with h | h <;> rw [h]
    · linarith [h10.1]
    · linarith [h10.2]

private def x22Nat (j0 t : Nat) : Int :=
  if t = (j0 + 2) % 4 then 2 else if t = j0 then 0 else -1

private def wt22Int (d : Nat) : Int :=
  if d % 4 = 0 then 0 else if d % 4 = 2 then 2 else 1

private def sum22Int (j0 u0 u1 : Nat) : Int :=
  x22Nat j0 0 * (wt22Int (0 + 4 - u0) * wt22Int (0 + 4 - u1)) +
  x22Nat j0 1 * (wt22Int (1 + 4 - u0) * wt22Int (1 + 4 - u1)) +
  x22Nat j0 2 * (wt22Int (2 + 4 - u0) * wt22Int (2 + 4 - u1)) +
  x22Nat j0 3 * (wt22Int (3 + 4 - u0) * wt22Int (3 + 4 - u1))

private lemma n2m2_int_bound (j0 u0 u1 : Nat) (hj : j0 < 4) (h0 : u0 < 4) (h1 : u1 < 4)
    (hne : ¬ (u0 = j0 ∧ u1 = j0)) : (sum22Int j0 u0 u1).natAbs < 4 := by
  have hdec : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 4,
      ¬ (b.val = a.val ∧ c.val = a.val) → (sum22Int a.val b.val c.val).natAbs < 4 := by
    decide
  exact hdec ⟨j0, hj⟩ ⟨u0, h0⟩ ⟨u1, h1⟩ hne

private lemma main_2648_n2m2_core (menu : Finset (Fin 2 → Fin 4))
    (hall : ∀ x, admissibleN 4 x → ∃ w ∈ menu, PN 2 2 ≤ |readingN 2 2 x w|)
    (j0 : Fin 4) (c : Nat) (hc0 : stripCount 2 0 = c) (hc1 : stripCount 2 1 = c) (hc_pos : 0 < c) :
    (fun _ : Fin 2 => j0) ∈ menu := by
  by_contra hj0_not
  let x : Fin 4 → ℝ := fun t => (x22Nat j0.val t.val : ℝ) / 2
  have hzn4 : ∀ a b : Nat, a < 4 → b < 4 → ((a : ZMod 4) = (b : ZMod 4) ↔ a = b) := by
    intro a b ha hb
    constructor
    · intro h
      have h1 := zmod_val_of_lt a (by omega : a < 4)
      have h2 := zmod_val_of_lt b (by omega : b < 4)
      rw [h] at h1; omega
    · intro h; rw [h]
  have hdiff4 : ∀ (a b d : Nat), a < 4 → b < 4 → d < 4 →
      ((a : ZMod 4) - (b : ZMod 4) = (2 : ZMod 4) + (d : ZMod 4) ↔ (a + 4 - b) % 4 = (2 + d) % 4) := by
    intro a b d ha hb hd
    have h1 : (a : ZMod 4) - (b : ZMod 4) = (((a + 4 - b) % 4 : Nat) : ZMod 4) := by
      have hz : (((a : Int) - (b : Int) - (((a + 4 - b) % 4 : Nat) : Int) : Int) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by omega)
      push_cast at hz; exact sub_eq_zero.1 hz
    have h2 : (2 : ZMod 4) + (d : ZMod 4) = (((2 + d) % 4 : Nat) : ZMod 4) := by
      have hz : (((2 : Int) + (d : Int) - (((2 + d) % 4 : Nat) : Int) : Int) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by omega)
      push_cast at hz; exact sub_eq_zero.1 hz
    rw [h1, h2, hzn4 _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  have hauto_z4 : ∀ u : ZMod 4,
      (autoA 2 u : ℝ) = ((c * c : Nat) : ℝ) * (wt22Int u.val : ℝ) := by
    intro u
    unfold autoA
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hc0, hc1]
    have hu_eq : u = (u.val : ZMod 4) := (ZMod.natCast_zmod_val u).symm
    have hu_lt : u.val < 4 := u.val_lt
    have hu_cases : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
    rw [hu_eq]
    have h00 := hdiff4 0 0 u.val (by omega) (by omega) hu_lt
    have h01 := hdiff4 0 1 u.val (by omega) (by omega) hu_lt
    have h10 := hdiff4 1 0 u.val (by omega) (by omega) hu_lt
    have h11 := hdiff4 1 1 u.val (by omega) (by omega) hu_lt
    simp only [Nat.cast_zero, Nat.cast_one] at h00 h01 h10 h11
    change (((if (0 : ZMod 4) - (0 : ZMod 4) = (2 : ZMod 4) + (u.val : ZMod 4) then c * c else 0) +
        (if (0 : ZMod 4) - (1 : ZMod 4) = (2 : ZMod 4) + (u.val : ZMod 4) then c * c else 0)) +
        ((if (1 : ZMod 4) - (0 : ZMod 4) = (2 : ZMod 4) + (u.val : ZMod 4) then c * c else 0) +
        (if (1 : ZMod 4) - (1 : ZMod 4) = (2 : ZMod 4) + (u.val : ZMod 4) then c * c else 0)) : Nat) =
      ((c * c : Nat) : ℝ) * (wt22Int (u.val : ZMod 4).val : ℝ)
    simp only [zmod_val_of_lt u.val hu_lt, h00, h01, h10, h11]
    rcases hu_cases with h | h | h | h
    · rw [h]
      simp only [show ¬((0 + 4 - 0) % 4 = (2 + 0) % 4) by omega,
        show ¬((0 + 4 - 1) % 4 = (2 + 0) % 4) by omega,
        show ¬((1 + 4 - 0) % 4 = (2 + 0) % 4) by omega,
        show ¬((1 + 4 - 1) % 4 = (2 + 0) % 4) by omega,
        show wt22Int 0 = 0 from rfl, ↓reduceIte]; norm_num
    · rw [h]
      simp only [show ¬((0 + 4 - 0) % 4 = (2 + 1) % 4) by omega,
        show (0 + 4 - 1) % 4 = (2 + 1) % 4 by omega,
        show ¬((1 + 4 - 0) % 4 = (2 + 1) % 4) by omega,
        show ¬((1 + 4 - 1) % 4 = (2 + 1) % 4) by omega,
        show wt22Int 1 = 1 from rfl, ↓reduceIte]; push_cast; ring
    · rw [h]
      simp only [show (0 + 4 - 0) % 4 = (2 + 2) % 4 by omega,
        show ¬((0 + 4 - 1) % 4 = (2 + 2) % 4) by omega,
        show ¬((1 + 4 - 0) % 4 = (2 + 2) % 4) by omega,
        show (1 + 4 - 1) % 4 = (2 + 2) % 4 by omega,
        show wt22Int 2 = 2 from rfl, ↓reduceIte]; push_cast; ring
    · rw [h]
      simp only [show ¬((0 + 4 - 0) % 4 = (2 + 3) % 4) by omega,
        show ¬((0 + 4 - 1) % 4 = (2 + 3) % 4) by omega,
        show (1 + 4 - 0) % 4 = (2 + 3) % 4 by omega,
        show ¬((1 + 4 - 1) % 4 = (2 + 3) % 4) by omega,
        show wt22Int 3 = 1 from rfl, ↓reduceIte]; push_cast; ring
  have hauto_wt_nat : ∀ a b : Nat, a < 4 → b < 4 →
      (autoA 2 ((a : ZMod 4) - (b : ZMod 4)) : ℝ) = ((c * c : Nat) : ℝ) * (wt22Int (a + 4 - b) : ℝ) := by
    intro a b ha hb
    rw [hauto_z4]
    have hval : ((a : ZMod 4) - (b : ZMod 4)).val = (a + 4 - b) % 4 := by
      have h1 : (a : ZMod 4) - (b : ZMod 4) = (((a + 4 - b) % 4 : Nat) : ZMod 4) := by
        have hz : (((a : Int) - (b : Int) - (((a + 4 - b) % 4 : Nat) : Int) : Int) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by omega)
        push_cast at hz; exact sub_eq_zero.1 hz
      rw [h1, zmod_val_of_lt _ (Nat.mod_lt _ (by omega))]
    have hwt_eq : wt22Int ((a : ZMod 4) - (b : ZMod 4)).val = wt22Int (a + 4 - b) := by
      dsimp only [wt22Int]; rw [hval, Nat.mod_mod]
    rw [hwt_eq]
  have hmass_wt : ∀ (w : Fin 2 → Fin 4) (t : Fin 4),
      (massN 2 2 w t : ℝ) = (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 *
        ((wt22Int (t.val + 4 - (w 0).val) * wt22Int (t.val + 4 - (w 1).val) : Int) : ℝ) := by
    intro w t
    rw [hmass_prod_N 2 2 (by omega), Fin.prod_univ_two,
      hauto_wt_nat t.val (w 0).val t.isLt (w 0).isLt,
      hauto_wt_nat t.val (w 1).val t.isLt (w 1).isLt]
    push_cast; ring
  have hscale4 : scaleN 2 2 = (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 * 6 := by
    dsimp only [scaleN]
    simp_rw [hmass_wt]
    rw [← Finset.mul_sum]
    have hsum6 : (∑ t : Fin 4, ((wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) *
        wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) : Int) : ℝ)) = 6 := by
      rw [Fin.sum_univ_four]
      have h0 : (Fin.ofNat 4 0 : Fin 4).val = 0 := rfl
      simp only [h0, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
        show (3 : Fin 4).val = 3 from rfl, wt22Int]
      norm_num
    rw [hsum6]
  have hP4 : PN 2 2 = 1 / 3 := by
    have hP_eq : PN 2 2 = |readingN 2 2 (parityN 4) (fun _ => Fin.ofNat 4 0)| := hP_eq_N 1 0
    rw [hP_eq]; dsimp only [readingN]
    simp_rw [hmass_wt]
    rw [hscale4]
    have hnum2 : (∑ t : Fin 4, parityN 4 t * ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 *
        ((wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) *
          wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) : Int) : ℝ))) =
        (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 * 2 := by
      have hpull : ∀ t : Fin 4, parityN 4 t * ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 *
          ((wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) *
            wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) : Int) : ℝ)) =
          ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2) *
          ((((-1 : Int) ^ t.val) * (wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) *
            wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val)) : Int) : ℝ) := by
        intro t; dsimp only [parityN]; push_cast; ring
      simp_rw [hpull, ← Finset.mul_sum]
      have hR : (∑ t : Fin 4, ((((-1 : Int) ^ t.val) *
          (wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val) *
           wt22Int (t.val + 4 - (Fin.ofNat 4 0 : Fin 4).val)) : Int) : ℝ)) = 2 := by
        rw [Fin.sum_univ_four]
        have h0 : (Fin.ofNat 4 0 : Fin 4).val = 0 := rfl
        simp only [h0, Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
          show (3 : Fin 4).val = 3 from rfl, wt22Int]
        norm_num
      rw [hR]
    rw [hnum2]
    have hne : (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 ≠ 0 := by positivity
    rw [show (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 * 2 / ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 * 6) = 1 / 3 by
      field_simp [hne]; ring]
    norm_num
  have hx_adm : admissibleN 4 x := by
    refine ⟨?_, ?_⟩
    · dsimp only [x]
      rw [← Finset.sum_div, Fin.sum_univ_four]
      have hj4 : j0.val = 0 ∨ j0.val = 1 ∨ j0.val = 2 ∨ j0.val = 3 := by have := j0.isLt; omega
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
        show (3 : Fin 4).val = 3 from rfl]
      rcases hj4 with hj | hj | hj | hj <;> rw [hj] <;> simp [x22Nat] <;> norm_num
    · have hle : ‖x‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro t; rw [Real.norm_eq_abs]; dsimp only [x, x22Nat]; split_ifs <;> norm_num
      have hge : 1 ≤ ‖x‖ := by
        have h := norm_le_pi_norm x ⟨(j0.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
        simpa [Real.norm_eq_abs, x, x22Nat] using h
      linarith
  obtain ⟨w, hwmem, hwP⟩ := hall x hx_adm
  have hw_ne : w ≠ fun _ => j0 := fun h => hj0_not (h ▸ hwmem)
  have hw_pair_ne : ¬ ((w 0).val = j0.val ∧ (w 1).val = j0.val) := by
    rintro ⟨h0, h1⟩
    apply hw_ne; funext i
    fin_cases i
    · exact Fin.ext h0
    · exact Fin.ext h1
  have hread_lt : |readingN 2 2 x w| < 1 / 3 := by
    dsimp only [readingN]
    simp_rw [hmass_wt]
    rw [hscale4]
    let S : Int := sum22Int j0.val (w 0).val (w 1).val
    have hnum : (∑ t : Fin 4, x t * ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 *
        ((wt22Int (t.val + 4 - (w 0).val) * wt22Int (t.val + 4 - (w 1).val) : Int) : ℝ))) =
        ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 / 2) * (S : ℝ) := by
      have hpull : ∀ t : Fin 4, x t * ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 *
          ((wt22Int (t.val + 4 - (w 0).val) * wt22Int (t.val + 4 - (w 1).val) : Int) : ℝ)) =
          ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 / 2) *
          ((x22Nat j0.val t.val * (wt22Int (t.val + 4 - (w 0).val) * wt22Int (t.val + 4 - (w 1).val)) : Int) : ℝ) := by
        intro t; dsimp only [x]; push_cast; ring
      simp_rw [hpull, ← Finset.mul_sum]
      apply congrArg (((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 / 2) * ·)
      rw [Fin.sum_univ_four]
      dsimp only [S, sum22Int]
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).val = 2 from rfl,
        show (3 : Fin 4).val = 3 from rfl]
      push_cast; rfl
    rw [hnum]
    have hne : (3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 ≠ 0 := by positivity
    rw [show ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 / 2) * (S : ℝ) /
        ((3 : ℝ) ^ 3 * ((c * c : Nat) : ℝ) ^ 2 * 6) = (S : ℝ) / 12 by field_simp [hne]; ring]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hlt4 : (S.natAbs : ℝ) < 4 := by
      exact_mod_cast n2m2_int_bound j0.val (w 0).val (w 1).val j0.isLt (w 0).isLt (w 1).isLt hw_pair_ne
    linarith
  rw [hP4] at hwP
  linarith

private lemma main_2648_n2m2 (menu : Finset (Fin 2 → Fin 4))
    (hall : ∀ x, admissibleN 4 x → ∃ w ∈ menu, PN 2 2 ≤ |readingN 2 2 x w|)
    (j0 : Fin 4) : (fun _ : Fin 2 => j0) ∈ menu := by
  have hc1 : stripCount 2 1 = stripCount 2 0 := stripCount_symm 2 (by omega) 0 (by omega)
  have hc_pos : 0 < stripCount 2 0 := by
    have hC0 := (Cn_props 2 (by omega)).2.1
    rw [poly_eval_zero] at hC0
    unfold Cn at hC0; rw [poly_sum_coeff] at hC0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hC0
    rw [Finset.sum_ite_eq (Finset.range 2) 0, if_pos (Finset.mem_range.2 (by omega))] at hC0
    exact Nat.cast_pos.1 hC0
  exact main_2648_n2m2_core menu hall j0 (stripCount 2 0) rfl hc1 hc_pos

set_option maxHeartbeats 400000 in
private lemma main_2648_n2_gen (k length : Nat) (hk : 1 ≤ k) (hnot22 : ¬ (k + 1 = 2 ∧ length + 2 = 2))
    (menu : Finset (Fin (length + 2) → Fin (2 * (k + 1))))
    (hall : ∀ x, admissibleN (2 * (k + 1)) x → ∃ w ∈ menu,
      haveI : NeZero (length + 2) := ⟨by omega⟩
      haveI : NeZero (2 * (k + 1)) := ⟨by omega⟩
      PN (k + 1) (length + 2) ≤ |readingN (k + 1) (length + 2) x w|)
    (j0 : Fin (2 * (k + 1))) : (fun _ : Fin (length + 2) => j0) ∈ menu := by
  by_contra hj0_not
  let n := k + 1
  let m := length + 2
  let p := 2 * n
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hp4 : 4 ≤ p := by omega
  have h2507 := main_2507 k length
  have hscale_pos : 0 < scaleN n m := hscale_pos_N k length
  have hP_eq : PN n m = |readingN n m (parityN p) (fun _ => Fin.ofNat p 0)| := hP_eq_N k length
  have hP_pos : 0 < PN n m := hP_pos_N k length
  have hF_lower : ∀ x : Fin p → ℝ, PN n m * ‖x‖ ≤ ‖F_linN n m x‖ := hF_lower_N k length hk
  let zero : Fin m → Fin p := fun _ => Fin.ofNat p 0
  let P := PN n m
  let F_lin := F_linN n m
  let parity := parityN p
  have hF_inj : Function.Injective F_lin := by
    intro x1 x2 heq
    have h0 : F_lin (x1 - x2) = 0 := by rw [map_sub, heq, sub_self]
    have hlow := hF_lower (x1 - x2)
    rw [h0, norm_zero] at hlow
    have hnorm0 : ‖x1 - x2‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hF_surj : Function.Surjective F_lin := LinearMap.injective_iff_surjective.1 hF_inj
  have hF_symm : ∀ x y : Fin p → ℝ, ∑ j : Fin p, y j * F_lin x j = ∑ t : Fin p, F_lin y t * x t := by
    intro x y
    simp only [F_lin, F_linN_apply]
    dsimp only [readingN]
    simp only [← mul_div_assoc, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro j _
    rw [hmass_const_N n m hn1, hmass_const_N n m hn1]
    have hneg : ((j.val : ZMod (2 * n)) - (t.val : ZMod (2 * n))) =
        -((t.val : ZMod (2 * n)) - (j.val : ZMod (2 * n))) := by ring
    rw [hneg, autoA_neg]
    ring
  have hF_sum : ∀ x : Fin p → ℝ, ∑ j : Fin p, F_lin x j = ∑ t : Fin p, x t := by
    intro x
    have h1 := hF_symm x (fun _ => 1)
    simp only [one_mul] at h1
    rw [h1]
    apply Finset.sum_congr rfl; intro t _
    have hconst1 : F_lin (fun _ => 1) t = 1 := by
      dsimp only [F_lin]; rw [F_linN_apply]; dsimp only [readingN]
      simp only [one_mul]
      rw [div_eq_one_iff_eq (ne_of_gt hscale_pos)]
      dsimp only [scaleN]
      let eZ : Fin p ≃ ZMod p :=
        { toFun := fun a => (a.val : ZMod p)
          invFun := fun u => ⟨u.val, u.val_lt⟩
          left_inv := fun a => Fin.ext (zmod_val_of_lt a.val a.isLt)
          right_inv := fun u => ZMod.natCast_zmod_val u }
      rw [← Equiv.sum_comp eZ.symm, ← Equiv.sum_comp eZ.symm]
      refine Fintype.sum_equiv (Equiv.subRight (t.val : ZMod p)) _ _ fun u => ?_
      simp only [Equiv.subRight_apply]
      rw [hmass_const_N n m hn1, hmass_zero_N n m hn1]
      have hu1 : ((eZ.symm u).val : ZMod (2 * n)) = u := ZMod.natCast_zmod_val u
      have hu2 : ((eZ.symm (u - (t.val : ZMod p))).val : ZMod (2 * n)) = u - (t.val : ZMod p) :=
        ZMod.natCast_zmod_val (u - (t.val : ZMod p))
      rw [hu1, hu2]
    rw [hconst1, one_mul]
  have hF_par : ∀ j : Fin p, F_lin parity j = parity j * readingN n m parity zero := by
    intro j
    dsimp only [F_lin]; rw [F_linN_apply]; dsimp only [readingN]
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    let eZ : Fin p ≃ ZMod p :=
      { toFun := fun a => (a.val : ZMod p)
        invFun := fun u => ⟨u.val, u.val_lt⟩
        left_inv := fun a => Fin.ext (zmod_val_of_lt a.val a.isLt)
        right_inv := fun u => ZMod.natCast_zmod_val u }
    rw [← Equiv.sum_comp eZ.symm, ← Equiv.sum_comp eZ.symm]
    refine Fintype.sum_equiv (Equiv.subRight (j.val : ZMod p)) _ _ fun u => ?_
    simp only [Equiv.subRight_apply]
    rw [hmass_const_N n m hn1, hmass_zero_N n m hn1]
    have hu1 : ((eZ.symm u).val : ZMod (2 * n)) = u := ZMod.natCast_zmod_val u
    have hu2 : ((eZ.symm (u - (j.val : ZMod p))).val : ZMod (2 * n)) = u - (j.val : ZMod p) :=
      ZMod.natCast_zmod_val (u - (j.val : ZMod p))
    rw [hu1, hu2]
    have hpar_mul : parity (eZ.symm u) = parity j * parity (eZ.symm (u - (j.val : ZMod p))) := by
      dsimp only [parity, parityN, eZ, Equiv.coe_fn_symm_mk]
      rw [← pow_add]
      have hmod2 : u.val % 2 = (j.val + (u - (j.val : ZMod p)).val) % 2 := by
        have hcong : (((u.val : Int) - ((j.val : Int) + ((u - (j.val : ZMod p)).val : Int)) : Int) : ZMod (2 * n)) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hcong
        have heven : ((2 * n : Nat) : Int) * q = 2 * ((n : Int) * q) := by push_cast; ring
        omega
      calc ((-1 : ℝ) ^ u.val) = (-1 : ℝ) ^ (u.val % 2) := neg_one_pow_eq_pow_mod_two u.val
        _ = (-1 : ℝ) ^ ((j.val + (u - (j.val : ZMod p)).val) % 2) := by rw [hmod2]
        _ = (-1 : ℝ) ^ (j.val + (u - (j.val : ZMod p)).val) := (neg_one_pow_eq_pow_mod_two _).symm
    rw [hpar_mul]; ring
  have hP_ne : P ≠ 0 := ne_of_gt hP_pos
  let s : ℝ := if 0 ≤ readingN n m parity zero then 1 else -1
  have hs_sq : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_read : s * readingN n m parity zero = P := by
    dsimp only [P]; rw [hP_eq]; dsimp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    linarith
  let σ0 : ℝ := parity j0
  have hσ0_sq : σ0 * σ0 = 1 := by
    dsimp only [σ0, parity, parityN]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hσ0_abs : |σ0| = 1 := by
    dsimp only [σ0, parity, parityN]; rw [abs_pow, abs_neg, abs_one, one_pow]
  let v : Fin p → ℝ := fun j => if j = j0 then 0 else σ0 * parity j + 1 / ((p : ℝ) - 1)
  have hpar_sum0 : ∑ j : Fin p, parity j = 0 := by
    dsimp only [parity, parityN]
    rw [Fin.sum_univ_eq_sum_range (fun t => (-1 : ℝ) ^ t)]
    have h2 : p = 2 * n := rfl
    rw [h2, sum_range_two_mul]
    apply Finset.sum_eq_zero; intro j _
    rw [pow_succ, pow_mul]; norm_num
  have hpe : ∑ j ∈ Finset.univ.erase j0, parity j = -σ0 := by
    have := Finset.add_sum_erase Finset.univ parity (Finset.mem_univ j0)
    rw [hpar_sum0] at this; dsimp only [σ0]; linarith
  have hv_sum0 : ∑ j : Fin p, v j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ j0)]
    have hv0 : v j0 = 0 := by simp [v]
    rw [hv0, zero_add]
    have hrest : ∑ j ∈ Finset.univ.erase j0, v j =
        σ0 * (∑ j ∈ Finset.univ.erase j0, parity j) +
        ∑ j ∈ Finset.univ.erase j0, (1 / ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_erase] at hj
      simp [v, hj.1]
    rw [hrest, hpe, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have : σ0 * -σ0 = -1 := by linarith [hσ0_sq]
    rw [this]
    field_simp [ne_of_gt hp1_pos]; ring
  have hv_dot : ∑ j : Fin p, (σ0 * parity j) * v j = (p : ℝ) * (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => (σ0 * parity j) * v j) (Finset.mem_univ j0)]
    have hv0 : v j0 = 0 := by simp [v]
    rw [hv0, mul_zero, zero_add]
    have hrest : ∑ j ∈ Finset.univ.erase j0, (σ0 * parity j) * v j =
        (∑ _j ∈ Finset.univ.erase j0, (1 : ℝ)) +
        (σ0 / ((p : ℝ) - 1)) * (∑ j ∈ Finset.univ.erase j0, parity j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_erase] at hj
      dsimp only [v]; rw [if_neg hj.1]
      have hpj2 : parity j * parity j = 1 := by
        dsimp only [parity, parityN]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (σ0 * parity j) * (σ0 * parity j + 1 / ((p : ℝ) - 1))
            = (σ0 * σ0) * (parity j * parity j) + σ0 / ((p : ℝ) - 1) * parity j := by ring
        _ = 1 + σ0 / ((p : ℝ) - 1) * parity j := by rw [hσ0_sq, hpj2]; ring
    rw [hrest, hpe, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hmul : σ0 / ((p : ℝ) - 1) * -σ0 = -(1 / ((p : ℝ) - 1)) := by
      have : σ0 * -σ0 = -1 := by linarith [hσ0_sq]
      calc
        σ0 / ((p : ℝ) - 1) * -σ0 = (σ0 * -σ0) / ((p : ℝ) - 1) := by ring
        _ = -(1 / ((p : ℝ) - 1)) := by rw [this]; ring
    rw [hmul]
    field_simp [ne_of_gt hp1_pos]; ring
  obtain ⟨u, hu⟩ := hF_surj v
  have hu_sum0 : ∑ t : Fin p, u t = 0 := by
    rw [← hF_sum u, hu, hv_sum0]
  let α : ℝ := ((p : ℝ) - 2) / (((p : ℝ) - 1) * P)
  have hu_dot : ∑ t : Fin p, (s * σ0 * parity t) * u t = (p : ℝ) * α := by
    have h1 : ∀ t : Fin p, (s * σ0 * parity t) = (1 / P) * F_lin (fun j => σ0 * parity j) t := by
      intro t
      have hlin : F_lin (fun j => σ0 * parity j) t = σ0 * F_lin parity t := by
        change F_lin (σ0 • parity) t = σ0 * F_lin parity t
        rw [map_smul]; rfl
      rw [hlin, hF_par t]
      have hsp : s * P = readingN n m parity zero := by
        calc
          s * P = s * (s * readingN n m parity zero) := by rw [hs_read]
          _ = (s * s) * readingN n m parity zero := by ring
          _ = readingN n m parity zero := by rw [hs_sq, one_mul]
      rw [← hsp]
      field_simp [hP_ne]
    have h2 : ∑ t : Fin p, (s * σ0 * parity t) * u t =
        (1 / P) * ∑ t : Fin p, F_lin (fun j => σ0 * parity j) t * u t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      rw [h1 t]; ring
    rw [h2, ← hF_symm u (fun j => σ0 * parity j), hu, hv_dot]
    dsimp only [α]; field_simp [ne_of_gt hp1_pos, hP_ne]
  have hex_t1 : ∃ t1 : Fin p, (s * σ0 * parity t1) * u t1 < α := by
    by_contra hge_all
    push_neg at hge_all
    have hall_eq : ∀ t : Fin p, (s * σ0 * parity t) * u t = α := by
      intro t
      by_contra hne
      have hlt : α < (s * σ0 * parity t) * u t := lt_of_le_of_ne (hge_all t) (Ne.symm hne)
      have hsum_gt : (p : ℝ) * α < ∑ j : Fin p, (s * σ0 * parity j) * u j := by
        have hc : (p : ℝ) * α = ∑ _j : Fin p, α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hc]
        exact Finset.sum_lt_sum (fun j _ => hge_all j) ⟨t, Finset.mem_univ t, hlt⟩
      linarith
    have hu_par : u = (α * s * σ0) • parity := by
      funext t
      have ht := hall_eq t
      have hpt2 : parity t * parity t = 1 := by
        dsimp only [parity, parityN]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsq1 : (s * σ0 * parity t) * (s * σ0 * parity t) = 1 := by
        calc
          (s * σ0 * parity t) * (s * σ0 * parity t)
              = (s * s) * (σ0 * σ0) * (parity t * parity t) := by ring
          _ = 1 := by rw [hs_sq, hσ0_sq, hpt2]; ring
      calc
        u t = ((s * σ0 * parity t) * (s * σ0 * parity t)) * u t := by rw [hsq1, one_mul]
        _ = (s * σ0 * parity t) * ((s * σ0 * parity t) * u t) := by ring
        _ = (s * σ0 * parity t) * α := by rw [ht]
        _ = ((α * s * σ0) • parity) t := by simp [Pi.smul_apply, smul_eq_mul]; ring
    have hv0_eq : v j0 = (α * s * σ0) * (parity j0 * readingN n m parity zero) := by
      rw [← hu, hu_par, map_smul]; simp [Pi.smul_apply, smul_eq_mul, hF_par j0]
    have hv0_0 : v j0 = 0 := by simp [v]
    rw [hv0_0] at hv0_eq
    have hval_rhs : (α * s * σ0) * (parity j0 * readingN n m parity zero) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      dsimp only [α]
      have hsp : s * readingN n m parity zero = P := hs_read
      have hσ : σ0 * parity j0 = 1 := hσ0_sq
      calc
        (((p : ℝ) - 2) / (((p : ℝ) - 1) * P) * s * σ0) * (parity j0 * readingN n m parity zero)
            = (((p : ℝ) - 2) / (((p : ℝ) - 1) * P)) * (σ0 * parity j0) * (s * readingN n m parity zero) := by ring
        _ = (((p : ℝ) - 2) / (((p : ℝ) - 1) * P)) * 1 * P := by rw [hσ, hsp]
        _ = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by field_simp [hP_ne, ne_of_gt hp1_pos]
    rw [hval_rhs] at hv0_eq
    have hp2_pos : (0 : ℝ) < ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
      exact div_pos (by linarith) hp1_pos
    linarith
  obtain ⟨t1, ht1⟩ := hex_t1
  let nonConst : Finset (Fin m → Fin p) :=
    Finset.univ.filter (fun w : Fin m → Fin p => ¬ ∀ i j : Fin m, w i = w j)
  have hnc_lt : ∀ w ∈ nonConst, |readingN n m parity w| < P := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hle : |readingN n m parity w| ≤ P := by
      dsimp only [P]; rw [hP_eq, hread_par_abs_N k length w, hread_par_abs_N k length zero]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h2507.2 w).2.1) (le_of_lt hscale_pos)
    refine lt_of_le_of_ne hle fun heq => hw.2 ?_
    dsimp only [P] at heq
    rw [hP_eq, hread_par_abs_N k length w, hread_par_abs_N k length zero] at heq
    have hnat_R : ((∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m w t : Int)).natAbs : ℝ) =
        ((∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m zero t : Int)).natAbs : ℝ) := by
      exact (div_left_inj' (ne_of_gt hscale_pos)).1 heq
    have hnat : (∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m w t : Int)).natAbs =
        (∑ t : Fin p, ((-1 : Int) ^ t.val) * (massN n m zero t : Int)).natAbs :=
      Nat.cast_injective hnat_R
    have hiff := (h2507.2 w).2.2.1 hnat
    rw [if_neg hnot22] at hiff
    exact hiff
  have hnc_ne : nonConst.Nonempty := by
    let w0 : Fin m → Fin p := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨w0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hall_eq => ?_⟩⟩
    have h01 := congrArg Fin.val (hall_eq ⟨0, by omega⟩ ⟨1, by omega⟩)
    simp [w0] at h01
    omega
  let η : ℝ := nonConst.inf' hnc_ne (fun w => P - |readingN n m parity w|)
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro w hw; linarith [hnc_lt w hw]
  have hη_le : ∀ w ∈ nonConst, |readingN n m parity w| ≤ P - η := by
    intro w hw
    have : η ≤ P - |readingN n m parity w| := Finset.inf'_le (fun w => P - |readingN n m parity w|) hw
    linarith
  let ε : ℝ := min (((p : ℝ) - 1) / (4 * (p : ℝ))) (η / (2 * P * ((1 + P) * ‖u‖ + 1)))
  have hε_pos : 0 < ε := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have h1 : 0 < ((p : ℝ) - 1) / (4 * (p : ℝ)) := div_pos hp1_pos (by linarith)
    have h2 : 0 < η / (2 * P * ((1 + P) * ‖u‖ + 1)) := by
      have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
      have hden : 0 < 2 * P * ((1 + P) * ‖u‖ + 1) := by positivity
      exact div_pos hη_pos hden
    exact lt_min h1 h2
  have hε_le1 : ε ≤ ((p : ℝ) - 1) / (4 * (p : ℝ)) := min_le_left _ _
  have hε_le2 : ε ≤ η / (2 * P * ((1 + P) * ‖u‖ + 1)) := min_le_right _ _
  let z : Fin p → ℝ := ((s * σ0 / P) • parity) - (ε • u)
  have hz_sum0 : ∑ t : Fin p, z t = 0 := by
    dsimp only [z]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hpar_sum0, hu_sum0]; ring
  have hz_norm_gt : (1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1))) / P < ‖z‖ := by
    have ht1_le : |z t1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z t1
    have hsign_abs : |s * σ0 * parity t1| = 1 := by
      rw [abs_mul, abs_mul, hs_abs, hσ0_abs]
      dsimp only [parity, parityN]; rw [abs_pow, abs_neg, abs_one, one_pow]; norm_num
    have hval_t1 : (s * σ0 * parity t1) * z t1 = 1 / P - ε * ((s * σ0 * parity t1) * u t1) := by
      dsimp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hpt2 : parity t1 * parity t1 = 1 := by
        dsimp only [parity, parityN]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (s * σ0 * parity t1) * (s * σ0 / P * parity t1 - ε * u t1)
            = (s * s) * (σ0 * σ0) * (parity t1 * parity t1) / P - ε * ((s * σ0 * parity t1) * u t1) := by ring
        _ = 1 / P - ε * ((s * σ0 * parity t1) * u t1) := by rw [hs_sq, hσ0_sq, hpt2]; ring
    have h1 : (1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1))) / P < (s * σ0 * parity t1) * z t1 := by
      rw [hval_t1]
      have hα_eq : (1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1))) / P = 1 / P - ε * α := by
        dsimp only [α]; field_simp [ne_of_gt hp1_pos, ne_of_gt hP_pos]
      rw [hα_eq]
      have : ε * ((s * σ0 * parity t1) * u t1) < ε * α := mul_lt_mul_of_pos_left ht1 hε_pos
      linarith
    have h2 : (s * σ0 * parity t1) * z t1 ≤ |z t1| := by
      calc
        (s * σ0 * parity t1) * z t1 ≤ |(s * σ0 * parity t1) * z t1| := le_abs_self _
        _ = |s * σ0 * parity t1| * |z t1| := abs_mul _ _
        _ = |z t1| := by rw [hsign_abs, one_mul]
    linarith
  have hnum_pos : 0 < 1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
    have hp4R : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hbound : ε * (((p : ℝ) - 2) / ((p : ℝ) - 1)) ≤ 1 / 4 := by
      have hle_frac : ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hp1_pos)
      have h1 : ε * (((p : ℝ) - 2) / ((p : ℝ) - 1)) ≤
          (((p : ℝ) - 1) / (4 * (p : ℝ))) * ((p : ℝ) / ((p : ℝ) - 1)) := by
        exact mul_le_mul hε_le1 hle_frac (div_nonneg (by linarith) (le_of_lt hp1_pos))
          (le_of_lt (div_pos hp1_pos (by linarith)))
      have h2 : (((p : ℝ) - 1) / (4 * (p : ℝ))) * ((p : ℝ) / ((p : ℝ) - 1)) = 1 / 4 := by
        field_simp [ne_of_gt hp1_pos, show (p : ℝ) ≠ 0 by linarith]
      linarith
    linarith
  have hz_norm_pos : 0 < ‖z‖ := lt_trans (div_pos hnum_pos hP_pos) hz_norm_gt
  let x : Fin p → ℝ := (‖z‖⁻¹) • z
  have hx_adm : admissibleN p x := by
    refine ⟨?_, ?_⟩
    · dsimp only [x]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz_sum0, mul_zero]
    · dsimp only [x]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_norm_pos,
        inv_mul_cancel₀ (ne_of_gt hz_norm_pos)]
  obtain ⟨w, hwmem, hwP⟩ := hall x hx_adm
  have hread_scale : |readingN n m x w| = |readingN n m z w| / ‖z‖ := by
    have hlin : readingN n m x w = ‖z‖⁻¹ * readingN n m z w := by
      dsimp only [readingN, x, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro t _; ring
    rw [hlin, abs_mul, abs_inv, abs_of_pos hz_norm_pos, inv_mul_eq_div]
  rw [hread_scale, le_div_iff₀ hz_norm_pos] at hwP
  by_cases hwc : ∀ i j : Fin m, w i = w j
  · let j1 : Fin p := w ⟨0, by omega⟩
    have hw_eq : w = fun _ => j1 := funext fun i => hwc i ⟨0, by omega⟩
    have hj1_ne : j1 ≠ j0 := fun h => hj0_not (by rw [← h, ← hw_eq]; exact hwmem)
    have hFz : readingN n m z w = σ0 * parity j1 - ε * v j1 := by
      rw [hw_eq]
      change F_lin z j1 = σ0 * parity j1 - ε * v j1
      dsimp only [z]
      rw [map_sub, map_smul, map_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, hF_par j1]
      have h1 : s * σ0 / P * (parity j1 * readingN n m parity zero) = σ0 * parity j1 := by
        have : s * readingN n m parity zero = P := hs_read
        calc
          s * σ0 / P * (parity j1 * readingN n m parity zero)
              = (σ0 * parity j1) * (s * readingN n m parity zero) / P := by ring
          _ = (σ0 * parity j1) * P / P := by rw [this]
          _ = σ0 * parity j1 := by field_simp [hP_ne]
      rw [h1]
    have hFz_le : |readingN n m z w| ≤ 1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
      rw [hFz]
      dsimp only [v]; rw [if_neg hj1_ne]
      have hsp_cases : σ0 * parity j1 = 1 ∨ σ0 * parity j1 = -1 := by
        have hsq : (σ0 * parity j1) ^ 2 = 1 := by
          have hpj2 : parity j1 * parity j1 = 1 := by
            dsimp only [parity, parityN]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            (σ0 * parity j1) ^ 2 = (σ0 * σ0) * (parity j1 * parity j1) := by ring
            _ = 1 := by rw [hσ0_sq, hpj2]; ring
        exact sq_eq_one_iff.1 hsq
      have hp4R : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
      rcases hsp_cases with hsp | hsp
      · rw [hsp]
        have heq1 : 1 - ε * (1 + 1 / ((p : ℝ) - 1)) = 1 - ε * ((p : ℝ) / ((p : ℝ) - 1)) := by
          field_simp [ne_of_gt hp1_pos]; ring
        rw [heq1]
        have hpos1 : 0 ≤ 1 - ε * ((p : ℝ) / ((p : ℝ) - 1)) := by
          have hmul : ε * ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 / 4 := by
            have hfrac_nn : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := div_nonneg (by linarith) (le_of_lt hp1_pos)
            have h1 := mul_le_mul_of_nonneg_right hε_le1 hfrac_nn
            have h2 : (((p : ℝ) - 1) / (4 * (p : ℝ))) * ((p : ℝ) / ((p : ℝ) - 1)) = 1 / 4 := by
              field_simp [ne_of_gt hp1_pos, show (p : ℝ) ≠ 0 by linarith]
            linarith
          linarith
        rw [abs_of_nonneg hpos1]
        have : ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hp1_pos)
        nlinarith
      · rw [hsp]
        have heq2 : -1 - ε * (-1 + 1 / ((p : ℝ) - 1)) = -(1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1))) := by
          field_simp [ne_of_gt hp1_pos]; ring
        rw [heq2, abs_neg, abs_of_pos hnum_pos]
    have hPnorm : 1 - ε * (((p : ℝ) - 2) / ((p : ℝ) - 1)) < P * ‖z‖ := by
      have := (div_lt_iff₀ hP_pos).1 hz_norm_gt
      linarith
    linarith
  · have hw_nc : w ∈ nonConst := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwc⟩
    have hpar_le := hη_le w hw_nc
    have hread_z_eq : readingN n m z w = (s * σ0 / P) * readingN n m parity w - ε * readingN n m u w := by
      dsimp only [readingN, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro t _; ring
    have hread_z_le : |readingN n m z w| ≤ (1 / P) * (P - η) + ε * ‖u‖ := by
      rw [hread_z_eq]
      have htri := abs_sub ((s * σ0 / P) * readingN n m parity w) (ε * readingN n m u w)
      have h1 : |(s * σ0 / P) * readingN n m parity w| = (1 / P) * |readingN n m parity w| := by
        rw [abs_mul, abs_div, abs_mul, hs_abs, hσ0_abs, abs_of_pos hP_pos]; ring
      have h2 : |ε * readingN n m u w| ≤ ε * ‖u‖ := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_left (hread_abs_le_norm_N k length u w) (le_of_lt hε_pos)
      have h3 : (1 / P) * |readingN n m parity w| ≤ (1 / P) * (P - η) :=
        mul_le_mul_of_nonneg_left hpar_le (div_nonneg zero_le_one (le_of_lt hP_pos))
      linarith
    have hz_lower2 : 1 / P - ε * ‖u‖ ≤ ‖z‖ := by
      have hpar_norm : ‖(s * σ0 / P) • parity‖ = 1 / P := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hs_abs, hσ0_abs, abs_of_pos hP_pos]
        have hpn1 : ‖parity‖ = 1 := by
          have hle : ‖parity‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg (by norm_num)]
            intro t; rw [Real.norm_eq_abs]; dsimp [parity, parityN]; rw [abs_pow, abs_neg, abs_one, one_pow]
          have hge : 1 ≤ ‖parity‖ := by
            have := norm_le_pi_norm parity ⟨0, by omega⟩
            simpa [Real.norm_eq_abs, parity, parityN] using this
          linarith
        rw [hpn1]; ring
      have htri := norm_sub_norm_le ((s * σ0 / P) • parity) (ε • u)
      rw [hpar_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos] at htri
      dsimp only [z]; linarith
    have hgap : (1 / P) * (P - η) + ε * ‖u‖ < P * (1 / P - ε * ‖u‖) := by
      have h1 : (1 / P) * (P - η) = 1 - η / P := by field_simp [hP_ne]
      have h2 : P * (1 / P - ε * ‖u‖) = 1 - ε * P * ‖u‖ := by field_simp [hP_ne]
      rw [h1, h2]
      have hden_pos : 0 < (1 + P) * ‖u‖ + 1 := by
        have : 0 ≤ ‖u‖ := norm_nonneg u; positivity
      have hmul : ε * ((1 + P) * ‖u‖ + 1) ≤ η / (2 * P) := by
        have hle := mul_le_mul_of_nonneg_right hε_le2 (le_of_lt hden_pos)
        have heq : η / (2 * P * ((1 + P) * ‖u‖ + 1)) * ((1 + P) * ‖u‖ + 1) = η / (2 * P) := by
          field_simp [hP_ne, ne_of_gt hden_pos]
        linarith
      have hstrict : ε * ((1 + P) * ‖u‖) < η / P := by
        have hlt1 : ε * ((1 + P) * ‖u‖) < ε * ((1 + P) * ‖u‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) hε_pos
        have hlt2 : η / (2 * P) < η / P := by
          have : 0 < η / (2 * P) := div_pos hη_pos (by linarith)
          have : η / P = 2 * (η / (2 * P)) := by ring
          linarith
        linarith
      have hsum_eq : ε * ‖u‖ + ε * P * ‖u‖ = ε * ((1 + P) * ‖u‖) := by ring
      linarith
    have hPz : P * (1 / P - ε * ‖u‖) ≤ P * ‖z‖ :=
      mul_le_mul_of_nonneg_left hz_lower2 (le_of_lt hP_pos)
    linarith

private lemma card_filter_congr_eq {α : Type*} (i1 i2 : Fintype α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α i1)).card =
    (@Finset.filter α q dq (@Finset.univ α i2)).card := by
  cases Subsingleton.elim i1 i2
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h a

private lemma pi_norm_eq_of_decEq {α β : Type*} [Fintype α] [Fintype β]
    (d1 d2 : DecidableEq α) (f : (α → β) → ℝ) :
    @norm ((α → β) → ℝ)
      (@NormedRing.toNorm _ (@Pi.normedRing (α → β) (fun _ => ℝ)
        (@Pi.instFintype α (fun _ => β) d1 _ _) (fun _ => Real.normedCommRing.toNormedRing))) f =
    @norm ((α → β) → ℝ)
      (@NormedRing.toNorm _ (@Pi.normedRing (α → β) (fun _ => ℝ)
        (@Pi.instFintype α (fun _ => β) d2 _ _) (fun _ => Real.normedCommRing.toNormedRing))) f := by
  cases Subsingleton.elim d1 d2; rfl

-- Main 2648 theorem using massN
private lemma main_2648 (k length : Nat) :
    let n := k + 1
    let m := length + 2
    let p := 2 * n
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero p := ⟨by omega⟩
    ∀ menu : Finset (Fin m → Fin p),
      (∀ x, admissibleN p x → ∃ w ∈ menu, PN n m ≤ |readingN n m x w|) ↔
        (if n = 1 then ∃ j : Fin p, (fun _ : Fin m => j) ∈ menu
         else ∀ j : Fin p, (fun _ : Fin m => j) ∈ menu) := by
  intro n m p menu
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  by_cases hn_one : n = 1
  · rw [if_pos hn_one]
    have hk0 : k = 0 := by omega
    subst hk0
    exact main_2648_n1 length menu
  · rw [if_neg hn_one]
    have hk1 : 1 ≤ k := by omega
    constructor
    · intro hall j0
      by_cases h22 : k + 1 = 2 ∧ length + 2 = 2
      · have hk1' : k = 1 := by omega
        have hl0 : length = 0 := by omega
        subst hk1'; subst hl0
        exact main_2648_n2m2 menu hall j0
      · exact main_2648_n2_gen k length hk1 h22 menu hall j0
    · intro hmenu x ⟨_, hxnorm⟩
      have hlow := hF_lower_N k length hk1 x
      rw [hxnorm, mul_one] at hlow
      obtain ⟨j0, hj0⟩ := exists_argmax_norm (F_linN n m x)
      refine ⟨fun _ => j0, hmenu j0, ?_⟩
      rw [F_linN_apply] at hj0
      linarith


end

end PEqualNP.Outside.L_lib_2648_aux

open PEqualNP.Outside.L_lib_2648_aux in
theorem PEqualNP.Outside.L_lib_2648 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k length : Nat,
  let n := k+1
  let m := length+2
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
    let Y := bottom (m)
    let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < m,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
  let scale : ℝ := ∑ t : Fin p, (mass (fun _ => Fin.ofNat p 0) t : ℝ)
  let reading := fun (x : Fin p → ℝ) (w : Fin m → Fin p) =>
    (∑ t : Fin p, x t * (mass w t : ℝ)) / scale
  let admissible := fun (x : Fin p → ℝ) => (∑ t : Fin p, x t) = 0 ∧ ‖x‖ = 1
  let parity := fun t : Fin p => (-1 : ℝ)^t.val
  let P := ‖fun w : Fin m → Fin p => reading parity w‖
  ∀ menu : Finset (Fin m → Fin p),
    (∀ x, admissible x → ∃ w ∈ menu, P ≤ |reading x w|) ↔
      (if n = 1 then ∃ j : Fin p, (fun _ : Fin m => j) ∈ menu
       else ∀ j : Fin p, (fun _ : Fin m => j) ∈ menu) := by
  intro k length n m p h bottom mass scale reading admissible parity P menu
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  have hmain := main_2648 k length menu
  have hmass_eq : ∀ (word : Fin m → Fin p) (t : Fin p), mass word t = massN n m word t := by
    intro word t
    dsimp only [mass, massN]
    refine card_filter_congr_eq _ _ _ _ fun f => ?_
    dsimp only [okN, liveN, bottomN, h, p, bottom, m, n]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · refine forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      refine and_congr ?_ (and_congr ?_ (forall_congr' fun i => imp_congr_right fun _ => and_congr ?_ ?_)) <;>
        (congr 1; split_ifs <;> rfl)
    · refine forall_congr' fun i => imp_congr_right fun _ => ?_
      have hstep : ∀ a b : Fin 3,
          (@ite Int ((a.val + 1) % 3 = b.val) (Classical.propDecidable _) 1 (-1)) = step3 a b := by
        intro a b; unfold step3; split_ifs <;> rfl
      simp only [hstep]
  have hscale_eq : scale = scaleN n m := by
    dsimp only [scale, scaleN]; simp_rw [hmass_eq]; rfl
  have hread_eq : ∀ (x : Fin p → ℝ) (w : Fin m → Fin p),
      reading x w = readingN n m x w := by
    intro x w; dsimp only [reading, readingN]; rw [hscale_eq]; simp_rw [hmass_eq]; rfl
  have hP_eq : P = PN n m := by
    dsimp only [P, PN]
    have hfun : (fun w : Fin m → Fin p => reading parity w) =
        (fun w : Fin m → Fin p => readingN n m (parityN (2 * n)) w) :=
      funext (fun w => hread_eq parity w)
    rw [hfun]
    exact pi_norm_eq_of_decEq (fun a b => Classical.propDecidable (a = b)) (instDecidableEqFin m) _
  have hadm_eq : ∀ x : Fin p → ℝ, admissible x ↔ admissibleN p x := fun _ => Iff.rfl
  rw [hP_eq]
  simp_rw [hread_eq, hadm_eq]
  have hite : (@ite Prop (k + 1 = 1) (instDecidableEqNat (k + 1) 1)
      (∃ j : Fin p, (fun _ : Fin m => j) ∈ menu)
      (∀ j : Fin p, (fun _ : Fin m => j) ∈ menu)) ↔
      (@ite Prop (n = 1) (Classical.propDecidable (n = 1))
        (∃ j : Fin p, (fun _ : Fin m => j) ∈ menu)
        (∀ j : Fin p, (fun _ : Fin m => j) ∈ menu)) := by
    by_cases h1 : k + 1 = 1 <;> simp [n, h1]
  exact hmain.trans hite
