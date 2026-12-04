import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDefs

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma extBwdCard {t a1 x1 : ℕ} (ht : 1 ≤ t) (haBound : a1 < 3) (hx1 : x1 < LVal t) :
    ((Finset.range (LVal t)).filter (fun x => extFwd t ((a1+2)%3) x x1 = true)).card = qVal t -
      if (a1 = 1 ∧ x1 < hVal t) ∨ (a1 = 2 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t) ∨
         (a1 = 0 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t)
      then 1 else 0 := by
  have hL_pos : 0 < LVal t := by have := q_lt_L ht; omega
  have hqL := q_lt_L ht
  have hhq := h_lt_q ht
  have h2hL := two_h_lt_L ht
  let fwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun y => extFwd t a1 x1 y = true)
  let aPrev : ℕ := (a1 + 2) % 3
  let bwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun x => extFwd t aPrev x x1 = true)
  change bwdSet.card = _
  let Q := (Finset.range (qVal t)).filter (fun diff =>
    let xv := (x1 + LVal t - diff) % LVal t
    ¬ (aPrev = 0 ∧ diff = 0 ∧ xv < hVal t) ∧
    ¬ (aPrev = 1 ∧ diff = 0 ∧ hVal t ≤ xv ∧ xv < 2 * hVal t) ∧
    ¬ (aPrev = 2 ∧ diff = hVal t ∧ xv < hVal t))
  have hbij : bwdSet.card = Q.card := by
    refine Finset.card_bij (fun x _ => (x1 + LVal t - x) % LVal t) ?_ ?_ ?_
    · intro x hx
      have hx_lt : x < LVal t := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have h := (extFwd_iff t aPrev x x1).mp (Finset.mem_filter.mp hx).2
      have hxv : (x1 + LVal t - (x1 + LVal t - x) % LVal t) % LVal t = x :=
        mod_sub_self_cancel hx1 hx_lt
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, ?_⟩
      dsimp only; rw [hxv]; exact h.2
    · intro x1a hx1a x2a hx2a heq
      have c1 := mod_sub_self_cancel hx1 (Finset.mem_range.mp (Finset.mem_filter.mp hx1a).1)
      have c2 := mod_sub_self_cancel hx1 (Finset.mem_range.mp (Finset.mem_filter.mp hx2a).1)
      rw [heq] at c1; omega
    · intro diff hdiff
      have hd_lt : diff < qVal t := Finset.mem_range.mp (Finset.mem_filter.mp hdiff).1
      have hd_prop := (Finset.mem_filter.mp hdiff).2
      let x : ℕ := (x1 + LVal t - diff) % LVal t
      have hx_lt : x < LVal t := Nat.mod_lt _ hL_pos
      have hrec : (x1 + LVal t - x) % LVal t = diff := mod_sub_self_cancel hx1 (lt_trans hd_lt hqL)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, ?_⟩, hrec⟩
      rw [extFwd_iff, hrec]; exact ⟨hd_lt, hd_prop⟩
  rw [hbij]
  have h0_sub : (x1 + LVal t - 0) % LVal t = x1 := by
    rw [Nat.sub_zero, add_mod_self, Nat.mod_eq_of_lt hx1]
  have hh_sub : (x1 + LVal t - hVal t) % LVal t < hVal t ↔ hVal t ≤ x1 ∧ x1 < 2 * hVal t := by
    by_cases hle : hVal t ≤ x1
    · rw [show x1 + LVal t - hVal t = (x1 - hVal t) + LVal t by omega, add_mod_self,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hdel : (a1 = 1 ∧ x1 < hVal t) ∨ (a1 = 2 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t) ∨
      (a1 = 0 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t)
  · rw [if_pos hdel]
    let badDiff : ℕ := if a1 = 0 then hVal t else 0
    have hbad_mem : badDiff ∈ Finset.range (qVal t) := by
      dsimp [badDiff]; split_ifs <;> exact Finset.mem_range.mpr (by omega)
    have hQeq : Q = (Finset.range (qVal t)).erase badDiff := by
      ext diff; simp only [Q, Finset.mem_filter, Finset.mem_erase, ne_eq]
      rcases hdel with ⟨ha1, hx⟩ | ⟨ha2, hx1a, hx1b⟩ | ⟨ha0, hx1a, hx1b⟩
      · have hap : aPrev = 0 := by dsimp [aPrev]; omega
        have hb : badDiff = 0 := by dsimp [badDiff]; simp [ha1]
        rw [hb]; constructor
        · rintro ⟨hr, h1, _, _⟩; exact ⟨fun heq => by subst heq; rw [h0_sub] at h1; exact h1 ⟨hap, rfl, hx⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, fun h => hne h.2.1, ?_, ?_⟩ <;> omega
      · have hap : aPrev = 1 := by dsimp [aPrev]; omega
        have hb : badDiff = 0 := by dsimp [badDiff]; simp [ha2]
        rw [hb]; constructor
        · rintro ⟨hr, _, h2, _⟩; exact ⟨fun heq => by subst heq; rw [h0_sub] at h2; exact h2 ⟨hap, rfl, hx1a, hx1b⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, ?_, fun h => hne h.2.1, ?_⟩ <;> omega
      · have hap : aPrev = 2 := by dsimp [aPrev]; omega
        have hb : badDiff = hVal t := by dsimp [badDiff]; simp [ha0]
        rw [hb]; constructor
        · rintro ⟨hr, _, _, h3⟩; exact ⟨fun heq => by subst heq; exact h3 ⟨hap, rfl, hh_sub.mpr ⟨hx1a, hx1b⟩⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, ?_, ?_, fun h => hne h.2.1⟩ <;> omega
    rw [hQeq, Finset.card_erase_of_mem hbad_mem, Finset.card_range]
  · rw [if_neg hdel, Nat.sub_zero]
    have hQeq : Q = Finset.range (qVal t) := by
      ext diff; simp only [Q, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> apply hdel
      · have ha1 : a1 = 1 := by dsimp [aPrev] at hc ⊢; omega
        rw [hc.2.1, h0_sub] at hc; exact Or.inl ⟨ha1, hc.2.2⟩
      · have ha2 : a1 = 2 := by dsimp [aPrev] at hc ⊢; omega
        rw [hc.2.1, h0_sub] at hc; exact Or.inr (Or.inl ⟨ha2, hc.2.2⟩)
      · have ha0 : a1 = 0 := by dsimp [aPrev] at hc ⊢; omega
        rw [hc.2.1] at hc; exact Or.inr (Or.inr ⟨ha0, hh_sub.mp hc.2.2⟩)
    rw [hQeq, Finset.card_range]

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
