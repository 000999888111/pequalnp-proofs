import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDefs

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma extFwdCard {t a1 x1 : ℕ} (ht : 1 ≤ t) (haBound : a1 < 3) (hx1 : x1 < LVal t) :
    ((Finset.range (LVal t)).filter (fun y => extFwd t a1 x1 y = true)).card = qVal t -
      if (a1 = 0 ∧ x1 < hVal t) ∨ (a1 = 1 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t) ∨ (a1 = 2 ∧ x1 < hVal t)
      then 1 else 0 := by
  have hL_pos : 0 < LVal t := by have := q_lt_L ht; omega
  have hqL := q_lt_L ht
  have hhq := h_lt_q ht
  have h2hL := two_h_lt_L ht
  let fwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun y => extFwd t a1 x1 y = true)
  let aPrev : ℕ := (a1 + 2) % 3
  let bwdSet : Finset ℕ := (Finset.range (LVal t)).filter (fun x => extFwd t aPrev x x1 = true)
  let Q := (Finset.range (qVal t)).filter (fun diff =>
    ¬ (a1 = 0 ∧ diff = 0 ∧ x1 < hVal t) ∧
    ¬ (a1 = 1 ∧ diff = 0 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t) ∧
    ¬ (a1 = 2 ∧ diff = hVal t ∧ x1 < hVal t))
  have hbij : fwdSet.card = Q.card := by
    refine Finset.card_bij (fun y _ => (y + LVal t - x1) % LVal t) ?_ ?_ ?_
    · intro y hy
      have h := (extFwd_iff t a1 x1 y).mp (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩
    · intro y1 hy1 y2 hy2 heq
      have c1 := mod_add_sub_cancel hx1 (Finset.mem_range.mp (Finset.mem_filter.mp hy1).1)
      have c2 := mod_add_sub_cancel hx1 (Finset.mem_range.mp (Finset.mem_filter.mp hy2).1)
      rw [heq] at c1; omega
    · intro diff hdiff
      have hd_lt : diff < qVal t := Finset.mem_range.mp (Finset.mem_filter.mp hdiff).1
      have hd_prop := (Finset.mem_filter.mp hdiff).2
      let y : ℕ := (x1 + diff) % LVal t
      have hy_lt : y < LVal t := Nat.mod_lt _ hL_pos
      have hrec : (y + LVal t - x1) % LVal t = diff := mod_sub_add_cancel hx1 (lt_trans hd_lt hqL)
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, ?_⟩, hrec⟩
      rw [extFwd_iff, hrec]; exact ⟨hd_lt, hd_prop⟩
  rw [hbij]
  by_cases hdel : (a1 = 0 ∧ x1 < hVal t) ∨ (a1 = 1 ∧ hVal t ≤ x1 ∧ x1 < 2 * hVal t) ∨ (a1 = 2 ∧ x1 < hVal t)
  · rw [if_pos hdel]
    let badDiff : ℕ := if a1 = 2 then hVal t else 0
    have hbad_mem : badDiff ∈ Finset.range (qVal t) := by
      dsimp [badDiff]; split_ifs <;> exact Finset.mem_range.mpr (by omega)
    have hQeq : Q = (Finset.range (qVal t)).erase badDiff := by
      ext diff; simp only [Q, Finset.mem_filter, Finset.mem_erase, ne_eq]
      rcases hdel with ⟨ha0, hx⟩ | ⟨ha1, hx1a, hx1b⟩ | ⟨ha2, hx⟩
      · have hb : badDiff = 0 := by dsimp [badDiff]; simp [ha0]
        rw [hb]; constructor
        · rintro ⟨hr, h1, _, _⟩; exact ⟨fun heq => h1 ⟨ha0, heq, hx⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, fun h => hne h.2.1, ?_, ?_⟩ <;> omega
      · have hb : badDiff = 0 := by dsimp [badDiff]; simp [ha1]
        rw [hb]; constructor
        · rintro ⟨hr, _, h2, _⟩; exact ⟨fun heq => h2 ⟨ha1, heq, hx1a, hx1b⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, ?_, fun h => hne h.2.1, ?_⟩ <;> omega
      · have hb : badDiff = hVal t := by dsimp [badDiff]; simp [ha2]
        rw [hb]; constructor
        · rintro ⟨hr, _, _, h3⟩; exact ⟨fun heq => h3 ⟨ha2, heq, hx⟩, hr⟩
        · rintro ⟨hne, hr⟩; refine ⟨hr, ?_, ?_, fun h => hne h.2.1⟩ <;> omega
    rw [hQeq, Finset.card_erase_of_mem hbad_mem, Finset.card_range]
  · rw [if_neg hdel, Nat.sub_zero]
    have hQeq : Q = Finset.range (qVal t) := by
      ext diff; simp only [Q, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> apply hdel
      · exact Or.inl ⟨hc.1, hc.2.2⟩
      · exact Or.inr (Or.inl ⟨hc.1, hc.2.2⟩)
      · exact Or.inr (Or.inr ⟨hc.1, hc.2.2⟩)
    rw [hQeq, Finset.card_range]

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
