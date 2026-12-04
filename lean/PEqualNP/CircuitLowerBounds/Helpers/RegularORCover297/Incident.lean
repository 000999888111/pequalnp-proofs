import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Graph
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDone

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma edgeCountNbr (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) : ((tradeGraph t cfg).filter (fun e => x ∈ e)).card =
      (Finset.univ.filter (fun y : Fin (nVal t) => graphAdj t cfg x y = true)).card := by
  symm
  refine Finset.card_bij (fun y _ => ({x, y} : Finset (Fin (nVal t)))) ?_ ?_ ?_
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := by intro h; subst h; rw [graphAdj_irrefl] at hadj; simp at hadj
    exact Finset.mem_filter.mpr ⟨(pair_mem_tradeGraph t cfg).mpr ⟨hxy, hadj⟩, Finset.mem_insert_self x {y}⟩
  · intro y1 hy1 y2 hy2 heq
    have h1 : x ≠ y1 := by
      intro h; subst h; have := (Finset.mem_filter.mp hy1).2; rw [graphAdj_irrefl] at this; simp at this
    have hmem : y1 ∈ ({x, y2} : Finset (Fin (nVal t))) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (Ne.symm h1)
  · intro e he
    obtain ⟨heG, hxe⟩ := Finset.mem_filter.mp he
    have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heG).1).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((pair_mem_tradeGraph t cfg).mp heG).2⟩, rfl⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [graphAdj_symm]; exact ((pair_mem_tradeGraph t cfg).mp heG).2⟩,
        by ext w; simp [or_comm]⟩

lemma splitNbr (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) : (Finset.univ.filter (fun y : Fin (nVal t) => graphAdj t cfg x y = true)).card =
      (Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t ∧ graphAdj t cfg x y = true)).card +
      (Finset.univ.filter (fun y : Fin (nVal t) => 10 * dVal t ≤ y.val ∧ graphAdj t cfg x y = true)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro h; by_cases hy : y.val < 10 * dVal t
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨by omega, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · rw [Finset.disjoint_left]; intro y h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
