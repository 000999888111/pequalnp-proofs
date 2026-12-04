import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Incident
import Mathlib.Data.Fintype.Prod
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDone

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma countCoreCore {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode) (x : Fin (nVal t)) (hx : x.val < 10 * dVal t) : (Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ graphAdj t cfg x y = true)).card = 10 * dVal t - 6 := by
  have hd := d_ge_three ht
  have hce := core_plus_ext ht
  have hM_pos : 0 < MVal t := by dsimp [MVal]; omega
  have hi : x.val / 10 < dVal t := by omega
  have hsame : (Finset.univ.filter (fun y : Fin (nVal t) =>
      y.val < 10 * dVal t ∧ y.val / 10 = x.val / 10 ∧ graphAdj t cfg x y = true)).card = 4 := by
    rw [← blockAdj_deg (cfg ⟨x.val / 10, hi⟩) ⟨x.val % 10, Nat.mod_lt _ (by omega)⟩]
    refine Finset.card_bij (fun y _ => (⟨y.val % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10)) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hylt, hdiv, hadj⟩ := (Finset.mem_filter.mp hy).2
      have hne : x.val ≠ y.val := by intro h; rw [Fin.ext h, graphAdj_irrefl] at hadj; simp at hadj
      simp only [graphAdj, hne, ↓reduceIte, ↓reduceDIte, hx, hylt, and_self, hdiv, hi] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    · intro a ha b hb heq
      have ha_d := (Finset.mem_filter.mp ha).2.2.1
      have hb_d := (Finset.mem_filter.mp hb).2.2.1
      have hm := congrArg Fin.val heq; dsimp at hm; exact Fin.ext (by omega)
    · intro s2 hs2
      have hadj := (Finset.mem_filter.mp hs2).2
      change blockAdj (cfg ⟨x.val / 10, hi⟩) (x.val % 10) s2.val = true at hadj
      let y : Fin (nVal t) := ⟨10 * (x.val / 10) + s2.val, by omega⟩
      have hy_lt : y.val < 10 * dVal t := by dsimp [y]; omega
      have hy_div : y.val / 10 = x.val / 10 := by dsimp [y]; omega
      have hy_mod : y.val % 10 = s2.val := by dsimp [y]; omega
      have hne : x.val ≠ y.val := by
        intro h; have : x.val % 10 = s2.val := by rw [h, hy_mod]
        rw [this, blockAdj_irrefl] at hadj; simp at hadj
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt, hy_div, ?_⟩, Fin.ext hy_mod⟩
      simp [graphAdj, hne, hx, hy_lt, hy_div, hi, hy_mod, hadj]
  have hdiff : (Finset.univ.filter (fun y : Fin (nVal t) =>
      y.val < 10 * dVal t ∧ y.val / 10 ≠ x.val / 10 ∧ graphAdj t cfg x y = true)).card =
      10 * (dVal t - 1) := by
    have hEq : Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ y.val / 10 ≠ x.val / 10 ∧ graphAdj t cfg x y = true) =
        Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t ∧ y.val / 10 ≠ x.val / 10) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
      · rintro ⟨hylt, hdiv⟩
        refine ⟨hylt, hdiv, ?_⟩
        have hne : x.val ≠ y.val := fun h => hdiv (by rw [h])
        simp [graphAdj, hne, hx, hylt, Ne.symm hdiv]
    rw [hEq]
    have hC_card : (Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t)).card = 10 * dVal t := by
      refine Eq.trans ?_ (Finset.card_range (10 * dVal t))
      refine Finset.card_bij (fun y _ => y.val)
        (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    have hblk : (Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ y.val / 10 = x.val / 10)).card = 10 := by
      refine Eq.trans ?_ (Finset.card_range 10)
      refine Finset.card_bij (fun y _ => y.val % 10)
        (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun a ha b hb h => by
          change a.val % 10 = b.val % 10 at h
          have ha1 := (Finset.mem_filter.mp ha).2.2; have hb1 := (Finset.mem_filter.mp hb).2.2
          exact Fin.ext (by omega))
        (fun s hs => ⟨⟨10 * (x.val / 10) + s, by have hs1 := Finset.mem_range.mp hs; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := Finset.mem_range.mp hs; try dsimp only; omega,
            by have := Finset.mem_range.mp hs; try dsimp only; omega⟩,
          by have := Finset.mem_range.mp hs; dsimp; omega⟩)
    have hsub : Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t ∧ y.val / 10 ≠ x.val / 10) =
        (Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t)) \
        (Finset.univ.filter (fun y : Fin (nVal t) => y.val < 10 * dVal t ∧ y.val / 10 = x.val / 10)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [hsub, Finset.card_sdiff_of_subset (fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩), hC_card, hblk]
    omega
  have hun : (Finset.univ.filter (fun y : Fin (nVal t) =>
      y.val < 10 * dVal t ∧ graphAdj t cfg x y = true)).card =
      (Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ y.val / 10 = x.val / 10 ∧ graphAdj t cfg x y = true)).card +
      (Finset.univ.filter (fun y : Fin (nVal t) =>
        y.val < 10 * dVal t ∧ y.val / 10 ≠ x.val / 10 ∧ graphAdj t cfg x y = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases h : y.val / 10 = x.val / 10 <;> tauto
    · rw [Finset.disjoint_left]; intro y h1 h2
      exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2.1
  rw [hun, hsame, hdiff]; omega

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
