import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Half
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Positive
import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Negative
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Choose

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

theorem regular_or_cover_297 :
    ∀ (t : ℕ), 1 ≤ t →
      let d : ℕ := 3 ^ t
      let n : ℕ := 61 * 9 ^ t
      let Uset := (Finset.univ : Finset (Fin n)).powersetCard 2
      ∀ (m : ℕ) (w : Fin m → ↥Uset → ℤ) (cut : Fin m → ℤ),
        (∀ g ∈ Uset.powersetCard (n.choose 2 / 2),
          (∀ x : Fin n, (g.filter (fun e => x ∈ e)).card = (n - 1) / 2) →
          ((∃ j, cut j ≤ ∑ e, w j e * (if e.val ∈ g then 1 else 0)) ↔
            ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (5 * d), S.powersetCard 2 ⊆ g)) →
        16 ^ d ≤ m := by
  intro t ht d n Uset m w cut hdec
  have hex : ∀ a : Fin (dVal t) → (Fin 4 → Bool),
      ∃ j : Fin m, cut j ≤ ∑ e : ↥(U t), w j e *
        (if e.val ∈ tradeGraph t (fun i => BlockMode.clique (a i)) then 1 else 0) := by
    intro a
    exact (hdec _ (tradeGraph_mem_halfLayer ht _) (tradeGraph_degree ht _)).mpr
      (tradeGraph_has_clique ht a)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hdiff_i : ∃ i0 : Fin (dVal t), a i0 ≠ b i0 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨i0, hi0⟩ := hdiff_i
    have hdiff_r : ∃ r : Fin 4, a i0 r ≠ b i0 r := by
      by_contra hall; push_neg at hall; exact hi0 (funext hall)
    obtain ⟨r, hr⟩ := hdiff_r
    let cfgA : Fin (dVal t) → BlockMode := fun i => BlockMode.clique (a i)
    let cfgB : Fin (dVal t) → BlockMode := fun i => BlockMode.clique (b i)
    let cfgH1 : Fin (dVal t) → BlockMode := Function.update cfgA i0 (BlockMode.traded (a i0) r)
    let cfgH2 : Fin (dVal t) → BlockMode := Function.update cfgB i0 (BlockMode.traded (b i0) r)
    have hpoint : ∀ e : ↥(U t),
        (if e.val ∈ tradeGraph t cfgA then (1 : ℤ) else 0) +
        (if e.val ∈ tradeGraph t cfgB then 1 else 0) =
        (if e.val ∈ tradeGraph t cfgH1 then 1 else 0) +
        (if e.val ∈ tradeGraph t cfgH2 then 1 else 0) := by
      intro e
      have hcard : e.val.card = 2 := (Finset.mem_powersetCard.mp e.property).2
      obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hcard
      have hmem : ∀ cfg, (e.val ∈ tradeGraph t cfg) ↔ graphAdj t cfg u v = true := by
        intro cfg; rw [heq, pair_mem_tradeGraph]; simp [huv]
      simp_rw [hmem]
      have hne_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
      by_cases hblock : u.val < 10 * dVal t ∧ v.val < 10 * dVal t ∧
          u.val / 10 = v.val / 10 ∧ u.val / 10 = i0.val
      · obtain ⟨hu, hv, hdiv, hi0eq⟩ := hblock
        have hfin : (⟨u.val / 10, by omega⟩ : Fin (dVal t)) = i0 := Fin.ext hi0eq
        simp only [graphAdj, hne_val, ↓reduceIte, ↓reduceDIte, hu, hv, and_self, ← hdiv, show u.val / 10 < dVal t by omega,
          hfin, cfgA, cfgB, cfgH1, cfgH2, Function.update_self]
        exact blockAdj_trade hr (u.val % 10) (v.val % 10)
      · have h1 : graphAdj t cfgH1 u v = graphAdj t cfgA u v := by
          by_cases hu : u.val < 10 * dVal t <;> by_cases hv : v.val < 10 * dVal t
          · simp only [graphAdj, hne_val, ↓reduceIte, ↓reduceDIte, hu, hv, and_self]
            by_cases hdiv : u.val / 10 = v.val / 10
            · simp only [← hdiv, ↓reduceIte, ↓reduceDIte, show u.val / 10 < dVal t by omega]
              have hne_i : (⟨u.val / 10, by omega⟩ : Fin (dVal t)) ≠ i0 := by
                intro h; exact hblock ⟨hu, hv, hdiv, congrArg Fin.val h⟩
              simp [cfgH1, Function.update_of_ne hne_i]
            · simp [hdiv]
          · simp [graphAdj, hne_val, hu, hv]
          · simp [graphAdj, hne_val, hu, hv]
          · simp [graphAdj, hne_val, hu, hv]
        have h2 : graphAdj t cfgH2 u v = graphAdj t cfgB u v := by
          by_cases hu : u.val < 10 * dVal t <;> by_cases hv : v.val < 10 * dVal t
          · simp only [graphAdj, hne_val, ↓reduceIte, ↓reduceDIte, hu, hv, and_self]
            by_cases hdiv : u.val / 10 = v.val / 10
            · simp only [← hdiv, ↓reduceIte, ↓reduceDIte, show u.val / 10 < dVal t by omega]
              have hne_i : (⟨u.val / 10, by omega⟩ : Fin (dVal t)) ≠ i0 := by
                intro h; exact hblock ⟨hu, hv, hdiv, congrArg Fin.val h⟩
              simp [cfgH2, Function.update_of_ne hne_i]
            · simp [hdiv]
          · simp [graphAdj, hne_val, hu, hv]
          · simp [graphAdj, hne_val, hu, hv]
          · simp [graphAdj, hne_val, hu, hv]
        rw [h1, h2]
    let j := f a
    have hja : cut j ≤ ∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgA then 1 else 0) := hf a
    have hjb : cut j ≤ ∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgB then 1 else 0) := by
      dsimp [j]; rw [hab]; exact hf b
    have hsum_eq :
        (∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgA then 1 else 0)) +
        (∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgB then 1 else 0)) =
        (∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgH1 then 1 else 0)) +
        (∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgH2 then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_add, ← mul_add, hpoint e]
    have hor : cut j ≤ ∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgH1 then 1 else 0) ∨
        cut j ≤ ∑ e : ↥(U t), w j e * (if e.val ∈ tradeGraph t cfgH2 then 1 else 0) := by
      by_contra hboth; push_neg at hboth; linarith
    rcases hor with h1 | h2
    · exact tradeGraph_no_clique_of_traded ht cfgH1 (i0 := i0) (lbl := a i0) (r := r) (by simp [cfgH1])
        ((hdec _ (tradeGraph_mem_halfLayer ht cfgH1) (tradeGraph_degree ht cfgH1)).mp ⟨j, h1⟩)
    · exact tradeGraph_no_clique_of_traded ht cfgH2 (i0 := i0) (lbl := b i0) (r := r) (by simp [cfgH2])
        ((hdec _ (tradeGraph_mem_halfLayer ht cfgH2) (tradeGraph_degree ht cfgH2)).mp ⟨j, h2⟩)
  have hcard := Fintype.card_le_of_injective f hinj
  have hdom : Fintype.card (Fin (dVal t) → (Fin 4 → Bool)) = 16 ^ d := by
    classical
    calc
      _ = Fintype.card (Fin 4 → Bool) ^ Fintype.card (Fin (dVal t)) := Fintype.card_fun
      _ = (Fintype.card Bool ^ Fintype.card (Fin 4)) ^ Fintype.card (Fin (dVal t)) := by rw [show Fintype.card (Fin 4 → Bool) = Fintype.card Bool ^ Fintype.card (Fin 4) from Fintype.card_fun]
      _ = 16 ^ d := by
        simp [dVal, d]
        exact Fintype.card_fin _
  rw [hdom, Fintype.card_fin] at hcard
  exact hcard

end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
