import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.Graph
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

lemma half_from_degree {t : ℕ} (ht : 1 ≤ t) (cfg : Fin (dVal t) → BlockMode)
    (dg : ∀ x : Fin (nVal t), ((tradeGraph t cfg).filter (fun e => x ∈ e)).card = DVal t) :
    tradeGraph t cfg ∈ (U t).powersetCard ((nVal t).choose 2 / 2) := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  have hhandshake : 2 * (tradeGraph t cfg).card = nVal t * DVal t := by
    have h1 : ∑ x : Fin (nVal t), ((tradeGraph t cfg).filter (fun e => x ∈ e)).card = nVal t * DVal t := by
      simp [dg]
    have h2 : ∑ x : Fin (nVal t), ((tradeGraph t cfg).filter (fun e => x ∈ e)).card =
        ∑ e ∈ tradeGraph t cfg, (Finset.univ.filter (fun x : Fin (nVal t) => x ∈ e)).card := by
      calc
        _ = ∑ x : Fin (nVal t), ∑ e ∈ tradeGraph t cfg, if x ∈ e then (1 : ℕ) else 0 := by simp [Finset.sum_boole]
        _ = ∑ e ∈ tradeGraph t cfg, ∑ x : Fin (nVal t), if x ∈ e then (1 : ℕ) else 0 := Finset.sum_comm
        _ = _ := by simp [Finset.sum_boole]
    have h3 : ∑ e ∈ tradeGraph t cfg, (Finset.univ.filter (fun x : Fin (nVal t) => x ∈ e)).card =
        2 * (tradeGraph t cfg).card := by
      have hterm : ∀ e ∈ tradeGraph t cfg,
          (Finset.univ.filter (fun x : Fin (nVal t) => x ∈ e)).card = 2 := by
        intro e he
        have he2 : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
        have : Finset.univ.filter (fun x : Fin (nVal t) => x ∈ e) = e := by ext x; simp
        rw [this, he2]
      rw [Finset.sum_congr rfl hterm]
      simp [mul_comm]
    omega
  have hchoose : 2 * ((nVal t).choose 2 / 2) = nVal t * DVal t := by
    rw [Nat.choose_two_right]
    have hnm := n_mod_four t
    have h4 : 4 ∣ (nVal t - 1) := by omega
    obtain ⟨k, hk⟩ := h4
    have hD : DVal t = 2 * k := by dsimp [DVal]; omega
    have hnum : nVal t * (nVal t - 1) / 2 / 2 = nVal t * k := by
      rw [hk, show nVal t * (4 * k) = 2 * (2 * (nVal t * k)) by ring,
        Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    rw [hnum, hD]; ring
  omega


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
