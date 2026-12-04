import PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297.ExtDefs
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297

open Finset

def U (t : ℕ) : Finset (Finset (Fin (nVal t))) :=
  (Finset.univ : Finset (Fin (nVal t))).powersetCard 2

def graphAdj (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (u v : Fin (nVal t)) : Bool :=
  let a := u.val
  let b := v.val
  if a = b then false
  else if a < 10 * dVal t ∧ b < 10 * dVal t then
    let i := a / 10
    let j := b / 10
    if i = j then
      if hi : i < dVal t then blockAdj (cfg ⟨i, hi⟩) (a % 10) (b % 10) else false
    else true
  else if a < 10 * dVal t ∧ 10 * dVal t ≤ b then
    let e := b - 10 * dVal t
    crossAdj t (a / 10) (a % 10) (e / MVal t) (e % MVal t)
  else if 10 * dVal t ≤ a ∧ b < 10 * dVal t then
    let e := a - 10 * dVal t
    crossAdj t (b / 10) (b % 10) (e / MVal t) (e % MVal t)
  else
    let e1 := a - 10 * dVal t
    let e2 := b - 10 * dVal t
    extAdj t (e1 / MVal t) (e1 % MVal t) (e2 / MVal t) (e2 % MVal t)

def isGraphEdge (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (e : Finset (Fin (nVal t))) : Prop :=
  ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ graphAdj t cfg u v = true

instance instDecIsGraphEdge (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (e : Finset (Fin (nVal t))) :
    Decidable (isGraphEdge t cfg e) := by
  unfold isGraphEdge; infer_instance

def tradeGraph (t : ℕ) (cfg : Fin (dVal t) → BlockMode) : Finset (Finset (Fin (nVal t))) :=
  (U t).filter (fun e => isGraphEdge t cfg e)

lemma graphAdj_irrefl (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (u : Fin (nVal t)) :
    graphAdj t cfg u u = false := by simp [graphAdj]

lemma graphAdj_symm (t : ℕ) (cfg : Fin (dVal t) → BlockMode) (u v : Fin (nVal t)) :
    graphAdj t cfg u v = graphAdj t cfg v u := by
  by_cases huv : u.val = v.val
  · have h : u = v := Fin.ext huv; subst v; rfl
  have hba : v.val ≠ u.val := Ne.symm huv
  by_cases hu : u.val < 10 * dVal t <;> by_cases hv : v.val < 10 * dVal t
  · simp only [graphAdj, huv, hba, ↓reduceIte, hu, hv, and_self]
    by_cases hij : u.val / 10 = v.val / 10
    · simp only [hij, ↓reduceIte]
      split_ifs with hi
      · exact blockAdj_symm _ _ _
      · rfl
    · simp [hij, Ne.symm hij]
  · have hv_ge : 10 * dVal t ≤ v.val := by omega
    simp [graphAdj, huv, hba, hu, hv, hv_ge, not_le.mpr hu]
  · have hu_ge : 10 * dVal t ≤ u.val := by omega
    simp [graphAdj, huv, hba, hu, hv, hu_ge, not_le.mpr hv]
  · have hu_ge : 10 * dVal t ≤ u.val := by omega
    have hv_ge : 10 * dVal t ≤ v.val := by omega
    simp only [graphAdj, huv, hba, ↓reduceIte, hu, hv, hu_ge, hv_ge, and_false]
    exact extAdj_symm _ _ _ _ _

lemma pair_mem_tradeGraph (t : ℕ) (cfg : Fin (dVal t) → BlockMode) {u v : Fin (nVal t)} :
    ({u, v} : Finset (Fin (nVal t))) ∈ tradeGraph t cfg ↔ u ≠ v ∧ graphAdj t cfg u v = true := by
  constructor
  · intro h
    obtain ⟨hU, hedge⟩ := Finset.mem_filter.mp h
    have hcard : ({u,v} : Finset _).card = 2 := (Finset.mem_powersetCard.mp hU).2
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := hedge
    have huv : u ≠ v := by intro h; subst v; simp at hcard
    refine ⟨huv, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · rwa [graphAdj_symm] at hadj
    · exact (hab rfl).elim
  · rintro ⟨huv, hadj⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩, ?_⟩
    exact ⟨u, Finset.mem_insert_self u {v},
      v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv, hadj⟩


end PEqualNP.CircuitLowerBounds.Helpers.RegularORCover297
