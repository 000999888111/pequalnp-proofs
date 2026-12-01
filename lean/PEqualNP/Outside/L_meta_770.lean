import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_770

open PEqualNP.MetaComplexity

private lemma hasCircuitSize_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s t : ℕ} (hst : s ≤ t)
    (h : PEqualNP.MetaComplexity.HasCircuitSize n f s) : PEqualNP.MetaComplexity.HasCircuitSize n f t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hst, h3⟩


private def paw : (Fin 4 → Bool) → Bool :=
  fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)

private lemma eq_fn :
    (fun x : Fin 6 → Bool => paw (fun i : Fin 4 => x (Fin.castAdd 2 i)) ||
      (x (Fin.natAdd 4 (0 : Fin 2)) && (x (Fin.castAdd 2 (3 : Fin 4)) || x (Fin.natAdd 4 (1 : Fin 2))))) =
    (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 3 && z 4) || (z 4 && z 5)) := by
  funext x; revert x; decide +kernel

theorem main : (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), PEqualNP.MetaComplexity.HasCircuitSize n g s → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) (s + 3)) → (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), (∃ x : Fin n → Bool, g x = true) → (∃ x : Fin n → Bool, x v = true ∧ g x = false) → (∃ x : Fin n → Bool, x v = false ∧ g x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) s → ∃ s' : ℕ, s' + 3 ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize n g s') → (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)) s ↔ 5 ≤ s) → ∀ m : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 3 && z 4) || (z 4 && z 5)) m ↔ 8 ≤ m := by
  intro hup hdn hpaw m
  constructor
  · intro hm
    rw [← eq_fn] at hm
    obtain ⟨s', hs', h4⟩ := hdn 4 m paw 3
      ⟨![true, true, false, false], by decide⟩
      ⟨![false, false, false, true], by decide⟩
      ⟨![false, false, false, false], by decide⟩ hm
    have hge := (hpaw s').1 h4
    omega
  · intro hm
    have h8 := hup 4 5 paw 3 ((hpaw 5).2 le_rfl)
    rw [eq_fn] at h8
    exact hasCircuitSize_mono hm h8

end PEqualNP.Outside.L_meta_770

theorem PEqualNP.Outside.L_meta_770 : (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), PEqualNP.MetaComplexity.HasCircuitSize n g s → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) (s + 3)) → (∀ (n s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), (∃ x : Fin n → Bool, g x = true) → (∃ x : Fin n → Bool, x v = true ∧ g x = false) → (∃ x : Fin n → Bool, x v = false ∧ g x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + 2) (fun x : Fin (n + 2) → Bool => g (fun i : Fin n => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) s → ∃ s' : ℕ, s' + 3 ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize n g s') → (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)) s ↔ 5 ≤ s) → ∀ m : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 3 && z 4) || (z 4 && z 5)) m ↔ 8 ≤ m :=
  PEqualNP.Outside.L_meta_770.main
