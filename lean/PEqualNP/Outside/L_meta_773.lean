import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_773

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma hasCircuitSize_mono {n : ℕ} {f : (Fin n → Bool) → Bool} {s t : ℕ} (hst : s ≤ t)
    (h : PEqualNP.MetaComplexity.HasCircuitSize n f s) : PEqualNP.MetaComplexity.HasCircuitSize n f t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, le_trans h2 hst, h3⟩


private def maj3 : (Fin 3 → Bool) → Bool := fun x : Fin 3 → Bool => (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

private def f6 : (Fin 6 → Bool) → Bool :=
  fun z => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 0 && z 4) || (z 0 && z 5)

private def C7 : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [10, 11]⟩], 12⟩

private lemma upper : HasCircuitSize 6 f6 7 := by
  refine ⟨C7, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C7, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have hx : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by simp [List.ofFn_succ]
    rw [hx]
    have key : ∀ a b c d e f : Bool, C7.eval [a, b, c, d, e, f] =
        ((a && b) || (a && c) || (b && c) || (a && d) || (a && e) || (a && f)) := by decide +kernel
    exact key (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private lemma eq_lhs :
    (fun x : Fin 6 → Bool => maj3 (fun i : Fin 3 => x (Fin.castAdd 3 i)) ||
      (x (Fin.castAdd 3 (0 : Fin 3)) && decide (∃ j : Fin 3, x (Fin.natAdd 3 j) = true))) = f6 := by
  funext x; revert x; decide +kernel

private lemma eq_rhs :
    (fun x : Fin 4 → Bool => maj3 (fun i : Fin 3 => x i.castSucc) ||
      (x (0 : Fin 3).castSucc && x (Fin.last 3))) =
    (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)) := by
  funext x; revert x; decide +kernel

theorem main : (∀ (n d s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), (∃ x : Fin n → Bool, x v = true ∧ g x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + (d + 1)) (fun x : Fin (n + (d + 1)) → Bool => g (fun i : Fin n => x (Fin.castAdd (d + 1) i)) || (x (Fin.castAdd (d + 1) v) && decide (∃ j : Fin (d + 1), x (Fin.natAdd n j) = true))) s → ∃ s' : ℕ, s' + d ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => g (fun i : Fin n => x i.castSucc) || (x v.castSucc && x (Fin.last n))) s') → (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)) s ↔ 5 ≤ s) → ∀ m : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 0 && z 4) || (z 0 && z 5)) m ↔ 7 ≤ m := by
  intro hstar hpaw m
  constructor
  · intro hm
    change HasCircuitSize 6 f6 m at hm
    rw [← eq_lhs] at hm
    obtain ⟨s', hs', h4⟩ := hstar 3 2 m maj3 0 ⟨![true, false, false], by decide⟩ hm
    rw [eq_rhs] at h4
    have hge := (hpaw s').1 h4
    omega
  · intro hm
    exact hasCircuitSize_mono hm upper

end PEqualNP.Outside.L_meta_773

theorem PEqualNP.Outside.L_meta_773 : (∀ (n d s : ℕ) (g : (Fin n → Bool) → Bool) (v : Fin n), (∃ x : Fin n → Bool, x v = true ∧ g x = false) → PEqualNP.MetaComplexity.HasCircuitSize (n + (d + 1)) (fun x : Fin (n + (d + 1)) → Bool => g (fun i : Fin n => x (Fin.castAdd (d + 1) i)) || (x (Fin.castAdd (d + 1) v) && decide (∃ j : Fin (d + 1), x (Fin.natAdd n j) = true))) s → ∃ s' : ℕ, s' + d ≤ s ∧ PEqualNP.MetaComplexity.HasCircuitSize (n + 1) (fun x : Fin (n + 1) → Bool => g (fun i : Fin n => x i.castSucc) || (x v.castSucc && x (Fin.last n))) s') → (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) || (x 0 && x 3)) s ↔ 5 ≤ s) → ∀ m : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun z : Fin 6 → Bool => (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2) || (z 0 && z 3) || (z 0 && z 4) || (z 0 && z 5)) m ↔ 7 ≤ m :=
  PEqualNP.Outside.L_meta_773.main
