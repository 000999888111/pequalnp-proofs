import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers.PermInputs in
theorem PEqualNP.Outside.L_meta_131268 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18125224376705810432 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hC
  let π : Fin 6 → Fin 8 := Fin.castAdd 2
  let D := relabel 6 8 π C
  have fanD : PEqualNP.MetaComplexity.FanInTwo D := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    simp only [D, relabel, List.filter_map, List.length_map]
    rfl
  have val : ∀ x : Fin 6 → Bool,
      (D.wires (List.ofFn x ++ [false, true])).getD D.output false = C.eval (List.ofFn x) := by
    intro x
    let y : Fin 8 → Bool := fun j => if h : j.val < 6 then x ⟨j.val, h⟩ else decide (j.val = 7)
    have hy1 : List.ofFn y = List.ofFn x ++ [false, true] := by
      simp [y, List.ofFn_succ]
    have hy2 : y ∘ π = x := by
      funext i
      simp [y, π, i.isLt]
    have := (rel_fold 6 8 π C.gates _ _ (rel_init 6 8 π y)).2.2 C.output
    rw [hy2, hy1] at this
    exact this
  obtain ⟨h, mono, bound, rigid⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fanD
  let pt : Nat → Fin 6 → Bool := fun m i => m.testBit i.val
  have stp : ∀ a b : Nat, pt a ≤ pt b → C.eval (List.ofFn (pt a)) = true →
      C.eval (List.ofFn (pt b)) = false → h (pt a) < h (pt b) := by
    intro a b le ea eb
    rcases lt_or_eq_of_le (mono le) with lt | eq
    · exact lt
    · have := rigid _ _ le eq D.output (by rw [val]; exact ea)
      rw [val, eb] at this
      exact absurd this (by decide)
  have tv : ∀ m : Nat, m < 64 → C.eval (List.ofFn (pt m)) =
      (18125224376705810432 : Nat).testBit m := by
    intro m hm
    rw [hC]
    congr 1
    simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, pt]
    interval_cases m <;> rfl
  have le1 : pt 16 ≤ pt 20 := by intro i; fin_cases i <;> decide
  have le2 : pt 20 ≤ pt 22 := by intro i; fin_cases i <;> decide
  have le3 : pt 22 ≤ pt 54 := by intro i; fin_cases i <;> decide
  have a1 := stp 16 20 le1 (by rw [tv 16 (by norm_num)]; decide) (by rw [tv 20 (by norm_num)]; decide)
  have a2 := mono le2
  have a3 := stp 22 54 le3 (by rw [tv 22 (by norm_num)]; decide) (by rw [tv 54 (by norm_num)]; decide)
  have b := bound (pt 54)
  rw [cnt] at b
  by_contra hlt
  push Not at hlt
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    calc 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
  omega
