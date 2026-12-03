import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_131282 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (14974414886335107664 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
    PEqualNP.MetaComplexity.Helpers.PermInputs in
  intro C fan hC
  by_contra hlt
  rw [not_le] at hlt
  let π : Fin 6 → Fin 8 := Fin.castAdd 2
  let D := relabel 6 8 π C
  have fanD : FanInTwo D := by
    intro g hg
    simp only [D, relabel, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [relGate] using fan g0 hg0
  have cnt : PEqualNP.NotBracket.notCount D = PEqualNP.NotBracket.notCount C := by
    simp only [PEqualNP.NotBracket.notCount, D, relabel, List.filter_map, List.length_map]
    rfl
  have val : ∀ x : Fin 6 → Bool,
      (D.wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π C.output) false
        = C.eval (List.ofFn x) := by
    intro x
    have hz : List.ofFn x ++ [false, true] = List.ofFn (Fin.append x ![false, true]) := by
      rw [List.ofFn_fin_append]; simp
    have hx : (Fin.append x ![false, true]) ∘ π = x := funext fun i => Fin.append_left _ _ i
    have R := rel_fold 6 8 π C.gates _ _ (rel_init 6 8 π (Fin.append x ![false, true]))
    rw [hx] at R
    obtain ⟨_, _, R3⟩ := R
    rw [hz]
    exact R3 C.output
  obtain ⟨h, mono, bnd, same⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D fanD
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b →
      (14974414886335107664 : Nat).testBit (tableIndex a) = true →
      (14974414886335107664 : Nat).testBit (tableIndex b) = false → h a < h b := by
    intro a b ab fa fb
    rcases lt_or_eq_of_le (mono ab) with lt | eq
    · exact lt
    · exfalso
      have := same a b ab eq (wmap 6 8 π C.output) (by rw [val, hC]; exact fa)
      rw [val, hC, fb] at this
      exact Bool.false_ne_true this
  let p24 : Fin 6 → Bool := ![false, false, false, true, true, false]
  let p26 : Fin 6 → Bool := ![false, true, false, true, true, false]
  let p30 : Fin 6 → Bool := ![false, true, true, true, true, false]
  let p31 : Fin 6 → Bool := ![true, true, true, true, true, false]
  have l1 : p24 ≤ p26 := by intro i; fin_cases i <;> decide
  have l2 : p26 ≤ p30 := by intro i; fin_cases i <;> decide
  have l3 : p30 ≤ p31 := by intro i; fin_cases i <;> decide
  have v24 : (14974414886335107664 : Nat).testBit (tableIndex p24) = true := by
    rw [show tableIndex p24 = 24 by simp [tableIndex, Fin.sum_univ_succ, p24]]
    decide
  have v26 : (14974414886335107664 : Nat).testBit (tableIndex p26) = false := by
    rw [show tableIndex p26 = 26 by simp [tableIndex, Fin.sum_univ_succ, p26]]
    decide
  have v30 : (14974414886335107664 : Nat).testBit (tableIndex p30) = true := by
    rw [show tableIndex p30 = 30 by simp [tableIndex, Fin.sum_univ_succ, p30]]
    decide
  have v31 : (14974414886335107664 : Nat).testBit (tableIndex p31) = false := by
    rw [show tableIndex p31 = 31 by simp [tableIndex, Fin.sum_univ_succ, p31]]
    decide
  have a1 := fall _ _ l1 v24 v26
  have a2 := mono l2
  have a3 := fall _ _ l3 v30 v31
  have b := bnd p31
  rw [cnt] at b
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    generalize PEqualNP.NotBracket.notCount C = k at hlt ⊢
    interval_cases k <;> norm_num
  omega
