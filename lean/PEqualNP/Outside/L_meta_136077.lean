
import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_136077 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17951340495311409425 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
    PEqualNP.MetaComplexity.Helpers.PermInputs in
  intro C fan hC
  let π : Fin 6 → Fin 8 := Fin.castLE (by norm_num)
  let C' := relabel 6 8 π C
  have fan' : FanInTwo C' := by
    intro g hg
    simp only [C', relabel, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    simpa [relGate] using fan g0 hg0
  have cnt : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
    simp only [PEqualNP.NotBracket.notCount, C', relabel, List.filter_map, List.length_map]
    congr 1
  have key : ∀ x : Fin 6 → Bool,
      (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false = C.eval (List.ofFn x) := by
    intro x
    let x' : Fin 8 → Bool := fun i => if h : (i : ℕ) < 6 then x ⟨i, h⟩ else (i : ℕ) == 7
    have e1 : List.ofFn x' = List.ofFn x ++ [false, true] := by
      simp [x', List.ofFn_succ]
    have e2 : x' ∘ π = x := by
      funext i
      simp [x', π, i.2]
    have R := rel_fold 6 8 π C.gates _ _ (rel_init 6 8 π x')
    rw [e2, e1] at R
    exact R.2.2 C.output
  obtain ⟨h, mono, bound, strict⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' fan'
  have val : ∀ x : Fin 6 → Bool,
      (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false =
        (17951340495311409425 : Nat).testBit (tableIndex x) := fun x => (key x).trans (hC x)
  let x1 : Fin 6 → Bool := ![false, false, false, false, false, false]
  let x2 : Fin 6 → Bool := ![true, false, false, false, false, false]
  let x3 : Fin 6 → Bool := ![true, true, false, false, true, false]
  let x4 : Fin 6 → Bool := ![true, true, true, false, true, false]
  have l12 : x1 ≤ x2 := by intro i; fin_cases i <;> decide
  have l23 : x2 ≤ x3 := by intro i; fin_cases i <;> decide
  have l34 : x3 ≤ x4 := by intro i; fin_cases i <;> decide
  have v1 := val x1
  have v2 := val x2
  have v3 := val x3
  have v4 := val x4
  have t1 : (17951340495311409425 : Nat).testBit (tableIndex x1) = true := by decide +kernel
  have t2 : (17951340495311409425 : Nat).testBit (tableIndex x2) = false := by decide +kernel
  have t3 : (17951340495311409425 : Nat).testBit (tableIndex x3) = true := by decide +kernel
  have t4 : (17951340495311409425 : Nat).testBit (tableIndex x4) = false := by decide +kernel
  rw [t1] at v1
  rw [t2] at v2
  rw [t3] at v3
  rw [t4] at v4
  have s12 : h x1 < h x2 := by
    rcases (mono l12).lt_or_eq with hl | he
    · exact hl
    · have := strict x1 x2 l12 he C'.output v1
      rw [v2] at this
      exact absurd this (by decide)
  have s34 : h x3 < h x4 := by
    rcases (mono l34).lt_or_eq with hl | he
    · exact hl
    · have := strict x3 x4 l34 he C'.output v3
      rw [v4] at this
      exact absurd this (by decide)
  have m23 := mono l23
  have b := bound x4
  rw [cnt] at b
  by_contra hk
  rw [not_le] at hk
  interval_cases (PEqualNP.NotBracket.notCount C) <;> simp at b <;> omega
