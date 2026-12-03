import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_131326 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12667710737716907268 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hC
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
    PEqualNP.MetaComplexity.Helpers.PermInputs in
  ·
    let π : Fin 6 → Fin 8 := Fin.castLE (by omega)
    let C' := relabel 6 8 π C
    have fan' : FanInTwo C' := by
      intro g hg
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩
    have hnc : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
      simp [PEqualNP.NotBracket.notCount, C', relabel, List.filter_map, Function.comp_def,
        relGate]
      rfl
    have key : ∀ x : Fin 6 → Bool,
        (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false = C.eval (List.ofFn x) := by
      intro x
      have hR : Rel 6 8 π (List.ofFn x) (List.ofFn x ++ [false, true]) := by
        refine ⟨by simp, by simp, ?_⟩
        intro w
        unfold wmap
        split
        · rename_i hw
          simp only [π, Fin.val_castLE]
          exact List.getD_append _ _ _ _ (by simpa using hw)
        · rename_i hw
          rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
      exact (rel_fold 6 8 π C.gates _ _ hR).2.2 C.output
    obtain ⟨h, hmono, hbound, hstep⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' fan'
    let a2 : Fin 6 → Bool := ![false, true, false, false, false, false]
    let a6 : Fin 6 → Bool := ![false, true, true, false, false, false]
    let a54 : Fin 6 → Bool := ![false, true, true, false, true, true]
    let a62 : Fin 6 → Bool := ![false, true, true, true, true, true]
    have v2 : C.eval (List.ofFn a2) = true := by rw [hC]; decide +kernel
    have v6 : C.eval (List.ofFn a6) = false := by rw [hC]; decide +kernel
    have v54 : C.eval (List.ofFn a54) = true := by rw [hC]; decide +kernel
    have v62 : C.eval (List.ofFn a62) = false := by rw [hC]; decide +kernel
    have l1 : a2 ≤ a6 := by intro i; fin_cases i <;> decide
    have l2 : a6 ≤ a54 := by intro i; fin_cases i <;> decide
    have l3 : a54 ≤ a62 := by intro i; fin_cases i <;> decide
    have s1 : h a2 < h a6 := by
      rcases lt_or_eq_of_le (hmono l1) with hl | he
      · exact hl
      · exfalso
        have t := hstep a2 a6 l1 he C'.output (by rw [key]; exact v2)
        rw [key, v6] at t
        exact Bool.false_ne_true t
    have s3 : h a54 < h a62 := by
      rcases lt_or_eq_of_le (hmono l3) with hl | he
      · exact hl
      · exfalso
        have t := hstep a54 a62 l3 he C'.output (by rw [key]; exact v54)
        rw [key, v62] at t
        exact Bool.false_ne_true t
    have m2 := hmono l2
    have b := hbound a62
    rw [hnc] at b
    by_contra hlt
    have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
    have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
