import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131220_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers.PermInputs

def π : Fin 6 → Fin 8 := Fin.castLE (by norm_num)

theorem wires_eq_fold (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem rel_raw (x : Fin 6 → Bool) :
    Rel 6 8 π (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    simp only [π, Fin.val_castLE]
    rw [List.getD_append _ _ _ _ (by simpa using hw)]
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp <;> omega), List.getD_eq_default _ _ (by simp <;> omega)]

theorem relabel_out (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 π C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π C.output) false
      = C.eval (List.ofFn x) := by
  have h := rel_fold 6 8 π C.gates _ _ (rel_raw x)
  unfold Circuit.eval
  rw [wires_eq_fold, wires_eq_fold]
  exact h.2.2 C.output

theorem relabel_fan (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (relabel 6 8 π C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem relabel_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 π C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only [List.filter_map]
  simp only [Function.comp_def, relGate]
  rw [List.length_map]
  exact congrArg List.length (List.filter_congr fun g _ => decide_eq_decide.mpr Iff.rfl)

def inp (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i

end PEqualNP.Outside.L_meta_131220_aux

open PEqualNP.Outside.L_meta_131220_aux PEqualNP.MetaComplexity.Helpers.PermInputs in
theorem PEqualNP.Outside.L_meta_131220 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hC
  obtain ⟨h, hmono, hbound, hkeep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 π C) (relabel_fan C fan)
  rw [relabel_notCount] at hbound
  have val : ∀ x : Fin 6 → Bool,
      ((relabel 6 8 π C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π C.output) false
        = (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
    intro x; rw [relabel_out, hC]
  have v24 := val (inp 24)
  have v28 := val (inp 28)
  have v30 := val (inp 30)
  have v31 := val (inp 31)
  have t24 : (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (inp 24)) = true := by decide
  have t28 : (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (inp 28)) = false := by decide
  have t30 : (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (inp 30)) = true := by decide
  have t31 : (6269950773522844808 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (inp 31)) = false := by decide
  have l1 : inp 24 ≤ inp 28 := by intro i; fin_cases i <;> decide
  have l2 : inp 28 ≤ inp 30 := by intro i; fin_cases i <;> decide
  have l3 : inp 30 ≤ inp 31 := by intro i; fin_cases i <;> decide
  have s1 : h (inp 24) < h (inp 28) := by
    rcases lt_or_eq_of_le (hmono l1) with lt | eq
    · exact lt
    · have := hkeep _ _ l1 eq _ (by rw [v24, t24])
      rw [v28, t28] at this
      exact absurd this (by decide)
  have s2 : h (inp 28) ≤ h (inp 30) := hmono l2
  have s3 : h (inp 30) < h (inp 31) := by
    rcases lt_or_eq_of_le (hmono l3) with lt | eq
    · exact lt
    · have := hkeep _ _ l3 eq _ (by rw [v30, t30])
      rw [v31, t31] at this
      exact absurd this (by decide)
  have top := hbound (inp 31)
  by_contra hlt
  push Not at hlt
  interval_cases hk : PEqualNP.NotBracket.notCount C <;> simp at top <;> omega
