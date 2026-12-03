import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.NotBracket

namespace PEqualNP.Outside.L_meta_131023

private def liftInput (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

private lemma appendRel (x : Fin 6 → Bool) :
    Rel 6 8 liftInput (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, fun w => ?_⟩
  by_cases h : w < 6
  · rw [show wmap 6 8 liftInput w = w by simp [wmap, h, liftInput]]
    exact List.getD_append _ _ _ _ (by simpa using h)
  · rw [show wmap 6 8 liftInput w = w - 6 + 8 by simp [wmap, h]]
    rw [List.getD_eq_default _ _ (by simp <;> omega),
      List.getD_eq_default _ _ (by simp <;> omega)]

private lemma twoNotOfFalls (C : Circuit) (fan : FanInTwo C)
    (a b c d : Fin 6 → Bool) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : C.eval (List.ofFn a) = true) (hb : C.eval (List.ofFn b) = false)
    (hc : C.eval (List.ofFn c) = true) (hd : C.eval (List.ofFn d) = false) :
    2 ≤ notCount C := by
  let D := relabel 6 8 liftInput C
  have dFan : FanInTwo D := by
    intro g hg
    obtain ⟨old, hold, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan old hold).1, by simpa [relGate] using (fan old hold).2⟩
  have dCount : notCount D = notCount C := by
    simp only [D, notCount, relabel, List.filter_map, List.length_map, Function.comp_def, relGate]
    rfl
  have same (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false, true])).getD D.output false =
        C.eval (List.ofFn x) :=
    (rel_fold 6 8 liftInput C.gates _ _ (appendRel x)).2.2 C.output
  obtain ⟨rank, rankMono, rankBound, preserves⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D dFan
  have fall {x y : Fin 6 → Bool} (hxy : x ≤ y)
      (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false) :
      rank x < rank y := by
    refine lt_of_le_of_ne (rankMono hxy) fun eq => ?_
    have rises := preserves x y hxy eq D.output ((same x).trans hx)
    rw [same y, hy] at rises
    contradiction
  have first := fall hab ha hb
  have middle := rankMono hbc
  have last := fall hcd hc hd
  have bound := rankBound d
  rw [dCount] at bound
  by_contra! small
  have casesCount : notCount C = 0 ∨ notCount C = 1 := by omega
  rcases casesCount with count | count <;> rw [count] at bound <;> omega

end PEqualNP.Outside.L_meta_131023

open PEqualNP.Outside.L_meta_131023 in
theorem PEqualNP.Outside.L_meta_131023 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18432334754767439631 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes
  let a (i : Fin 6) := (1 : Nat).testBit i.val
  let b (i : Fin 6) := (33 : Nat).testBit i.val
  let c (i : Fin 6) := (41 : Nat).testBit i.val
  let d (i : Fin 6) := (45 : Nat).testBit i.val
  have hab : a ≤ b := by decide +kernel
  have hbc : b ≤ c := by decide +kernel
  have hcd : c ≤ d := by decide +kernel
  have ha : C.eval (List.ofFn a) = true := (computes a).trans (by decide +kernel)
  have hb : C.eval (List.ofFn b) = false := (computes b).trans (by decide +kernel)
  have hc : C.eval (List.ofFn c) = true := (computes c).trans (by decide +kernel)
  have hd : C.eval (List.ofFn d) = false := (computes d).trans (by decide +kernel)
  exact twoNotOfFalls C fan a b c d hab hbc hcd ha hb hc hd
