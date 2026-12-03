import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

-- Adapted from 96b427fbd43287f1555e76ba0f6b64d73878a142:lean/PEqualNP/Outside/L_meta_131007.lean.
-- The same rank bridge applies to the new table and inclusion chain.
namespace PEqualNP.Outside.L_meta_136055

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def π : Fin 6 → Fin 8 := Fin.castLE (by decide)

theorem fan_rel (C : Circuit) (h : FanInTwo C) : FanInTwo (relabel 6 8 π C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(h g0 hg0).1, by simpa [relGate] using (h g0 hg0).2⟩

theorem not_rel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 π C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, relGate]
    split <;> simp_all

theorem eval_rel (C : Circuit) (y : Fin 6 → Bool) :
    ((relabel 6 8 π C).wires (List.ofFn y ++ [false, true])).getD (wmap 6 8 π C.output) false =
      C.eval (List.ofFn y) := by
  have hR : Rel 6 8 π (List.ofFn y) (List.ofFn y ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      have hl : w < (List.ofFn y).length := by simpa using hw
      show (List.ofFn y ++ [false, true]).getD w false = _
      exact List.getD_append _ _ _ _ hl
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 π C.gates _ _ hR).2.2 C.output

def pt (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i

theorem main (C : Circuit) (fan : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (6340790823279962280 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 π C) (fan_rel C fan)
  rw [not_rel] at hbound
  have key : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → h x < h y := by
    intro x y xy ex ey
    rcases lt_or_eq_of_le (hmono xy) with hlt | heq
    · exact hlt
    · have := hstep x y xy heq (wmap 6 8 π C.output)
      rw [eval_rel, eval_rel] at this
      rw [this ex] at ey
      exact absurd ey (by decide)
  have v0 : C.eval (List.ofFn (pt 40)) = true := by rw [hC]; decide
  have v1 : C.eval (List.ofFn (pt 42)) = false := by rw [hC]; decide
  have v2 : C.eval (List.ofFn (pt 62)) = true := by rw [hC]; decide
  have v3 : C.eval (List.ofFn (pt 63)) = false := by rw [hC]; decide
  have l01 : pt 40 ≤ pt 42 := fun i => by revert i; decide
  have l12 : pt 42 ≤ pt 62 := fun i => by revert i; decide
  have l23 : pt 62 ≤ pt 63 := fun i => by revert i; decide
  have h01 := key _ _ l01 v0 v1
  have h12 := hmono l12
  have h23 := key _ _ l23 v2 v3
  have hb := hbound (pt 63)
  by_contra hn
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
  omega

end PEqualNP.Outside.L_meta_136055

theorem PEqualNP.Outside.L_meta_136055 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (6340790823279962280 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  fun C fan hC => PEqualNP.Outside.L_meta_136055.main C fan hC
