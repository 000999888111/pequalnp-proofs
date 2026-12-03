import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132136_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.1, by omega⟩

def ptOf (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i.1

lemma relabel_fan (C : Circuit) (hf : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  simp only [relabel, List.mem_map] at hg
  obtain ⟨g0, hm, rfl⟩ := hg
  refine ⟨(hf g0 hm).1, ?_⟩
  simpa [relGate] using (hf g0 hm).2

lemma relabel_nots (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, relGate]
    split <;> simp_all

lemma relabel_out (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD
        (wmap 6 8 emb C.output) false = C.eval (List.ofFn x) := by
  have base : Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, fun w => ?_⟩
    unfold wmap
    by_cases hw : w < 6
    · rw [dif_pos hw]
      show (List.ofFn x ++ [false, true]).getD w false = _
      exact List.getD_append _ _ _ _ (by simpa using hw)
    · rw [dif_neg hw, List.getD_eq_default _ _ (by simp <;> omega),
        List.getD_eq_default _ _ (by simp <;> omega)]
  exact (rel_fold 6 8 emb C.gates _ _ base).2.2 C.output

theorem main (C : Circuit) (hf : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (1084522863243733640 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨r, rmono, rlt, rkeep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (relabel_fan C hf)
  rw [relabel_nots] at rlt

  have fall : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → r x < r y := by
    intro x y hxy hx hy
    refine lt_of_le_of_ne (rmono hxy) fun heq => ?_
    have k := rkeep x y hxy heq (wmap 6 8 emb C.output)
    rw [relabel_out, relabel_out] at k
    rw [k hx] at hy
    exact Bool.noConfusion hy
  have a0 : C.eval (List.ofFn (ptOf 17)) = true := by rw [hC]; decide
  have a1 : C.eval (List.ofFn (ptOf 49)) = false := by rw [hC]; decide
  have a2 : C.eval (List.ofFn (ptOf 51)) = true := by rw [hC]; decide
  have a3 : C.eval (List.ofFn (ptOf 55)) = false := by rw [hC]; decide
  have s1 : ptOf 17 ≤ ptOf 49 := fun i => by revert i; decide
  have s2 : ptOf 49 ≤ ptOf 51 := fun i => by revert i; decide
  have s3 : ptOf 51 ≤ ptOf 55 := fun i => by revert i; decide
  have r1 := fall _ _ s1 a0 a1
  have r2 := rmono s2
  have r3 := fall _ _ s3 a2 a3
  have r4 := rlt (ptOf 55)
  by_contra hlt
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hle
  omega

end PEqualNP.Outside.L_meta_132136_aux

theorem PEqualNP.Outside.L_meta_132136 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (1084522863243733640 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  fun C hf hC => PEqualNP.Outside.L_meta_132136_aux.main C hf hC
