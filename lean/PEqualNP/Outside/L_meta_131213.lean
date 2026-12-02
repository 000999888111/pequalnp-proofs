import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131213_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

private theorem rank_bound (C : Circuit) (hf : FanInTwo C) :
    ∃ h : (Fin 6 → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2 ^ PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  let π : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩
  let E := relabel 6 8 π C
  have he : FanInTwo E := by
    intro g hg
    change g ∈ C.gates.map (relGate 6 8 π) at hg
    rcases List.mem_map.mp hg with ⟨old,hOld,eq⟩
    subst g
    simpa [relGate] using hf old hOld
  have hc : PEqualNP.NotBracket.notCount E = PEqualNP.NotBracket.notCount C := by
    change ((C.gates.map (relGate 6 8 π)).filter _).length = (C.gates.filter _).length
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
      by_cases b : g.op = GateOp.not <;> simp [List.filter_cons,relGate,b] at ih ⊢ <;> exact ih
  obtain ⟨h, mono, cap, ordered⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) E he
  have bridge (x : Fin 6 → Bool) :
      (E.wires (List.ofFn x ++ [false,true])).getD E.output false = C.eval (List.ofFn x) := by
    apply (rel_fold 6 8 π C.gates (List.ofFn x) (List.ofFn x ++ [false,true]) ?_).2.2 C.output
    refine ⟨by simp, by simp, ?_⟩
    intro w
    by_cases hw : w<6
    · simp only [wmap,dif_pos hw,π]
      exact List.getD_append _ _ _ _ (by simpa using hw)
    · simp only [wmap,dif_neg hw]
      rw [List.getD_eq_default _ _ (by simp <;> omega),List.getD_eq_default _ _ (by simp <;> omega)]
  refine ⟨h,mono,fun x => hc ▸ cap x,?_⟩
  intro x y le eq htrue
  rw [← bridge x] at htrue
  rw [← bridge y]
  exact ordered x y le eq E.output htrue

private def entry (k : Nat) (i : Fin 6) : Bool := k.testBit i.val

private theorem two_falls (M a b c d : Nat)
    (ab : entry a ≤ entry b) (bc : entry b ≤ entry c) (cd : entry c ≤ entry d)
    (va : M.testBit (tableIndex (entry a)) = true) (vb : M.testBit (tableIndex (entry b)) = false)
    (vc : M.testBit (tableIndex (entry c)) = true) (vd : M.testBit (tableIndex (entry d)) = false)
    (C : Circuit) (hf : FanInTwo C)
    (rep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = M.testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, mono, cap, ordered⟩ := rank_bound C hf
  have rise {x y : Fin 6 → Bool} (le : x ≤ y) (on : C.eval (List.ofFn x) = true)
      (off : C.eval (List.ofFn y) = false) : h x < h y := by
    apply lt_of_le_of_ne (mono le)
    intro eq
    have same := ordered x y le eq on
    rw [off] at same
    contradiction
  have first := rise ab ((rep _).trans va) ((rep _).trans vb)
  have middle := mono bc
  have last := rise cd ((rep _).trans vc) ((rep _).trans vd)
  have top := cap (entry d)
  by_contra! tooSmall
  interval_cases hn : PEqualNP.NotBracket.notCount C <;> simp [hn] at top <;> omega

end PEqualNP.Outside.L_meta_131213_aux

theorem PEqualNP.Outside.L_meta_131213 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17549396350457318144 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C)  := by
  exact PEqualNP.Outside.L_meta_131213_aux.two_falls 17549396350457318144 9 13 15 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
