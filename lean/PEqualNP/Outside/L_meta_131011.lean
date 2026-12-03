import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131011.RankProof

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs
open PEqualNP.MarkedInversionRank PEqualNP.NotBracket

private def input (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

private theorem floor (T a b c d : Nat)
    (ab : input a ≤ input b) (bc : input b ≤ input c) (cd : input c ≤ input d)
    (ha : T.testBit (tableIndex (input a)) = true)
    (hb : T.testBit (tableIndex (input b)) = false)
    (hc : T.testBit (tableIndex (input c)) = true)
    (hd : T.testBit (tableIndex (input d)) = false)
    (C : Circuit) (fan : FanInTwo C)
    (eval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x)) :
    2 ≤ notCount C := by
  let p : Fin 6 → Fin 8 := fun j => ⟨j.val, by omega⟩
  let D := relabel 6 8 p C
  have fanD : FanInTwo D := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(fan g₀ hg₀).1, by simpa [relGate] using (fan g₀ hg₀).2⟩
  have count : notCount D = notCount C := by
    simp only [D, relabel, notCount, List.filter_map, List.length_map]
    rfl
  have transfer (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false, true])).getD D.output false = C.eval (List.ofFn x) := by
    let y : Fin 8 → Bool := fun j => if h : j.val < 6 then x ⟨j.val, h⟩ else j.val == 7
    have restrict : y ∘ p = x := by
      funext j
      simp [y, p, j.isLt]
    have append : List.ofFn y = List.ofFn x ++ [false, true] := by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp only [List.length_ofFn] at h₁
        rw [List.getElem_ofFn]
        by_cases hi : i < 6
        · have hleft : i < (List.ofFn x).length := by simpa using hi
          rw [List.getElem_append_left hleft, List.getElem_ofFn]
          simp [y, hi]
        · have hright : (List.ofFn x).length ≤ i := by simp; omega
          rw [List.getElem_append_right hright]
          have e : i = 6 ∨ i = 7 := by omega
          rcases e with rfl | rfl <;> rfl
    have initial := rel_init 6 8 p y
    rw [restrict, append] at initial
    exact (rel_fold 6 8 p C.gates _ _ initial).2.2 C.output
  obtain ⟨r, mono, bound, stable⟩ := circuit_rank (n := 6) D fanD
  have strict {u v : Fin 6 → Bool} (le : u ≤ v)
      (on : C.eval (List.ofFn u) = true) (off : C.eval (List.ofFn v) = false) :
      r u < r v := by
    apply lt_of_le_of_ne (mono le)
    intro eq
    have bad := stable u v le eq D.output ((transfer u).trans on)
    rw [transfer v, off] at bad
    contradiction
  have fall₁ := strict ab ((eval _).trans ha) ((eval _).trans hb)
  have fall₂ := strict cd ((eval _).trans hc) ((eval _).trans hd)
  have middle := mono bc
  have limit := bound (input d)
  rw [count] at limit
  by_contra hn
  have small : notCount C ≤ 1 := by omega
  have cap : 2 ^ notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) small
  omega


theorem result : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18427597770915573761 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  floor 18427597770915573761 0 1 17 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_131011.RankProof

theorem PEqualNP.Outside.L_meta_131011 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18427597770915573761 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  exact PEqualNP.Outside.L_meta_131011.RankProof.result
