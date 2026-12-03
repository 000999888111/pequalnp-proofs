import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131280_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

private def liftInput (n : Nat) (i : Fin n) : Fin (n+2) := ⟨i.val, by omega⟩

private theorem paddedRel {n : Nat} (x : Fin n → Bool) :
    Rel n (n+2) (liftInput n) (List.ofFn x) (List.ofFn x ++ [false,true]) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  by_cases raw : w < n
  · simp only [wmap, dite_eq_left raw, liftInput]
    exact List.getD_append _ _ _ _ (by simpa using raw)
  · rw [wmap, dite_eq_right raw, List.getD_eq_default _ _ (by simp),
        List.getD_eq_default _ _ (by simp; omega)]

private theorem rank {n : Nat} (C : Circuit) (fan : FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → C.eval (List.ofFn x)=true → C.eval (List.ofFn y)=true := by
  let C' := relabel n (n+2) (liftInput n) C
  have fan' : FanInTwo C' := by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    exact ⟨(fan g0 hg0).1,by simpa [relGate] using (fan g0 hg0).2⟩
  have count : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
    simp [C', PEqualNP.NotBracket.notCount, relabel, List.filter_map, Function.comp_def, relGate]; rfl
  have eval (x : Fin n → Bool) :
      C'.eval (List.ofFn x ++ [false,true]) = C.eval (List.ofFn x) :=
    (rel_fold n (n+2) (liftInput n) C.gates _ _ (paddedRel x)).2.2 C.output
  obtain ⟨h,mono,cap,agree⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n:=n) C' fan'
  refine ⟨h,mono,by simpa [count] using cap, ?_⟩
  intro x y xy same htrue
  have result := agree x y xy same C'.output
  change C'.eval (List.ofFn x ++ [false,true]) = true →
    C'.eval (List.ofFn y ++ [false,true]) = true at result
  rw [eval x,eval y] at result
  exact result htrue

theorem two_drops {n : Nat} (C : Circuit) (fan : FanInTwo C)
    {a b c d : Fin n → Bool} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (fa : C.eval (List.ofFn a) = true) (fb : C.eval (List.ofFn b) = false)
    (fc : C.eval (List.ofFn c) = true) (fd : C.eval (List.ofFn d) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h,mono,cap,agree⟩ := rank C fan
  have falling (x y : Fin n → Bool) (xy : x ≤ y)
      (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false) :
      h x < h y := by
    have le := mono xy
    by_contra! no
    exact Bool.false_ne_true (hy.symm.trans (agree x y xy (Nat.le_antisymm le no) hx))
  have first := falling a b ab fa fb
  have middle := mono bc
  have second := falling c d cd fc fd
  have top := cap d
  by_contra! count
  interval_cases PEqualNP.NotBracket.notCount C <;> norm_num at top <;> omega

end PEqualNP.Outside.L_meta_131280_aux

theorem PEqualNP.Outside.L_meta_131280 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (14710726725665752068 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes
  let a : Fin 6 → Bool := fun i => (16 : Nat).testBit i.val
  let b : Fin 6 → Bool := fun i => (20 : Nat).testBit i.val
  let c : Fin 6 → Bool := fun i => (21 : Nat).testBit i.val
  let d : Fin 6 → Bool := fun i => (23 : Nat).testBit i.val
  have ab : a ≤ b := by
    change ∀ i : Fin 6, a i ≤ b i
    decide
  have bc : b ≤ c := by
    change ∀ i : Fin 6, b i ≤ c i
    decide
  have cd : c ≤ d := by
    change ∀ i : Fin 6, c i ≤ d i
    decide
  apply PEqualNP.Outside.L_meta_131280_aux.two_drops C fan ab bc cd
  · rw [computes]
    decide
  · rw [computes]
    decide
  · rw [computes]
    decide
  · rw [computes]
    decide
