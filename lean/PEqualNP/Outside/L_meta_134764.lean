import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_134764

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := Fin.castLE (by omega)

def pad (C : Circuit) : Circuit := relabel 6 8 emb C

theorem pad_fan (C : Circuit) (fan : FanInTwo C) : FanInTwo (pad C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem pad_not (C : Circuit) : PEqualNP.NotBracket.notCount (pad C) = PEqualNP.NotBracket.notCount C := by
  simp [PEqualNP.NotBracket.notCount, pad, relabel, List.filter_map, Function.comp_def, relGate]
  rfl

theorem pad_out (C : Circuit) (x : Fin 6 → Bool) :
    ((pad C).wires (List.ofFn x ++ [false, true])).getD (pad C).output false = C.eval (List.ofFn x) := by
  have start : Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      simp only [emb, Fin.val_castLE]
      exact List.getD_append _ _ _ _ (by simpa using hw)
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 emb C.gates _ _ start).2.2 C.output

theorem two_falls (C : Circuit) (fan : FanInTwo C) (p q r s : Fin 6 → Bool)
    (pq : p ≤ q) (qr : q ≤ r) (rs : r ≤ s)
    (vp : C.eval (List.ofFn p) = true) (vq : C.eval (List.ofFn q) = false)
    (vr : C.eval (List.ofFn r) = true) (vs : C.eval (List.ofFn s) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, mono, bound, keep⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (pad C) (pad_fan C fan)
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b → C.eval (List.ofFn a) = true → C.eval (List.ofFn b) = false →
      h a < h b := by
    intro a b ab va vb
    refine lt_of_le_of_ne (mono ab) ?_
    intro same
    have t := keep a b ab same (pad C).output (by rw [pad_out]; exact va)
    rw [pad_out, vb] at t
    exact Bool.false_ne_true t
  have f1 := fall p q pq vp vq
  have f2 := fall r s rs vr vs
  have mid := mono qr
  have top := bound s
  rw [pad_not] at top
  by_contra few
  have small : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def p : Fin 6 → Bool := ![true, false, false, false, false, true]
def q : Fin 6 → Bool := ![true, false, false, true, false, true]
def r : Fin 6 → Bool := ![true, false, true, true, false, true]
def s : Fin 6 → Bool := ![true, true, true, true, false, true]

end PEqualNP.Outside.L_meta_134764

open PEqualNP.Outside.L_meta_134764 in
theorem PEqualNP.Outside.L_meta_134764 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17939931335593754624 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hC
  refine two_falls C fan p q r s ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · rw [hC]; decide +kernel
  · rw [hC]; decide +kernel
  · rw [hC]; decide +kernel
  · rw [hC]; decide +kernel
