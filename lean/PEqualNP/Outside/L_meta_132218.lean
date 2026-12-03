import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132218_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

theorem two_falls (C : Circuit) (fan : FanInTwo C) (f : (Fin 6 → Bool) → Bool)
    (hC : ∀ x, C.eval (List.ofFn x) = f x) (a b c d : Fin 6 → Bool)
    (hab : ∀ i, a i ≤ b i) (hbc : ∀ i, b i ≤ c i) (hcd : ∀ i, c i ≤ d i)
    (fa : f a = true) (fb : f b = false) (fc : f c = true) (fd : f d = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  let π : Fin 6 → Fin 8 := Fin.castLE (by omega)
  let C' := relabel 6 8 π C
  have fan' : FanInTwo C' := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩
  have cnt : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    simp only [C', relabel, List.filter_map, List.length_map]
    rfl
  have rel (x : Fin 6 → Bool) : Rel 6 8 π (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      simp only [π, Fin.val_castLE]
      try exact List.getD_append _ _ _ _ (by simpa using hw)
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp <;> omega), List.getD_eq_default _ _ (by simp <;> omega)]
  have val (x : Fin 6 → Bool) :
      (C'.wires (List.ofFn x ++ [false, true])).getD C'.output false = f x :=
    ((rel_fold 6 8 π C.gates _ _ (rel x)).2.2 C.output).trans (hC x)
  obtain ⟨h, mono, cap, ord⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' fan'
  have rise (x y : Fin 6 → Bool) (xy : x ≤ y) (fx : f x = true) (fy : f y = false) : h x < h y := by
    rcases (mono xy).lt_or_eq with lt | eq
    · exact lt
    · have := ord x y xy eq C'.output (by rw [val]; exact fx)
      rw [val, fy] at this
      exact absurd this (by decide)
  have h1 := rise a b hab fa fb
  have h2 := rise c d hcd fc fd
  have h3 := mono (show b ≤ c from hbc)
  have h4 := cap d
  rw [cnt] at h4
  by_contra hk
  have hk' : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hk'
  omega

end PEqualNP.Outside.L_meta_132218_aux

theorem PEqualNP.Outside.L_meta_132218 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (14738254681172082831 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hC
  exact PEqualNP.Outside.L_meta_132218_aux.two_falls C fan _ hC ![false, false, false, false, false, false] ![false, false, true, false, false, false] ![true, true, true, false, false, false] ![true, true, true, true, false, false]
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
