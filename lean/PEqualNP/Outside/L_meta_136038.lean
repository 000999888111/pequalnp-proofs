import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_136038

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

theorem rel0 (x : Fin 6 → Bool) : Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    show (List.ofFn x ++ [false, true]).getD w false = (List.ofFn x).getD w false
    rw [List.getD_append _ _ _ _ (show w < (List.ofFn x).length by rw [List.length_ofFn]; exact hw)]
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem two_nots (f : (Fin 6 → Bool) → Bool) (x0 x1 x2 x3 : Fin 6 → Bool)
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (v0 : f x0 = true) (v1 : f x1 = false) (v2 : f x2 = true) (v3 : f x3 = false)
    (C : Circuit) (fan : FanInTwo C) (hev : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have fan' : FanInTwo (relabel 6 8 emb C) := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩
  have hnc : PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount relabel
    simp only [List.filter_map, List.length_map]
    rfl
  have hout : ∀ x : Fin 6 → Bool,
      ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false = f x := by
    intro x
    rw [← hev x]
    exact (rel_fold 6 8 emb C.gates _ _ (rel0 x)).2.2 C.output
  obtain ⟨h, hmono, hlt, hkey⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) fan'
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b → f a = true → f b = false → h a < h b := by
    intro a b hab ha hb
    rcases Nat.lt_or_ge (h a) (h b) with hl | hg
    · exact hl
    · exfalso
      have heq : h a = h b := le_antisymm (hmono hab) hg
      have hw := hkey a b hab heq (wmap 6 8 emb C.output) (by rw [hout a]; exact ha)
      rw [hout b, hb] at hw
      exact Bool.noConfusion hw
  have e1 := fall x0 x1 h01 v0 v1
  have e2 := hmono h12
  have e3 := fall x2 x3 h23 v2 v3
  have e4 := hlt x3
  rw [hnc] at e4
  by_contra hcon
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
  omega

end PEqualNP.Outside.L_meta_136038

theorem PEqualNP.Outside.L_meta_136038 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17361555382866027043 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hev
  exact PEqualNP.Outside.L_meta_136038.two_nots
    (fun x => (17361555382866027043 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x))
    ![false, false, false, false, false, false] ![false, false, true, false, false, false] ![true, false, true, false, false, false] ![true, true, true, false, false, false]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    C fan hev
