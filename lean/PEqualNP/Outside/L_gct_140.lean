import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

def lo (i : Fin 6) : Fin 3 := ![0, 1, 2, 0, 0, 1] i
def hi (i : Fin 6) : Fin 3 := ![0, 1, 2, 1, 2, 2] i

def aa (i : Fin 6) (a : Fin 3) : ℤ :=
  if a = lo i ∨ (3 ≤ i.val ∧ a = hi i) then 1 else 0

def cc (i : Fin 6) (b c : Fin 3) : ℤ :=
  if i.val < 3 then (if c = lo i then 1 else 0)
  else if (b = lo i ∧ c = hi i) ∨ (b = hi i ∧ c = lo i) then 1 else 0

def dd (i : Fin 6) (b d : Fin 3) : ℤ :=
  if i.val < 3 then (if d = lo i then (if b = lo i then 1 else -1) else 0)
  else if (b = lo i ∧ d = hi i) ∨ (b = hi i ∧ d = lo i) then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem int_identity : ∀ (a b c d : Fin 3),
    PEqualNP.RiffleRank.pairId (Fin 3) ℤ a b c d = ∑ i : Fin 6, aa i a * cc i b c * dd i b d := by
  decide +kernel

theorem proof (F : Type) [Field F] : PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  refine ⟨fun i a b c d => (aa i a : F) * (cc i b c : F) * (dd i b d : F), ?_, ?_⟩
  · intro i
    exact ⟨fun a => (aa i a : F), fun b c => (cc i b c : F), fun b d => (dd i b d : F), fun _ _ _ _ => rfl⟩
  · intro a b c d
    have h := congrArg (Int.castRingHom F) (int_identity a b c d)
    simpa [PEqualNP.RiffleRank.pairId, map_sum] using h

end PEqualNP.Outside.L_gct_140

theorem PEqualNP.Outside.L_gct_140 : (∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F)) := by
  intro F inst
  exact PEqualNP.Outside.L_gct_140.proof F
