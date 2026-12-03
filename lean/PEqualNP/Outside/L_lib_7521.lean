import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7521

abbrev E := {e : Fin 4 × Fin 4 // e.1 ≠ e.2}

def Hn (step : Fin 4 → Fin 4 → ZMod 3 → ZMod 3) : Matrix (ZMod 3 × E) (ZMod 3 × E) ℕ :=
  Matrix.of fun x y =>
    if x.2.val.2 = y.2.val.1 ∧ y.2.val.2 ≠ x.2.val.1 ∧
        y.1 = step x.2.val.1 x.2.val.2 x.1 then 1 else 0

def tw : Fin 4 → Fin 4 → ZMod 3 → ZMod 3 :=
  fun u v s => if u < v then s + 1 else s - 1

lemma tr0 : Matrix.trace ((Hn (fun _ _ s => s)) ^ 3) = 72 := by
  decide +kernel

lemma tr1 : Matrix.trace ((Hn tw) ^ 3) = 0 := by
  decide +kernel

end PEqualNP.Outside.L_lib_7521

theorem PEqualNP.Outside.L_lib_7521 : (∀ (R : Type) [CommRing R],
  let E := {e : Fin 4 × Fin 4 // e.1 ≠ e.2}
  let H : (Fin 4 → Fin 4 → ZMod 3 → ZMod 3) → Matrix (ZMod 3 × E) (ZMod 3 × E) R :=
    fun step x y =>
      if x.2.val.2 = y.2.val.1 ∧ y.2.val.2 ≠ x.2.val.1 ∧
          y.1 = step x.2.val.1 x.2.val.2 x.1 then 1 else 0
  let twist : Fin 4 → Fin 4 → ZMod 3 → ZMod 3 :=
    fun u v s => if u < v then s + 1 else s - 1
  (Matrix.trace ((H (fun _ _ s => s)) ^ 3), Matrix.trace ((H twist) ^ 3)) = (72, 0)) := by
  intro R _ E H twist
  have key : ∀ step, H step = (Nat.castRingHom R).mapMatrix (PEqualNP.Outside.L_lib_7521.Hn step) := by
    intro step
    ext x y
    simp only [H, PEqualNP.Outside.L_lib_7521.Hn, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply]
    split_ifs <;> simp
  have ht : ∀ M : Matrix (ZMod 3 × E) (ZMod 3 × E) ℕ,
      Matrix.trace ((Nat.castRingHom R).mapMatrix M) = ((Matrix.trace M : ℕ) : R) := by
    intro M
    simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact (map_sum (Nat.castRingHom R) _ _).symm
  rw [key (fun _ _ s => s), key twist, ← map_pow, ← map_pow, ht, ht]
  have e1 : twist = PEqualNP.Outside.L_lib_7521.tw := rfl
  rw [e1, PEqualNP.Outside.L_lib_7521.tr0, PEqualNP.Outside.L_lib_7521.tr1]
  simp
