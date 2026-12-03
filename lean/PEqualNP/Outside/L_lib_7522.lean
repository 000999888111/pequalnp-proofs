import PEqualNP.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace PEqualNP.Outside.L_lib_7522_aux

def transition {ι : Type} [DecidableEq ι] {R : Type} [Zero R] [One R]
    (f : ι → ι) : Matrix ι ι R := fun x y => if y = f x then 1 else 0

lemma transition_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Type} [CommRing R] (f g : ι → ι) :
    (transition f : Matrix ι ι R) * transition g = transition (g ∘ f) := by
  ext x z
  simp only [Matrix.mul_apply, transition]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma transition_cube {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : Type} [CommRing R] (f : ι → ι) :
    (transition f : Matrix ι ι R) ^ 3 = transition (fun x => f (f (f x))) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, transition_mul, transition_mul]
  rfl

end PEqualNP.Outside.L_lib_7522_aux

open PEqualNP.Outside.L_lib_7522_aux in
theorem PEqualNP.Outside.L_lib_7522 : ∀ (R : Type) [CommRing R],
  let nextV : ZMod 6 → Bool → ZMod 6 := fun v dir => if dir then v + 1 else v - 1
  let H : Bool → Matrix (ZMod 3 × (ZMod 6 × Bool)) (ZMod 3 × (ZMod 6 × Bool)) R :=
    fun twist x y =>
      let w := nextV x.2.1 x.2.2
      let j : ZMod 3 := if twist then
        (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
      if y = (j, (w, x.2.2)) then 1 else 0
  (Matrix.trace ((H false) ^ 3), Matrix.trace ((H true) ^ 3)) = (0, 0) := by
  intro R _ nextV H
  let f (twist : Bool) (x : ZMod 3 × (ZMod 6 × Bool)) :=
    let w := nextV x.2.1 x.2.2
    let j : ZMod 3 := if twist then
      (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
    (j, (w, x.2.2))
  have hH (t : Bool) : H t = (transition (f t) : Matrix _ _ R) := by
    rfl
  have hno : ∀ t x, f t (f t (f t x)) ≠ x := by
    decide +kernel
  have hz (t : Bool) : Matrix.trace ((H t) ^ 3) = 0 := by
    rw [hH, transition_cube]
    simp only [Matrix.trace, Matrix.diag, transition]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (Ne.symm (hno t x))
  exact Prod.ext (hz false) (hz true)
