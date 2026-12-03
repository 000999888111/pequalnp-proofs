import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7523_aux

abbrev State := ZMod 3 × (ZMod 6 × Bool)

def advance (twist : Bool) (x : State) : State :=
  let w := if x.2.2 then x.2.1 + 1 else x.2.1 - 1
  let j := if twist then (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
  (j, (w, x.2.2))

def transition (R : Type) [CommRing R] (f : State → State) : Matrix State State R :=
  fun x y => if y = f x then 1 else 0

theorem transition_mul (R : Type) [CommRing R] (f g : State → State) :
    transition R f * transition R g = transition R (g ∘ f) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [transition, Function.comp_apply]
  · intro z _ h
    simp [transition, h]
  · simp

theorem transition_pow (R : Type) [CommRing R] (f : State → State) (k : ℕ) :
    transition R f ^ k = transition R (f^[k]) := by
  induction k with
  | zero =>
    ext x y
    simp [transition, Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ, ih, transition_mul, Function.iterate_succ']

theorem trace_zero (R : Type) [CommRing R] (f : State → State) (h : ∀ x, f x ≠ x) :
    Matrix.trace (transition R f) = 0 := by
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_eq_zero (fun x _ => if_neg (Ne.symm (h x)))

end PEqualNP.Outside.L_lib_7523_aux

open PEqualNP.Outside.L_lib_7523_aux in
theorem PEqualNP.Outside.L_lib_7523 : ∀ (R : Type) [CommRing R],
  let nextV : ZMod 6 → Bool → ZMod 6 := fun v dir => if dir then v + 1 else v - 1
  let H : Bool → Matrix (ZMod 3 × (ZMod 6 × Bool)) (ZMod 3 × (ZMod 6 × Bool)) R :=
    fun twist x y =>
      let w := nextV x.2.1 x.2.2
      let j : ZMod 3 := if twist then
        (if x.2.1.val < w.val then x.1 + 1 else x.1 - 1) else x.1
      if y = (j, (w, x.2.2)) then 1 else 0
  (Matrix.trace ((H false) ^ 6), Matrix.trace ((H true) ^ 6)) = (36, 0) := by
  intro R inst
  change (Matrix.trace (transition R (advance false) ^ 6),
    Matrix.trace (transition R (advance true) ^ 6)) = (36, 0)
  rw [transition_pow, transition_pow]
  have h0 : ∀ x : State, ((advance false)^[6]) x = x := by decide +kernel
  have h1 : ∀ x : State, ((advance true)^[6]) x ≠ x := by decide +kernel
  rw [trace_zero R _ h1]
  simp [Matrix.trace, Matrix.diag, transition, h0, Fintype.card_prod, ZMod.card]
