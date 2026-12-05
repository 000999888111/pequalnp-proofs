import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22387

theorem key {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) →
      xs.countP (fun x => !(p x || q x)) + (xs.countP p + xs.countP q) = xs.length := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x (List.mem_cons_self ..)
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

end PEqualNP.Outside.L_lib_22387

theorem PEqualNP.Outside.L_lib_22387 : (
  ∀ (α : Type) (xs : List α) (p q r s : α → Bool) (t : Nat),
    (∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) →
    (∀ x ∈ xs, ¬ (r x = true ∧ s x = true)) →
    let base := xs.length
    let a := xs.countP p + xs.countP q
    let b := xs.countP r + xs.countP s
    let y := xs.countP (fun x => !(p x || q x))
    let n := xs.countP (fun x => !(r x || s x))
    (if t ≤ y then (1 : Int) else 0) - (if t ≤ n then 1 else 0) =
      (if t+a ≤ base ∧ base < t+b then 1 else 0) -
      (if t+b ≤ base ∧ base < t+a then 1 else 0)
  ) := by
  intro α xs p q r s t hpq hrs
  have h1 := PEqualNP.Outside.L_lib_22387.key p q xs hpq
  have h2 := PEqualNP.Outside.L_lib_22387.key r s xs hrs
  intro base a b y n
  simp only [base, a, b, y, n] at *
  split_ifs <;> omega
