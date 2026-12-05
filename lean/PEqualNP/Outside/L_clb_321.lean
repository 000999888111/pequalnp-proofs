import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_321 :
  ∀ (i z j w : Nat),
  ¬ (z = 2*i ∨ z = 2*i+1) → ¬ (w = 2*j ∨ w = 2*j+1) →
  let edge := fun a b c e : Nat => (a=c ∧ b=e) ∨ (a=e ∧ b=c)
  let shared := fun a => edge a z (2*j) w ∨ edge a z (2*j+1) w
  (if shared (2*i) then 1 else 0) + (if shared (2*i+1) then 1 else 0) =
    (if i=j ∧ z=w then (2 : Nat)
     else if i≠j ∧ (z=2*j ∨ z=2*j+1) ∧ (w=2*i ∨ w=2*i+1) then 1 else 0) := by
  intro i z j w hz hw
  dsimp only
  split_ifs <;> omega
