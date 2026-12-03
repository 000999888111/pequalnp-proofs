set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
theorem PEqualNP.Outside.L_lib_7856 :
  let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (a.val != b.val) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (12780104 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  letI allThree (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
    decidable_of_iff (p 0 ∧ p 1 ∧ p 2) (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true] <;> rfl)
  exact of_decide_eq_true rfl
