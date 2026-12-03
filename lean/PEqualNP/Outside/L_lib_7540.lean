import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7540 :
∀ {R : Type} [CommRing R] (m : ℕ)
  (F : (Fin m → R) → R) (H : Fin m → (Fin m → R) → R),
  (∀ s : Fin m → R, F s = Finset.univ.sum (fun i : Fin m => H i s * (s i ^ 2 - 1))) →
  ∀ (S : Finset (Fin m)) (s : Fin m → R),
    (∀ i ∈ S, s i = 0) → (∀ i ∉ S, s i ^ 2 = 1) →
    S.sum (fun i => H i s) = - F s := by
  intro R _ m F H hF S s h0 h1
  rw [hF s, ← Finset.sum_add_sum_compl S]
  have hcompl : Sᶜ.sum (fun i : Fin m => H i s * (s i ^ 2 - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hni : i ∉ S := Finset.mem_compl.mp hi
    rw [h1 i hni, sub_self, mul_zero]
  have hS : S.sum (fun i : Fin m => H i s * (s i ^ 2 - 1)) = - S.sum (fun i => H i s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h0 i hi]
    ring
  rw [hcompl, add_zero, hS, neg_neg]
