import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18955 : (∀ (n m : ℕ) (adjG : Fin n → Fin n → Prop) (adjH : Fin m → Fin m → Prop)
  (f : Fin n → Fin m) (w : Fin n → ZMod 3),
  (∀ u v : Fin n, adjG u v → adjH (f u) (f v)) →
  (∀ c : Fin n → ZMod 3, (∀ u v : Fin n, adjG u v → c u ≠ c v) →
    (Finset.univ : Finset (Fin n)).sum (fun v => w v * c v) = 0) →
  ∀ cp : Fin m → ZMod 3, (∀ x y : Fin m, adjH x y → cp x ≠ cp y) →
    (∀ u v : Fin n, adjG u v → cp (f u) ≠ cp (f v)) ∧
    (Finset.univ : Finset (Fin m)).sum
      (fun y => ((Finset.univ : Finset (Fin n)).filter (fun v => f v = y)).sum w * cp y) = 0) := by
  intro n m adjG adjH f w hf hw cp hcp
  have hpull : ∀ u v : Fin n, adjG u v → cp (f u) ≠ cp (f v) :=
    fun u v h => hcp _ _ (hf u v h)
  refine ⟨hpull, ?_⟩
  have h0 := hw (fun v => cp (f v)) hpull
  rw [← h0]
  simp_rw [Finset.sum_mul]
  have key : ∀ y : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun v => f v = y)).sum
      (fun v => w v * cp y) =
      ((Finset.univ : Finset (Fin n)).filter (fun v => f v = y)).sum (fun v => w v * cp (f v)) := by
    intro y
    refine Finset.sum_congr rfl ?_
    intro v hv
    rw [(Finset.mem_filter.mp hv).2]
  simp_rw [key]
  exact Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ => Finset.mem_univ (f x))
    (f := fun v => w v * cp (f v))
