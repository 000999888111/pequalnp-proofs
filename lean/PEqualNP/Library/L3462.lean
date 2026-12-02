import Mathlib

/-!
Row L-lib-3462 (pair collision count): for distinct a, b among n points and c colours,
c times the number of colourings with f a = f b equals c ^ n.
-/

namespace PEqualNP.Library.Floor3462

/-- A colour for `a` together with a colouring that agrees at `a` and `b` is the same thing
as an arbitrary colouring: overwrite the value at `a`. -/
def pairEquiv {n c : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Fin c × {f : Fin n → Fin c // f a = f b}) ≃ (Fin n → Fin c) where
  toFun p := Function.update p.2.1 a p.1
  invFun g := (g a, ⟨Function.update g a (g b), by
    simp [Function.update_of_ne hab.symm]⟩)
  left_inv := by
    rintro ⟨t, f, hf⟩
    have hb : Function.update f a t b = f b := Function.update_of_ne hab.symm _ _
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp
    · simp only [hb, Function.update_idem]
      rw [← hf]
      exact Function.update_eq_self a f
  right_inv := by
    intro g
    simp only [Function.update_idem]
    exact Function.update_eq_self a g

end PEqualNP.Library.Floor3462

theorem PEqualNP.Library.L3462 : ∀ (n c : ℕ) (a b : Fin n), a ≠ b →
  c * (Finset.univ.filter (fun f : Fin n → Fin c => f a = f b)).card = c ^ n := by
  intro n c a b hab
  have h1 : (Finset.univ.filter (fun f : Fin n → Fin c => f a = f b)).card
      = Fintype.card {f : Fin n → Fin c // f a = f b} :=
    (Fintype.card_subtype _).symm
  have h2 := Fintype.card_congr (PEqualNP.Library.Floor3462.pairEquiv (c := c) a b hab)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h2
  rw [h1]
  exact h2
