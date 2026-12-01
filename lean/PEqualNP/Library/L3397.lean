import PEqualNP.Library.NotProfileExtraction

theorem PEqualNP.Library.L3397 :
let fits := fun (n r s : ℕ) (f : (Fin n → Bool) → Bool) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x
∀ (a b r s : ℕ) (h : (Fin a → Bool) → Bool) (f : (Fin b → Bool) → Bool),
  Monotone h → h (fun _ => false) = false → h (fun _ => true) = true →
  Monotone f → f (fun _ => false) = false → f (fun _ => true) = true →
  fits (a*b) (r+1) s (fun x => h (fun i => f (fun j => x (finProdFinEquiv (i,j))))) →
  fits a 0 s h ∨ fits b r s f := by
  dsimp only
  intro a b r s h f hm h0 h1 fm f0 f1 w
  exact NotProfileComposition.oneStep h f r s ⟨hm,h0,h1⟩ ⟨fm,f0,f1⟩ w
