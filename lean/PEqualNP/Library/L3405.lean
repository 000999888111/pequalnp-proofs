import PEqualNP.Library.NotProfileFirstDrop
import PEqualNP.Library.NotProfileGuard

theorem PEqualNP.Library.L3405 :
∀ (n : ℕ) (pre post : List PEqualNP.CircuitLowerBounds.Gate) (ins : List ℕ) (out : ℕ)
  (b : Bool) (A : List (Fin n → Bool)),
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨pre ++ (⟨.not,ins⟩ : PEqualNP.CircuitLowerBounds.Gate) :: post,out⟩
  let g := fun x : Fin n → Bool =>
    (⟨pre,ins.headD (n+pre.length)⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x)
  let f := fun x : Fin n → Bool => C.eval (List.ofFn x)
  PEqualNP.MetaComplexity.FanInTwo C → (∀ gate ∈ pre ++ post, gate.op ≠ .not) →
  Monotone f → (∀ a ∈ A, g a = b) →
  (∀ x, g x = b → ∃ a ∈ A, if b then a ≤ x else x ≤ a) →
  ∃ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo E ∧
    PEqualNP.NotBracket.notCount E ≤ 0 ∧ E.size ≤ C.size+2+A.length*(C.size+3) ∧
    ∀ x : Fin n → Bool, E.eval (List.ofFn x) = f x := by
  intro n pre post ins out b A C g f ok pos mono side cover
  obtain ⟨hg,D,fit,diag⟩ := NotProfileFirstDrop.exposeOne (n := n) pre post ins out ok pos
  have size : C.size = pre.length+1+post.length := by
    simp [C,PEqualNP.CircuitLowerBounds.Circuit.size]; omega
  rw [size]
  exact NotProfileGuard.guardCover f g D b A mono hg fit diag side cover
