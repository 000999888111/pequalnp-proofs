import PEqualNP.Library.NotProfileWeightBand

theorem PEqualNP.Library.L3406 :
∀ (n d p q s : ℕ) (f : (Fin n → Bool) → Bool),
  let N := n + (n+1)
  let weight := fun (m : ℕ) (x : Fin m → Bool) => ∑ i, (x i).toNat
  let maj := fun x : Fin N → Bool => decide (n+1 ≤ weight N x)
  let fits := fun (m k t : ℕ) (h : (Fin m → Bool) → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ k ∧ C.size ≤ t ∧ ∀ x, C.eval (List.ofFn x) = h x
  let cap := Nat.rec s (fun _ v => q*(2*v+2*n+12+p+1)+2) d
  2^d = n+1 → Monotone f → fits N 0 p maj →
  (∀ j, j ≤ n → fits n 0 s (fun x =>
    if weight n x < j then false else if j+1 ≤ weight n x then true else f x)) →
  ¬ fits n 0 cap f →
  ∃ (u : ℕ) (h : (Fin N → Bool) → Bool) (D : (Fin (N+1) → Bool) → Bool),
    Monotone h ∧ fits (N+1) 0 u D ∧ (∀ x, D (Fin.cons (!(maj x)) x) = h x) ∧
    fits N 1 (u+p+1) h ∧ ¬ fits N 0 (q*(u+p+1)) h :=
  NotProfileWeightBand.majorityDrop
