import PEqualNP.Library.L3397

theorem PEqualNP.Library.L3398 :
let fits := fun (n r s : ℕ) (f : (Fin n → Bool) → Bool) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x
∀ (n k s : ℕ) (h : (Fin n → Bool) → Bool),
  Monotone h → h (fun _ => false) = false → h (fun _ => true) = true →
  let w : ℕ → ℕ := Nat.rec n (fun _ t => n*t)
  let H : (j : ℕ) → (Fin (w j) → Bool) → Bool :=
    @Nat.rec (fun j => (Fin (w j) → Bool) → Bool) h
      (fun _ prev x => h (fun i => prev (fun j => x (finProdFinEquiv (i,j)))))
  w k = n^(k+1) ∧ (fits (w k) k s (H k) → fits n 0 s h) := by
  dsimp only
  intro n k s h hm h0 h1
  let w : ℕ → ℕ := Nat.rec n (fun _ t => n * t)
  let H : (j : ℕ) → (Fin (w j) → Bool) → Bool :=
    @Nat.rec (fun j => (Fin (w j) → Bool) → Bool) h
      (fun _ prev x => h (fun i => prev (fun j => x (finProdFinEquiv (i,j)))))
  have hw (j : ℕ) : w j = n ^ (j + 1) := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      change n * w j = n ^ ((j+1)+1)
      rw [ih, pow_succ' n (j+1)]
  have hp (j : ℕ) : Monotone (H j) ∧ H j (fun _ => false) = false ∧ H j (fun _ => true) = true := by
    induction j with
    | zero => exact ⟨hm,h0,h1⟩
    | succ j ih =>
      obtain ⟨mon, bot, top⟩ := ih
      refine ⟨fun _ _ hxy => hm (fun i => mon (fun l => hxy (finProdFinEquiv (i,l)))), ?_, ?_⟩
      · change h (fun _ => H j (fun _ => false)) = false
        simpa only [bot] using h0
      · change h (fun _ => H j (fun _ => true)) = true
        simpa only [top] using h1
  refine ⟨hw k, ?_⟩
  induction k with
  | zero => exact fun circuit => circuit
  | succ k ih =>
    intro circuit
    obtain ⟨mon, bot, top⟩ := hp k
    exact (PEqualNP.Library.L3397 n (w k) k s h (H k) hm h0 h1 mon bot top circuit).elim id ih
