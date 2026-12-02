import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7402

private abbrev Coloring (n : ℕ) := Fin (n + 1) → Fin 3

private def Related {n : ℕ} (c d : Coloring n) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ t, c t = σ (d t)

private def colorSetoid (n : ℕ) : Setoid (Coloring n) where
  r := Related
  iseqv := by
    refine ⟨fun c => ⟨Equiv.refl _, fun _ => rfl⟩, ?_, ?_⟩
    · intro c d h
      obtain ⟨σ, hσ⟩ := h
      exact ⟨σ.symm, fun t => by rw [hσ t]; simp⟩
    · intro c d e hcd hde
      obtain ⟨σ, hσ⟩ := hcd
      obtain ⟨τ, hτ⟩ := hde
      exact ⟨τ.trans σ, fun t => by rw [hσ t, hτ t]; rfl⟩

private def flip : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem flip_zero : flip 0 = 0 := by decide +kernel

private theorem flip_fixed : ∀ t : Fin 3, flip t = t → t = 0 := by decide +kernel

private def permutation {n : ℕ} (c : Coloring n) (b : Bool) : Equiv.Perm (Fin 3) :=
  (Equiv.swap (c 0) 0).trans (if b then flip else Equiv.refl _)

private theorem first_zero {n : ℕ} (c : Coloring n) (b : Bool) :
    permutation c b (c 0) = 0 := by
  cases b <;> simp [permutation, flip_zero]

private def tailCode {n : ℕ} (c : Coloring n) (b : Bool) : Fin n → Fin 3 :=
  fun t => permutation c b (c t.succ)

private theorem code_related {n : ℕ} {c d : Coloring n} {b e : Bool}
    (h : tailCode c b = tailCode d e) : Related c d := by
  refine ⟨(permutation d e).trans (permutation c b).symm, ?_⟩
  intro t
  apply (permutation c b).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun i => congrFun h i) t
  rw [first_zero, first_zero]

private theorem code_fixed {n : ℕ} (c : Coloring n)
    (h : tailCode c false = tailCode c true) : tailCode c false = fun _ => 0 := by
  funext t
  apply flip_fixed
  have ht := congrFun h t
  simpa [tailCode, permutation] using ht.symm

private def spare {n : ℕ} (x : Coloring n × Bool) : Prop :=
  x.2 = true ∧ tailCode x.1 false = fun _ => 0

private noncomputable def pairedCode {n : ℕ} (x : Coloring n × Bool) :
    (Fin n → Fin 3) ⊕ Unit := by
  classical
  exact if spare x then Sum.inr () else Sum.inl (tailCode x.1 x.2)

private theorem representatives_bound {n : ℕ} (T : Finset (Coloring n))
    (one : ∀ c ∈ T, ∀ d ∈ T, Related c d → c = d) :
    2 * T.card ≤ 3 ^ n + 1 := by
  classical
  let D := T.product (Finset.univ : Finset Bool)
  have inj : Set.InjOn pairedCode (↑D : Set (Coloring n × Bool)) := by
    rintro ⟨c, b⟩ hc ⟨d, e⟩ hd same
    have cT := (Finset.mem_product.mp (show (c, b) ∈ D from hc)).1
    have dT := (Finset.mem_product.mp (show (d, e) ∈ D from hd)).1
    by_cases left : spare (c, b) <;> by_cases right : spare (d, e)
    · exact Prod.ext (one c cT d dT (code_related (left.2.trans right.2.symm)))
        (left.1.trans right.1.symm)
    · simp only [pairedCode, ite_eq_left left, ite_eq_right right, reduceCtorEq] at same
    · simp only [pairedCode, ite_eq_right left, ite_eq_left right, reduceCtorEq] at same
    · have codes : tailCode c b = tailCode d e := by
        simpa only [pairedCode, ite_eq_right left, ite_eq_right right, Sum.inl.injEq] using same
      have cd := one c cT d dT (code_related codes)
      subst d
      have be : b = e := by
        cases b <;> cases e
        · rfl
        · exact (right ⟨rfl, code_fixed c codes⟩).elim
        · exact (left ⟨rfl, code_fixed c codes.symm⟩).elim
        · rfl
      exact Prod.ext rfl be
  have count := Finset.card_le_univ (D.image pairedCode)
  rw [Finset.card_image_of_injOn inj] at count
  simpa [D, Fintype.card_sum, Fintype.card_fun, Nat.mul_comm] using count

private theorem families_bound {n : ℕ} (F : Finset (Finset (Coloring n)))
    (invariant : ∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Coloring n),
      c ∈ S → (fun t => σ (c t)) ∈ S) :
    F.card ≤ 2 ^ ((3 ^ n + 1) / 2) := by
  classical
  let Q := Quotient (colorSetoid n)
  let q : Coloring n → Q := Quotient.mk (colorSetoid n)
  have onto : Function.Surjective q := by
    intro u
    exact Quotient.inductionOn u (fun c => ⟨c, rfl⟩)
  let : Fintype Q := Fintype.ofSurjective q onto
  let rep : Q → Coloring n := fun u => Classical.choose (onto u)
  have rep_eq (u : Q) : q (rep u) = u := Classical.choose_spec (onto u)
  have rep_inj : Function.Injective rep := by
    intro u v equal
    simpa only [rep_eq] using congrArg q equal
  let T := Finset.univ.image rep
  have single : ∀ c ∈ T, ∀ d ∈ T, Related c d → c = d := by
    intro c hc d hd same
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd
    have heq : q (rep u) = q (rep v) := Quotient.sound same
    rw [rep_eq, rep_eq] at heq
    exact congrArg rep heq
  have count := representatives_bound T single
  change 2 * (Finset.univ.image rep).card ≤ 3 ^ n + 1 at count
  rw [Finset.card_image_of_injective _ rep_inj, Finset.card_univ] at count
  have half : Fintype.card Q ≤ (3 ^ n + 1) / 2 := by omega
  let image (S : Finset (Coloring n)) : Finset Q := S.image q
  have recover (S : Finset (Coloring n)) (hS : S ∈ F) (c : Coloring n) :
      q c ∈ image S ↔ c ∈ S := by
    constructor
    · intro h
      obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp h
      have hr : Related c d := Quotient.exact heq.symm
      obtain ⟨σ, hσ⟩ := hr
      rw [funext hσ]
      exact invariant S hS σ d hd
    · exact Finset.mem_image_of_mem q
  have inj : Set.InjOn image (↑F : Set (Finset (Coloring n))) := by
    intro S hS U hU equal
    apply Finset.ext
    intro c
    rw [← recover S hS c, ← recover U hU c, equal]
  have bound := Finset.card_le_univ (F.image image)
  rw [Finset.card_image_of_injOn inj, Fintype.card_finset] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) half)

theorem solve :
    ∀ (k : ℕ), 1 ≤ k →
      (Fintype.card (Fin k → Fin 3) = 3 ^ k) ∧
      (∀ T : Finset (Fin k → Fin 3),
        (∀ c₁ ∈ T, ∀ c₂ ∈ T, (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c₁ t = σ (c₂ t)) → c₁ = c₂) →
        2 * Finset.card T ≤ 3 ^ (k - 1) + 1) ∧
      (∀ F : Finset (Finset (Fin k → Fin 3)),
        (∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3), c ∈ S → (fun t => σ (c t)) ∈ S) →
        Finset.card F ≤ 2 ^ ((3 ^ (k - 1) + 1) / 2)) := by
  intro k positive
  cases k with
  | zero => omega
  | succ n =>
    refine ⟨by simp, ?_, ?_⟩
    · intro T h
      simpa using representatives_bound T h
    · intro F h
      simpa using families_bound F h

end PEqualNP.Outside.L_lib_7402

theorem PEqualNP.Outside.L_lib_7402 :
    ∀ (k : ℕ), 1 ≤ k →
      (Fintype.card (Fin k → Fin 3) = 3 ^ k) ∧
      (∀ T : Finset (Fin k → Fin 3),
        (∀ c₁ ∈ T, ∀ c₂ ∈ T, (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c₁ t = σ (c₂ t)) → c₁ = c₂) →
        2 * Finset.card T ≤ 3 ^ (k - 1) + 1) ∧
      (∀ F : Finset (Finset (Fin k → Fin 3)),
        (∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3), c ∈ S → (fun t => σ (c t)) ∈ S) →
        Finset.card F ≤ 2 ^ ((3 ^ (k - 1) + 1) / 2)) :=
  PEqualNP.Outside.L_lib_7402.solve
