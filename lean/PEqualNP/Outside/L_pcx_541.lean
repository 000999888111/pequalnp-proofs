import Mathlib

namespace PEqualNP.Outside.L_pcx_541

open scoped BigOperators

private noncomputable def favg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

private lemma favg_congr {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a = g a) : favg f = favg g := by
  exact congrArg favg (funext h)

private lemma favg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    favg (fun a => f a + g a) = favg f + favg g := by
  simp [favg, Finset.sum_add_distrib, add_div]

private lemma favg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    favg (fun a => f a - g a) = favg f - favg g := by
  simp [favg, Finset.sum_sub_distrib, sub_div]

private lemma favg_mul {α : Type*} [Fintype α] (f : α → ℝ) (k : ℝ) :
    favg (fun a => k * f a) = k * favg f := by
  rw [favg, favg, ← Finset.mul_sum, mul_div_assoc]

private lemma favg_const {α : Type*} [Fintype α] [Nonempty α] (k : ℝ) :
    favg (fun _ : α => k) = k := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [favg, nsmul_eq_mul, mul_comm _ k, h]

private lemma favg_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : favg f ≤ favg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

private lemma abs_favg_le {α : Type*} [Fintype α] (f : α → ℝ) :
    |favg f| ≤ favg (fun a => |f a|) := by
  have h : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  simp only [favg, abs_div, abs_of_nonneg h]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h

private lemma favg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    favg (fun a => favg (f a)) = favg (fun b => favg (fun a => f a b)) := by
  simp only [favg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ)]

private lemma favg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    favg (fun a => f (e a)) = favg f := by
  rw [favg, favg, e.sum_comp f, Fintype.card_congr e]

private lemma favg_abs_bound {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ}
    {z : ℝ} (h : ∀ a, |f a| ≤ z) : |favg f| ≤ z := by
  calc
    |favg f| ≤ favg (fun a => |f a|) := abs_favg_le f
    _ ≤ favg (fun _ => z) := favg_mono h
    _ = z := favg_const z

private lemma favg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    favg (fun p : α × β => f p.1 p.2) = favg (fun a => favg (f a)) := by
  simp only [favg, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [Fintype.sum_prod_type, mul_comm (Fintype.card β : ℝ)]

private lemma favg_mul_separate {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    favg (fun p : α × β => f p.1 * g p.2) = favg f * favg g := by
  rw [favg_prod (fun a b => f a * g b)]
  have h (a : α) : favg (fun b => f a * g b) = favg g * f a := by
    rw [favg_mul, mul_comm]
  rw [favg_congr h, favg_mul, mul_comm]

private lemma exchange_pair_stein {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (T : β → α ≃ α) (hT : ∀ b a, T b (T b a) = a)
    (X : α → ℝ) (lam B K : ℝ) (hlam : 0 < lam) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hdelta : ∀ a b, |X (T b a) - X a| ≤ B)
    (hreg : ∀ a, favg (fun b => X (T b a) - X a) = -lam * X a)
    (g g' : ℝ → ℝ)
    (hTaylor : ∀ x y, |g y - g x - (y - x) * g' x| ≤ K * |y - x| ^ 2) :
    let q := fun a => favg (fun b => (X (T b a) - X a) ^ 2) / (2 * lam)
    |favg (fun a => X a * g (X a)) - favg (fun a => q a * g' (X a))|
      ≤ K * B ^ 3 / (2 * lam) := by
  intro q
  let D := fun a b => X (T b a) - X a
  let m := fun F : α → β → ℝ => favg (fun a => favg (F a))
  have m_congr {F G : α → β → ℝ} (h : ∀ a b, F a b = G a b) : m F = m G :=
    favg_congr (fun a => favg_congr (h a))
  have m_sub (F G : α → β → ℝ) :
      m (fun a b => F a b - G a b) = m F - m G := by
    simp only [m, favg_sub]
  have m_mul (F : α → β → ℝ) (c : ℝ) : m (fun a b => c * F a b) = c * m F := by
    simp only [m, favg_mul]
  let P := fun a b => D a b * g (X a)
  let Q := fun a b => D a b * g (X (T b a))
  let R := fun a b => D a b ^ 2 * g' (X a)
  have hmPQ : m Q = -m P := by
    have hswap : m (fun a b => P (T b a) b) = m P := by
      dsimp only [m]
      rw [favg_swap (fun a b => P (T b a) b), favg_swap P]
      exact favg_congr (fun b => favg_equiv (T b) (fun a => P a b))
    have hqp : m Q = m (fun a b => (-1 : ℝ) * P (T b a) b) := by
      apply m_congr
      intro a b
      simp only [P, Q, D, hT]
      ring
    rw [hqp, m_mul, hswap, neg_one_mul]
  have hmP : m P = -lam * favg (fun a => X a * g (X a)) := by
    rw [← favg_mul]
    apply favg_congr
    intro a
    rw [show P a = (fun b => g (X a) * D a b) by funext b; exact mul_comm _ _]
    rw [favg_mul, hreg a]
    ring
  have hmR : m R = (2 * lam) * favg (fun a => q a * g' (X a)) := by
    rw [← favg_mul]
    apply favg_congr
    intro a
    rw [show R a = (fun b => g' (X a) * D a b ^ 2) by funext b; exact mul_comm _ _]
    rw [favg_mul]
    dsimp [q, D]
    field_simp [hlam.ne']
  let E := fun a b => D a b * (g (X (T b a)) - g (X a) - D a b * g' (X a))
  have hmE : m E = 2 * lam * (favg (fun a => X a * g (X a)) - favg (fun a => q a * g' (X a))) := by
    calc
      m E = m (fun a b => Q a b - P a b - R a b) := m_congr (by intro a b; dsimp [E, Q, P, R]; ring)
      _ = _ := by rw [m_sub, m_sub, hmPQ, hmP, hmR]; ring
  have hE (a : α) (b : β) : |E a b| ≤ K * B ^ 3 := by
    have hD : |D a b| ≤ B := hdelta a b
    calc
      |E a b| ≤ |D a b| * (K * |D a b| ^ 2) := by
        rw [show E a b = D a b * _ from rfl, abs_mul]
        exact mul_le_mul_of_nonneg_left (hTaylor _ _) (abs_nonneg _)
      _ = K * |D a b| ^ 3 := by ring
      _ ≤ K * B ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hD _) hK
  have hbound : |m E| ≤ K * B ^ 3 :=
    favg_abs_bound (fun a => favg_abs_bound (hE a))
  rw [hmE, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)] at hbound
  apply (le_div_iff₀ (by positivity : 0 < 2 * lam)).2
  exact (mul_comm _ _).le.trans hbound

private noncomputable def observationSwap {α β : Type*} (obs : α → β)
    (E : β → β → α ≃ α)
    (hE : ∀ a b x, obs (E a b x) = b ↔ obs x = a) : (α × β) ≃ (α × β) where
  toFun p := (E (obs p.1) p.2 p.1, obs p.1)
  invFun p := ((E p.2 (obs p.1)).symm p.1, obs p.1)
  left_inv p := by
    have hp : obs (E (obs p.1) p.2 p.1) = p.2 := (hE _ _ _).2 rfl
    simp [hp]
  right_inv p := by
    have hp : obs ((E p.2 (obs p.1)).symm p.1) = p.2 :=
      (hE p.2 (obs p.1) ((E p.2 (obs p.1)).symm p.1)).1 (by simp)
    simp [hp]

private lemma favg_observation {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (obs : α → β) (E : β → β → α ≃ α)
    (hE : ∀ a b x, obs (E a b x) = b ↔ obs x = a) (g : β → ℝ) :
    favg (fun a => g (obs a)) = favg g := by
  have h := favg_equiv (observationSwap obs E hE) (fun p : α × β => g p.2)
  have h1 : favg (fun p : α × β => g (obs p.1)) = favg (fun a => g (obs a)) := by
    rw [favg_prod (fun a (_ : β) => g (obs a))]
    exact favg_congr (fun _ => favg_const _)
  have h2 : favg (fun p : α × β => g p.2) = favg g := by
    rw [favg_prod (fun (_ : α) b => g b), favg_const]
  exact h1.symm.trans (h.trans h2)

private noncomputable def observationSwitch {α β : Type*} (obs : α → β)
    (E : β → β → α ≃ α)
    (hE : ∀ a b x, obs (E a b x) = b ↔ obs x = a) : (α × α) ≃ (α × α) where
  toFun p := (E (obs p.1) (obs p.2) p.1, (E (obs p.1) (obs p.2)).symm p.2)
  invFun p := ((E (obs p.2) (obs p.1)).symm p.1, E (obs p.2) (obs p.1) p.2)
  left_inv p := by
    have h1 : obs (E (obs p.1) (obs p.2) p.1) = obs p.2 := (hE _ _ _).2 rfl
    have h2 : obs ((E (obs p.1) (obs p.2)).symm p.2) = obs p.1 :=
      (hE (obs p.1) (obs p.2) ((E (obs p.1) (obs p.2)).symm p.2)).1 (by simp)
    simp [h1, h2]
  right_inv p := by
    have h1 : obs ((E (obs p.2) (obs p.1)).symm p.1) = obs p.2 :=
      (hE (obs p.2) (obs p.1) ((E (obs p.2) (obs p.1)).symm p.1)).1 (by simp)
    have h2 : obs (E (obs p.2) (obs p.1) p.2) = obs p.1 := (hE _ _ _).2 rfl
    simp [h1, h2]

private lemma favg_observation_cov {α β : Type*} [Fintype α] [Nonempty α]
    (obs : α → β) (E : β → β → α ≃ α)
    (hE : ∀ a b x, obs (E a b x) = b ↔ obs x = a) (f : α → ℝ) (g : β → ℝ)
    (L M : ℝ) (hM : 0 ≤ M) (hg : ∀ b, |g b| ≤ M)
    (hf : ∀ x y, |f (E (obs x) (obs y) x) - f x| ≤ L) :
    |favg (fun x => g (obs x) * f x) - favg (fun x => g (obs x)) * favg f| ≤ M * L := by
  let A : α × α → ℝ := fun p => g (obs p.1) * f p.1
  let B : α × α → ℝ := fun p => g (obs p.2) * f p.1
  let e := observationSwitch obs E hE
  have hA : favg A = favg (fun x => g (obs x) * f x) := by
    change favg (fun p : α × α => g (obs p.1) * f p.1) = _
    rw [favg_prod (fun x (_ : α) => g (obs x) * f x)]
    exact favg_congr (fun _ => favg_const _)
  have hB : favg B = favg (fun x => g (obs x)) * favg f := by
    calc
      favg B = favg (fun p : α × α => f p.1 * g (obs p.2)) :=
        favg_congr (fun p => mul_comm _ _)
      _ = _ := (favg_mul_separate f (g ∘ obs)).trans (mul_comm _ _)
  rw [← hA, ← hB, ← favg_equiv e A, ← favg_sub]
  apply favg_abs_bound
  rintro ⟨x,y⟩
  have hx : obs (E (obs x) (obs y) x) = obs y := (hE _ _ _).2 rfl
  rw [show A (e (x,y)) - B (x,y) = g (obs y) * (f (E (obs x) (obs y) x) - f x) by
    dsimp [A, B, e, observationSwitch]; rw [hx]; ring, abs_mul]
  exact mul_le_mul (hg _) (hf x y) (abs_nonneg _) hM

private noncomputable def hitSum {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, A i (σ i)

private noncomputable def hitCenter {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j) / n

private noncomputable def hitNorm {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (hitSum A σ - hitCenter A) / Real.sqrt n

private noncomputable def rowSwap {n : ℕ} (ij : Fin n × Fin n) :
    Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun σ := (Equiv.swap ij.1 ij.2).trans σ
  invFun σ := (Equiv.swap ij.1 ij.2).trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

private lemma hitSum_swap {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    hitSum A (rowSwap (i,j) σ) - hitSum A σ =
      A i (σ j) + A j (σ i) - A i (σ i) - A j (σ j) := by
  classical
  by_cases hij : i = j
  · subst j
    simp [hitSum, rowSwap]
  · let f : Fin n → ℝ := fun k => A k (σ (Equiv.swap i j k)) - A k (σ k)
    have hf : ∑ k, f k = ∑ k ∈ ({i,j} : Finset (Fin n)), f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [f, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    rw [Finset.sum_pair hij] at hf
    simp only [f, Equiv.swap_apply_left, Equiv.swap_apply_right, Finset.sum_sub_distrib] at hf
    change (∑ k, A k (σ (Equiv.swap i j k))) - (∑ k, A k (σ k)) = _
    linarith only [hf]

private noncomputable def hitDelta {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : ℝ := A i (σ j) + A j (σ i) - A i (σ i) - A j (σ j)

private lemma hitNorm_swap {n : ℕ} (A : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    hitNorm A (rowSwap (i,j) σ) - hitNorm A σ = hitDelta A σ i j / Real.sqrt n := by
  rw [hitNorm, hitNorm, ← sub_div, sub_sub_sub_cancel_right, hitSum_swap]
  rfl

private lemma hitNorm_swap_bound {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    |hitNorm A (rowSwap (i,j) σ) - hitNorm A σ| ≤ 2 / Real.sqrt n := by
  rw [hitNorm_swap, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases hA i (σ j) with ⟨h₁,h₂⟩
  rcases hA j (σ i) with ⟨h₃,h₄⟩
  rcases hA i (σ i) with ⟨h₅,h₆⟩
  rcases hA j (σ j) with ⟨h₇,h₈⟩
  exact abs_le.mpr ⟨by dsimp [hitDelta]; linarith, by dsimp [hitDelta]; linarith⟩

private lemma hitNorm_regression {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    favg (fun ij => hitNorm A (rowSwap ij σ) - hitNorm A σ) = -(2 / n) * hitNorm A σ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt n ≠ 0 := by positivity
  have h1 : (∑ i : Fin n, ∑ j : Fin n, A i (σ j)) = ∑ i, ∑ j, A i j :=
    Finset.sum_congr rfl (fun i _ => Equiv.sum_comp σ (A i))
  have h2 : (∑ i : Fin n, ∑ j : Fin n, A j (σ i)) = ∑ i, ∑ j, A i j := by
    rw [Finset.sum_comm, h1]
  rw [favg_prod (fun i j => hitNorm A (rowSwap (i,j) σ) - hitNorm A σ)]
  rw [favg_congr (fun i => favg_congr (fun j => hitNorm_swap A σ i j))]
  simp only [favg, ← Finset.sum_div, div_div, Fintype.card_fin, hitDelta,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hitSum, hitNorm, hitCenter]
  field_simp
  ring

private abbrev DistinctPair (α : Type*) := {p : α × α // p.1 ≠ p.2}

private noncomputable def outputRelabelPair {α : Type*} [DecidableEq α] (a b : DistinctPair α) :
    Equiv.Perm α := let T := Equiv.swap a.val.1 b.val.1
  T.trans (Equiv.swap (T a.val.2) b.val.2)

private lemma outputRelabelPair_fst {α : Type*} [DecidableEq α] (a b : DistinctPair α) :
    outputRelabelPair a b a.val.1 = b.val.1 := by
  have hT : b.val.1 ≠ Equiv.swap a.val.1 b.val.1 a.val.2 := by
    intro h
    apply a.property
    apply (Equiv.swap a.val.1 b.val.1).injective
    exact (Equiv.swap_apply_left _ _).trans h
  simpa only [outputRelabelPair, Equiv.trans_apply, Equiv.swap_apply_left] using
    Equiv.swap_apply_of_ne_of_ne hT b.property

private lemma outputRelabelPair_snd {α : Type*} [DecidableEq α] (a b : DistinctPair α) :
    outputRelabelPair a b a.val.2 = b.val.2 := by
  simp [outputRelabelPair]

private def obsPair {α : Type*} {i j : α} (hij : i ≠ j) (σ : Equiv.Perm α) : DistinctPair α :=
  ⟨(σ i, σ j), fun h => hij (σ.injective h)⟩

private noncomputable def permPost {α : Type*} (π : Equiv.Perm α) : Equiv.Perm (Equiv.Perm α) where
  toFun σ := σ.trans π
  invFun σ := σ.trans π.symm
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

private lemma obsPair_post {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    (a b : DistinctPair α) (σ : Equiv.Perm α) :
    obsPair hij (permPost (outputRelabelPair a b) σ) = b ↔ obsPair hij σ = a := by
  have h1 := outputRelabelPair_fst a b
  have h2 := outputRelabelPair_snd a b
  rcases a with ⟨⟨a₁,a₂⟩, ha⟩
  rcases b with ⟨⟨b₁,b₂⟩, hb⟩
  simp only [Subtype.ext_iff]
  change ((outputRelabelPair ⟨(a₁,a₂), ha⟩ ⟨(b₁,b₂), hb⟩) (σ i),
    (outputRelabelPair ⟨(a₁,a₂), ha⟩ ⟨(b₁,b₂), hb⟩) (σ j)) = (b₁,b₂) ↔ (σ i, σ j) = (a₁,a₂)
  change (outputRelabelPair ⟨(a₁,a₂), ha⟩ ⟨(b₁,b₂), hb⟩) a₁ = b₁ at h1
  change (outputRelabelPair ⟨(a₁,a₂), ha⟩ ⟨(b₁,b₂), hb⟩) a₂ = b₂ at h2
  simp only [Prod.mk.injEq]
  constructor
  · intro ⟨h₁,h₂⟩
    exact ⟨(outputRelabelPair _ _).injective (h₁.trans h1.symm),
      (outputRelabelPair _ _).injective (h₂.trans h2.symm)⟩
  · intro ⟨h₁,h₂⟩
    exact ⟨(congrArg (outputRelabelPair _ _) h₁).trans h1,
      (congrArg (outputRelabelPair _ _) h₂).trans h2⟩

private lemma hitNorm_post_swap_bound {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    |hitNorm A (permPost (Equiv.swap a b) σ) - hitNorm A σ| ≤ 2 / Real.sqrt n := by
  have h : permPost (Equiv.swap a b) σ = rowSwap (σ.symm a, σ.symm b) σ := by
    change σ.trans (Equiv.swap a b) = (Equiv.swap (σ.symm a) (σ.symm b)).trans σ
    have he := Equiv.trans_swap_trans_symm a b σ
    simpa [Equiv.trans_assoc] using congrArg (fun e => e.trans σ) he
  rw [h]
  exact hitNorm_swap_bound A hA σ _ _

private lemma hitNorm_post_pair_bound {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (σ : Equiv.Perm (Fin n)) (a b : DistinctPair (Fin n)) :
    |hitNorm A (permPost (outputRelabelPair a b) σ) - hitNorm A σ| ≤ 4 / Real.sqrt n := by
  let T := Equiv.swap a.val.1 b.val.1
  let U := Equiv.swap (T a.val.2) b.val.2
  have h : permPost (outputRelabelPair a b) σ = permPost U (permPost T σ) := by
    simp [outputRelabelPair, T, U, permPost, Equiv.trans_assoc]
  rw [h]
  have h1 : |hitNorm A (permPost T σ) - hitNorm A σ| ≤ 2 / Real.sqrt n :=
    hitNorm_post_swap_bound A hA σ a.val.1 b.val.1
  have h2 : |hitNorm A (permPost U (permPost T σ)) - hitNorm A (permPost T σ)| ≤ 2 / Real.sqrt n :=
    hitNorm_post_swap_bound A hA (permPost T σ) (T a.val.2) b.val.2
  refine (abs_sub_le _ (hitNorm A (permPost T σ)) _).trans ((add_le_add h2 h1).trans_eq ?_)
  ring

private noncomputable def gaussianScore (t x : ℝ) : ℝ := Real.exp (-t * x ^ 2)

private lemma gaussianScore_dparam (x t : ℝ) :
    HasDerivAt (fun u => gaussianScore u x) (-x ^ 2 * gaussianScore t x) t := by
  convert (((hasDerivAt_id t).neg).mul_const (x ^ 2)).exp using 1 <;>
    simp [gaussianScore, mul_comm]

private lemma favg_hasDerivAt {α : Type*} [Fintype α] {f f' : α → ℝ → ℝ} {t : ℝ}
    (h : ∀ a, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun u => favg (fun a => f a u)) (favg (fun a => f' a t)) t := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => h a)).div_const _

private lemma gaussianScore_lower {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ)
    (T v η : ℝ) (hT : 0 ≤ T) (hv : 0 ≤ v) (hη : 0 ≤ η)
    (hstein : ∀ t ∈ Set.Icc 0 T,
      |favg (fun a => X a ^ 2 * gaussianScore t (X a)) -
       v * favg (fun a => (1 - 2*t*X a^2) * gaussianScore t (X a))| ≤ η) :
    (1 - η*T) / Real.sqrt (1 + 2*T*v) ≤ favg (fun a => gaussianScore T (X a)) := by
  let F := fun t => favg (fun a => gaussianScore t (X a))
  let M := fun t => favg (fun a => X a ^ 2 * gaussianScore t (X a))
  let U := fun t : ℝ => 1 + 2*t*v
  let H := fun t => Real.sqrt (U t) * F t
  have hU (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 1 ≤ U t := by
    unfold U
    nlinarith [mul_nonneg ht.1 hv]
  have hF (t : ℝ) : HasDerivAt F (-M t) t := by
    rw [← neg_one_mul, ← favg_mul]
    exact favg_hasDerivAt (f' := fun a s => (-1 : ℝ) * (X a ^ 2 * gaussianScore s (X a)))
      (fun a => by simpa only [neg_one_mul, neg_mul, one_mul] using gaussianScore_dparam (X a) t)
  have hH (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt H (v / Real.sqrt (U t) * F t + Real.sqrt (U t) * (-M t)) t := by
    have hUD : HasDerivAt U (2*v) t := by
      convert (((hasDerivAt_id t).const_mul 2).mul_const v).const_add 1 using 1 <;>
        simp [U, mul_assoc]
    convert ((hUD.sqrt (by linarith [hU t ht])).mul (hF t)) using 1
    field_simp [show Real.sqrt (U t) ≠ 0 by positivity [hU t ht]]
  have hD (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      |v / Real.sqrt (U t) * F t + Real.sqrt (U t) * (-M t)| ≤ η := by
    have hspos : 0 < Real.sqrt (U t) := Real.sqrt_pos.2 (by linarith [hU t ht])
    have hs : 1 ≤ Real.sqrt (U t) := by simpa using Real.sqrt_le_sqrt (hU t ht)
    have hsq := Real.sq_sqrt (show 0 ≤ U t by linarith [hU t ht])
    have hs' := hstein t ht
    rw [show (fun a => (1 - 2*t*X a^2) * gaussianScore t (X a)) =
        (fun a => gaussianScore t (X a) - (2*t) * (X a^2 * gaussianScore t (X a))) by
          funext a; ring, favg_sub, favg_mul] at hs'
    change |M t - v * (F t - (2*t) * M t)| ≤ η at hs'
    rw [show v / Real.sqrt (U t) * F t + Real.sqrt (U t) * (-M t) =
        -(M t - v * (F t - (2*t) * M t)) / Real.sqrt (U t) by
          field_simp; nlinarith only [hsq, congrArg (fun z => z * M t) hsq],
        abs_div, abs_neg, abs_of_pos hspos]
    exact (div_le_iff₀ hspos).2 (le_trans hs' (by nlinarith [mul_nonneg hη (sub_nonneg.mpr hs)]))
  have hLip := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H) (f' := fun t => v / Real.sqrt (U t) * F t + Real.sqrt (U t) * (-M t))
    (fun t ht => (hH t ht).hasDerivWithinAt) (fun t ht => by simpa [Real.norm_eq_abs] using hD t ht)
    (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  have hH0 : H 0 = 1 := by simp [H, F, U, gaussianScore, favg_const]
  rw [hH0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hLip
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith [hU T (Set.right_mem_Icc.mpr hT)]))).2
  have := (abs_le.mp hLip).1
  change -(η * T) ≤ Real.sqrt (U T) * F T - 1 at this
  linarith only [this]

private noncomputable def gaussianG (t x : ℝ) : ℝ := x * gaussianScore t x
private noncomputable def gaussianG' (t x : ℝ) : ℝ := (1 - 2*t*x^2) * gaussianScore t x

private lemma gaussianG_deriv (t x : ℝ) : HasDerivAt (gaussianG t) (gaussianG' t x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-t)).exp
  convert (hasDerivAt_id x).mul h using 1
  · rfl
  · simp only [gaussianG', gaussianScore, Pi.pow_apply, id_eq]
    ring

private lemma gaussianG'_deriv (t x : ℝ) :
    HasDerivAt (gaussianG' t) ((-6*t*x + 4*t^2*x^3) * gaussianScore t x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-t)).exp
  have h' := (((hasDerivAt_id x).pow 2).const_mul (2*t)).const_sub 1
  convert h'.mul h using 1
  · rfl
  · simp only [gaussianG', gaussianScore, Pi.pow_apply, id_eq]
    ring

private lemma gauss_pow_one_le (x : ℝ) : |x| * Real.exp (-x^2) ≤ 1 := by
  by_cases hx : |x| ≤ 1
  · have he : Real.exp (-x^2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
    exact (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans (by simpa using he)
  · have hxs : |x| ≤ x^2 := by
      rw [← sq_abs]
      have hp := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr (le_of_not_ge hx))
      nlinarith only [hp]
    calc
      _ ≤ x^2 * Real.exp (-x^2) := mul_le_mul_of_nonneg_right hxs (Real.exp_nonneg _)
      _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

private lemma gauss_pow_three_le (x : ℝ) : |x|^3 * Real.exp (-x^2) ≤ 4 := by
  have he : x^2 / 2 * Real.exp (-(x^2 / 2)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have he' : 0 ≤ x^2 / 2 * Real.exp (-(x^2 / 2)) := by positivity
  have hp := pow_le_pow_left₀ he' he 2
  have hr : (x^2 / 2 * Real.exp (-(x^2 / 2)))^2 = x^4 * Real.exp (-x^2) / 4 := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, show -(x^2 / 2) + -(x^2 / 2) = -x^2 by ring]
    ring
  have hfour : x^4 * Real.exp (-x^2) ≤ 4 := by rw [hr] at hp; linarith
  by_cases hx : |x| ≤ 1
  · have hp3 : |x|^3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 3
    have hi := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
    exact (mul_le_mul_of_nonneg_right hp3 (Real.exp_nonneg _)).trans (by simp; linarith)
  · calc
      _ ≤ |x|^4 * Real.exp (-x^2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        calc
          |x|^3 = |x|^3 * 1 := (mul_one _).symm
          _ ≤ |x|^3 * |x| := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)
          _ = |x|^4 := by ring
      _ = x^4 * Real.exp (-x^2) := by rw [show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul, sq_abs]]
      _ ≤ 4 := hfour

private lemma gaussianG'_second_bound (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    |(-6*t*x + 4*t^2*x^3) * gaussianScore t x| ≤ 22 * Real.sqrt t := by
  let y := Real.sqrt t * x
  have hsq : y ^ 2 = t * x ^ 2 := by dsimp [y]; rw [mul_pow, Real.sq_sqrt ht]
  have hExp : gaussianScore t x = Real.exp (-y ^ 2) := by simp [gaussianScore, hsq, neg_mul]
  have h1 : t * x = Real.sqrt t * y := by dsimp [y]; rw [← mul_assoc, ← sq, Real.sq_sqrt ht]
  have h3 : t^2 * x^3 = Real.sqrt t * y^3 := by
    calc
      _ = (t*x) * (t*x^2) := by ring
      _ = _ := by rw [h1, ← hsq]; ring
  rw [show -6*t*x + 4*t^2*x^3 = Real.sqrt t * (-6*y + 4*y^3) by
      linear_combination -6*h1 + 4*h3, hExp, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg t),
    abs_of_nonneg (Real.exp_nonneg _), mul_assoc]
  rw [mul_comm (22:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ (|-6*y| + |4*y^3|) * Real.exp (-y^2) :=
      mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_nonneg _)
    _ = 6 * (|y| * Real.exp (-y^2)) + 4 * (|y|^3 * Real.exp (-y^2)) := by
      rw [abs_mul (-6:ℝ) y, abs_mul (4:ℝ) (y^3), abs_pow y]
      norm_num
      ring
    _ ≤ 22 := by linarith [gauss_pow_one_le y, gauss_pow_three_le y]

private lemma gaussianG'_lipschitz (t : ℝ) (ht : 0 ≤ t) (x y : ℝ) :
    |gaussianG' t y - gaussianG' t x| ≤ (22 * Real.sqrt t) * |y - x| := by
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gaussianG' t) (f' := fun z => (-6*t*z + 4*t^2*z^3) * gaussianScore t z)
    (fun z _ => (gaussianG'_deriv t z).hasDerivWithinAt)
    (fun z _ => by simpa [Real.norm_eq_abs] using gaussianG'_second_bound t ht z)
    (Set.mem_univ x) (Set.mem_univ y)

private lemma gaussianG_taylor (t : ℝ) (ht : 0 ≤ t) (x y : ℝ) :
    |gaussianG t y - gaussianG t x - (y-x) * gaussianG' t x|
      ≤ 22 * Real.sqrt t * |y-x|^2 := by
  let f := fun z => gaussianG t z - (z-x) * gaussianG' t x
  have hf z : HasDerivAt f (gaussianG' t z - gaussianG' t x) z := by
    have h := (gaussianG_deriv t z).sub (((hasDerivAt_id z).sub_const x).mul_const (gaussianG' t x))
    convert h using 1
    · rfl
    · simp only [one_mul]
  have hseg (z : ℝ) (hz : z ∈ Set.uIcc x y) : |z-x| ≤ |y-x| := by
    rcases le_total x y with hxy | hyx
    · rw [Set.uIcc_of_le hxy] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith [hz.2]
    · rw [Set.uIcc_comm, Set.uIcc_of_le hyx] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
      linarith [hz.1]
  have hder (z : ℝ) (hz : z ∈ Set.uIcc x y) :
      ‖gaussianG' t z - gaussianG' t x‖ ≤ (22 * Real.sqrt t) * |y-x| := by
    rw [Real.norm_eq_abs]
    exact (gaussianG'_lipschitz t ht x z).trans (mul_le_mul_of_nonneg_left (hseg z hz) (by positivity))
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun z => gaussianG' t z - gaussianG' t x)
    (fun z _ => (hf z).hasDerivWithinAt)
    hder
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [f, sub_self, zero_mul, sub_zero, Real.norm_eq_abs] at h
  rw [show gaussianG t y - gaussianG t x - (y-x)*gaussianG' t x =
      gaussianG t y - (y-x)*gaussianG' t x - gaussianG t x by ring,
    pow_two, ← mul_assoc]
  exact h

private lemma favg_sq_diff {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    favg (fun a => favg (fun b => (f a - f b)^2)) =
      2 * (favg (fun a => (f a)^2) - (favg f)^2) := by
  have h (a : α) : favg (fun b => (f a - f b)^2) =
      (f a)^2 + (-2 * f a) * favg f + favg (fun b => (f b)^2) := by
    rw [favg_congr (fun b => show (f a - f b)^2 = (f a)^2 + (-2*f a) * f b + (f b)^2 by ring),
      favg_add, favg_add, favg_const, favg_mul]
  rw [favg_congr h, favg_add, favg_add, favg_const]
  have h' : favg (fun a => (-2 * f a) * favg f) = (-2 * favg f) * favg f := by
    rw [favg_congr (fun a => show (-2 * f a) * favg f = (-2 * favg f) * f a by ring), favg_mul]
  rw [h']; ring

private lemma favg_variance_le_quarter {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    favg (fun a => (f a)^2) - (favg f)^2 ≤ 1/4 := by
  have hm : favg (fun a => (f a)^2) ≤ favg f := favg_mono (fun a => by
    nlinarith only [mul_nonneg (hf a).1 (sub_nonneg.2 (hf a).2)])
  nlinarith only [hm, sq_nonneg (favg f - 1/2)]

private lemma contrast_iid_bound {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (A : α → β → ℝ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    favg (fun i => favg (fun j => favg (fun a => favg (fun b =>
      ((A i b - A j b) - (A i a - A j a))^2)))) ≤ 1 := by
  have h1 (i j : α) : favg (fun a => favg (fun b =>
      ((A i b - A j b) - (A i a - A j a))^2)) ≤ 2 * favg (fun a => (A i a - A j a)^2) := by
    rw [favg_swap]
    rw [favg_sq_diff (fun a => A i a - A j a)]
    nlinarith only [sq_nonneg (favg (fun a => A i a - A j a))]
  refine (favg_mono (fun i => favg_mono (h1 i))).trans ?_
  rw [show (favg (fun i => favg (fun j => 2 * favg (fun a => (A i a - A j a)^2)))) =
      2 * favg (fun a => favg (fun i => favg (fun j => (A i a - A j a)^2))) by
    simp only [favg_mul]
    congr 1
    calc
      _ = favg (fun i => favg (fun a => favg (fun j => (A i a - A j a)^2))) :=
        favg_congr (fun i => favg_swap (fun j a => (A i a - A j a)^2))
      _ = _ := favg_swap (fun i a => favg (fun j => (A i a - A j a)^2))]
  have hx (a : β) : favg (fun i => favg (fun j => (A i a - A j a)^2)) ≤ 1/2 := by
    rw [favg_sq_diff (fun i => A i a)]
    linarith only [favg_variance_le_quarter (fun i => A i a) (fun i => hA i a)]
  have h2 := favg_mono hx
  rw [favg_const] at h2
  linarith only [h2]

private lemma card_distinct_pair {n : ℕ} : Fintype.card (DistinctPair (Fin n)) = n*(n-1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : DistinctPair (Fin n) ≃ s := Equiv.subtypeEquivProp (by
    funext p
    exact propext (by simp [s]))
  rw [Fintype.card_congr e, Fintype.card_coe]
  simp [s, Nat.mul_sub_one]

private lemma favg_distinct_pair {n : ℕ} (hn : 2 ≤ n) (f : Fin n × Fin n → ℝ)
    (hf : ∀ i, f (i,i) = 0) :
    favg f = ((n : ℝ)-1)/n * favg (fun p : DistinctPair (Fin n) => f p.val) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ)-1 ≠ 0 := by linarith
  have hs : (∑ p, f p) = ∑ p : DistinctPair (Fin n), f p.val := by
    rw [← Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 ≠ p.2)
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) (by simp) f]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    rintro ⟨i,j⟩ _ h
    have hij : i = j := by simpa using h
    subst j
    exact hf i
  rw [favg, favg, hs, card_distinct_pair, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp

private noncomputable def contrast {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j a b : Fin n) : ℝ := A i b + A j a - A i a - A j b

private lemma raw_delta_sq_mean_le {n : ℕ} (hn : 2 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    favg (fun ij : Fin n × Fin n => favg (fun σ : Equiv.Perm (Fin n) =>
      (hitDelta A σ ij.1 ij.2)^2)) ≤ (n : ℝ) / ((n : ℝ)-1) := by
  letI : NeZero n := ⟨by omega⟩
  letI : Nonempty (DistinctPair (Fin n)) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
    intro h
    have h' : (0:ℕ) = 1 := congrArg Fin.val h
    exact Nat.zero_ne_one h'⟩⟩
  let k (ij : Fin n × Fin n) (ab : Fin n × Fin n) := (contrast A ij.1 ij.2 ab.1 ab.2)^2
  have hn' : 0 < ((n : ℝ)-1)/n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have hkdiv (ij : Fin n × Fin n) : favg (k ij) = ((n : ℝ)-1)/n * favg (fun σ : Equiv.Perm (Fin n) =>
      (hitDelta A σ ij.1 ij.2)^2) := by
    rcases ij with ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      have h0 : ∀ ab : Fin n × Fin n, k (i,i) ab = 0 := by intro; dsimp [k, contrast]; ring
      have h1 : ∀ σ : Equiv.Perm (Fin n), (hitDelta A σ i i)^2 = 0 := by intro; dsimp [hitDelta]; ring
      rw [favg_congr h0, favg_congr h1, favg_const, favg_const, mul_zero]
    · rw [favg_distinct_pair hn (k (i,j)) (fun a => by dsimp [k, contrast]; ring)]
      apply congrArg (((n:ℝ)-1)/n * ·)
      symm
      exact favg_observation (obsPair hij) (fun a b => permPost (outputRelabelPair a b))
        (obsPair_post hij) (fun p => k (i,j) p.val)
  have hK : favg (fun ij => favg (k ij)) ≤ 1 := by
    have he : favg (fun ij => favg (k ij)) = favg (fun i => favg (fun j => favg (fun a => favg (fun b =>
        ((A i b - A j b) - (A i a - A j a))^2)))) := by
      rw [favg_prod (fun i j => favg (k (i,j)))]
      apply favg_congr
      intro i
      apply favg_congr
      intro j
      rw [favg_prod (fun a b => k (i,j) (a,b))]
      apply favg_congr
      intro a
      apply favg_congr
      intro b
      dsimp [k, contrast]; ring
    rw [he]
    exact contrast_iid_bound A hA
  rw [favg_congr hkdiv, favg_mul] at hK
  apply (show (favg (fun ij : Fin n × Fin n => favg (fun σ : Equiv.Perm (Fin n) =>
    (hitDelta A σ ij.1 ij.2)^2))) ≤ 1 / (((n : ℝ)-1)/n) by
      apply (le_div_iff₀ hn').2
      exact (mul_comm _ _).le.trans hK).trans
  rw [one_div_div]

private noncomputable def swapQuadratic {n : ℕ} (A : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (1/4) * favg (fun ij : Fin n × Fin n => (hitDelta A σ ij.1 ij.2)^2)

private lemma swapQuadratic_eq {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    favg (fun ij => (hitNorm A (rowSwap ij σ) - hitNorm A σ)^2) / (2*(2/n)) =
      swapQuadratic A σ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (0 : ℝ) ≤ n := by positivity
  have h (ij : Fin n × Fin n) : (hitNorm A (rowSwap ij σ) - hitNorm A σ)^2 =
      (1 / (n : ℝ)) * (hitDelta A σ ij.1 ij.2)^2 := by
    rcases ij with ⟨i,j⟩
    rw [hitNorm_swap, div_pow, Real.sq_sqrt hn1, div_eq_mul_inv, one_div, mul_comm]
  rw [favg_congr h, favg_mul, swapQuadratic]
  field_simp
  ring

private lemma hitQuad_cov_bound {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (f : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x y, |f y - f x| ≤ K*|y-x|) :
    |favg (fun σ => swapQuadratic A σ * f (hitNorm A σ)) -
      favg (swapQuadratic A) * favg (fun σ => f (hitNorm A σ))| ≤ 4*K/Real.sqrt n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let g := fun σ => f (hitNorm A σ)
  let B := fun (σ : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) => (hitDelta A σ ij.1 ij.2)^2
  let v := fun ij => favg (fun σ => B σ ij)
  have hpos : 0 ≤ K * (4/Real.sqrt n) := by positivity
  have hlocal (ij : Fin n × Fin n) :
      |favg (fun σ => B σ ij * g σ) - v ij * favg g| ≤ 4 * (K*(4/Real.sqrt n)) := by
    rcases ij with ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      have hb : ∀ σ, B σ (i,i) = 0 := by intro; dsimp [B, hitDelta]; ring
      have hg : ∀ σ, B σ (i,i) * g σ = 0 := fun σ => by simp [hb]
      rw [favg_congr hg, favg_const]
      simp [v, hb, favg_const, hpos]
    let c := fun (p : DistinctPair (Fin n)) => (contrast A i j p.val.1 p.val.2)^2
    have hc (p : DistinctPair (Fin n)) : |c p| ≤ 4 := by
      have h1 := hA i p.val.2
      have h2 := hA j p.val.1
      have h3 := hA i p.val.1
      have h4 := hA j p.val.2
      have he : |contrast A i j p.val.1 p.val.2| ≤ 2 :=
        abs_le.mpr ⟨by dsimp [contrast]; linarith [h1.1,h2.1,h3.2,h4.2],
          by dsimp [contrast]; linarith [h1.2,h2.2,h3.1,h4.1]⟩
      dsimp [c]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2 |>.trans_eq (by norm_num : (2:ℝ)^2 = 4)
    exact favg_observation_cov (obsPair hij) (fun a b => permPost (outputRelabelPair a b))
      (obsPair_post hij) g c (K * (4/Real.sqrt n)) 4 (by norm_num) hc (fun σ τ => by
        apply (hf _ _).trans
        exact mul_le_mul_of_nonneg_left (hitNorm_post_pair_bound A hA σ _ _) hK)
  have hmean := favg_abs_bound hlocal
  have hAeq : favg (fun σ => swapQuadratic A σ * g σ) = (1/4) * favg (fun ij => favg (fun σ => B σ ij * g σ)) := by
    calc
      _ = favg (fun σ => favg (fun ij => (1/4:ℝ) * (B σ ij * g σ))) := by
        apply favg_congr
        intro σ
        rw [favg_mul]
        change (1/4:ℝ) * favg (B σ) * g σ = _
        rw [favg_congr (fun ij => mul_comm (B σ ij) (g σ)), favg_mul]
        ring
      _ = favg (fun σ => (1/4:ℝ) * favg (fun ij => B σ ij * g σ)) :=
        favg_congr (fun σ => favg_mul _ _)
      _ = _ := by rw [favg_mul, favg_swap (fun σ ij => B σ ij * g σ)]
  have hV : favg (swapQuadratic A) * favg g = (1/4) * favg (fun ij => v ij * favg g) := by
    have hV' : favg (swapQuadratic A) = (1/4)*favg v := by
      change favg (fun σ => (1/4:ℝ) * favg (B σ)) = _
      rw [favg_mul, favg_swap B]
    rw [hV', show (fun ij => v ij * favg g) = fun ij => favg g * v ij by funext ij; exact mul_comm _ _, favg_mul]
    ring
  change |favg (fun σ => swapQuadratic A σ * g σ) - favg (swapQuadratic A) * favg g| ≤ _
  rw [hAeq, hV, ← mul_sub, ← favg_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  refine (mul_le_mul_of_nonneg_left hmean (by norm_num)).trans_eq ?_
  ring

private lemma hit_gaussian_lower {n : ℕ} (hn : 2 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (T : ℝ) (hT : 0 ≤ T) :
    let η := 132 * Real.sqrt T / Real.sqrt n
    (1 - η*T) / Real.sqrt (1 + 2*T*((n:ℝ)/(4*((n:ℝ)-1))))
      ≤ favg (fun σ => gaussianScore T (hitNorm A σ)) := by
  intro η
  letI : NeZero n := ⟨by omega⟩
  have hn' : (0 : ℝ) < n := by positivity
  have hs : 0 < Real.sqrt n := by positivity
  let v := favg (swapQuadratic A)
  have hv0 : 0 ≤ v := by
    rw [← favg_const (α := Equiv.Perm (Fin n)) (0 : ℝ)]
    exact favg_mono (fun σ => by
      have h : favg (fun _ : Fin n × Fin n => (0:ℝ)) ≤
          favg (fun ij : Fin n × Fin n => (hitDelta A σ ij.1 ij.2)^2) :=
        favg_mono (fun _ => sq_nonneg _)
      rw [favg_const] at h
      dsimp [swapQuadratic]; positivity)
  have hv1 : v ≤ (n:ℝ)/(4*((n:ℝ)-1)) := by
    change favg (fun σ => (1/4:ℝ) * favg (fun ij : Fin n × Fin n => (hitDelta A σ ij.1 ij.2)^2)) ≤ _
    rw [favg_mul]
    rw [favg_swap (fun σ (ij : Fin n × Fin n) => (hitDelta A σ ij.1 ij.2)^2)]
    have hne : (n:ℝ)-1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
    exact (mul_le_mul_of_nonneg_left (raw_delta_sq_mean_le hn A hA) (by norm_num)).trans_eq (by field_simp)
  have hStein (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      |favg (fun σ => hitNorm A σ ^ 2 * gaussianScore t (hitNorm A σ)) -
        v * favg (fun σ => (1 - 2*t*(hitNorm A σ)^2) * gaussianScore t (hitNorm A σ))| ≤ η := by
    let K := 22 * Real.sqrt t
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hEq : ∀ σ, favg (fun ij => (hitNorm A (rowSwap ij σ) - hitNorm A σ)^2) / (2*(2/n)) =
        swapQuadratic A σ := swapQuadratic_eq (by omega) A
    have hq := exchange_pair_stein rowSwap (fun ij σ => (rowSwap ij).left_inv σ) (hitNorm A)
      (2/n) (2/Real.sqrt n) K (by positivity) (by positivity) hK
      (fun σ ij => by rcases ij with ⟨i,j⟩; exact hitNorm_swap_bound A hA σ i j)
      (hitNorm_regression (by omega) A) (gaussianG t) (gaussianG' t) (gaussianG_taylor t ht.1)
    dsimp only at hq
    have hqq : |favg (fun σ => hitNorm A σ ^ 2 * gaussianScore t (hitNorm A σ)) -
      favg (fun σ => swapQuadratic A σ * gaussianG' t (hitNorm A σ))| ≤ 2*K/Real.sqrt n := by
      have h1 (σ) : hitNorm A σ * gaussianG t (hitNorm A σ) = (hitNorm A σ)^2 * gaussianScore t (hitNorm A σ) := by
        dsimp [gaussianG]; ring
      rw [favg_congr h1, favg_congr (fun σ => congrArg (· * gaussianG' t (hitNorm A σ)) (hEq σ))] at hq
      convert hq using 1
      have hh := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      field_simp [hs.ne', hn'.ne']
      nlinarith only [hh, congrArg (fun x => x*K) hh]
    have hcov := hitQuad_cov_bound (by omega) A hA (gaussianG' t) K hK (gaussianG'_lipschitz t ht.1)
    change |favg (fun σ => (hitNorm A σ)^2 * gaussianScore t (hitNorm A σ)) -
      v * favg (fun σ => gaussianG' t (hitNorm A σ))| ≤ η
    refine (abs_sub_le _ (favg (fun σ => swapQuadratic A σ * gaussianG' t (hitNorm A σ))) _).trans
      ((add_le_add hqq hcov).trans ?_)
    calc
      _ = (132 * Real.sqrt t)/Real.sqrt n := by dsimp [K]; ring
      _ ≤ η := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by norm_num)) hs.le
  have h := gaussianScore_lower (hitNorm A) T v η hT hv0 (by dsimp [η]; positivity) hStein
  by_cases hh : 0 ≤ 1 - η*T
  · refine le_trans ?_ h
    apply div_le_div_of_nonneg_left hh (by positivity)
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_nonneg hT (sub_nonneg.mpr hv1)]
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (Real.sqrt_nonneg _)) ?_
    rw [← favg_const (α := Equiv.Perm (Fin n)) (0:ℝ)]
    exact favg_mono (fun _ => Real.exp_nonneg _)

open Classical

private noncomputable def pcxFilter {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun a => Classical.propDecidable (p a)) s

private lemma mem_pcxFilter {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ pcxFilter s p ↔ a ∈ s ∧ p a := by simp only [pcxFilter, Finset.mem_filter]

private lemma finset_classical_inter {α : Type*} [DecidableEq α] (C D : Finset α) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; C ∩ D) = C ∩ D := by
  have h : (fun a b : α => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq α) :=
    Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq α => @min (Finset α) (@Finset.instMin α d) C D) h

private lemma posted_counts_iff {α β : Type*} [DecidableEq α]
    (D : Finset α) (sel : Finset α → Prop) (reads : Finset α → β → Prop) (r b : ℕ) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
     r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ,
       b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card) ↔
    (let pats := pcxFilter D.powerset (fun A => ∃ C, sel C ∧ C ∩ D = A)
     r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ,
       b ≤ (pcxFilter pats (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card) := by
  classical
  let P := pcxFilter D.powerset (fun A => ∃ C, sel C ∧ C ∩ D = A)
  let P' :=
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
  let R (σ : β) := pcxFilter P (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)
  let R' (σ : β) :=
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    P'.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)
  change (r = P'.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ, b ≤ (R' σ).card) ↔
    (r = P.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ, b ≤ (R σ).card)
  have he (C : Finset α) : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; C ∩ D) = C ∩ D :=
    finset_classical_inter C D
  have hp : P' = P := by
    ext A
    simp only [P', P, Finset.mem_filter, mem_pcxFilter]
    constructor
    · rintro ⟨hA,C,hC,hD⟩
      exact ⟨hA,C,hC,(he C).symm.trans hD⟩
    · rintro ⟨hA,C,hC,hD⟩
      exact ⟨hA,C,hC,(he C).trans hD⟩
  have hr (σ : β) : R' σ = R σ := by
    ext A
    simp only [R', R, Finset.mem_filter, mem_pcxFilter, hp]
    constructor
    · rintro ⟨hA,C,hC,hD,hσ⟩
      exact ⟨hA,C,hC,(he C).symm.trans hD,hσ⟩
    · rintro ⟨hA,C,hC,hD,hσ⟩
      exact ⟨hA,C,hC,(he C).trans hD,hσ⟩
  simp only [hp, hr]

/-- Number of permutation rows whose selected port is on the indicated shore. -/
def fiberHits {n N : ℕ} (p : Fin n → Fin n → Fin N) (S : Finset (Fin N))
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => p i (σ i) ∈ S).card

-- The flipped cover lattice and extreme orbit decomposition are adapted from
-- 66322889c68112863b09ebdeaa7c84b86e46c9a8:lean/PEqualNP/Outside/L_pcx_520.lean,
-- `fiber_bound`. No stability estimate is needed here.
set_option maxHeartbeats 1000000 in
lemma fiber_cube (n N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread_ex : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
      I ⊆ C ∧ Disjoint O C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p i j ∈ C ↔ σ i = j)
    (A : Finset (Fin N)) :
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    let FA := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ
    ∃ (cycles : Finset (Finset (Fin n))) (base : ℕ)
      (encode : Equiv.Perm (Fin n) → Finset (Finset (Fin n))),
      (∀ o ∈ cycles, 2 ≤ o.card) ∧ cycles.sum Finset.card ≤ n ∧
      Set.InjOn encode FA ∧
      ∀ σ ∈ FA, encode σ ⊆ cycles ∧
        fiberHits p S σ = base + (encode σ).sum Finset.card := by
  classical
  intro cov sel reads FA
  by_cases hFA_empty : ¬ FA.Nonempty
  · refine ⟨∅, 0, fun _ => ∅, by simp, by simp, ?_, ?_⟩
    · intro σ hσ
      exact (hFA_empty ⟨σ, hσ⟩).elim
    · intro σ hσ
      exact (hFA_empty ⟨σ, hσ⟩).elim
  have hFA_ne : FA.Nonempty := not_not.mp hFA_empty
  have hmix : ∀ C1 C2 : Finset (Fin N), sel C1 → C1 ∩ D = A → sel C2 → C2 ∩ D = A →
      let Cm := A ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ ((C1 ∪ C2) ∩ ((Finset.univ \ S) \ D))
      let Cj := A ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ ((C1 ∩ C2) ∩ ((Finset.univ \ S) \ D))
      sel Cm ∧ Cm ∩ D = A ∧ sel Cj ∧ Cj ∩ D = A := by
    intro C1 C2 hsel1 hD1 hsel2 hD2 Cm Cj
    have hmem_m : ∀ x : Fin N, x ∈ Cm ↔
        (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ x ∈ C1 ∧ x ∈ C2) ∨ (x ∉ D ∧ x ∉ S ∧ (x ∈ C1 ∨ x ∈ C2)) := by
      intro x
      simp only [Cm, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ((hA | ⟨⟨h1, h2⟩, hS, hnD⟩) | ⟨h12, hnS, hnD⟩)
        · exact Or.inl ⟨hAD x hA, hA⟩
        · exact Or.inr (Or.inl ⟨hnD, hS, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hnD, hnS, h12⟩)
      · rintro (⟨_, hA⟩ | ⟨hnD, hS, h1, h2⟩ | ⟨hnD, hnS, h12⟩)
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hS, hnD⟩)
        · exact Or.inr ⟨h12, hnS, hnD⟩
    have hmem_j : ∀ x : Fin N, x ∈ Cj ↔
        (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ (x ∈ C1 ∨ x ∈ C2)) ∨ (x ∉ D ∧ x ∉ S ∧ x ∈ C1 ∧ x ∈ C2) := by
      intro x
      simp only [Cj, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ((hA | ⟨h12, hS, hnD⟩) | ⟨⟨h1, h2⟩, hnS, hnD⟩)
        · exact Or.inl ⟨hAD x hA, hA⟩
        · exact Or.inr (Or.inl ⟨hnD, hS, h12⟩)
        · exact Or.inr (Or.inr ⟨hnD, hnS, h1, h2⟩)
      · rintro (⟨_, hA⟩ | ⟨hnD, hS, h12⟩ | ⟨hnD, hnS, h1, h2⟩)
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨h12, hS, hnD⟩)
        · exact Or.inr ⟨⟨h1, h2⟩, hnS, hnD⟩
    have hcov_m : cov Cm := by
      intro ed hed
      have h1 := hsel1.1 ed hed
      have h2 := hsel2.1 ed hed
      by_cases h1D : ed.1 ∈ D
      · by_cases h1A : ed.1 ∈ A
        · exact Or.inl ((hmem_m ed.1).mpr (Or.inl ⟨h1D, h1A⟩))
        · have hn1 : ed.1 ∉ C1 := fun h => h1A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have hn2 : ed.1 ∉ C2 := fun h => h1A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h21 : ed.2 ∈ C1 := h1.resolve_left hn1
          have h22 : ed.2 ∈ C2 := h2.resolve_left hn2
          by_cases h2D : ed.2 ∈ D
          · exact Or.inr ((hmem_m ed.2).mpr (Or.inl ⟨h2D, hD1 ▸ Finset.mem_inter.mpr ⟨h21, h2D⟩⟩))
          · by_cases h2S : ed.2 ∈ S
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, h21, h22⟩)))
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2S, Or.inl h21⟩)))
      · by_cases h2D : ed.2 ∈ D
        · by_cases h2A : ed.2 ∈ A
          · exact Or.inr ((hmem_m ed.2).mpr (Or.inl ⟨h2D, h2A⟩))
          · have hn1 : ed.2 ∉ C1 := fun h => h2A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have hn2 : ed.2 ∉ C2 := fun h => h2A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h11 : ed.1 ∈ C1 := h1.resolve_right hn1
            have h12 : ed.1 ∈ C2 := h2.resolve_right hn2
            by_cases h1S : ed.1 ∈ S
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, h11, h12⟩)))
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inl h11⟩)))
        · have hb := hbip ed hed h1D h2D
          by_cases h1S : ed.1 ∈ S
          · have h2nS : ed.2 ∉ S := hb.mp h1S
            by_cases h11 : ed.1 ∈ C1
            · by_cases h12 : ed.1 ∈ C2
              · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, h11, h12⟩)))
              · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, Or.inr (h2.resolve_left h12)⟩)))
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, Or.inl (h1.resolve_left h11)⟩)))
          · have h2S : ed.2 ∈ S := by_contra fun h => h1S (hb.mpr h)
            by_cases h21 : ed.2 ∈ C1
            · by_cases h22 : ed.2 ∈ C2
              · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, h21, h22⟩)))
              · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inr (h2.resolve_right h22)⟩)))
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inl (h1.resolve_right h21)⟩)))
    have hcov_j : cov Cj := by
      intro ed hed
      have h1 := hsel1.1 ed hed
      have h2 := hsel2.1 ed hed
      by_cases h1D : ed.1 ∈ D
      · by_cases h1A : ed.1 ∈ A
        · exact Or.inl ((hmem_j ed.1).mpr (Or.inl ⟨h1D, h1A⟩))
        · have hn1 : ed.1 ∉ C1 := fun h => h1A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have hn2 : ed.1 ∉ C2 := fun h => h1A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h21 : ed.2 ∈ C1 := h1.resolve_left hn1
          have h22 : ed.2 ∈ C2 := h2.resolve_left hn2
          by_cases h2D : ed.2 ∈ D
          · exact Or.inr ((hmem_j ed.2).mpr (Or.inl ⟨h2D, hD1 ▸ Finset.mem_inter.mpr ⟨h21, h2D⟩⟩))
          · by_cases h2S : ed.2 ∈ S
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inl h21⟩)))
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2S, h21, h22⟩)))
      · by_cases h2D : ed.2 ∈ D
        · by_cases h2A : ed.2 ∈ A
          · exact Or.inr ((hmem_j ed.2).mpr (Or.inl ⟨h2D, h2A⟩))
          · have hn1 : ed.2 ∉ C1 := fun h => h2A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have hn2 : ed.2 ∉ C2 := fun h => h2A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h11 : ed.1 ∈ C1 := h1.resolve_right hn1
            have h12 : ed.1 ∈ C2 := h2.resolve_right hn2
            by_cases h1S : ed.1 ∈ S
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inl h11⟩)))
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, h11, h12⟩)))
        · have hb := hbip ed hed h1D h2D
          by_cases h1S : ed.1 ∈ S
          · have h2nS : ed.2 ∉ S := hb.mp h1S
            by_cases h21 : ed.2 ∈ C1
            · by_cases h22 : ed.2 ∈ C2
              · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, h21, h22⟩)))
              · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inr (h2.resolve_right h22)⟩)))
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inl (h1.resolve_right h21)⟩)))
          · have h2S : ed.2 ∈ S := by_contra fun h => h1S (hb.mpr h)
            by_cases h11 : ed.1 ∈ C1
            · by_cases h12 : ed.1 ∈ C2
              · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, h11, h12⟩)))
              · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inr (h2.resolve_left h12)⟩)))
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inl (h1.resolve_left h11)⟩)))
    have hsum_eq : Cm.sum w + Cj.sum w = C1.sum w + C2.sum w := by
      have hite : ∀ C : Finset (Fin N), C.sum w = ∑ x : Fin N, if x ∈ C then w x else 0 :=
        fun C => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite Cm, hite Cj, hite C1, hite C2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxD : x ∈ D
      · have h1 : x ∈ C1 ↔ x ∈ A := by rw [← hD1]; simp [hxD]
        have h2 : x ∈ C2 ↔ x ∈ A := by rw [← hD2]; simp [hxD]
        have hm : x ∈ Cm ↔ x ∈ A := by rw [hmem_m]; simp [hxD]
        have hj : x ∈ Cj ↔ x ∈ A := by rw [hmem_j]; simp [hxD]
        by_cases hxA : x ∈ A <;> simp [h1, h2, hm, hj, hxA]
      · by_cases hxS : x ∈ S
        · have hm : x ∈ Cm ↔ x ∈ C1 ∧ x ∈ C2 := by rw [hmem_m]; simp [hxD, hxS]
          have hj : x ∈ Cj ↔ x ∈ C1 ∨ x ∈ C2 := by rw [hmem_j]; simp [hxD, hxS]
          by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hm, hj, h1, h2]
        · have hm : x ∈ Cm ↔ x ∈ C1 ∨ x ∈ C2 := by rw [hmem_m]; simp [hxD, hxS]
          have hj : x ∈ Cj ↔ x ∈ C1 ∧ x ∈ C2 := by rw [hmem_j]; simp [hxD, hxS]
          by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hm, hj, h1, h2]
    have hmin1 := hsel1.2.1
    have hmin2 := hsel2.2.1
    have hCm_min : ∀ B, cov B → Cm.sum w ≤ B.sum w := fun B hB => by
      have := hmin1 Cm hcov_m
      have := hmin1 Cj hcov_j
      have := hmin2 Cm hcov_m
      have := hmin2 Cj hcov_j
      have := hmin1 B hB
      omega
    have hCj_min : ∀ B, cov B → Cj.sum w ≤ B.sum w := fun B hB => by
      have := hmin1 Cm hcov_m
      have := hmin1 Cj hcov_j
      have := hmin2 Cm hcov_m
      have := hmin2 Cj hcov_j
      have := hmin1 B hB
      omega
    have hICm : I ⊆ Cm := fun x hx => by
      have h1 := hsel1.2.2.1 hx; have h2 := hsel2.2.2.1 hx
      rw [hmem_m]
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hD1 ▸ Finset.mem_inter.mpr ⟨h1, hxD⟩⟩
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl ⟨hxD, hxS, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hxD, hxS, Or.inl h1⟩)
    have hICj : I ⊆ Cj := fun x hx => by
      have h1 := hsel1.2.2.1 hx; have h2 := hsel2.2.2.1 hx
      rw [hmem_j]
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hD1 ▸ Finset.mem_inter.mpr ⟨h1, hxD⟩⟩
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl ⟨hxD, hxS, Or.inl h1⟩)
        · exact Or.inr (Or.inr ⟨hxD, hxS, h1, h2⟩)
    have hOCm : Disjoint O Cm := by
      rw [Finset.disjoint_left]; intro x hxO hxCm
      have hn1 := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      rcases (hmem_m x).mp hxCm with ⟨_, hA⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1 | h2⟩
      · exact hn1 (Finset.mem_inter.mp (hD1.symm ▸ hA)).1
      · exact hn1 h1
      · exact hn1 h1
      · exact hn2 h2
    have hOCj : Disjoint O Cj := by
      rw [Finset.disjoint_left]; intro x hxO hxCj
      have hn1 := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      rcases (hmem_j x).mp hxCj with ⟨_, hA⟩ | ⟨_, _, h1 | h2⟩ | ⟨_, _, h1, _⟩
      · exact hn1 (Finset.mem_inter.mp (hD1.symm ▸ hA)).1
      · exact hn1 h1
      · exact hn2 h2
      · exact hn1 h1
    have hDm : Cm ∩ D = A := by
      ext x; simp only [Finset.mem_inter, hmem_m]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ⟨⟨_, hA⟩ | ⟨hnD, _⟩ | ⟨hnD, _⟩, hxD⟩
        · exact hA
        · exact (hnD hxD).elim
        · exact (hnD hxD).elim
      · intro hA; exact ⟨Or.inl ⟨hAD x hA, hA⟩, hAD x hA⟩
    have hDj : Cj ∩ D = A := by
      ext x; simp only [Finset.mem_inter, hmem_j]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ⟨⟨_, hA⟩ | ⟨hnD, _⟩ | ⟨hnD, _⟩, hxD⟩
        · exact hA
        · exact (hnD hxD).elim
        · exact (hnD hxD).elim
      · intro hA; exact ⟨Or.inl ⟨hAD x hA, hA⟩, hAD x hA⟩
    exact ⟨⟨hcov_m, hCm_min, hICm, hOCm⟩, hDm, ⟨hcov_j, hCj_min, hICj, hOCj⟩, hDj⟩
  let pos (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i => p i (σ i) ∈ S \ D
  have hFA_op : ∀ σ1 ∈ FA, ∀ σ2 ∈ FA,
      (∀ i, σ1 i ≠ σ2 i → (p i (σ1 i) ∈ S \ D ↔ p i (σ2 i) ∉ S \ D) ∧ p i (σ1 i) ∉ D ∧ p i (σ2 i) ∉ D) ∧
      (∃ τ ∈ FA, pos τ = pos σ1 ∩ pos σ2) ∧
      (∃ ρ ∈ FA, pos ρ = pos σ1 ∪ pos σ2) := by
    intro σ1 h1 σ2 h2
    obtain ⟨C1, hsel1, hD1, hread1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨C2, hsel2, hD2, hread2⟩ := (Finset.mem_filter.mp h2).2
    let Cm := A ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ ((C1 ∪ C2) ∩ ((Finset.univ \ S) \ D))
    let Cj := A ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ ((C1 ∩ C2) ∩ ((Finset.univ \ S) \ D))
    obtain ⟨hselm, hDm, hselj, hDj⟩ := hmix C1 C2 hsel1 hD1 hsel2 hD2
    obtain ⟨τ, hreadm⟩ := hread_ex Cm hselm
    obtain ⟨ρ, hreadj⟩ := hread_ex Cj hselj
    have hτFA : τ ∈ FA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cm, hselm, hDm, hreadm⟩
    have hρFA : ρ ∈ FA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cj, hselj, hDj, hreadj⟩
    have hdiff : ∀ i, σ1 i ≠ σ2 i →
        (p i (σ1 i) ∈ S \ D ↔ p i (σ2 i) ∉ S \ D) ∧ p i (σ1 i) ∉ D ∧ p i (σ2 i) ∉ D := by
      intro i hne
      have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
      have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
      have hn1D : p i (σ1 i) ∉ D := by
        intro hD
        have : p i (σ1 i) ∈ C2 := (Finset.mem_inter.mp (hD2.symm ▸ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))).1
        exact hne ((hread2 i (σ1 i)).mp this).symm
      have hn2D : p i (σ2 i) ∉ D := by
        intro hD
        have : p i (σ2 i) ∈ C1 := (Finset.mem_inter.mp (hD1.symm ▸ (hD2 ▸ Finset.mem_inter.mpr ⟨h2in, hD⟩))).1
        exact hne ((hread1 i (σ2 i)).mp this)
      refine ⟨?_, hn1D, hn2D⟩
      simp only [Finset.mem_sdiff, hn1D, hn2D, not_false_eq_true, and_true]
      constructor
      · intro h1S h2S
        have h1j : p i (σ1 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, Finset.mem_sdiff.mpr ⟨h1S, hn1D⟩⟩))
        have h2j : p i (σ2 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in, Finset.mem_sdiff.mpr ⟨h2S, hn2D⟩⟩))
        exact hne (((hreadj i (σ1 i)).mp h1j).symm.trans ((hreadj i (σ2 i)).mp h2j))
      · intro hn2S
        by_contra hn1S
        have h1m : p i (σ1 i) ∈ Cm := Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn1S⟩, hn1D⟩⟩)
        have h2m : p i (σ2 i) ∈ Cm := Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn2S⟩, hn2D⟩⟩)
        exact hne (((hreadm i (σ1 i)).mp h1m).symm.trans ((hreadm i (σ2 i)).mp h2m))
    have hτpos : pos τ = pos σ1 ∩ pos σ2 := by
      ext i
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      by_cases heq : σ1 i = σ2 i
      · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
        have h2in : p i (σ1 i) ∈ C2 := (hread2 i (σ1 i)).mpr heq.symm
        have hm_in : p i (σ1 i) ∈ Cm := by
          by_cases hD : p i (σ1 i) ∈ D
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))
          · by_cases hS : p i (σ1 i) ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1in, h2in⟩, Finset.mem_sdiff.mpr ⟨hS, hD⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩, hD⟩⟩)
        have hτi : τ i = σ1 i := (hreadm i (σ1 i)).mp hm_in
        rw [hτi, heq]; simp
      · obtain ⟨hflip, hn1D, hn2D⟩ := hdiff i heq
        by_cases h1SD : p i (σ1 i) ∈ S \ D
        · have h2nSD : p i (σ2 i) ∉ S \ D := hflip.mp h1SD
          have h2nS : p i (σ2 i) ∉ S := fun hS => h2nSD (Finset.mem_sdiff.mpr ⟨hS, hn2D⟩)
          have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
          have hm_in : p i (σ2 i) ∈ Cm := Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in,
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2nS⟩, hn2D⟩⟩)
          have hτi : τ i = σ2 i := (hreadm i (σ2 i)).mp hm_in
          rw [hτi]; simp [h2nSD]
        · have h1nS : p i (σ1 i) ∉ S := fun hS => h1SD (Finset.mem_sdiff.mpr ⟨hS, hn1D⟩)
          have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
          have hm_in : p i (σ1 i) ∈ Cm := Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1nS⟩, hn1D⟩⟩)
          have hτi : τ i = σ1 i := (hreadm i (σ1 i)).mp hm_in
          rw [hτi]; simp [h1SD]
    have hρpos : pos ρ = pos σ1 ∪ pos σ2 := by
      ext i
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases heq : σ1 i = σ2 i
      · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
        have h2in : p i (σ1 i) ∈ C2 := (hread2 i (σ1 i)).mpr heq.symm
        have hj_in : p i (σ1 i) ∈ Cj := by
          by_cases hD : p i (σ1 i) ∈ D
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))
          · by_cases hS : p i (σ1 i) ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, Finset.mem_sdiff.mpr ⟨hS, hD⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1in, h2in⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩, hD⟩⟩)
        have hρi : ρ i = σ1 i := (hreadj i (σ1 i)).mp hj_in
        rw [hρi, heq]; simp
      · obtain ⟨hflip, hn1D, hn2D⟩ := hdiff i heq
        by_cases h1SD : p i (σ1 i) ∈ S \ D
        · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
          have hj_in : p i (σ1 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, h1SD⟩))
          have hρi : ρ i = σ1 i := (hreadj i (σ1 i)).mp hj_in
          rw [hρi]; simp [h1SD]
        · have h2SD : p i (σ2 i) ∈ S \ D := by_contra fun h => h1SD (hflip.mpr h)
          have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
          have hj_in : p i (σ2 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in, h2SD⟩))
          have hρi : ρ i = σ2 i := (hreadj i (σ2 i)).mp hj_in
          rw [hρi]; simp [h2SD]
    exact ⟨hdiff, ⟨τ, hτFA, hτpos⟩, ⟨ρ, hρFA, hρpos⟩⟩
  have hpos_inj : Set.InjOn pos FA := by
    intro σ1 h1 σ2 h2 heq
    apply Equiv.ext
    intro i
    by_contra hne
    have hflip := ((hFA_op σ1 h1 σ2 h2).1 i hne).1
    have hi := Finset.ext_iff.mp heq i
    simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    tauto
  obtain ⟨σmin, hσmin, hmin_card⟩ := Finset.exists_min_image FA (fun σ => (pos σ).card) hFA_ne
  obtain ⟨σmax, hσmax, hmax_card⟩ := Finset.exists_max_image FA (fun σ => (pos σ).card) hFA_ne
  have hmin_sub : ∀ σ ∈ FA, pos σmin ⊆ pos σ := by
    intro σ hσ
    obtain ⟨τ, hτ, hτpos⟩ := (hFA_op σmin hσmin σ hσ).2.1
    have hle := hmin_card τ hτ
    rw [hτpos] at hle
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    rw [← heq]; exact Finset.inter_subset_right
  have hmax_sup : ∀ σ ∈ FA, pos σ ⊆ pos σmax := by
    intro σ hσ
    obtain ⟨ρ, hρ, hρpos⟩ := (hFA_op σmax hσmax σ hσ).2.2
    have hle := hmax_card ρ hρ
    rw [hρpos] at hle
    have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left hle
    rw [heq]; exact Finset.subset_union_right
  let π : Equiv.Perm (Fin n) := σmin.symm * σmax
  have hσ_eq : ∀ σ ∈ FA, ∀ i, σ i = if i ∈ pos σ \ pos σmin then σmax i else σmin i := by
    intro σ hσ i
    by_cases hi : i ∈ pos σ \ pos σmin
    · rw [if_pos hi]
      have h1 : i ∈ pos σ := (Finset.mem_sdiff.mp hi).1
      have h2 : i ∈ pos σmax := hmax_sup σ hσ h1
      by_contra hne
      have hflip := ((hFA_op σ hσ σmax hσmax).1 i hne).1
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hflip.mp h1 h2
    · rw [if_neg hi]
      have h1 : i ∈ pos σ ↔ i ∈ pos σmin := by
        constructor
        · intro h; by_contra hn; exact hi (Finset.mem_sdiff.mpr ⟨h, hn⟩)
        · exact fun h => hmin_sub σ hσ h
      by_contra hne
      have hflip := ((hFA_op σ hσ σmin hσmin).1 i hne).1
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      tauto
  have hπ_inv : ∀ σ ∈ FA, ∀ i, i ∈ pos σ \ pos σmin ↔ π i ∈ pos σ \ pos σmin := by
    intro σ hσ
    let U := pos σ \ pos σmin
    have hmap : U.image π ⊆ U := by
      intro j hj
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hj
      by_contra hnot
      have h1 : σ (π i) = σmin (π i) := by rw [hσ_eq σ hσ (π i), if_neg hnot]
      have h2 : σmin (π i) = σmax i := by simp [π]
      have h3 : σ i = σmax i := by rw [hσ_eq σ hσ i, if_pos hiU]
      have heq : π i = i := σ.injective (h1.trans (h2.trans h3.symm))
      rw [heq] at hnot
      exact hnot hiU
    have hcard : (U.image π).card = U.card := Finset.card_image_of_injective U π.injective
    have heq : U.image π = U := Finset.eq_of_subset_of_card_le hmap (le_of_eq hcard.symm)
    intro i
    change i ∈ U ↔ π i ∈ U
    constructor
    · intro hi; rw [← heq]; exact Finset.mem_image_of_mem π hi
    · intro hpi
      rw [← heq] at hpi
      obtain ⟨i', hi', hEq⟩ := Finset.mem_image.mp hpi
      exact π.injective hEq ▸ hi'
  let orb (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => ∃ m : ℕ, (π ^ m) i = j
  have horb_self : ∀ i, i ∈ orb i := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have horb_step : ∀ i j, j ∈ orb i → π j ∈ orb i := by
    intro i j hj
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + 1, by rw [pow_succ']; rfl⟩
  have horb_eq : ∀ i j, j ∈ orb i → orb j = orb i := by
    intro i j hj
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2
    have hsub : orb ((π ^ m) i) ⊆ orb i := by
      intro x hx
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r + m, by rw [pow_add]; rfl⟩
    have hinj : Function.Injective (π ^ m) := (π ^ m).injective
    have hcard : (orb i).card ≤ (orb ((π ^ m) i)).card := by
      have hmaps : ∀ x ∈ orb i, (π ^ m) x ∈ orb ((π ^ m) i) := by
        intro x hx
        obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ?_⟩
        show ((π ^ r) * (π ^ m)) i = ((π ^ m) * (π ^ r)) i
        rw [← pow_add, ← pow_add, add_comm]
      exact Finset.card_le_card_of_injOn (fun x => (π ^ m) x) hmaps (fun _ _ _ _ h => hinj h)
    exact Finset.eq_of_subset_of_card_le hsub hcard
  let O_orb : Finset (Finset (Fin n)) := (Finset.univ.image orb).filter fun o => 2 ≤ o.card
  have hO_disj : ∀ o1 ∈ O_orb, ∀ o2 ∈ O_orb, o1 ≠ o2 → Disjoint o1 o2 := by
    intro o1 h1 o2 h2 hne
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((horb_eq i1 x hx1).symm.trans (horb_eq i2 x hx2))
  have hO_sum : O_orb.sum Finset.card ≤ n := by
    rw [← Finset.card_biUnion hO_disj]
    simpa using Finset.card_le_univ (O_orb.biUnion fun x => x)
  let toL (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
    O_orb.filter fun o => o ⊆ pos σ \ pos σmin
  have htoL_mem : ∀ σ ∈ FA, ∀ i, i ∈ pos σ \ pos σmin ↔ orb i ∈ toL σ := by
    intro σ hσ i
    have hpow : ∀ m : ℕ, (π ^ m) i ∈ pos σ \ pos σmin ↔ i ∈ pos σ \ pos σmin := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ']; exact (hπ_inv σ hσ _).symm.trans ih
    constructor
    · intro hi
      have hsub : orb i ⊆ pos σ \ pos σmin := by
        intro j hj; obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2; exact (hpow m).mpr hi
      have hne : π i ≠ i := by
        intro hpi
        have h1 : σmax i = σmin i := by
          have := congrArg σmin hpi; simpa [π] using this
        have h2 : i ∈ pos σmax := hmax_sup σ hσ (Finset.mem_sdiff.mp hi).1
        have h3 : i ∉ pos σmin := (Finset.mem_sdiff.mp hi).2
        simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, h1] at h2 h3
        exact h3 h2
      have hcard2 : 2 ≤ (orb i).card := by
        have hsub2 : ({i, π i} : Finset (Fin n)) ⊆ orb i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact horb_self x
          · rw [Finset.mem_singleton.mp hx]; exact horb_step i i (horb_self i)
        calc 2 = ({i, π i} : Finset (Fin n)).card := (Finset.card_pair hne.symm).symm
          _ ≤ (orb i).card := Finset.card_le_card hsub2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem orb (Finset.mem_univ i), hcard2⟩, hsub⟩
    · intro horb
      exact (Finset.mem_filter.mp horb).2 (horb_self i)
  have htoL_inj : Set.InjOn toL FA := by
    intro σ1 h1 σ2 h2 heq
    apply hpos_inj h1 h2
    ext i
    have hsub1 := hmin_sub σ1 h1
    have hsub2 := hmin_sub σ2 h2
    have h1i := htoL_mem σ1 h1 i
    have h2i := htoL_mem σ2 h2 i
    rw [heq] at h1i
    have hiff := h1i.trans h2i.symm
    simp only [Finset.mem_sdiff] at hiff
    by_cases hmin : i ∈ pos σmin
    · exact ⟨fun _ => hsub2 hmin, fun _ => hsub1 hmin⟩
    · tauto
  let deletedHits (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i => p i (σ i) ∈ S ∩ D
  have hdeleted : ∀ σ ∈ FA, deletedHits σ = deletedHits σmin := by
    intro σ hσ
    ext i
    simp only [deletedHits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    by_cases heq : σ i = σmin i
    · rw [heq]
    · obtain ⟨_, hnD, hminD⟩ := (hFA_op σ hσ σmin hσmin).1 i heq
      simp [hnD, hminD]
  have hhitParts (σ : Equiv.Perm (Fin n)) :
      fiberHits p S σ = (deletedHits σ).card + (pos σ).card := by
    have hdis : Disjoint (deletedHits σ) (pos σ) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).2).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hi).2).2
    have hunion : Finset.univ.filter (fun i => p i (σ i) ∈ S) =
        deletedHits σ ∪ pos σ := by
      ext i
      simp only [deletedHits, pos, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    unfold fiberHits
    rw [hunion, Finset.card_union_of_disjoint hdis]
  refine ⟨O_orb, fiberHits p S σmin, toL, fun o ho => (Finset.mem_filter.mp ho).2,
    hO_sum, htoL_inj, ?_⟩
  intro σ hσ
  have hcodesub : toL σ ⊆ O_orb := Finset.filter_subset _ _
  refine ⟨hcodesub, ?_⟩
  have hdis : ∀ o₁ ∈ toL σ, ∀ o₂ ∈ toL σ, o₁ ≠ o₂ → Disjoint o₁ o₂ :=
    fun o₁ h₁ o₂ h₂ hne => hO_disj o₁ (hcodesub h₁) o₂ (hcodesub h₂) hne
  have hunion : (toL σ).biUnion (fun o => o) = pos σ \ pos σmin := by
    ext i
    constructor
    · intro hi
      obtain ⟨o, ho, hio⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp ho).2 hio
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨orb i, (htoL_mem σ hσ i).mp hi, horb_self i⟩
  have hweight : (toL σ).sum Finset.card = (pos σ \ pos σmin).card := by
    rw [← Finset.card_biUnion hdis, hunion]
  have hdiffcard := Finset.card_sdiff_of_subset (hmin_sub σ hσ)
  have hcard_le := Finset.card_le_card (hmin_sub σ hσ)
  rw [hhitParts σ, hhitParts σmin, hdeleted σ hσ, hweight]
  omega

private lemma fiber_sperner {α : Type*} [DecidableEq α]
    (cycles : Finset α) (L : Finset (Finset α))
    (hsub : ∀ X ∈ L, X ⊆ cycles)
    (hanti : IsAntichain (· ⊆ ·) (L : Set (Finset α))) :
    L.card ≤ cycles.card.choose (cycles.card / 2) := by
  classical
  let f (X : Finset α) := X.subtype (· ∈ cycles)
  have hback : ∀ X ∈ L, (f X).map (Function.Embedding.subtype _) = X :=
    fun X hX => Finset.subtype_map_of_mem (fun _ hi => hsub X hX hi)
  have hinj : Set.InjOn f L := by
    intro X hX Y hY he
    rw [← hback X hX, ← hback Y hY, he]
  have hanti' : IsAntichain (· ⊆ ·)
      (L.image f : Set (Finset {x // x ∈ cycles})) := by
    intro X hX Y hY hne hXY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    apply hanti hx hy (fun h => hne (congrArg f h))
    intro a ha
    let a' : {x // x ∈ cycles} := ⟨a, hsub x hx ha⟩
    have ha' : a' ∈ f x := Finset.mem_subtype.mpr ha
    have hy' : a' ∈ f y := hXY ha'
    exact Finset.mem_subtype.mp hy'
  simpa [Finset.card_image_of_injOn hinj] using hanti'.sperner

/-- Integer hit intervals of length `J` split into `(J+1)/2` antichains. -/
lemma fiber_weight_interval {α : Type*} [DecidableEq α]
    (cycles : Finset α) (sz : α → ℕ) (base J : ℕ) (lo : ℤ)
    (L : Finset (Finset α)) (hsize : ∀ o ∈ cycles, 2 ≤ sz o)
    (hsub : ∀ X ∈ L, X ⊆ cycles)
    (hinterval : ∀ X ∈ L, lo ≤ ((base + X.sum sz : ℕ) : ℤ) ∧
      ((base + X.sum sz : ℕ) : ℤ) < lo + J) :
    L.card ≤ ((J + 1) / 2) * cycles.card.choose (cycles.card / 2) := by
  classical
  let bin (X : Finset α) : ℕ := (((base + X.sum sz : ℕ) : ℤ) - lo).toNat / 2
  have hmaps : Set.MapsTo bin (L : Set (Finset α)) (Finset.range ((J + 1) / 2)) := by
    intro X hX
    have ⟨hlo, hhi⟩ := hinterval X hX
    change bin X ∈ Finset.range ((J + 1) / 2)
    rw [Finset.mem_range]
    dsimp only [bin]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _ ∈ Finset.range ((J + 1) / 2), cycles.card.choose (cycles.card / 2) := by
      apply Finset.sum_le_sum
      intro b _
      apply fiber_sperner cycles _ (fun X hX => hsub X (Finset.mem_filter.mp hX).1)
      intro X hX Y hY hne hXY
      have ⟨hXL, hXb⟩ := Finset.mem_filter.mp hX
      have ⟨hYL, hYb⟩ := Finset.mem_filter.mp hY
      have hnsub : ¬ Y ⊆ X := fun h => hne (Finset.Subset.antisymm hXY h)
      obtain ⟨o, hoY, hoX⟩ := Finset.not_subset.mp hnsub
      have ho := Finset.mem_sdiff.mpr ⟨hoY, hoX⟩
      have hsz := hsize o (hsub Y hYL hoY)
      have hle : sz o ≤ (Y \ X).sum sz := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ho
      have hsum : (Y \ X).sum sz + X.sum sz = Y.sum sz := Finset.sum_sdiff hXY
      have hloX := (hinterval X hXL).1
      have hloY := (hinterval Y hYL).1
      dsimp only [bin] at hXb hYb
      omega
    _ = _ := by simp

lemma fiber_code_interval {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (H : β → ℕ) (cycles : Finset α) (sz : α → ℕ)
    (base J : ℕ) (lo : ℤ) (encode : β → Finset α)
    (hsize : ∀ o ∈ cycles, 2 ≤ sz o)
    (hinj : Set.InjOn encode F)
    (hencode : ∀ σ ∈ F, encode σ ⊆ cycles ∧ H σ = base + (encode σ).sum sz) :
    let B := F.filter fun σ => lo ≤ (H σ : ℤ) ∧ (H σ : ℤ) < lo + J
    B.card ≤ ((J + 1) / 2) * cycles.card.choose (cycles.card / 2) := by
  classical
  intro B'
  let B := F.filter fun σ => lo ≤ (H σ : ℤ) ∧ (H σ : ℤ) < lo + J
  have hB : B' = B := by
    ext σ
    simp only [B', B, Finset.mem_filter]
  have hinjB : Set.InjOn encode B := by
    intro σ hσ τ hτ he
    exact hinj (Finset.mem_filter.mp hσ).1 (Finset.mem_filter.mp hτ).1 he
  rw [hB, ← Finset.card_image_of_injOn hinjB]
  apply fiber_weight_interval cycles sz base J lo _ hsize
  · intro X hX
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hX
    exact (hencode σ (Finset.mem_filter.mp hσ).1).1
  · intro X hX
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hX
    rw [← (hencode σ (Finset.mem_filter.mp hσ).1).2]
    exact (Finset.mem_filter.mp hσ).2

open scoped Classical BigOperators
noncomputable section Rectangular

/-- The rows and columns have two shores, with an extra part on the second shore.
For the balanced orbit take `(m,e) = (n/2, n%2)`. -/
abbrev RectRight (m e : ℕ) := Fin m ⊕ Fin e
abbrev RectVertex (m e : ℕ) := Fin m ⊕ RectRight m e

abbrev RectTransport {X : Type*} (p q : X → Bool) :=
  {ρ : Equiv.Perm X // ∀ a, p a = q (ρ a)}

private theorem rectBoolEq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private def rectTransportEquiv {X : Type*} (p q : X → Bool) :
    RectTransport p q ≃
      ({a // p a = true} ≃ {b // q b = true}) ×
      ({a // ¬p a = true} ≃ {b // ¬q b = true}) where
  toFun ρ := (ρ.1.subtypeEquiv (fun a => by rw [ρ.2 a]),
    ρ.1.subtypeEquiv (fun a => by rw [ρ.2 a]))
  invFun ef := ⟨Equiv.subtypeCongr ef.1 ef.2, fun a => by
    apply rectBoolEq
    by_cases ha : p a = true
    · have hb := (ef.1 ⟨a, ha⟩).property
      simpa [Equiv.subtypeCongr, Equiv.sumCongr, ha] using hb
    · have hb := (ef.2 ⟨a, ha⟩).property
      simpa [Equiv.subtypeCongr, Equiv.sumCongr, ha] using hb⟩
  left_inv ρ := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    by_cases h : p a = true <;> simp [Equiv.subtypeCongr, Equiv.sumCongr, Equiv.subtypeEquiv, h]
  right_inv ef := by
    apply Prod.ext
    · apply Equiv.ext
      intro a
      apply Subtype.ext
      simp [Equiv.subtypeCongr, Equiv.sumCongr, Equiv.subtypeEquiv, a.property]
    · apply Equiv.ext
      intro a
      apply Subtype.ext
      simp [Equiv.subtypeCongr, Equiv.sumCongr, Equiv.subtypeEquiv, a.property]

private theorem rectTransportCard {X : Type*} [Fintype X] (p q : X → Bool)
    [Fintype (RectTransport p q)]
    (h : Fintype.card {a // p a = true} = Fintype.card {b // q b = true}) :
    Fintype.card (RectTransport p q) =
      (Fintype.card {a // p a = true}).factorial *
        (Fintype.card X - Fintype.card {a // p a = true}).factorial := by
  rw [Fintype.card_congr (rectTransportEquiv p q), Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivOfCardEq h),
    Fintype.card_equiv (Fintype.equivOfCardEq
      (Fintype.card_compl_eq_card_compl (fun a => p a = true) (fun a => q a = true) h)),
    Fintype.card_subtype_compl]

/-- The first group is true, the second is false. -/
def rectSide {m e : ℕ} : RectVertex m e → Bool
  | .inl _ => true
  | .inr _ => false

abbrev RectCol {m e : ℕ} := @RectTransport (RectVertex m e) rectSide rectSide

/-- It is enough to relabel only the second group of rows. The column relabeling
is arbitrary within each group. Repeated cubes are retained as distinct labels. -/
abbrev RectLabel (m e : ℕ) := Equiv.Perm (RectRight m e) × @RectCol m e

private def rectRows {m e : ℕ} (ρ : Equiv.Perm (RectRight m e)) :
    Equiv.Perm (RectVertex m e) :=
  Equiv.sumCongr (Equiv.refl _) ρ

@[simp] private theorem rectSideRows {m e : ℕ}
    (ρ : Equiv.Perm (RectRight m e)) (z : RectVertex m e) :
    rectSide (rectRows ρ z) = rectSide z := by
  cases z <;> rfl

private def rectFlipFn {m e : ℕ} (x : Fin m → Bool) :
    RectVertex m e → RectVertex m e
  | .inl a => if x a then .inl a else .inr (.inl a)
  | .inr (.inl a) => if x a then .inr (.inl a) else .inl a
  | .inr (.inr b) => .inr (.inr b)

private theorem rectFlipInvolutive {m e : ℕ} (x : Fin m → Bool) :
    Function.Involutive (@rectFlipFn m e x) := by
  rintro (a | (a | b))
  · cases h : x a <;> simp [rectFlipFn, h]
  · cases h : x a <;> simp [rectFlipFn, h]
  · rfl

private def rectFlip {m e : ℕ} (x : Fin m → Bool) : Equiv.Perm (RectVertex m e) :=
  ⟨rectFlipFn x, rectFlipFn x, rectFlipInvolutive x, rectFlipInvolutive x⟩

@[simp] private theorem rectFlipLeftSide {m e : ℕ} (x : Fin m → Bool) (a : Fin m) :
    rectSide (@rectFlip m e x (.inl a)) = x a := by
  change rectSide (@rectFlipFn m e x (.inl a)) = x a
  cases h : x a <;> simp [rectFlipFn, rectSide, h]

private def rectRightDemand {m e : ℕ} (x : Fin m → Bool) : RectRight m e → Bool
  | .inl a => !(x a)
  | .inr _ => false

@[simp] private theorem rectFlipRightSide {m e : ℕ} (x : Fin m → Bool) (b : RectRight m e) :
    rectSide (rectFlip x (.inr b)) = rectRightDemand x b := by
  change rectSide (rectFlipFn x (.inr b)) = rectRightDemand x b
  rcases b with a | b
  · cases h : x a <;> simp [rectFlipFn, rectSide, rectRightDemand, h]
  · rfl

/-- Bit true means straight; bit false means crossed. -/
def rectCube {m e : ℕ} (l : RectLabel m e) (x : Fin m → Bool) :
    Equiv.Perm (RectVertex m e) :=
  ((rectRows l.1).symm.trans (rectFlip x)).trans l.2.1

private def rectSlot {m e : ℕ} : RectVertex m e → Option (Fin m)
  | .inl a => some a
  | .inr (.inl a) => some a
  | .inr (.inr _) => none

private def rectBaseRole {m e : ℕ} (u v : RectVertex m e) : Option (Fin m) :=
  match rectSlot u, rectSlot v with
  | some a, some b => if a = b then some a else none
  | _, _ => none

/-- The common port sign is positive exactly on the two diagonal blocks. -/
def rectSign {m e : ℕ} (i j : RectVertex m e) : Bool :=
  decide (rectSide i = rectSide j)

/-- The coordinate controlling this port, if any. -/
def rectRole {m e : ℕ} (l : RectLabel m e) (i j : RectVertex m e) : Option (Fin m) :=
  rectBaseRole ((rectRows l.1).symm i) (l.2.1.symm j)

/-- Fixed assignments are read only when `rectRole` is `none`. -/
def rectFixed {m e : ℕ} (l : RectLabel m e) (i j : RectVertex m e) : Bool :=
  decide ((rectRows l.1).symm i = l.2.1.symm j)

private theorem rectBasePort {m e : ℕ} (x : Fin m → Bool) (u v : RectVertex m e) :
    rectFlip x u = v ↔
      match rectBaseRole u v with
      | none => decide (u = v) = true
      | some a => rectSign u v = x a := by
  change rectFlipFn x u = v ↔ _
  rcases u with a | (a | d) <;> rcases v with b | (b | f)
  all_goals simp only [rectFlipFn, rectBaseRole, rectSlot, rectSign, rectSide]
  all_goals
    first
    | by_cases h : a = b
      · subst b
        cases hx : x a <;> simp [hx]
      · cases hx : x a <;> simp [hx, h]
    | cases hx : x a <;> simp [hx]
    | simp

/-- A port in a nonconstant coordinate is selected iff its bit equals its sign. -/
theorem rectCubePort {m e : ℕ} (l : RectLabel m e) (x : Fin m → Bool)
    (i j : RectVertex m e) :
    rectCube l x i = j ↔
      match rectRole l i j with
      | none => rectFixed l i j = true
      | some a => rectSign i j = x a := by
  have hr : rectSide ((rectRows l.1).symm i) = rectSide i := by
    simpa only [Equiv.apply_symm_apply] using (rectSideRows l.1 ((rectRows l.1).symm i)).symm
  have hc : rectSide (l.2.1.symm j) = rectSide j := by
    simpa only [Equiv.apply_symm_apply] using l.2.2 (l.2.1.symm j)
  have he (z : RectVertex m e) : l.2.1 z = j ↔ z = l.2.1.symm j :=
    l.2.1.eq_symm_apply.symm
  change l.2.1 (rectFlip x ((rectRows l.1).symm i)) = j ↔ _
  rw [he]
  simpa only [rectRole, rectFixed, rectSign, hr, hc] using
    (rectBasePort x ((rectRows l.1).symm i) (l.2.1.symm j))

private def rectBits {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) (a : Fin m) : Bool :=
  rectSide (σ (.inl a))

private def rectCrossRight {m e : ℕ} (σ : Equiv.Perm (RectVertex m e))
    (b : RectRight m e) : Bool :=
  rectSide (σ (.inr b))

/-- The type of a permutation is its second-to-first cross count. -/
def rectCrossCount {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) : ℕ :=
  Fintype.card {b // rectCrossRight σ b = true}

private def rectInlEquiv {m e : ℕ} :
    Fin m ≃ {z : RectVertex m e // rectSide z = true} where
  toFun a := ⟨.inl a, rfl⟩
  invFun := fun z => match z with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => Bool.noConfusion h
  left_inv := by intro a; rfl
  right_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · cases h

private def rectDemandEquiv {m e : ℕ} (x : Fin m → Bool) :
    {a // ¬x a = true} ≃ {b : RectRight m e // rectRightDemand x b = true} where
  toFun a := ⟨.inl a.1, by
    change !(x a.1) = true
    have ha := a.property
    cases h : x a.1 <;> simp_all⟩
  invFun := fun b => match b with
    | ⟨.inl a, h⟩ => ⟨a, by
        change !(x a) = true at h
        cases ha : x a <;> simp_all⟩
    | ⟨.inr _, h⟩ => Bool.noConfusion h
  left_inv := by intro a; rfl
  right_inv := by
    rintro ⟨a | b, h⟩
    · rfl
    · cases h

private theorem rectCrossBalance {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    Fintype.card {b : RectRight m e // rectRightDemand (rectBits σ) b = true} =
      rectCrossCount σ := by
  have hs := Fintype.card_congr
    ((Equiv.subtypeSum (p := fun (z : RectVertex m e) => rectSide (σ z) = true)).symm.trans
      ((σ.subtypeEquiv (p := fun z => rectSide (σ z) = true)
        (q := fun z => rectSide z = true) (fun _ => Iff.rfl)).trans (@rectInlEquiv m e).symm))
  rw [Fintype.card_sum, Fintype.card_fin] at hs
  change Fintype.card {a // rectBits σ a = true} + rectCrossCount σ = m at hs
  rw [← Fintype.card_congr (rectDemandEquiv (e := e) (rectBits σ)),
    Fintype.card_subtype_compl, Fintype.card_fin]
  omega

abbrev RectHit {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :=
  {l : RectLabel m e // ∃ x, rectCube l x = σ}

private abbrev RectRowHit {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :=
  RectTransport (rectRightDemand (rectBits σ)) (rectCrossRight σ)

private theorem rectHitBits {m e : ℕ} {l : RectLabel m e} {x : Fin m → Bool}
    {σ : Equiv.Perm (RectVertex m e)} (h : rectCube l x = σ) : x = rectBits σ := by
  funext a
  have hh := congrArg (fun τ : Equiv.Perm (RectVertex m e) => rectSide (τ (.inl a))) h
  change rectSide (l.2.1 (rectFlip x (.inl a))) = rectBits σ a at hh
  rw [← l.2.2, rectFlipLeftSide] at hh
  exact hh

private def rectRowOfHit {m e : ℕ} {σ : Equiv.Perm (RectVertex m e)}
    (l : RectHit σ) : RectRowHit σ :=
  ⟨l.1.1, by
    obtain ⟨x, hx⟩ := l.2
    rw [rectHitBits hx] at hx
    intro b
    have hh := congrArg (fun τ : Equiv.Perm (RectVertex m e) =>
      rectSide (τ (.inr (l.1.1 b)))) hx
    change rectSide (l.1.2.1 (rectFlip (rectBits σ) (.inr (l.1.1.symm (l.1.1 b))))) =
      rectCrossRight σ (l.1.1 b) at hh
    rw [Equiv.symm_apply_apply, ← l.1.2.2, rectFlipRightSide] at hh
    exact hh⟩

private def rectColOfRowHit {m e : ℕ} {σ : Equiv.Perm (RectVertex m e)}
    (ρ : RectRowHit σ) : @RectCol m e :=
  ⟨(rectFlip (rectBits σ)).symm.trans ((rectRows ρ.1).trans σ), by
    intro z
    obtain ⟨u, rfl⟩ := (rectFlip (rectBits σ)).surjective z
    change rectSide (rectFlip (rectBits σ) u) =
      rectSide (σ (rectRows ρ.1 ((rectFlip (rectBits σ)).symm (rectFlip (rectBits σ) u))))
    rw [Equiv.symm_apply_apply]
    rcases u with a | b
    · rw [rectFlipLeftSide] <;> rfl
    · simpa [rectFlipRightSide, rectRows, Equiv.sumCongr, rectCrossRight] using ρ.2 b⟩

private def rectHitOfRow {m e : ℕ} {σ : Equiv.Perm (RectVertex m e)}
    (ρ : RectRowHit σ) : RectHit σ :=
  ⟨(ρ.1, rectColOfRowHit ρ), rectBits σ, by
    apply Equiv.ext
    intro z
    simp only [rectCube, rectColOfRowHit, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply]⟩

private def rectHitEquiv {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    RectHit σ ≃ RectRowHit σ where
  toFun := rectRowOfHit
  invFun := rectHitOfRow
  left_inv l := by
    obtain ⟨x, hx⟩ := l.2
    rw [rectHitBits hx] at hx
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Equiv.ext
      intro z
      let u := rectRows l.1.1 ((rectFlip (rectBits σ)).symm z)
      have hh := congrArg (fun τ : Equiv.Perm (RectVertex m e) => τ u) hx
      simpa only [u, rectCube, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply, rectHitOfRow, rectColOfRowHit, rectRowOfHit] using hh.symm
  right_inv ρ := Subtype.ext rfl

private theorem rectRightCard (m e : ℕ) : Fintype.card (RectRight m e) = m + e := by
  simp

/-- Exact covering multiplicity with the first row group kept fixed. -/
theorem rectHitCard {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    Fintype.card (RectHit σ) =
      (rectCrossCount σ).factorial * (m + e - rectCrossCount σ).factorial := by
  rw [Fintype.card_congr (rectHitEquiv σ)]
  change Fintype.card (RectTransport (rectRightDemand (rectBits σ)) (rectCrossRight σ)) = _
  have h := rectTransportCard (rectRightDemand (rectBits σ)) (rectCrossRight σ)
    (rectCrossBalance σ)
  rw [rectCrossBalance σ, rectRightCard] at h
  exact h

/-- Number of labelled cubes (with repetition). -/
theorem rectLabelCard (m e : ℕ) :
    Fintype.card (RectLabel m e) = ((m + e).factorial * m.factorial) * (m + e).factorial := by
  have ha : Fintype.card {z : RectVertex m e // rectSide z = true} = m := by
    rw [← Fintype.card_congr (@rectInlEquiv m e), Fintype.card_fin]
  have hv : Fintype.card (RectVertex m e) = m + (m + e) := by simp
  change Fintype.card (Equiv.Perm (RectRight m e) ×
    RectTransport (@rectSide m e) (@rectSide m e)) = _
  have hcol : Fintype.card (RectTransport (@rectSide m e) (@rectSide m e)) =
      m.factorial * (m + e).factorial := by
    have h := rectTransportCard (@rectSide m e) (@rectSide m e) rfl
    rwa [ha, hv, Nat.add_sub_cancel_left] at h
  rw [Fintype.card_prod, Fintype.card_perm, rectRightCard, hcol, mul_assoc]

/-- For type `k`, the ratio of labels to hits is `m! * (m+e)! * choose (m+e) k`. -/
theorem rectLabelHitIdentity {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    Fintype.card (RectLabel m e) = Fintype.card (RectHit σ) *
      ((m + e).factorial * m.factorial * (m + e).choose (rectCrossCount σ)) := by
  have hle : rectCrossCount σ ≤ m + e := by
    rw [← rectRightCard]
    exact Fintype.card_subtype_le _
  have he := Nat.choose_mul_factorial_mul_factorial hle
  rw [rectLabelCard, rectHitCard]
  calc
    ((m + e).factorial * m.factorial) * (m + e).factorial =
        ((m + e).choose (rectCrossCount σ) * (rectCrossCount σ).factorial *
          (m + e - rectCrossCount σ).factorial) * (m.factorial * (m + e).factorial) := by
            rw [he]
            ring
    _ = _ := by ring

/-- The permutations with a specified cross count. -/
abbrev RectPermType (m e k : ℕ) :=
  {σ : Equiv.Perm (RectVertex m e) // rectCrossCount σ = k}

/-- Bit assignments with exactly `k` crossed pairs. -/
abbrev RectBitChoice (m k : ℕ) :=
  {x : Fin m → Bool // Fintype.card {a // ¬x a = true} = k}

private def rectBitsFinsetEquiv (m k : ℕ) :
    RectBitChoice m k ≃ {s : Finset (Fin m) // s.card = k} where
  toFun x := ⟨Finset.univ.filter (fun a => ¬x.1 a = true),
    (Fintype.card_subtype (fun a => ¬x.1 a = true)).symm.trans x.2⟩
  invFun s := ⟨fun a => decide (a ∉ s.1), by
    rw [Fintype.card_subtype]
    have hs : Finset.univ.filter (fun a => ¬decide (a ∉ s.1) = true) = s.1 := by
      ext a
      simp
    rw [hs]
    exact s.2⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    change decide (a ∉ Finset.univ.filter (fun b => ¬x.1 b = true)) = x.1 a
    cases h : x.1 a <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext a
    change a ∈ Finset.univ.filter (fun b => ¬decide (b ∉ s.1) = true) ↔ a ∈ s.1
    simp

theorem rectBitChoiceCard (m k : ℕ) : Fintype.card (RectBitChoice m k) = m.choose k := by
  rw [Fintype.card_congr (rectBitsFinsetEquiv m k), Fintype.card_finset_len, Fintype.card_fin]

private theorem rectBitsCount {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    Fintype.card {a // ¬rectBits σ a = true} = rectCrossCount σ :=
  (Fintype.card_congr (rectDemandEquiv (e := e) (rectBits σ))).trans (rectCrossBalance σ)

theorem rectCubeType {m e : ℕ} (l : RectLabel m e) (x : Fin m → Bool) :
    rectCrossCount (rectCube l x) = Fintype.card {a // ¬x a = true} := by
  have hx : x = rectBits (rectCube l x) := rectHitBits rfl
  exact (rectBitsCount (rectCube l x)).symm.trans
    (congrArg (fun y : Fin m → Bool => Fintype.card {a // ¬y a = true}) hx.symm)

private abbrev RectIncidences (m e k : ℕ) := Σ σ : RectPermType m e k, RectHit σ.1

private theorem rectIncidenceExt {m e k : ℕ} {a b : RectIncidences m e k}
    (hσ : a.1.1 = b.1.1) (hl : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨⟨σ, hσk⟩, ⟨l, hlσ⟩⟩
  rcases b with ⟨⟨τ, hτk⟩, ⟨j, hjτ⟩⟩
  dsimp at hσ hl
  subst τ
  subst j
  rfl

private def rectIncidenceEquiv (m e k : ℕ) :
    RectIncidences m e k ≃ RectLabel m e × RectBitChoice m k where
  toFun a := (a.2.1, ⟨rectBits a.1.1, (rectBitsCount a.1.1).trans a.1.2⟩)
  invFun a := ⟨⟨rectCube a.1 a.2.1, (rectCubeType a.1 a.2.1).trans a.2.2⟩,
    ⟨a.1, a.2.1, rfl⟩⟩
  left_inv a := by
    apply rectIncidenceExt
    · obtain ⟨x, hx⟩ := a.2.2
      change rectCube a.2.1 (rectBits a.1.1) = a.1.1
      simpa only [rectHitBits hx] using hx
    · rfl
  right_inv a := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (rectHitBits (l := a.1) (x := a.2.1) rfl).symm

/-- The size of the type-`k` class, by double-counting its labelled cube incidences. -/
theorem rectPermTypeCard (m e k : ℕ) :
    Fintype.card (RectPermType m e k) =
      m.factorial * (m + e).factorial * m.choose k * (m + e).choose k := by
  let l := m + e
  let h := k.factorial * (l - k).factorial
  letI instHit : (i : RectPermType m e k) → Fintype (RectHit i.1) :=
    fun i => inferInstance
  have hc := Fintype.card_congr (rectIncidenceEquiv m e k)
  rw [Fintype.card_sigma, Fintype.card_prod, rectLabelCard, rectBitChoiceCard] at hc
  have hsum : (∑ σ : RectPermType m e k, Fintype.card (RectHit σ.1)) =
      Fintype.card (RectPermType m e k) * h := by
    calc
      _ = ∑ _ : RectPermType m e k, h := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [rectHitCard, σ.2]
      _ = _ := by simp [Finset.sum_const, Nat.nsmul_eq_mul]
  rw [hsum] at hc
  have hh : h ≠ 0 := (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
  apply mul_right_cancel₀ hh
  by_cases hk : k ≤ l
  · have he : l.choose k * h = l.factorial := by
      simpa only [h, mul_assoc] using Nat.choose_mul_factorial_mul_factorial hk
    calc
      Fintype.card (RectPermType m e k) * h = ((l.factorial * m.factorial) * l.factorial) *
          m.choose k := hc
      _ = (m.factorial * l.factorial * m.choose k) * l.factorial := by ring
      _ = (m.factorial * l.factorial * m.choose k) * (l.choose k * h) := by rw [he]
      _ = _ := by ring
  · have hz : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by dsimp [l] at hk; omega)
    simpa only [hz, mul_zero, zero_mul] using hc

/-- A positive uniform lower bound for all multiplicities, with exact
normalization by the largest right-shore binomial coefficient. -/
def rectMinHit (m e : ℕ) : ℕ :=
  ((m + e) / 2).factorial * (m + e - (m + e) / 2).factorial

theorem rectMinHitPos (m e : ℕ) : 0 < rectMinHit m e :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem rectMinHitLe {m e : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    rectMinHit m e ≤ Fintype.card (RectHit σ) := by
  let l := m + e
  let k := rectCrossCount σ
  have hk : k ≤ l := by
    change rectCrossCount σ ≤ m + e
    rw [← rectRightCard]
    exact Fintype.card_subtype_le _
  have hh : l / 2 ≤ l := by omega
  have hmax := Nat.choose_le_middle k l
  have hp := Nat.choose_pos hh
  have he := Nat.choose_mul_factorial_mul_factorial hh
  have he' := Nat.choose_mul_factorial_mul_factorial hk
  rw [rectHitCard]
  change rectMinHit m e ≤ k.factorial * (l - k).factorial
  apply le_of_mul_le_mul_left _ hp
  calc
    l.choose (l / 2) * rectMinHit m e = l.factorial := by
      change l.choose (l / 2) * ((l / 2).factorial * (l - l / 2).factorial) = _
      simpa only [mul_assoc] using he
    _ = l.choose k * (k.factorial * (l - k).factorial) := by
      simpa only [mul_assoc] using he'.symm
    _ ≤ _ := Nat.mul_le_mul_right _ hmax

theorem rectLabelMinHitIdentity (m e : ℕ) :
    Fintype.card (RectLabel m e) =
      rectMinHit m e * ((m + e).factorial * m.factorial * (m + e).choose ((m + e) / 2)) := by
  have hm : (m + e) / 2 ≤ m + e := by omega
  have he := Nat.choose_mul_factorial_mul_factorial hm
  rw [rectLabelCard]
  unfold rectMinHit
  calc
    ((m + e).factorial * m.factorial) * (m + e).factorial =
        ((m + e).factorial * m.factorial) *
          ((m + e).choose ((m + e) / 2) * ((m + e) / 2).factorial *
            (m + e - (m + e) / 2).factorial) := by rw [he]
    _ = _ := by ring

/-- The balanced rectangle can be transported to the vertex type in the brief. -/
def rectFinEquiv (n : ℕ) : Fin n ≃ RectVertex (n / 2) (n % 2) :=
  (finCongr (show n = n / 2 + (n / 2 + n % 2) by omega)).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

/-- The labelled cube on the original `Fin n` vertex type. -/
def rectFinCube (n : ℕ) (l : RectLabel (n / 2) (n % 2)) (x : Fin (n / 2) → Bool) :
    Equiv.Perm (Fin n) :=
  ((rectFinEquiv n).trans (rectCube l x)).trans (rectFinEquiv n).symm

theorem rectFinCubePort (n : ℕ) (l : RectLabel (n / 2) (n % 2))
    (x : Fin (n / 2) → Bool) (i j : Fin n) :
    rectFinCube n l x i = j ↔
      match rectRole l (rectFinEquiv n i) (rectFinEquiv n j) with
      | none => rectFixed l (rectFinEquiv n i) (rectFinEquiv n j) = true
      | some a => rectSign (rectFinEquiv n i) (rectFinEquiv n j) = x a := by
  change (rectFinEquiv n).symm (rectCube l x (rectFinEquiv n i)) = j ↔ _
  have he : (rectFinEquiv n).symm (rectCube l x (rectFinEquiv n i)) = j ↔
      rectCube l x (rectFinEquiv n i) = rectFinEquiv n j := by
    simpa only [Equiv.symm_symm] using
      ((rectFinEquiv n).symm.eq_symm_apply
        (x := j) (y := rectCube l x (rectFinEquiv n i))).symm
  rw [he]
  have hp := rectCubePort l x (rectFinEquiv n i) (rectFinEquiv n j)
  cases hr : rectRole l (rectFinEquiv n i) (rectFinEquiv n j) <;> simpa only [hr] using hp

private def rectCentral (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k

private def rectDensity (t : ℕ) : ℝ := (t.choose (t / 2) : ℝ) / 2 ^ t

private theorem rectCentralNonneg (k : ℕ) : 0 ≤ rectCentral k := by
  unfold rectCentral
  positivity

private theorem rectDensityCentral (t : ℕ) : rectDensity t = rectCentral ((t + 1) / 2) := by
  have hEven (k : ℕ) : rectDensity (2 * k) = rectCentral ((2 * k + 1) / 2) := by
    unfold rectDensity rectCentral
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
      Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
  have hOdd (k : ℕ) : rectDensity (2 * k + 1) = rectCentral ((2 * k + 1 + 1) / 2) := by
    have h : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      omega
    unfold rectDensity rectCentral
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, h]
    push_cast
    rw [pow_succ (2 : ℝ), pow_mul, pow_succ (4 : ℝ)]
    norm_num
    field_simp
    <;> ring
  rcases show t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 by omega with h | h
  · exact (congrArg rectDensity h).trans
      ((hEven (t / 2)).trans (congrArg (fun u => rectCentral ((u + 1) / 2)) h.symm))
  · exact (congrArg rectDensity h).trans
      ((hOdd (t / 2)).trans (congrArg (fun u => rectCentral ((u + 1) / 2)) h.symm))

private theorem rectCentralStep (k : ℕ) :
    ((k : ℝ) + 1) * rectCentral (k + 1) = ((k : ℝ) + 1 / 2) * rectCentral k := by
  have h : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold rectCentral
  rw [pow_succ, ← mul_div_assoc, h, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  norm_num
  <;> ring

private theorem rectCentralSqMono : Monotone (fun k : ℕ => (k : ℝ) * rectCentral k ^ 2) := by
  apply monotone_nat_of_le_succ
  intro k
  change (k : ℝ) * rectCentral k ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * rectCentral (k + 1) ^ 2
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
  calc
    ((k : ℝ) + 1) * ((k : ℝ) * rectCentral k ^ 2) ≤
        (((k : ℝ) + 1 / 2) * rectCentral k) ^ 2 := by
      nlinarith only [sq_nonneg (rectCentral k)]
    _ = (((k : ℝ) + 1) * rectCentral (k + 1)) ^ 2 := by rw [rectCentralStep]
    _ = _ := by ring

/-- Squaring the central-binomial recurrence and telescoping gives the
balanced ratio with `√2` itself, so no upper-side Stirling estimate is needed. -/
theorem rectBalancedChooseRatio (n : ℕ) :
    (2 : ℝ) ^ (n / 2) * (((n / 2 + n % 2).choose ((n / 2 + n % 2) / 2) : ℕ) : ℝ) ≤
      Real.sqrt 2 * (n.choose (n / 2) : ℝ) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hn0 : n = 0
  · subst n
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 :=
      (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by rw [hsqrt]; norm_num)
    simpa using h1
  let l := n / 2 + n % 2
  let s := (l + 1) / 2
  have hl : (n + 1) / 2 = l := by dsimp [l]; omega
  have hnl : n = l + n / 2 := by dsimp [l]; omega
  have hsl : s ≤ l := by dsimp [s]; omega
  have hls : l ≤ 2 * s := by dsimp [s]; omega
  have hs : 0 < s := by dsimp [s, l]; omega
  have hls' : (l : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hls
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsq : rectCentral s ^ 2 ≤ (Real.sqrt 2 * rectCentral l) ^ 2 := by
    rw [mul_pow, hsqrt]
    apply le_of_mul_le_mul_left _ hs'
    calc
      (s : ℝ) * rectCentral s ^ 2 ≤ (l : ℝ) * rectCentral l ^ 2 := rectCentralSqMono hsl
      _ ≤ (2 * (s : ℝ)) * rectCentral l ^ 2 :=
        mul_le_mul_of_nonneg_right hls' (sq_nonneg _)
      _ = _ := by ring
  have hlin := (sq_le_sq₀ (rectCentralNonneg s)
    (mul_nonneg (Real.sqrt_nonneg _) (rectCentralNonneg l))).mp hsq
  have hd : (2 : ℝ) ^ n = (2 : ℝ) ^ l * (2 : ℝ) ^ (n / 2) := by
    rw [← pow_add, ← hnl]
  have hnorm : rectDensity l ≤ Real.sqrt 2 * rectDensity n := by
    rw [rectDensityCentral l, rectDensityCentral n, hl]
    exact hlin
  change (2 : ℝ) ^ (n / 2) * (l.choose (l / 2) : ℝ) ≤ _
  calc
    (2 : ℝ) ^ (n / 2) * (l.choose (l / 2) : ℝ) = rectDensity l * (2 : ℝ) ^ n := by
      rw [rectDensity, hd]
      field_simp
      <;> ring
    _ ≤ (Real.sqrt 2 * rectDensity n) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by
      rw [rectDensity]
      field_simp <;> ring

/-- The unrepeated label family meets the sharp upper inequality. -/
theorem rectBalancedOrbitBound (n : ℕ) :
    (2 : ℝ) ^ (n / 2) * (Fintype.card (RectLabel (n / 2) (n % 2)) : ℝ) ≤
      Real.sqrt 2 * (rectMinHit (n / 2) (n % 2) : ℝ) * (n.factorial : ℝ) := by
  let m := n / 2
  let l := n / 2 + n % 2
  have hn : l + m = n := by dsimp [l, m]; omega
  have hf := Nat.add_choose_mul_factorial_mul_factorial l m
  rw [hn] at hf
  have hf' : (n.choose m : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hf
  have hr := rectBalancedChooseRatio n
  change (2 : ℝ) ^ m * (l.choose (l / 2) : ℝ) ≤ Real.sqrt 2 * (n.choose m : ℝ) at hr
  rw [rectLabelMinHitIdentity]
  push_cast
  change (2 : ℝ) ^ m * ((rectMinHit m (n % 2) : ℝ) *
      ((l.factorial : ℝ) * (m.factorial : ℝ) * (l.choose (l / 2) : ℝ))) ≤ _
  calc
    _ = ((2 : ℝ) ^ m * (l.choose (l / 2) : ℝ)) *
        ((rectMinHit m (n % 2) : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ)) := by ring
    _ ≤ (Real.sqrt 2 * (n.choose m : ℝ)) *
        ((rectMinHit m (n % 2) : ℝ) * (l.factorial : ℝ) * (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by rw [← hf']; ring

/-- Each label is repeated `M/L` times, and the residual `M % L`
labels are copies of the identity label. -/
abbrev RectRepeated (m e M : ℕ) :=
  (Fin (M / Fintype.card (RectLabel m e)) × RectLabel m e) ⊕
    Fin (M % Fintype.card (RectLabel m e))

def rectRepeatedLabel {m e M : ℕ} : RectRepeated m e M → RectLabel m e
  | .inl a => a.2
  | .inr _ => (Equiv.refl _, ⟨Equiv.refl _, fun _ => rfl⟩)

theorem rectRepeatedCard (m e M : ℕ) : Fintype.card (RectRepeated m e M) = M := by
  simp only [RectRepeated, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.div_add_mod' _ _

theorem rectRepeatedHitLe {m e M : ℕ} (σ : Equiv.Perm (RectVertex m e)) :
    (M / Fintype.card (RectLabel m e)) * rectMinHit m e ≤
      Fintype.card {v : RectRepeated m e M // ∃ x, rectCube (rectRepeatedLabel v) x = σ} := by
  let q := M / Fintype.card (RectLabel m e)
  let f : Fin q × RectHit σ →
      {v : RectRepeated m e M // ∃ x, rectCube (rectRepeatedLabel v) x = σ} :=
    fun a => ⟨.inl (a.1, a.2.1), a.2.2⟩
  have hfin : Function.Injective f := by
    intro a b h
    have h' : (Sum.inl (a.1, a.2.1) : RectRepeated m e M) =
        .inl (b.1, b.2.1) := congrArg Subtype.val h
    have hp := Sum.inl.inj h'
    exact Prod.ext (congrArg (fun p : Fin q × RectLabel m e => p.1) hp)
      (Subtype.ext (congrArg (fun p : Fin q × RectLabel m e => p.2) hp))
  have hc := Fintype.card_le_of_injective f hfin
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  exact (Nat.mul_le_mul_left q (rectMinHitLe σ)).trans hc

theorem rectRepeatedFinHitLe {n M : ℕ} (σ : Equiv.Perm (Fin n)) :
    (M / Fintype.card (RectLabel (n / 2) (n % 2))) * rectMinHit (n / 2) (n % 2) ≤
      Fintype.card {v : RectRepeated (n / 2) (n % 2) M //
        ∃ x, rectFinCube n (rectRepeatedLabel v) x = σ} := by
  let F := rectFinEquiv n
  let τ := (F.symm.trans σ).trans F
  have hh (v : RectRepeated (n / 2) (n % 2) M) :
      (∃ x, rectCube (rectRepeatedLabel v) x = τ) ↔
        ∃ x, rectFinCube n (rectRepeatedLabel v) x = σ := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, Equiv.ext fun z => ?_⟩
      change F.symm (rectCube (rectRepeatedLabel v) x (F z)) = σ z
      rw [hx]
      simp only [τ, Equiv.trans_apply, Equiv.symm_apply_apply]
    · rintro ⟨x, hx⟩
      refine ⟨x, Equiv.ext fun z => ?_⟩
      apply F.symm.injective
      have hz := congrArg (fun π : Equiv.Perm (Fin n) => π (F.symm z)) hx
      simpa only [rectFinCube, F, τ, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply] using hz
  rw [← Fintype.card_congr (Equiv.subtypeEquivRight hh)]
  exact rectRepeatedHitLe τ

/-- A large binary label space loses arbitrarily little to integer rounding. -/
theorem rectExistsRounded (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < (2 ^ d : ℕ) / Fintype.card (RectLabel (n / 2) (n % 2)) ∧
      (2 : ℝ) ^ (n / 2 + d) ≤ (Real.sqrt 2 + ε) *
        (((2 ^ d : ℕ) / Fintype.card (RectLabel (n / 2) (n % 2)) *
          rectMinHit (n / 2) (n % 2) : ℕ) : ℝ) * (n.factorial : ℝ) := by
  let L := Fintype.card (RectLabel (n / 2) (n % 2))
  let H := rectMinHit (n / 2) (n % 2)
  have hL : 0 < L := by
    dsimp [L]
    rw [rectLabelCard]
    positivity
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨B, hB⟩ := exists_nat_gt (Real.sqrt 2 / ε)
  have hB' : Real.sqrt 2 < ε * (B : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hB
  let d := (B + 1) * L
  let T := (2 : ℕ) ^ d
  let q := T / L
  let r := T % L
  have hq : B + 1 ≤ q :=
    (Nat.le_div_iff_mul_le hL).mpr (show d < 2 ^ d from Nat.lt_two_pow_self).le
  have hqpos : 0 < q := by omega
  have hBq : (B : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show B ≤ q by omega)
  have hBq' : Real.sqrt 2 ≤ ε * (q : ℝ) :=
    hB'.le.trans (mul_le_mul_of_nonneg_left hBq hε.le)
  have hrt : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.mod_lt T hL).le
  have hTL : (T : ℝ) = (q : ℝ) * (L : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' T L).symm
  have hSlack : Real.sqrt 2 * (r : ℝ) ≤ ε * (q : ℝ) * (L : ℝ) :=
    (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hBq' hL'.le)
  have hscale : Real.sqrt 2 * (T : ℝ) ≤ (Real.sqrt 2 + ε) * ((q : ℝ) * (L : ℝ)) := by
    rw [hTL]
    calc
      _ = Real.sqrt 2 * ((q : ℝ) * (L : ℝ)) + Real.sqrt 2 * (r : ℝ) := by ring
      _ ≤ Real.sqrt 2 * ((q : ℝ) * (L : ℝ)) + ε * (q : ℝ) * (L : ℝ) :=
        by exact add_le_add (le_refl _) hSlack
      _ = _ := by ring
  have hT : (T : ℝ) = (2 : ℝ) ^ d := by simp [T]
  refine ⟨d, hqpos, ?_⟩
  rw [pow_add, ← hT]
  push_cast
  change (2 : ℝ) ^ (n / 2) * (T : ℝ) ≤
    (Real.sqrt 2 + ε) * ((q : ℝ) * (H : ℝ)) * (n.factorial : ℝ)
  apply le_of_mul_le_mul_right _ hL'
  calc
    ((2 : ℝ) ^ (n / 2) * (T : ℝ)) * (L : ℝ) =
        ((2 : ℝ) ^ (n / 2) * (L : ℝ)) * (T : ℝ) := by ring
    _ ≤ (Real.sqrt 2 * (H : ℝ) * (n.factorial : ℝ)) * (T : ℝ) :=
      mul_le_mul_of_nonneg_right (rectBalancedOrbitBound n) (by positivity)
    _ = (Real.sqrt 2 * (T : ℝ)) * ((H : ℝ) * (n.factorial : ℝ)) := by ring
    _ ≤ ((Real.sqrt 2 + ε) * ((q : ℝ) * (L : ℝ))) * ((H : ℝ) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring

end Rectangular

open Classical

section HostConstruction

-- The conditional weighted-cover gadget and its weight proof are adapted from
-- lean/PEqualNP/Outside/L_pcx_480.lean at 66322889c68112863b09ebdeaa7c84b86e46c9a8.
-- Unlike that construction, the signs and the port roles are inputs, and a
-- constant-one port can have either sign. No cube generation is needed here.

-- A port with some variable uses the common sign table. A port with no
-- variable reads its fixed truth value, independently of its sign.
abbrev HostCube (n : Nat) :=
  (Fin n → Fin n → Option (Fin (n / 2))) × (Fin n → Fin n → Bool)

def hostReads {n : Nat} (sign : Fin n → Fin n → Bool) (C : HostCube n)
    (bits : Fin (n / 2) → Bool) (i j : Fin n) : Prop :=
  match C.1 i j with
  | none => C.2 i j = true
  | some m => bits m = sign i j

private abbrev CellRole (k : Nat) := Bool ⊕ (Bool × Fin k)

private abbrev CellRole.fixed1 {k : Nat} : CellRole k := Sum.inl true
private abbrev CellRole.fixed0 {k : Nat} : CellRole k := Sum.inl false
private abbrev CellRole.diagTrue {k : Nat} (m : Fin k) : CellRole k := Sum.inr (true, m)
private abbrev CellRole.diagFalse {k : Nat} (m : Fin k) : CellRole k := Sum.inr (false, m)

private def cellRole {n : Nat} (sign : Fin n → Fin n → Bool) (C : HostCube n)
    (i j : Fin n) : CellRole (n / 2) :=
  match C.1 i j with
  | none => Sum.inl (C.2 i j)
  | some m => Sum.inr (sign i j, m)

private lemma cellRole_spec {n : Nat} (sign : Fin n → Fin n → Bool) (C : HostCube n)
    (bits : Fin (n / 2) → Bool) (i j : Fin n) :
    (cellRole sign C i j = CellRole.fixed1 → hostReads sign C bits i j) ∧
    (cellRole sign C i j = CellRole.fixed0 → ¬ hostReads sign C bits i j) ∧
    (∀ m, cellRole sign C i j = CellRole.diagTrue m →
      sign i j = true ∧ (hostReads sign C bits i j ↔ bits m = true)) ∧
    (∀ m, cellRole sign C i j = CellRole.diagFalse m →
      sign i j = false ∧ (hostReads sign C bits i j ↔ bits m = false)) := by
  cases hv : C.1 i j with
  | none => cases hf : C.2 i j <;> simp [cellRole, hostReads, CellRole.fixed1, CellRole.fixed0, CellRole.diagTrue, CellRole.diagFalse, hv, hf]
  | some k => cases hs : sign i j <;> simp [cellRole, hostReads, CellRole.fixed1, CellRole.fixed0, CellRole.diagTrue, CellRole.diagFalse, hv, hs]

private abbrev Vert (n d : Nat) :=
  (Fin n × Fin n × Bool) ⊕
  (Fin d) ⊕ (Fin d) ⊕ (Fin d) ⊕
  (Fin (n / 2)) ⊕ (Fin (n / 2)) ⊕
  (Finset (Fin d)) ⊕ (Finset (Fin d)) ⊕
  (Finset (Fin d) × Fin (n / 2)) ⊕ (Finset (Fin d) × Fin (n / 2))

private def vPort {n d : Nat} (i j : Fin n) (pol : Bool) : Vert n d := Sum.inl (i, j, pol)
private def vSel {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inl t)
private def vNegL {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inr (Sum.inl t))
private def vNegR {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
private def vBitU {n d : Nat} (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))
private def vBitV {n d : Nat} (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))))
private def vGR {n d : Nat} (A : Finset (Fin d)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A))))))
private def vGL {n d : Nat} (A : Finset (Fin d)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A)))))))
private def vHR {n d : Nat} (A : Finset (Fin d)) (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, m)))))))))
private def vHL {n d : Nat} (A : Finset (Fin d)) (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A, m)))))))))

private def isDVert {n d : Nat} : Vert n d → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

private def isSVert {n d : Nat} (sign : Fin n → Fin n → Bool) : Vert n d → Bool
  | Sum.inl (i, j, pol) => if pol then sign i j else !sign i j
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (Sum.inl _)) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))))) => true

private def wBig (n d : Nat) : Nat :=
  2 ^ d * (2 + 2 * (n / 2)) + 1

private def wVert {n d : Nat} : Vert n d → Nat
  | Sum.inl _ => wBig n d
  | Sum.inr (Sum.inl _) => 2 * wBig n d
  | Sum.inr (Sum.inr (Sum.inl _)) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => wBig n d
  | _ => 1

private def dirEdge {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (u v : Vert n d) : Prop :=
  (∃ i j, u = vPort i j true ∧ v = vPort i j false) ∨
  (∃ t, u = vSel t ∧ (v = vNegL t ∨ v = vNegR t)) ∨
  (∃ m, u = vBitU m ∧ v = vBitV m) ∨
  (∃ A, u = vGR A ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegL t) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.fixed1 ∧ sign i j = true ∧ v = vPort i j true) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.fixed0 ∧ sign i j = false ∧ v = vPort i j false))) ∨
  (∃ A, u = vGL A ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegR t) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.fixed0 ∧ sign i j = true ∧ v = vPort i j false) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.fixed1 ∧ sign i j = false ∧ v = vPort i j true))) ∨
  (∃ A m, u = vHR A m ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegL t) ∨
    v = vBitU m ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.diagTrue m ∧ v = vPort i j true) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.diagFalse m ∧ v = vPort i j false))) ∨
  (∃ A m, u = vHL A m ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegR t) ∨
    v = vBitV m ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.diagTrue m ∧ v = vPort i j false) ∨
    (∃ i j, cellRole sign (assign A) i j = CellRole.diagFalse m ∧ v = vPort i j true)))

private lemma dirEdge_bip {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    {u v : Vert n d} (h : dirEdge sign assign u v) (hu : isDVert u = false) (hv : isDVert v = false) :
    isSVert sign u ≠ isSVert sign v := by
  let b0 : Fin (n / 2) → Bool := fun _ => false
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨t, rfl, rfl | rfl⟩ | ⟨m, rfl, rfl⟩ |
    ⟨A, rfl, h⟩ | ⟨A, rfl, h⟩ | ⟨A, m, rfl, h⟩ | ⟨A, m, rfl, h⟩
  · simp [vPort, isSVert]
  · simp [vSel, isDVert] at hu
  · simp [vSel, isDVert] at hu
  · simp [vBitU, vBitV, isSVert]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨i, j, _, hin, rfl⟩ | ⟨i, j, _, hin, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vGR, vNegL, isSVert]
    · simp [vGR, vPort, isSVert, hin]
    · simp [vGR, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨i, j, _, hin, rfl⟩ | ⟨i, j, _, hin, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vGL, vNegR, isSVert]
    · simp [vGL, vPort, isSVert, hin]
    · simp [vGL, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vHR, vNegL, isSVert]
    · simp [vHR, vBitU, isSVert]
    · have hin := ((cellRole_spec sign (assign A) b0 i j).2.2.1 m hr).1
      simp [vHR, vPort, isSVert, hin]
    · have hin := ((cellRole_spec sign (assign A) b0 i j).2.2.2 m hr).1
      simp [vHR, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vHL, vNegR, isSVert]
    · simp [vHL, vBitV, isSVert]
    · have hin := ((cellRole_spec sign (assign A) b0 i j).2.2.1 m hr).1
      simp [vHL, vPort, isSVert, hin]
    · have hin := ((cellRole_spec sign (assign A) b0 i j).2.2.2 m hr).1
      simp [vHL, vPort, isSVert, hin]

private lemma dirEdge_ne {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    {u v : Vert n d} (h : dirEdge sign assign u v) : u ≠ v := by
  by_cases hu : isDVert u = false
  · by_cases hv : isDVert v = false
    · intro heq; subst heq; exact dirEdge_bip sign assign h hu hv rfl
    · intro heq; subst heq; exact hv hu
  · intro heq; subst heq
    rcases h with ⟨_, _, h1, _⟩ | ⟨t, h1, h2 | h2⟩ | ⟨_, h1, _⟩ |
      ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · simp [h1, vPort, isDVert] at hu
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · simp [h1, vBitU, isDVert] at hu
    · simp [h1, vGR, isDVert] at hu
    · simp [h1, vGL, isDVert] at hu
    · simp [h1, vHR, isDVert] at hu
    · simp [h1, vHL, isDVert] at hu

section HostProofs

open Classical

private lemma sum_vert_decomp {n d : Nat} (C : Finset (Vert n d)) :
    C.sum wVert =
      (∑ ij : Fin n × Fin n,
        ((if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
         (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0))) +
      (∑ t : Fin d,
        ((if vSel t ∈ C then 2 * wBig n d else 0) +
         (if vNegL t ∈ C then wBig n d else 0) +
         (if vNegR t ∈ C then wBig n d else 0))) +
      (∑ m : Fin (n / 2),
        ((if vBitU m ∈ C then wBig n d else 0) +
         (if vBitV m ∈ C then wBig n d else 0))) +
      (∑ A : Finset (Fin d),
        ((if vGR A ∈ C then 1 else 0) + (if vGL A ∈ C then 1 else 0))) +
      (∑ A : Finset (Fin d), ∑ m : Fin (n / 2),
        ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0))) := by
  have h1 : C.sum wVert = ∑ v : Vert n d, if v ∈ C then wVert v else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [h1]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    vPort, vSel, vNegL, vNegR, vBitU, vBitV, vGR, vGL, vHR, vHL, wVert,
    Finset.sum_add_distrib, add_assoc]
  convert rfl <;> exact if_congr Iff.rfl rfl rfl

private def covV {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (C : Finset (Vert n d)) : Prop :=
  ∀ u v, dirEdge sign assign u v → u ∈ C ∨ v ∈ C

private def minWeight (n d : Nat) : Nat :=
  (n * n + 2 * d + n / 2) * wBig n d + (2 ^ d * (2 + 2 * (n / 2)) - (2 + n / 2))

private noncomputable def mkC {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) : Finset (Vert n d) :=
  Finset.univ.filter (fun v : Vert n d =>
    match v with
    | Sum.inl (i, j, pol) => if pol then hostReads sign (assign A) b i j else ¬ hostReads sign (assign A) b i j
    | Sum.inr (Sum.inl t) => t ∈ A
    | Sum.inr (Sum.inr (Sum.inl t)) => t ∉ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => t ∉ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))) => b m = true
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))) => b m = false
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A0)))))) => A0 ≠ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A0))))))) => A0 ≠ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A0, m))))))))) =>
        A0 ≠ A ∨ b m = false
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A0, m))))))))) =>
        A0 ≠ A ∨ b m = true)

private lemma mkC_cov {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) :
    covV sign assign (mkC sign assign A b) := by
  intro u v huv
  rcases huv with ⟨i, j, rfl, rfl⟩ | ⟨t, rfl, rfl | rfl⟩ | ⟨m, rfl, rfl⟩ |
    ⟨A0, rfl, h⟩ | ⟨A0, rfl, h⟩ | ⟨A0, m, rfl, h⟩ | ⟨A0, m, rfl, h⟩
  · simp [mkC, vPort]; tauto
  · simp [mkC, vSel, vNegL]; tauto
  · simp [mkC, vSel, vNegR]; tauto
  · simp [mkC, vBitU, vBitV]
  · by_cases hA : A0 = A
    · subst hA; right
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨i, j, hr, _, rfl⟩ | ⟨i, j, hr, _, rfl⟩
      · simp [mkC, vSel, ht]
      · simp [mkC, vNegL, ht]
      · simp [mkC, vPort, (cellRole_spec sign (assign A0) b i j).1 hr]
      · simp [mkC, vPort, (cellRole_spec sign (assign A0) b i j).2.1 hr]
    · left; simp [mkC, vGR, hA]
  · by_cases hA : A0 = A
    · subst hA; right
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨i, j, hr, _, rfl⟩ | ⟨i, j, hr, _, rfl⟩
      · simp [mkC, vSel, ht]
      · simp [mkC, vNegR, ht]
      · simp [mkC, vPort, (cellRole_spec sign (assign A0) b i j).2.1 hr]
      · simp [mkC, vPort, (cellRole_spec sign (assign A0) b i j).1 hr]
    · left; simp [mkC, vGL, hA]
  · by_cases hA : A0 = A
    · subst hA
      cases hbm : b m with
      | false => left; simp [mkC, vHR, hbm]
      | true =>
        right
        rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
        · simp [mkC, vSel, ht]
        · simp [mkC, vNegL, ht]
        · simp [mkC, vBitU, hbm]
        · simp [mkC, vPort, ((cellRole_spec sign (assign A0) b i j).2.2.1 m hr).2, hbm]
        · simp [mkC, vPort, ((cellRole_spec sign (assign A0) b i j).2.2.2 m hr).2, hbm]
    · left; simp [mkC, vHR, hA]
  · by_cases hA : A0 = A
    · subst hA
      cases hbm : b m with
      | true => left; simp [mkC, vHL, hbm]
      | false =>
        right
        rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
        · simp [mkC, vSel, ht]
        · simp [mkC, vNegR, ht]
        · simp [mkC, vBitV, hbm]
        · simp [mkC, vPort, ((cellRole_spec sign (assign A0) b i j).2.2.1 m hr).2, hbm]
        · simp [mkC, vPort, ((cellRole_spec sign (assign A0) b i j).2.2.2 m hr).2, hbm]
    · left; simp [mkC, vHL, hA]

private lemma mkC_sum {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) :
    (mkC sign assign A b).sum wVert = minWeight n d := by
  let k := n / 2
  let W := wBig n d
  rw [sum_vert_decomp]
  have hp : (∑ ij : Fin n × Fin n,
      ((if vPort ij.1 ij.2 true ∈ mkC sign assign A b then W else 0) +
       (if vPort ij.1 ij.2 false ∈ mkC sign assign A b then W else 0))) = n * n * W := by
    have h1 : ∀ ij : Fin n × Fin n,
        (if vPort ij.1 ij.2 true ∈ mkC sign assign A b then W else 0) +
        (if vPort ij.1 ij.2 false ∈ mkC sign assign A b then W else 0) = W := by
      intro ij; simp only [mkC, vPort, Finset.mem_filter, Finset.mem_univ, true_and, ite_true,
        Bool.false_eq_true, ite_false]
      by_cases h : hostReads sign (assign A) b ij.1 ij.2 <;> simp [h]
    simp [h1, Finset.sum_const]
  have hs : (∑ t : Fin d,
      ((if vSel t ∈ mkC sign assign A b then 2 * W else 0) +
       (if vNegL t ∈ mkC sign assign A b then W else 0) +
       (if vNegR t ∈ mkC sign assign A b then W else 0))) = 2 * d * W := by
    have h1 : ∀ t : Fin d,
        (if vSel t ∈ mkC sign assign A b then 2 * W else 0) +
        (if vNegL t ∈ mkC sign assign A b then W else 0) +
        (if vNegR t ∈ mkC sign assign A b then W else 0) = 2 * W := by
      intro t; simp only [mkC, vSel, vNegL, vNegR, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : t ∈ A <;> simp [h] <;> ring
    simp [h1, Finset.sum_const]; ring
  have hb : (∑ m : Fin k,
      ((if vBitU m ∈ mkC sign assign A b then W else 0) +
       (if vBitV m ∈ mkC sign assign A b then W else 0))) = k * W := by
    have h1 : ∀ m : Fin k,
        (if vBitU m ∈ mkC sign assign A b then W else 0) +
        (if vBitV m ∈ mkC sign assign A b then W else 0) = W := by
      intro m; simp only [mkC, vBitU, vBitV, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b m <;> simp
    simp [h1, Finset.sum_const]
  have hg : (∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ mkC sign assign A b then 1 else 0) +
       (if vGL A0 ∈ mkC sign assign A b then 1 else 0))) = 2 * 2 ^ d - 2 := by
    have h1 : ∀ A0 : Finset (Fin d),
        (if vGR A0 ∈ mkC sign assign A b then 1 else 0) +
        (if vGL A0 ∈ mkC sign assign A b then 1 else 0) = if A0 = A then 0 else 2 := by
      intro A0; simp only [mkC, vGR, vGL, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : A0 = A <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hc : (Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A)).card = 2 ^ d - 1 := by
      have : Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A) = Finset.univ.erase A := by
        ext A0; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ]
      simp
    rw [hc]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hh : (∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ mkC sign assign A b then 1 else 0) +
       (if vHL A0 m ∈ mkC sign assign A b then 1 else 0))) = 2 * k * 2 ^ d - k := by
    have h1 : ∀ A0 : Finset (Fin d),
        (∑ m : Fin k, ((if vHR A0 m ∈ mkC sign assign A b then 1 else 0) +
                       (if vHL A0 m ∈ mkC sign assign A b then 1 else 0))) =
        if A0 = A then k else 2 * k := by
      intro A0
      by_cases h : A0 = A
      · subst h
        have h2 : ∀ m : Fin k,
            (if vHR A0 m ∈ mkC sign assign A0 b then 1 else 0) +
            (if vHL A0 m ∈ mkC sign assign A0 b then 1 else 0) = 1 := by
          intro m; simp only [mkC, vHR, vHL, Finset.mem_filter, Finset.mem_univ, true_and]
          cases b m <;> simp
        simp [h2]
      · have h2 : ∀ m : Fin k,
            (if vHR A0 m ∈ mkC sign assign A b then 1 else 0) +
            (if vHL A0 m ∈ mkC sign assign A b then 1 else 0) = 2 := by
          intro m; simp [mkC, vHR, vHL, h]
        simp [h, h2]; ring
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc1 : (Finset.univ.filter (fun A0 : Finset (Fin d) => A0 = A)).card = 1 := by
      rw [Finset.filter_eq']; simp
    have hc2 : (Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A)).card = 2 ^ d - 1 := by
      have : Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A) = Finset.univ.erase A := by
        ext A0; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ]
      simp
    rw [hc1, hc2]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have : 2 * k * 2 ^ d = 2 * k + (2 ^ d - 1) * (2 * k) := by
      calc 2 * k * 2 ^ d = 2 * k * (1 + (2 ^ d - 1)) := by congr 1; omega
        _ = 2 * k + (2 ^ d - 1) * (2 * k) := by ring
    omega
  change (∑ ij : Fin n × Fin n,
      ((if vPort ij.1 ij.2 true ∈ mkC sign assign A b then W else 0) +
       (if vPort ij.1 ij.2 false ∈ mkC sign assign A b then W else 0))) +
    (∑ t : Fin d,
      ((if vSel t ∈ mkC sign assign A b then 2 * W else 0) +
       (if vNegL t ∈ mkC sign assign A b then W else 0) +
       (if vNegR t ∈ mkC sign assign A b then W else 0))) +
    (∑ m : Fin k,
      ((if vBitU m ∈ mkC sign assign A b then W else 0) +
       (if vBitV m ∈ mkC sign assign A b then W else 0))) +
    (∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ mkC sign assign A b then 1 else 0) +
       (if vGL A0 ∈ mkC sign assign A b then 1 else 0))) +
    (∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ mkC sign assign A b then 1 else 0) +
       (if vHL A0 m ∈ mkC sign assign A b then 1 else 0))) =
    (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k))
  rw [hp, hs, hb, hg, hh]
  have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ≤ 2 * 2 ^ d := by omega
  have h2kd : k ≤ 2 * k * 2 ^ d := by nlinarith
  have hLt : 2 ^ d * (2 + 2 * k) = 2 * 2 ^ d + 2 * k * 2 ^ d := by ring
  have hW_eq : (n * n + 2 * d + k) * W = n * n * W + 2 * d * W + k * W := by ring
  omega

private lemma cov_lb_tight {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (C : Finset (Vert n d)) (hC : covV sign assign C)
    (hP_eq : ∀ ij : Fin n × Fin n,
      (if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
      (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0) = wBig n d)
    (hS_eq : ∀ t : Fin d,
      (if vSel t ∈ C then 2 * wBig n d else 0) +
      (if vNegL t ∈ C then wBig n d else 0) +
      (if vNegR t ∈ C then wBig n d else 0) = 2 * wBig n d)
    (hB_eq : ∀ m : Fin (n / 2),
      (if vBitU m ∈ C then wBig n d else 0) +
      (if vBitV m ∈ C then wBig n d else 0) = wBig n d) :
    minWeight n d ≤ C.sum wVert ∧
    (C.sum wVert ≤ minWeight n d → ∃ (A : Finset (Fin d)) (b : Fin (n / 2) → Bool),
      (∀ t, vSel t ∈ C ↔ t ∈ A) ∧
      ∀ i j : Fin n, vPort i j true ∈ C ↔ hostReads sign (assign A) b i j) := by
  let k := n / 2
  let W := wBig n d
  have hWpos : 0 < W := by dsimp only [W, wBig]; omega
  let A : Finset (Fin d) := Finset.univ.filter (fun t => vSel t ∈ C)
  let b : Fin k → Bool := fun m => decide (vBitU m ∈ C)
  have hport_xor : ∀ i j, vPort i j false ∈ C ↔ vPort i j true ∉ C := by
    intro i j
    have hpe := hP_eq (i, j)
    by_cases h1 : vPort i j true ∈ C <;> by_cases h2 : vPort i j false ∈ C <;>
      simp only [h1, h2, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hpe ⊢ <;> omega
  have hnegL_iff : ∀ t : Fin d, vNegL t ∈ C ↔ t ∉ A := by
    intro t
    have hse := hS_eq t
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
      simp only [h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hse ⊢ <;> omega
  have hnegR_iff : ∀ t : Fin d, vNegR t ∈ C ↔ t ∉ A := by
    intro t
    have hse := hS_eq t
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
      simp only [h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hse ⊢ <;> omega
  have hbitV_iff : ∀ m : Fin k, vBitV m ∈ C ↔ b m = false := by
    intro m
    have hbe := hB_eq m
    simp only [b, decide_eq_false_iff_not]
    by_cases h1 : vBitU m ∈ C <;> by_cases h2 : vBitV m ∈ C <;>
      simp only [h1, h2, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hbe ⊢ <;> omega
  have hA0_ne : ∀ A0 : Finset (Fin d), A0 ≠ A →
      vGR A0 ∈ C ∧ vGL A0 ∈ C ∧ ∀ m : Fin k, vHR A0 m ∈ C ∧ vHL A0 m ∈ C := by
    intro A0 hne
    have hex : (∃ t ∈ A0, t ∉ A) ∨ (∃ t ∈ A, t ∉ A0) := by
      by_contra hall
      apply hne
      apply Finset.Subset.antisymm
      · intro t ht; by_contra hnA; exact hall (Or.inl ⟨t, ht, hnA⟩)
      · intro t ht; by_contra hnA0; exact hall (Or.inr ⟨t, ht, hnA0⟩)
    rcases hex with ⟨t, htA0, hntA⟩ | ⟨t, htA, hntA0⟩
    · have hnsel : vSel t ∉ C := by simpa [A, Finset.mem_filter] using hntA
      refine ⟨(hC (vGR A0) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))).resolve_right hnsel,
        (hC (vGL A0) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inl ⟨t, htA0, rfl⟩⟩)))))).resolve_right hnsel,
        fun m => ⟨(hC (vHR A0 m) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, m, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))))).resolve_right hnsel,
          (hC (vHL A0 m) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A0, m, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))))).resolve_right hnsel⟩⟩
    · have hnL : vNegL t ∉ C := by rw [hnegL_iff]; simp [htA]
      have hnR : vNegR t ∉ C := by rw [hnegR_iff]; simp [htA]
      refine ⟨(hC (vGR A0) (vNegL t) (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))).resolve_right hnL,
        (hC (vGL A0) (vNegR t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩)))))).resolve_right hnR,
        fun m => ⟨(hC (vHR A0 m) (vNegL t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, m, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))))).resolve_right hnL,
          (hC (vHL A0 m) (vNegR t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A0, m, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))))).resolve_right hnR⟩⟩
  have hAm_ge : ∀ m : Fin k,
      1 ≤ (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) := by
    intro m
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      simp [hHL]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      simp [hHR]
  have hrestG : ∑ A0 ∈ Finset.univ.erase A,
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) = 2 * 2 ^ d - 2 := by
    have h1 : ∀ A0 ∈ Finset.univ.erase A,
        (if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0) = 2 := by
      intro A0 hA0
      have := hA0_ne A0 (Finset.mem_erase.1 hA0).1
      simp [this.1, this.2.1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    simp only [Fintype.card_finset, Fintype.card_fin, smul_eq_mul]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hrestH : ∑ A0 ∈ Finset.univ.erase A, ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) =
      (2 ^ d - 1) * (2 * k) := by
    have h1 : ∀ A0 ∈ Finset.univ.erase A,
        (∑ m : Fin k, ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0))) = 2 * k := by
      intro A0 hA0
      have hne := (hA0_ne A0 (Finset.mem_erase.1 hA0).1).2.2
      have h2 : ∀ m : Fin k,
          (if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0) = 2 := by
        intro m; simp [(hne m).1, (hne m).2]
      simp [h2]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    simp [Fintype.card_finset, Fintype.card_fin]
  have hg_ge : 2 * 2 ^ d - 2 ≤ ∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG]; omega
  have hA_term : k ≤ ∑ m : Fin k,
      ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0)) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hAm_ge m)
    simpa using this
  have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2k_eq : 2 * k * 2 ^ d = 2 * k + (2 ^ d - 1) * (2 * k) := by
    calc 2 * k * 2 ^ d = 2 * k * (1 + (2 ^ d - 1)) := by congr 1; omega
      _ = 2 * k + (2 ^ d - 1) * (2 * k) := by ring
  have hh_ge : 2 * k * 2 ^ d - k ≤ ∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestH]; omega
  have hCsum : C.sum wVert = (n * n + 2 * d + k) * W +
      (∑ A0 : Finset (Fin d), ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0))) +
      (∑ A0 : Finset (Fin d), ∑ m : Fin k, ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0))) := by
    rw [sum_vert_decomp]
    have h1 : (∑ ij : Fin n × Fin n,
        ((if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
         (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0))) = n * n * W := by
      simp only [hP_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]; rfl
    have h2 : (∑ t : Fin d,
        ((if vSel t ∈ C then 2 * wBig n d else 0) +
         (if vNegL t ∈ C then wBig n d else 0) +
         (if vNegR t ∈ C then wBig n d else 0))) = 2 * d * W := by
      simp only [hS_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [W]; ring
    have h3 : (∑ m : Fin (n / 2),
        ((if vBitU m ∈ C then wBig n d else 0) +
         (if vBitV m ∈ C then wBig n d else 0))) = k * W := by
      simp only [hB_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
    rw [h1, h2, h3]
    ring
  have h2d : 2 ≤ 2 * 2 ^ d := by omega
  have h2kd : k ≤ 2 * k * 2 ^ d := by nlinarith
  have hLt : 2 ^ d * (2 + 2 * k) = 2 * 2 ^ d + 2 * k * 2 ^ d := by ring
  have hmin_eq : minWeight n d = (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k)) := rfl
  refine ⟨by rw [hmin_eq]; omega, ?_⟩
  intro hCle
  have hg_eq : ∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) = 2 * 2 ^ d - 2 := by
    rw [hmin_eq] at hCle; omega
  have hh_eq : ∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) = 2 * k * 2 ^ d - k := by
    rw [hmin_eq] at hCle; omega
  have hGR_out : vGR A ∉ C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG] at hg_eq
    intro hmem; simp [hmem] at hg_eq
  have hGL_out : vGL A ∉ C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG] at hg_eq
    intro hmem; simp [hmem] at hg_eq
  have hHm_out : ∀ m : Fin k,
      (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) = 1 := by
    have hA_eq : ∑ m : Fin k,
        ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0)) = k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestH] at hh_eq; omega
    intro m
    by_contra hne
    have hgt : 2 ≤ (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) := by
      have := hAm_ge m; omega
    have h1 := Finset.sum_le_sum (s := Finset.univ.erase m) (fun x _ => hAm_ge x)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hA_eq
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ m))
    omega
  refine ⟨A, b, fun t => by simp [A], fun i j => ?_⟩
  have hspec := cellRole_spec sign (assign A) b i j
  rcases hr : cellRole sign (assign A) i j with p | ⟨p, m⟩ <;> cases p
  · have h0 := hspec.2.1 hr
    have hpf : vPort i j false ∈ C := by
      cases hin : sign i j with
      | false =>
        exact (hC (vGR A) (vPort i j false)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inr ⟨i, j, hr, hin, rfl⟩))⟩))))).resolve_left hGR_out
      | true =>
        exact (hC (vGL A) (vPort i j false)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inl ⟨i, j, hr, hin, rfl⟩))⟩)))))).resolve_left hGL_out
    have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
    simp [h0, hnp]
  · have h1 := hspec.1 hr
    have hp : vPort i j true ∈ C := by
      cases hin : sign i j with
      | false =>
        exact (hC (vGL A) (vPort i j true)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inr ⟨i, j, hr, hin, rfl⟩))⟩)))))).resolve_left hGL_out
      | true =>
        exact (hC (vGR A) (vPort i j true)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inl ⟨i, j, hr, hin, rfl⟩))⟩))))).resolve_left hGR_out
    simp [h1, hp]
  · have hd := (hspec.2.2.2 m hr).2
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL_in : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      have hHR_out : vHR A m ∉ C := by
        have := hHm_out m; simp [hHL_in] at this; exact this
      have hpf := (hC (vHR A m) (vPort i j false)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHR_out
      have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
      simp [hd, hbm, hnp]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR_in : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      have hHL_out : vHL A m ∉ C := by
        have := hHm_out m; simp [hHR_in] at this; exact this
      have hp := (hC (vHL A m) (vPort i j true)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHL_out
      simp [hd, hbm, hp]
  · have hd := (hspec.2.2.1 m hr).2
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL_in : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      have hHR_out : vHR A m ∉ C := by
        have := hHm_out m; simp [hHL_in] at this; exact this
      have hp := (hC (vHR A m) (vPort i j true)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHR_out
      simp [hd, hbm, hp]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR_in : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      have hHL_out : vHL A m ∉ C := by
        have := hHm_out m; simp [hHR_in] at this; exact this
      have hpf := (hC (vHL A m) (vPort i j false)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHL_out
      have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
      simp [hd, hbm, hnp]


private lemma cov_lb {n d : Nat} (sign : Fin n → Fin n → Bool) (assign : Finset (Fin d) → HostCube n)
    (C : Finset (Vert n d)) (hC : covV sign assign C) :
    minWeight n d ≤ C.sum wVert ∧
    (C.sum wVert ≤ minWeight n d → ∃ (A : Finset (Fin d)) (b : Fin (n / 2) → Bool),
      (∀ t, vSel t ∈ C ↔ t ∈ A) ∧
      ∀ i j : Fin n, vPort i j true ∈ C ↔ hostReads sign (assign A) b i j) := by
  let k := n / 2
  let W := wBig n d
  have hWpos : 0 < W := by dsimp only [W, wBig]; omega
  have hP_ge : ∀ ij : Fin n × Fin n,
      W ≤ (if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0) := by
    intro ij
    have he := hC (vPort ij.1 ij.2 true) (vPort ij.1 ij.2 false) (Or.inl ⟨ij.1, ij.2, rfl, rfl⟩)
    rcases he with h | h <;> simp [h]
  have hS_ge : ∀ t : Fin d,
      2 * W ≤ (if vSel t ∈ C then 2 * W else 0) +
              (if vNegL t ∈ C then W else 0) +
              (if vNegR t ∈ C then W else 0) := by
    intro t
    have h1 := hC (vSel t) (vNegL t) (Or.inr (Or.inl ⟨t, rfl, Or.inl rfl⟩))
    have h2 := hC (vSel t) (vNegR t) (Or.inr (Or.inl ⟨t, rfl, Or.inr rfl⟩))
    by_cases hs : vSel t ∈ C
    · simp only [hs, ite_true]; omega
    · have hl := h1.resolve_left hs
      have hr := h2.resolve_left hs
      simp only [hs, hl, hr, ite_true, ite_false]; omega
  have hB_ge : ∀ m : Fin k,
      W ≤ (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) := by
    intro m
    have he := hC (vBitU m) (vBitV m) (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))
    rcases he with h | h <;> simp [h]
  let sP := ∑ ij : Fin n × Fin n,
    ((if vPort ij.1 ij.2 true ∈ C then W else 0) + (if vPort ij.1 ij.2 false ∈ C then W else 0))
  let sS := ∑ t : Fin d,
    ((if vSel t ∈ C then 2 * W else 0) + (if vNegL t ∈ C then W else 0) + (if vNegR t ∈ C then W else 0))
  let sB := ∑ m : Fin k,
    ((if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0))
  have hsP_ge : n * n * W ≤ sP := by
    have hp := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hP_ge ij)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hp
    exact hp
  have hsS_ge : 2 * d * W ≤ sS := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hS_ge t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have hmul : 2 * d * W = d * (2 * W) := by ring
    rw [hmul]
    exact hs
  have hsB_ge : k * W ≤ sB := by
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hB_ge m)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
    exact hb
  by_cases htight : sP + sS + sB = (n * n + 2 * d + k) * W
  · have hP_eq : ∀ ij : Fin n × Fin n,
        (if vPort ij.1 ij.2 true ∈ C then W else 0) +
        (if vPort ij.1 ij.2 false ∈ C then W else 0) = W := by
      intro ij
      by_contra hne
      have hgt : 2 * W ≤ (if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0) := by
        have hge := hP_ge ij
        by_cases h1 : vPort ij.1 ij.2 true ∈ C <;> by_cases h2 : vPort ij.1 ij.2 false ∈ C <;>
          simp only [h1, h2, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase ij) (fun x _ => hP_ge x)
      have hsp : sP = ((if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase ij, ((if vPort x.1 x.2 true ∈ C then W else 0) +
            (if vPort x.1 x.2 false ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ ij)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h1
      have hn2 : 1 ≤ n * n := by
        have hi := ij.1.isLt
        have hn : 1 ≤ n := by omega
        nlinarith
      have h2 : (n * n - 1) * W + 2 * W = n * n * W + W := by zify [hn2]; ring
      nlinarith
    have hS_eq : ∀ t : Fin d,
        (if vSel t ∈ C then 2 * W else 0) +
        (if vNegL t ∈ C then W else 0) +
        (if vNegR t ∈ C then W else 0) = 2 * W := by
      intro t
      by_contra hne
      have hgt : 3 * W ≤ (if vSel t ∈ C then 2 * W else 0) +
          (if vNegL t ∈ C then W else 0) + (if vNegR t ∈ C then W else 0) := by
        have hge := hS_ge t
        by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
          simp only [h1, h2, h3, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase t) (fun x _ => hS_ge x)
      have hss : sS = ((if vSel t ∈ C then 2 * W else 0) + (if vNegL t ∈ C then W else 0) +
          (if vNegR t ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase t, ((if vSel x ∈ C then 2 * W else 0) +
            (if vNegL x ∈ C then W else 0) + (if vNegR x ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ t)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => Fin.elim0 (hd0 ▸ t))
      have h2 : (d - 1) * (2 * W) + 3 * W = 2 * d * W + W := by zify [hd1]; ring
      nlinarith
    have hB_eq : ∀ m : Fin k,
        (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) = W := by
      intro m
      by_contra hne
      have hgt : 2 * W ≤ (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) := by
        have hge := hB_ge m
        by_cases h1 : vBitU m ∈ C <;> by_cases h2 : vBitV m ∈ C <;>
          simp only [h1, h2, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase m) (fun x _ => hB_ge x)
      have hsb : sB = ((if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase m, ((if vBitU x ∈ C then W else 0) +
            (if vBitV x ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ m))
      have h2 : (k - 1) * W + 2 * W = k * W + W := by zify [hk1]; ring
      nlinarith
    exact cov_lb_tight sign assign C hC hP_eq hS_eq hB_eq
  · have hdvd : W ∣ (sP + sS + sB) := by
      apply dvd_add
      · apply dvd_add
        · apply Finset.dvd_sum; intro ij _; apply dvd_add <;> split_ifs <;> simp
        · apply Finset.dvd_sum; intro t _
          apply dvd_add
          · apply dvd_add <;> split_ifs <;> simp
          · split_ifs <;> simp
      · apply Finset.dvd_sum; intro m _; apply dvd_add <;> split_ifs <;> simp
    obtain ⟨q0, hq0⟩ := hdvd
    have hge : (n * n + 2 * d + k) * W ≤ sP + sS + sB := by nlinarith
    rw [hq0] at hge htight
    have hqle : n * n + 2 * d + k ≤ q0 := Nat.le_of_mul_le_mul_right (by linarith) hWpos
    have hqne : q0 ≠ n * n + 2 * d + k := fun h => htight (by rw [h, Nat.mul_comm])
    have hq1 : n * n + 2 * d + k + 1 ≤ q0 := by omega
    have hgt : (n * n + 2 * d + k + 1) * W ≤ sP + sS + sB := by
      rw [hq0, Nat.mul_comm W q0]
      exact Nat.mul_le_mul_right W hq1
    have hCsum : sP + sS + sB ≤ C.sum wVert := by
      rw [sum_vert_decomp]
      dsimp only [sP, sS, sB, W, k]
      omega
    have hW_eq : (n * n + 2 * d + k + 1) * W = (n * n + 2 * d + k) * W + W := by ring
    have hmin_eq : minWeight n d = (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k)) := rfl
    have hW_def : W = 2 ^ d * (2 + 2 * k) + 1 := rfl
    have hstrict : minWeight n d < C.sum wVert := by
      rw [hmin_eq]
      omega
    exact ⟨le_of_lt hstrict, fun hle => absurd hle (not_le_of_gt hstrict)⟩
-- The conclusion is exactly the posted available true b (2 ^ d) d.
-- Each label is counted once even if several bit assignments read the same permutation.
set_option maxHeartbeats 600000 in
lemma host_available {n d b : Nat} (sign : Fin n → Fin n → Bool)
    (assign : Finset (Fin d) → HostCube n)
    (hperm : ∀ A bits, ∃ σ : Equiv.Perm (Fin n),
      ∀ i j, hostReads sign (assign A) bits i j ↔ σ i = j)
    (hmultiple : ∀ σ : Equiv.Perm (Fin n),
      b ≤ (Finset.univ.filter (fun A : Finset (Fin d) => ∃ bits,
        ∀ i j, hostReads sign (assign A) bits i j ↔ σ i = j)).card) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N)),
      D.card = d ∧
      (true = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        Function.Injective (fun e : Fin n × Fin n => p e.1 e.2) ∧ ∀ i j, p i j ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
        ∀ i j, p i j ∈ C ↔ σ i = j
      let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
      2 ^ d = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Equiv.Perm (Fin n),
        b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card := by
  classical
  let N := Fintype.card (Vert n d)
  let eV : Vert n d ≃ Fin N := Fintype.equivFin (Vert n d)
  let G : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun xy =>
      xy.1 < xy.2 ∧ (dirEdge sign assign (eV.symm xy.1) (eV.symm xy.2) ∨
        dirEdge sign assign (eV.symm xy.2) (eV.symm xy.1)))
  let w : Fin N → Nat := fun x => wVert (eV.symm x)
  let p : Fin n → Fin n → Fin N := fun i j => eV (vPort i j true)
  let eD : Fin d ↪ Fin N := ⟨fun t => eV (vSel t), by
    intro a b hab
    have h := eV.injective hab
    simpa [vSel] using h⟩
  let D : Finset (Fin N) := Finset.univ.map eD
  let S : Finset (Fin N) := Finset.univ.filter (fun x => isSVert sign (eV.symm x) = true)
  have hD_card : D.card = d := by simp [D]
  have hD_mem (x : Fin N) : x ∈ D ↔ isDVert (eV.symm x) = true := by
    simp only [D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      change isDVert (eV.symm (eV (vSel t))) = true
      simp [vSel, isDVert]
    · intro hx
      rcases h : eV.symm x with a | t | b | c | e1 | e2 | e3 | e4 | e5 | e6 <;>
        simp [h, isDVert] at hx
      refine ⟨t, ?_⟩
      change eV (vSel t) = x
      rw [show vSel t = eV.symm x from h.symm, eV.apply_symm_apply]
  have hw : ∀ x, 0 < w x := by
    have hv : ∀ v : Vert n d, 0 < wVert v := by
      intro v
      rcases v with a | t | b | c | e1 | e2 | e3 | e4 | e5 | e6 <;>
        simp only [wVert, wBig] <;> omega
    exact fun x => hv (eV.symm x)
  have hp : Function.Injective (fun e : Fin n × Fin n => p e.1 e.2) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    have h := eV.injective hij
    simpa [vPort] using h
  have hpD : ∀ i j, p i j ∉ D := by
    intro i j
    rw [hD_mem]
    simp [p, vPort, isDVert]
  have hG_lt : ∀ e ∈ G, e.1 < e.2 := fun e he => (Finset.mem_filter.1 he).2.1
  have hG_bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S) := by
    intro e he h1 h2
    rw [hD_mem] at h1 h2
    have hd1 : isDVert (eV.symm e.1) = false := by simpa only [Bool.not_eq_true] using h1
    have hd2 : isDVert (eV.symm e.2) = false := by simpa only [Bool.not_eq_true] using h2
    have hne : isSVert sign (eV.symm e.1) ≠ isSVert sign (eV.symm e.2) := by
      rcases (Finset.mem_filter.1 he).2.2 with hdir | hdir
      · exact dirEdge_bip sign assign hdir hd1 hd2
      · exact (dirEdge_bip sign assign hdir hd2 hd1).symm
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1s : isSVert sign (eV.symm e.1) <;> cases h2s : isSVert sign (eV.symm e.2) <;> simp_all
  have hcov_iff : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covV sign assign (C.map eV.symm.toEmbedding) := by
    intro C
    constructor
    · intro hC u v huv
      have hne : eV u ≠ eV v := fun h => dirEdge_ne sign assign huv (eV.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : (eV u, eV v) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
            true_and]
          exact ⟨hlt, Or.inl (by simpa using huv)⟩
        rcases hC (eV u, eV v) he with h | h
        · left; exact Finset.mem_map.2 ⟨eV u, h, by simp⟩
        · right; exact Finset.mem_map.2 ⟨eV v, h, by simp⟩
      · have he : (eV v, eV u) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
            true_and]
          exact ⟨hgt, Or.inr (by simpa using huv)⟩
        rcases hC (eV v, eV u) he with h | h
        · right; exact Finset.mem_map.2 ⟨eV v, h, by simp⟩
        · left; exact Finset.mem_map.2 ⟨eV u, h, by simp⟩
    · intro hC e he
      rcases (Finset.mem_filter.1 he).2.2 with hdir | hdir
      · rcases hC _ _ hdir with h | h
        · left; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
        · right; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
      · rcases hC _ _ hdir with h | h
        · right; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
        · left; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
  have hsum_eq : ∀ C : Finset (Fin N), C.sum w = (C.map eV.symm.toEmbedding).sum wVert := by
    intro C; rw [Finset.sum_map]; rfl
  let good (σ : Equiv.Perm (Fin n)) := Finset.univ.filter (fun A : Finset (Fin d) => ∃ bits,
    ∀ i j, hostReads sign (assign A) bits i j ↔ σ i = j)
  have hgood (σ : Equiv.Perm (Fin n)) : b ≤ (good σ).card := hmultiple σ
  let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel := fun (C : Finset (Fin N)) =>
    cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧
      (∅ : Finset (Fin N)) ⊆ C ∧ Disjoint (∅ : Finset (Fin N)) C
  let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
    ∀ i j, p i j ∈ C ↔ σ i = j
  let pats := pcxFilter D.powerset (fun A => ∃ C, sel C ∧ C ∩ D = A)
  have hsel_label (A : Finset (Fin d)) (C : Finset (Fin N))
      (h : ∀ t, eD t ∈ C ↔ t ∈ A) : C ∩ D = A.map eD := by
    ext x
    simp only [Finset.mem_inter, D, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, t, rfl⟩
      exact ⟨t, (h t).1 hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(h t).2 ht, t, rfl⟩
  have hmk (A : Finset (Fin d)) (bits : Fin (n / 2) → Bool) :
      ∃ C, sel C ∧ C ∩ D = A.map eD ∧
        ∀ i j, p i j ∈ C ↔ hostReads sign (assign A) bits i j := by
    let C : Finset (Fin N) := (mkC sign assign A bits).map eV.toEmbedding
    have hmapC : C.map eV.symm.toEmbedding = mkC sign assign A bits := by
      ext v; simp [C]
    have hc : cov C := (hcov_iff C).2 (by rw [hmapC]; exact mkC_cov sign assign A bits)
    have hmin : ∀ B, cov B → C.sum w ≤ B.sum w := by
      intro B hB
      rw [hsum_eq C, hmapC, mkC_sum sign assign A bits, hsum_eq B]
      exact (cov_lb sign assign _ ((hcov_iff B).1 hB)).1
    refine ⟨C, ⟨hc, hmin, Finset.empty_subset _, by simp⟩, ?_, ?_⟩
    · apply hsel_label
      intro t
      change eV (vSel t) ∈ C ↔ t ∈ A
      simp [C, mkC, vSel]
    · intro i j
      simp [C, mkC, p, vPort]
  have hread (C : Finset (Fin N)) (hC : sel C) : ∃ σ, reads C σ := by
    have hCV := (hcov_iff C).1 hC.1
    have hCle : (C.map eV.symm.toEmbedding).sum wVert ≤ minWeight n d := by
      let B0 : Finset (Fin N) := (mkC sign assign ∅ (fun _ => false)).map eV.toEmbedding
      have hB0 : B0.map eV.symm.toEmbedding = mkC sign assign ∅ (fun _ => false) := by
        ext v; simp [B0]
      have hB0cov : cov B0 :=
        (hcov_iff B0).2 (by rw [hB0]; exact mkC_cov sign assign ∅ (fun _ => false))
      have hle := hC.2.1 B0 hB0cov
      rw [hsum_eq C, hsum_eq B0, hB0, mkC_sum] at hle
      exact hle
    obtain ⟨A, bits, _, hport⟩ := (cov_lb sign assign _ hCV).2 hCle
    obtain ⟨σ, hσ⟩ := hperm A bits
    refine ⟨σ, fun i j => ?_⟩
    rw [← hσ i j, ← hport i j]
    simp [p]
  have hin_pats (A : Finset (Fin d)) : A.map eD ∈ pats := by
    obtain ⟨C, hc, hlabel, _⟩ := hmk A (fun _ => false)
    refine mem_pcxFilter.2 ⟨Finset.mem_powerset.2 ?_, C, hc, hlabel⟩
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map.2 ⟨t, Finset.mem_univ t, rfl⟩
  have hallPats : pats = D.powerset := by
    apply Finset.Subset.antisymm (fun _ h => (mem_pcxFilter.1 h).1)
    intro P hP
    have hPD := Finset.mem_powerset.1 hP
    let A := Finset.univ.filter (fun t : Fin d => eD t ∈ P)
    have hA : A.map eD = P := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hx
        exact (Finset.mem_filter.1 ht).2
      · intro hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.1 (show x ∈ Finset.univ.map eD from hPD hx)
        exact Finset.mem_map.2 ⟨t, by simp [A, hx], rfl⟩
    rw [← hA]
    exact hin_pats A
  let enc : Finset (Fin d) ↪ Finset (Fin N) := ⟨Finset.map eD, Finset.map_injective eD⟩
  refine ⟨N, G, w, p, D, S, ∅, ∅, hD_card,
    fun _ => ⟨rfl, rfl, hw, hG_lt, hp, hpD⟩, hG_bip, ?_⟩
  apply (posted_counts_iff D sel reads (2 ^ d) b).2
  change 2 ^ d = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ,
    b ≤ (pcxFilter pats (fun P => ∃ C, sel C ∧ C ∩ D = P ∧ reads C σ)).card
  refine ⟨by rw [hallPats, Finset.card_powerset, hD_card], hread, ?_⟩
  intro σ
  calc
    b ≤ (good σ).card := hgood σ
    _ = ((good σ).map enc).card := by simp
    _ ≤ _ := Finset.card_le_card (by
      intro P hP
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hP
      obtain ⟨bits, hbits⟩ := (Finset.mem_filter.1 hA).2
      obtain ⟨C, hC, hlabel, hport⟩ := hmk A bits
      exact mem_pcxFilter.2 ⟨hin_pats A, C, hC, hlabel,
        fun i j => (hport i j).trans (hbits i j)⟩)

end HostProofs

end HostConstruction

private def Avail (n : ℕ) (simple : Bool) (b r d : ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N)),
    D.card = d ∧
    (simple = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      Function.Injective (fun e : Fin n × Fin n => p e.1 e.2) ∧ ∀ i j, p i j ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Equiv.Perm (Fin n),
      b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card

private lemma available_upper (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b d : ℕ, 0 < b ∧ Avail n true b (2^d) d ∧
    (2 : ℝ)^(n/2 + d) ≤ (Real.sqrt 2 + ε) * (b : ℝ) * (n.factorial : ℝ) := by
  classical
  obtain ⟨d, hq, hnum⟩ := rectExistsRounded n hε
  let M := (2 : ℕ)^d
  let b := (M / Fintype.card (RectLabel (n / 2) (n % 2))) * rectMinHit (n / 2) (n % 2)
  refine ⟨b, d, Nat.mul_pos hq (rectMinHitPos _ _), ?_, hnum⟩
  let e : Finset (Fin d) ≃ RectRepeated (n/2) (n%2) M := Fintype.equivOfCardEq (by
    rw [rectRepeatedCard, Fintype.card_finset, Fintype.card_fin])
  let l := fun A => rectRepeatedLabel (e A)
  let sign := fun i j : Fin n => rectSign (rectFinEquiv n i) (rectFinEquiv n j)
  let assign : Finset (Fin d) → HostCube n := fun A =>
    (fun i j => rectRole (l A) (rectFinEquiv n i) (rectFinEquiv n j),
     fun i j => rectFixed (l A) (rectFinEquiv n i) (rectFinEquiv n j))
  have hport (A : Finset (Fin d)) (bits : Fin (n/2) → Bool) (i j : Fin n) :
      hostReads sign (assign A) bits i j ↔ rectFinCube n (l A) bits i = j := by
    rw [rectFinCubePort]
    change (match rectRole (l A) (rectFinEquiv n i) (rectFinEquiv n j) with
      | none => rectFixed (l A) (rectFinEquiv n i) (rectFinEquiv n j) = true
      | some a => bits a = rectSign (rectFinEquiv n i) (rectFinEquiv n j)) ↔ _
    cases h : rectRole (l A) (rectFinEquiv n i) (rectFinEquiv n j)
    · rfl
    · exact eq_comm
  apply host_available sign assign (fun A bits => ⟨_, hport A bits⟩)
  intro σ
  let F := Finset.univ.filter (fun A : Finset (Fin d) => ∃ bits,
    ∀ i j, hostReads sign (assign A) bits i j ↔ σ i = j)
  let P := {v : RectRepeated (n / 2) (n % 2) M // ∃ bits, rectFinCube n (rectRepeatedLabel v) bits = σ}
  let f : P → F := fun a => ⟨e.symm a.val, by
    obtain ⟨bits, hb⟩ := a.property
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, bits, fun i j => ?_⟩
    rw [hport]
    have he : l (e.symm a.val) = rectRepeatedLabel a.val := by simp [l]
    rw [he, hb]⟩
  have hf : Function.Injective f := fun a a' he =>
    Subtype.ext (e.symm.injective (congrArg Subtype.val he))
  change b ≤ F.card
  rw [← Fintype.card_coe]
  exact (rectRepeatedFinHitLe (M := M) σ).trans (Fintype.card_le_of_injective f hf)

private lemma mean_hits_eq {n N : ℕ} (p : Fin n → Fin n → Fin N) (S : Finset (Fin N))
    (σ : Equiv.Perm (Fin n)) :
    hitSum (fun i j => if p i j ∈ S then 1 else 0) σ = (fiberHits p S σ : ℝ) := by
  classical
  simp [hitSum, fiberHits, Finset.sum_boole]

private lemma weight_mesh_sum (a : ℝ) (ha : 0 < a) (c K : ℕ) :
    let g := fun x : ℝ => Real.exp (-a * x^2)
    let w := fun k : ℕ => if k < c then g (c-k-1 : ℕ) else
      if c < k then g (k-c-1 : ℕ) else 1
    ∑ k ∈ Finset.range K, w k ≤ 3 + Real.sqrt (Real.pi / a) := by
  classical
  intro g w
  have hanti : AntitoneOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hx hxy 2
    exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr (le_of_lt ha))
  have hint : MeasureTheory.IntegrableOn g (Set.Ioi 0) := (integrable_exp_neg_mul_sq ha).integrableOn
  have hnonneg : ∀ x, 0 ≤ g x := fun x => Real.exp_nonneg _
  have hA : ∑' k : ℕ, g k ≤ 1 + Real.sqrt (Real.pi / a) / 2 := by
    have h := hanti.tsum_le_integral hint (fun x _ => hnonneg x)
    change (∑' k : ℕ, g k) ≤ g 0 + ∫ x in Set.Ioi (0:ℝ), Real.exp (-a*x^2) at h
    rw [integral_gaussian_Ioi] at h
    simpa [g] using h
  let L := (Finset.range K).filter (· < c)
  let R := (Finset.range K).filter (c < ·)
  let C := (Finset.range K).filter (· = c)
  have hs : Summable (fun k : ℕ => g k) := hanti.summable_of_integrableOn_Ioi_zero hint (fun x _ => hnonneg x)
  have hL : ∑ k ∈ L, w k ≤ ∑' k : ℕ, g k := by
    let f := fun k : ℕ => c-k-1
    have hf : Set.InjOn f L := by
      intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      dsimp [f] at h
      omega
    calc
      _ = ∑ k ∈ L, g (f k) := Finset.sum_congr rfl (fun k hk => by
        have hh := (Finset.mem_filter.mp hk).2
        simp [w, f, hh])
      _ = ∑ k ∈ L.image f, g k := (Finset.sum_image (f := fun k : ℕ => g k) hf).symm
      _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => hnonneg _)
  have hR : ∑ k ∈ R, w k ≤ ∑' k : ℕ, g k := by
    let f := fun k : ℕ => k-c-1
    have hf : Set.InjOn f R := by
      intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      dsimp [f] at h
      omega
    calc
      _ = ∑ k ∈ R, g (f k) := Finset.sum_congr rfl (fun k hk => by
        have hh := (Finset.mem_filter.mp hk).2
        simp [w, f, hh, not_lt.mpr hh.le])
      _ = ∑ k ∈ R.image f, g k := (Finset.sum_image (f := fun k : ℕ => g k) hf).symm
      _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => hnonneg _)
  have hC : ∑ k ∈ C, w k ≤ 1 := by
    have hsub : C ⊆ {c} := fun k hk => Finset.mem_singleton.mpr (Finset.mem_filter.mp hk).2
    have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; split_ifs <;> positivity
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    simpa [w] using hh
  have hpart : ∑ k ∈ Finset.range K, w k = (∑ k ∈ L, w k) + (∑ k ∈ R, w k) + ∑ k ∈ C, w k := by
    have hCR : Disjoint R C := Finset.disjoint_left.mpr (fun k hk hkc => by
      have h1 := (Finset.mem_filter.mp hk).2
      have h2 := (Finset.mem_filter.mp hkc).2
      omega)
    have hLCR : Disjoint L (R ∪ C) := Finset.disjoint_left.mpr (fun k hk hkr => by
      have h1 := (Finset.mem_filter.mp hk).2
      rcases Finset.mem_union.mp hkr with h | h
      · have h2 := (Finset.mem_filter.mp h).2; omega
      · have h2 := (Finset.mem_filter.mp h).2; omega)
    have he : L ∪ (R ∪ C) = Finset.range K := by
      ext k
      simp only [L, R, C, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk,_⟩ | ⟨hk,_⟩ | ⟨hk,_⟩) <;> exact hk
      · intro hk
        rcases lt_trichotomy k c with h | h | h
        · exact Or.inl ⟨hk,h⟩
        · exact Or.inr (Or.inr ⟨hk,h⟩)
        · exact Or.inr (Or.inl ⟨hk,h⟩)
    rw [← he, Finset.sum_union hLCR, Finset.sum_union hCR, add_assoc]
  rw [hpart]
  linarith only [hL, hR, hC, hA]

private lemma fiber_weighted_score {α : Type*} [DecidableEq α]
    (n : ℕ) (hn : 0 < n) (T μ : ℝ) (hT : 0 < T) (hμ : 0 ≤ μ)
    (F : Finset α) (H : α → ℕ) (hhits : ∀ σ ∈ F, H σ ≤ n) (L : ℕ)
    (hc : ∀ k : ℕ, (F.filter (fun σ => H σ/2 = k)).card ≤ L) :
    ∑ σ ∈ F, gaussianScore T (((H σ : ℝ) - μ)/Real.sqrt n) ≤
      (L:ℝ) * (3 + Real.sqrt (Real.pi / (4*T/n))) := by
  classical
  let c : ℕ := ⌊μ/2⌋₊
  let a := 4*T/(n:ℝ)
  let g := fun x : ℝ => Real.exp (-a*x^2)
  let w := fun k : ℕ => if k < c then g (c-k-1 : ℕ) else
    if c < k then g (k-c-1 : ℕ) else 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < Real.sqrt n := by positivity
  have hclo : (2:ℝ)*c ≤ μ := by
    have h := Nat.floor_le (div_nonneg hμ (by norm_num : (0:ℝ) ≤ 2))
    change (c:ℝ) ≤ μ/2 at h
    linarith
  have hchi : μ < (2:ℝ)*c+2 := by
    have h := Nat.lt_floor_add_one (μ/2)
    change μ/2 < (c:ℝ)+1 at h
    linarith
  have hW (j k : ℕ) (hk : j/2 = k) :
      gaussianScore T (((j:ℝ)-μ)/Real.sqrt n) ≤ w k := by
    have hl : (2:ℝ)*k ≤ j := by exact_mod_cast (show 2*k ≤ j by omega)
    have hu : (j:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast (show j ≤ 2*k+1 by omega)
    have he (u : ℕ) (hh : 2*(u:ℝ) ≤ |(j:ℝ)-μ|) :
        gaussianScore T (((j:ℝ)-μ)/Real.sqrt n) ≤ g u := by
      apply Real.exp_le_exp.mpr
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)*u) hh 2
      rw [sq_abs] at hsq
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hpos : (0:ℝ) ≤ T/n := by positivity
      have ht := mul_le_mul_of_nonneg_left hsq hpos
      convert neg_le_neg ht using 1 <;> ring
    by_cases hk1 : k < c
    · rw [show w k = g (c-k-1 : ℕ) by simp [w, hk1]]
      apply he
      rw [Nat.cast_sub (by omega : 1 ≤ c-k), Nat.cast_sub hk1.le, Nat.cast_one,
        abs_of_nonpos (by linarith [show (k:ℝ)+1 ≤ c by exact_mod_cast (show k+1 ≤ c by omega)])]
      linarith
    · by_cases hk2 : c < k
      · rw [show w k = g (k-c-1 : ℕ) by simp [w, hk1, hk2]]
        apply he
        rw [Nat.cast_sub (by omega : 1 ≤ k-c), Nat.cast_sub hk2.le, Nat.cast_one,
          abs_of_nonneg (by linarith [show (c:ℝ)+1 ≤ k by exact_mod_cast (show c+1 ≤ k by omega)])]
        linarith
      · rw [show w k = 1 by simp [w, hk1, hk2]]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT.le) (sq_nonneg _))
  have wnonneg (k : ℕ) : 0 ≤ w k := by dsimp [w]; split_ifs <;> positivity
  have hmem : ∀ σ ∈ F, H σ/2 ∈ Finset.range (n/2+1) := by
    intro σ hσ
    exact Finset.mem_range.mpr (by have := hhits σ hσ; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  calc
    _ ≤ ∑ k ∈ Finset.range (n/2+1), (L:ℝ) * w k := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ ∑ _ ∈ F.filter (fun σ => H σ/2 = k), w k := by
          apply Finset.sum_le_sum
          intro σ hσ
          exact hW (H σ) k (Finset.mem_filter.mp hσ).2
        _ = ((F.filter (fun σ => H σ/2 = k)).card : ℝ) * w k := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc k) (wnonneg k)
    _ = (L:ℝ) * ∑ k ∈ Finset.range (n/2+1), w k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mesh_sum a ha c _) (Nat.cast_nonneg _)

open Filter

private lemma central_wallis_bound (k : ℕ) (hk : 0 < k) :
    rectCentral k ≤ 1 / Real.sqrt (Real.pi * k) := by
  have hfacNat := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
  rw [show 2*k-k=k by omega, ← Nat.centralBinom_eq_two_mul_choose, Nat.mul_assoc, ← pow_two] at hfacNat
  have hfac : (k.centralBinom : ℝ) * (k.factorial : ℝ)^2 = ((2*k).factorial : ℝ) := by exact_mod_cast hfacNat
  have hWC : Real.Wallis.W k * ((2*(k:ℝ)+1) * rectCentral k^2) = 1 := by
    rw [Real.Wallis.W_eq_factorial_ratio]
    unfold rectCentral
    have he : (2:ℝ)^(4*k) = ((4:ℝ)^k)^2 := by
      calc
        (2:ℝ)^(4*k) = ((2:ℝ)^4)^k := pow_mul _ _ _
        _ = ((4:ℝ)^2)^k := by norm_num
        _ = (4:ℝ)^(2*k) := (pow_mul _ _ _).symm
        _ = (4:ℝ)^(k*2) := by rw [Nat.mul_comm 2 k]
        _ = _ := pow_mul _ _ _
    rw [he, ← hfac]
    have hC : (k.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
    field_simp [hC] <;> ring
  have hnonneg : 0 ≤ (2*(k:ℝ)+1)*rectCentral k^2 := by positivity
  have hprod := mul_le_mul_of_nonneg_right (Real.Wallis.le_W k) hnonneg
  rw [hWC] at hprod
  have hdiff : ((2*(k:ℝ)+1)/(2*(k:ℝ)+2)*(Real.pi/2))*((2*(k:ℝ)+1)*rectCentral k^2)
      - Real.pi*k*rectCentral k^2 = Real.pi*rectCentral k^2 / (4*(k:ℝ)+4) := by
    field_simp
    ring
  have hpos : 0 ≤ Real.pi*rectCentral k^2 / (4*(k:ℝ)+4) := by positivity
  have hle : Real.pi*k*rectCentral k^2 ≤ 1 := by linarith only [hprod, hdiff, hpos]
  have hs : 0 < Real.sqrt (Real.pi * k) := by positivity
  apply (le_div_iff₀ hs).2
  apply (sq_le_sq₀ (mul_nonneg (rectCentralNonneg k) hs.le) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, mul_comm]
  exact hle

private lemma central_coefficient_bound (n : ℕ) (hn : 2 ≤ n) :
    (Nat.choose (n/2) (n/2/2) : ℝ) / (2:ℝ)^(n/2) ≤ 2/Real.sqrt (Real.pi*((n:ℝ)-1)) := by
  let k := (n/2+1)/2
  have hk : 0 < k := by dsimp [k]; omega
  have hk' : (n:ℝ)-1 ≤ 4*(k:ℝ) := by
    have h : n ≤ 4*k+1 := by dsimp [k]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  change rectDensity (n/2) ≤ _
  rw [rectDensityCentral]
  refine (central_wallis_bound k hk).trans ?_
  have hroot : Real.sqrt (Real.pi * ((n:ℝ)-1)) ≤ 2*Real.sqrt (Real.pi*k) := by
    rw [show (2:ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le])
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa using hroot

private noncomputable def lowerScoreBound (T : ℝ) (n : ℕ) : ℝ :=
  (1 - (132 * Real.sqrt T / Real.sqrt n)*T) / Real.sqrt (1 + (T/2)*(1 + 1 / ((n:ℝ)-1)))

private noncomputable def upperScoreBound (T : ℝ) (n : ℕ) : ℝ :=
  6/Real.sqrt (Real.pi*((n:ℝ)-1)) + Real.sqrt (1 + 1 / ((n:ℝ)-1)) / Real.sqrt T

private lemma gaussian_den_rewrite (n : ℕ) (hn : 2 ≤ n) (T : ℝ) :
    1 + 2*T*((n:ℝ)/(4*((n:ℝ)-1))) = 1 + (T/2)*(1 + 1 / ((n:ℝ)-1)) := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  field_simp
  ring

private lemma mesh_scale (n : ℕ) (hn : 2 ≤ n) (T : ℝ) (hT : 0 < T) :
    (2 / Real.sqrt (Real.pi*((n:ℝ)-1))) * (3 + Real.sqrt (Real.pi / (4*T/n))) =
      upperScoreBound T n := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnn : (0:ℝ) < n := by linarith
  have hpdiv : Real.sqrt (Real.pi / (4*T/(n:ℝ))) =
      Real.sqrt Real.pi * Real.sqrt n / (2*Real.sqrt T) := by
    rw [show Real.pi / (4*T/(n:ℝ)) = (Real.pi*n)/(4*T) by field_simp <;> ring,
      Real.sqrt_div (by positivity : 0 ≤ Real.pi*(n:ℝ)),
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
  unfold upperScoreBound
  have hp : (1:ℝ) + 1 / ((n:ℝ)-1) = (n:ℝ)/((n:ℝ)-1) := by field_simp <;> ring
  rw [hpdiv, hp, Real.sqrt_div hnn.le]
  simp only [Real.sqrt_mul Real.pi_pos.le]
  field_simp
  ring

private lemma lowerScoreBound_tendsto (T : ℝ) (hT : 0 < T) :
    Filter.Tendsto (lowerScoreBound T) Filter.atTop (nhds (1/Real.sqrt (1+T/2))) := by
  have hn : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hs : Filter.Tendsto (fun n : ℕ => Real.sqrt n) Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp hn
  have h0 := tendsto_inv_atTop_zero.comp hs
  have h1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1:ℝ) hn)
  have h2 : Filter.Tendsto (fun n : ℕ => (1:ℝ) + 1 / ((n:ℝ)-1)) Filter.atTop (nhds 1) := by
    simpa [one_div, sub_eq_add_neg] using tendsto_const_nhds.add h1
  have hA : Filter.Tendsto (fun n : ℕ => 1 - (132 * Real.sqrt T / Real.sqrt n)*T) Filter.atTop (nhds 1) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.sub ((tendsto_const_nhds.mul h0).mul_const T)
  have hB : Filter.Tendsto (fun n : ℕ => 1 + (T/2)*(1 + 1 / ((n:ℝ)-1))) Filter.atTop (nhds (1+T/2)) := by
    simpa using tendsto_const_nhds.add (h2.const_mul (T/2))
  exact hA.div (Real.continuous_sqrt.continuousAt.tendsto.comp hB) (by positivity)

private lemma upperScoreBound_tendsto (T : ℝ) (hT : 0 < T) :
    Filter.Tendsto (upperScoreBound T) Filter.atTop (nhds (1/Real.sqrt T)) := by
  have hn : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  have hx := tendsto_atTop_add_const_right _ (-1:ℝ) hn
  have h0 : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.pi*((n:ℝ)-1))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (hx.const_mul_atTop Real.pi_pos)
  have h1 := tendsto_inv_atTop_zero.comp hx
  have h2 : Filter.Tendsto (fun n : ℕ => (1:ℝ) + 1 / ((n:ℝ)-1)) Filter.atTop (nhds 1) := by
    simpa [one_div, sub_eq_add_neg] using tendsto_const_nhds.add h1
  have hA : Filter.Tendsto (fun n : ℕ => (6:ℝ) / Real.sqrt (Real.pi*((n:ℝ)-1))) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h0).const_mul (6:ℝ)
  have hB : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 + 1 / ((n:ℝ)-1)) / Real.sqrt T)
      Filter.atTop (nhds (1/Real.sqrt T)) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h2).div_const (Real.sqrt T)
  change Tendsto (fun n : ℕ => 6/Real.sqrt (Real.pi*((n:ℝ)-1)) +
    Real.sqrt (1 + 1 / ((n:ℝ)-1)) / Real.sqrt T) atTop (nhds (1/Real.sqrt T))
  simpa only [zero_add] using hA.add hB

private lemma eventually_score_gap (c : ℝ) (hc : 0 < c) (hsmall : c < Real.sqrt 2) :
    ∃ (T : ℝ) (n₀ : ℕ), 0 < T ∧ 2 ≤ n₀ ∧
      ∀ n ≥ n₀, c * upperScoreBound T n ≤ lowerScoreBound T n := by
  have hc2 : c^2 < 2 := by
    have h := (sq_lt_sq₀ hc.le (Real.sqrt_nonneg _)).mpr hsmall
    simpa using h
  let T := (c^2+1)/(1-c^2/2)
  have hT : 0 < T := by dsimp [T]; exact div_pos (by positivity) (by linarith)
  have hTeq : T*(1-c^2/2)=c^2+1 := by
    dsimp [T]
    exact div_mul_cancel₀ _ (by linarith)
  have hgap : c * (1/Real.sqrt T) < 1/Real.sqrt (1+T/2) := by
    rw [mul_one_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hT.le]
    nlinarith only [hTeq]
  have ha := lowerScoreBound_tendsto T hT
  have hb := (upperScoreBound_tendsto T hT).const_mul c
  have h := hb.eventually_lt ha hgap
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  exact ⟨T, max 2 N, hT, le_max_left _ _, fun n hn => (hN n ((le_max_right _ _).trans hn)).le⟩

private lemma gaussian_sum_lower (n : ℕ) (hn : 2 ≤ n) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (T : ℝ) (hT : 0 ≤ T) :
    (n.factorial:ℝ) * lowerScoreBound T n ≤
      ∑ σ : Equiv.Perm (Fin n), gaussianScore T (hitNorm A σ) := by
  have h := hit_gaussian_lower hn A hA T hT
  dsimp only at h
  rw [gaussian_den_rewrite n hn T] at h
  change lowerScoreBound T n ≤ favg (fun σ => gaussianScore T (hitNorm A σ)) at h
  unfold favg at h
  rw [Fintype.card_perm, Fintype.card_fin] at h
  calc
    _ = lowerScoreBound T n * (n.factorial:ℝ) := mul_comm _ _
    _ ≤ _ := (le_div_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp h

private lemma weighted_multicover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (A : Finset β) (rel : α → β → Prop) (w : α → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (b : ℕ)
    (hb : ∀ x ∈ F, b ≤ (pcxFilter A (rel x)).card) :
    (b:ℝ) * F.sum w ≤ ∑ y ∈ A, (F.filter (fun x => rel x y)).sum w := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ F, ((pcxFilter A (rel x)).card:ℝ) * w x :=
      Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (by exact_mod_cast hb x hx) (hw x hx))
    _ = _ := by
      have he (x : α) : ((pcxFilter A (rel x)).card:ℝ) * w x = ∑ y ∈ A, if rel x y then w x else 0 := by
        unfold pcxFilter
        rw [← Finset.sum_filter]; simp [nsmul_eq_mul]
      simp only [he, Finset.sum_filter]
      exact Finset.sum_comm

set_option maxHeartbeats 1200000 in
private lemma available_lower_score (n : ℕ) (hn : 2 ≤ n) (T : ℝ) (hT : 0 < T)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c * upperScoreBound T n ≤ lowerScoreBound T n)
    (b r d : ℕ) (h : Avail n false b r d) :
    c * (b:ℝ) * (n.factorial:ℝ) ≤ (2:ℝ)^(n/2) * (r:ℝ) := by
  classical
  obtain ⟨N,G,w,p,D,S,I,O,hD,_,hbip,hmodel⟩ := h
  let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel := fun (C : Finset (Fin N)) => cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
  let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) => ∀ i j, p i j ∈ C ↔ σ i = j
  let pats := pcxFilter D.powerset (fun A => ∃ C, sel C ∧ C ∩ D = A)
  let rel := fun σ A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ
  have hnorm := (posted_counts_iff D sel reads r b).1 hmodel
  change r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧
    ∀ σ, b ≤ (pcxFilter pats (rel σ)).card at hnorm
  obtain ⟨hr,hread,hmult⟩ := hnorm
  let A : Fin n → Fin n → ℝ := fun i j => if p i j ∈ S then 1 else 0
  let W := fun σ => gaussianScore T (hitNorm A σ)
  let F := fun Z => (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => rel σ Z)
  let B := upperScoreBound T n
  have hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 := by
    intro i j
    dsimp [A]
    split <;> norm_num
  have hHN : 0 ≤ hitCenter A := by
    unfold hitCenter
    exact div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hA i j).1))) (Nat.cast_nonneg _)
  have hW (σ) : 0 ≤ W σ := Real.exp_nonneg _
  have hWsum : (n.factorial:ℝ) * lowerScoreBound T n ≤ ∑ σ, W σ :=
    gaussian_sum_lower n hn A hA T hT.le
  have hF (Z : Finset (Fin N)) : ∑ σ ∈ F Z, W σ ≤ (2:ℝ)^(n/2) * B := by
    obtain ⟨cycles,base,code,hsize,hsum,hinj,hcode⟩ := fiber_cube n N G w p D S I O hbip hread Z
    have hcycles_le : cycles.card ≤ n/2 := by
      have he : 2 * cycles.card ≤ cycles.sum Finset.card := by
        simpa [Finset.sum_const, Nat.mul_comm] using
          (Finset.sum_le_sum (s := cycles) (f := fun _ => 2) (g := Finset.card) hsize)
      omega
    have hcounts (k : ℕ) : ((F Z).filter (fun σ => fiberHits p S σ / 2 = k)).card ≤
        Nat.choose (n/2) (n/2/2) := by
      have hEquiv (σ : Equiv.Perm (Fin n)) : fiberHits p S σ / 2 = k ↔
          ((2*k:ℕ):ℤ) ≤ (fiberHits p S σ : ℤ) ∧ (fiberHits p S σ : ℤ) < ((2*k:ℕ):ℤ) + (2:ℕ) := by omega
      have hset : (F Z).filter (fun σ => fiberHits p S σ / 2 = k) =
          (F Z).filter (fun σ => ((2*k:ℕ):ℤ) ≤ (fiberHits p S σ : ℤ) ∧
            (fiberHits p S σ : ℤ) < ((2*k:ℕ):ℤ) + (2:ℕ)) := by
        ext σ; simp only [Finset.mem_filter, hEquiv]
      rw [hset]
      have h := fiber_code_interval (F Z) (fiberHits p S) cycles Finset.card base 2 ((2*k:ℕ):ℤ) code hsize hinj hcode
      exact (by simpa using h : _ ≤ cycles.card.choose (cycles.card / 2)).trans
        ((Nat.choose_le_choose _ hcycles_le).trans (Nat.choose_le_middle _ _))
    have hH (σ : Equiv.Perm (Fin n)) : fiberHits p S σ ≤ n := by
      unfold fiberHits
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (fun i => p i (σ i) ∈ S)
    have hweight (σ : Equiv.Perm (Fin n)) : W σ = gaussianScore T (((fiberHits p S σ:ℝ)-hitCenter A)/Real.sqrt n) := by
      simp only [W, hitNorm, A, mean_hits_eq p S σ]
    simp only [hweight]
    refine (fiber_weighted_score n (by omega) T (hitCenter A) hT hHN (F Z) (fiberHits p S)
      (fun σ _ => hH σ) _ hcounts).trans ?_
    have hdiv := central_coefficient_bound n hn
    have hcl := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(n/2))).mp hdiv
    calc
      _ ≤ (2 / Real.sqrt (Real.pi*((n:ℝ)-1))) * 2^(n/2) *
          (3 + Real.sqrt (Real.pi/(4*T/n))) :=
        mul_le_mul_of_nonneg_right hcl (by positivity)
      _ = (2:ℝ)^(n/2) * B := by
        change _ = (2:ℝ)^(n/2) * upperScoreBound T n
        rw [← mesh_scale n hn T hT]
        ring
  have htotal := weighted_multicover (Finset.univ : Finset (Equiv.Perm (Fin n))) pats rel W
    (fun σ _ => hW σ) b (fun σ _ => hmult σ)
  have htotal' : (b:ℝ) * (∑ σ, W σ) ≤ ∑ Z ∈ pats, (F Z).sum W := by
    refine htotal.trans_eq (Finset.sum_congr rfl (fun Z _ => ?_))
    apply congrArg (fun s : Finset (Equiv.Perm (Fin n)) => s.sum W)
    ext σ
    simp only [F, Finset.mem_filter]
  have hsumB : ∑ Z ∈ pats, ∑ σ ∈ F Z, W σ ≤ (r:ℝ) * ((2:ℝ)^(n/2) * B) := by
    calc
      _ ≤ ∑ _ ∈ pats, ((2:ℝ)^(n/2) * B) := Finset.sum_le_sum (fun Z _ => hF Z)
      _ = _ := by rw [hr]; simp [nsmul_eq_mul]
  have hpos : 0 < B := by
    have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    unfold B upperScoreBound
    positivity
  apply le_of_mul_le_mul_right _ hpos
  calc
    c * (b:ℝ) * (n.factorial:ℝ) * B = (b:ℝ) * ((n.factorial:ℝ) * (c*B)) := by ring
    _ ≤ (b:ℝ) * ((n.factorial:ℝ) * lowerScoreBound T n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap (by positivity)) (by positivity)
    _ ≤ (b:ℝ) * ∑ σ, W σ := mul_le_mul_of_nonneg_left hWsum (by positivity)
    _ ≤ (r:ℝ) * ((2:ℝ)^(n/2) * B) := htotal'.trans hsumB
    _ = (2:ℝ)^(n/2) * (r:ℝ) * B := by ring

private lemma eventual_available_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (b r d : ℕ), 0 < b → Avail n false b r d →
      (Real.sqrt 2 - ε) * (b:ℝ) * (n.factorial:ℝ) ≤ (2:ℝ)^(n/2) * (r:ℝ) := by
  by_cases hε₂ : ε < Real.sqrt 2
  · obtain ⟨T,n₀,hT,hn₀,h⟩ := eventually_score_gap (Real.sqrt 2 - ε) (sub_pos.mpr hε₂) (sub_lt_self _ hε)
    exact ⟨n₀, fun n hn b r d _ ha => available_lower_score n (hn₀.trans hn) T hT _
      (sub_nonneg.mpr hε₂.le) (h n hn) b r d ha⟩
  · refine ⟨0, fun n _ b r d _ _ => ?_⟩
    have h : Real.sqrt 2 - ε ≤ 0 := sub_nonpos.mpr (le_of_not_gt hε₂)
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity)).trans (by positivity)

end PEqualNP.Outside.L_pcx_541

theorem PEqualNP.Outside.L_pcx_541 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ ε : ℝ, 0 < ε → ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
  let V := Fin n
  let available := fun (simple : Bool) (b r d : Nat) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : V → V → Fin N) (D S I O : Finset (Fin N)),
      D.card = d ∧
      (simple = true → I = ∅ ∧ O = ∅ ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        Function.Injective (fun e : V × V => p e.1 e.2) ∧ ∀ i j, p i j ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        ∀ i j, p i j ∈ C ↔ σ i = j
      let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
      r = pats.card ∧ (∀ C, sel C → ∃ σ, reads C σ) ∧ ∀ σ : Equiv.Perm V,
        b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card
  (∀ b r d : Nat, 0 < b → available false b r d →
    (Real.sqrt 2 - ε) * (b : ℝ) * (n.factorial : ℝ) ≤ (2 : ℝ)^(n/2) * (r : ℝ)) ∧
  ∃ b d : Nat, 0 < b ∧ available true b (2^d) d ∧
    (2 : ℝ)^(n/2 + d) ≤ (Real.sqrt 2 + ε) * (b : ℝ) * (n.factorial : ℝ) := by
  classical
  intro ε hε
  obtain ⟨n₀, hlower⟩ := PEqualNP.Outside.L_pcx_541.eventual_available_lower ε hε
  refine ⟨n₀, ?_⟩
  intro n hn
  exact ⟨hlower n hn, PEqualNP.Outside.L_pcx_541.available_upper n hε⟩
