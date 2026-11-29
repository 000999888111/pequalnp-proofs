import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3166

def Bal {α : Type} {r : ℕ} (x : α → Fin r) (k : ℕ) : Prop := ∀ a, Nat.card {v // x v = a} = k

def Ref {α β γ : Type} (a : α → β) (x : α → γ) : Prop := ∀ u v, a u = a v → x u = x v

noncomputable def cnt {ι : Type} [Fintype ι] (p : ι → Prop) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter p).card

noncomputable def bC (q r : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if q = r + 1 then r else q

theorem cnt_eq {ι : Type} [Fintype ι] (p : ι → Prop) : cnt p = Nat.card {i // p i} := by
  classical
  unfold cnt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem bC_pos (q r : ℕ) (h : q = r + 1) : bC q r = r := by
  unfold bC
  simp [h]

theorem bC_neg (q r : ℕ) (h : ¬ q = r + 1) : bC q r = q := by
  unfold bC
  simp [h]

theorem stab_card {α : Type} [Finite α] {r k : ℕ} (x : α → Fin r) (hx : Bal x k) :
    Nat.card {π : Equiv.Perm α // x ∘ π = x} = k.factorial ^ r := by
  classical
  cases nonempty_fintype α
  have h := DomMulAct.stabilizer_card x
  rw [← Nat.card_eq_fintype_card] at h
  rw [h]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin r)), (Fintype.card {a // x a = i}).factorial = k.factorial := by
    intro i _
    rw [← Nat.card_eq_fintype_card, hx i]
  rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem bal_trans {α : Type} [Finite α] {r k : ℕ} (x y : α → Fin r) (hx : Bal x k) (hy : Bal y k) :
    ∃ ρ : Equiv.Perm α, y ∘ ρ = x := by
  have he : ∀ a, Nonempty ({v // x v = a} ≃ {v // y v = a}) := by
    intro a
    exact Finite.card_eq.mp (by rw [hx a, hy a])
  let e := fun a => (he a).some
  refine ⟨(Equiv.sigmaFiberEquiv x).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y)), ?_⟩
  funext v
  exact ((e (x v)) ⟨v, rfl⟩).2

theorem fib_card {α : Type} [Finite α] {r k : ℕ} (x y : α → Fin r) (hx : Bal x k) (hy : Bal y k) :
    Nat.card {π : Equiv.Perm α // y ∘ π = x} = k.factorial ^ r := by
  obtain ⟨ρ, hρ⟩ := bal_trans x y hx hy
  rw [← stab_card y hy]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight ρ⁻¹) ?_)
  intro π
  constructor
  · intro h
    funext v
    have h1 := congrFun h (ρ⁻¹ v)
    have h2 := congrFun hρ (ρ⁻¹ v)
    have h3 : ρ (ρ⁻¹ v) = v := by simp
    simp only [Function.comp_apply] at h1 h2
    rw [h3] at h2
    show y (π (ρ⁻¹ v)) = y v
    rw [h1, ← h2]
  · intro h
    funext v
    have h1 : y (π (ρ⁻¹ (ρ v))) = y (ρ v) := congrFun h (ρ v)
    have h2 : y (ρ v) = x v := congrFun hρ v
    have h3 : ρ⁻¹ (ρ v) = v := by simp
    rw [h3] at h1
    show y (π v) = x v
    rw [h1, h2]

theorem bal_comp_perm {α : Type} {r k : ℕ} (x : α → Fin r) (hx : Bal x k) (π : Equiv.Perm α) :
    Bal (x ∘ π) k := by
  intro a
  rw [← hx a]
  exact Nat.card_congr (Equiv.subtypeEquiv π (by intro v; rfl))

theorem bal_count {α : Type} [Finite α] {r k : ℕ} (x₀ : α → Fin r) (h₀ : Bal x₀ k) :
    Nat.card {x : α → Fin r // Bal x k} * k.factorial ^ r = (Nat.card α).factorial := by
  classical
  cases nonempty_fintype α
  let F : Equiv.Perm α → {x : α → Fin r // Bal x k} := fun π => ⟨x₀ ∘ π, bal_comp_perm x₀ h₀ π⟩
  have h1 : Nat.card (Equiv.Perm α) = Nat.card (Σ y, {π // F π = y}) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv F).symm
  have : Fintype {x : α → Fin r // Bal x k} := Fintype.ofFinite _
  rw [Nat.card_sigma] at h1
  have h2 : ∀ y ∈ (Finset.univ : Finset {x : α → Fin r // Bal x k}),
      Nat.card {π // F π = y} = k.factorial ^ r := by
    intro y _
    rw [← fib_card y.1 x₀ y.2 h₀]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (by intro π; simp [F, Subtype.ext_iff]))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_perm] at h1
  exact h1.symm

theorem bal_exists (n r k : ℕ) (h : n = r * k) : ∃ x : Fin n → Fin r, Bal x k := by
  subst h
  refine ⟨fun v => (finProdFinEquiv.symm v).1, ?_⟩
  intro a
  have e : {v : Fin (r * k) // (finProdFinEquiv.symm v).1 = a} ≃ Fin k :=
    { toFun := fun v => (finProdFinEquiv.symm v.1).2
      invFun := fun j => ⟨finProdFinEquiv (a, j), by simp⟩
      left_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        show finProdFinEquiv (a, (finProdFinEquiv.symm v).2) = v
        have h1 : (a, (finProdFinEquiv.symm v).2) = finProdFinEquiv.symm v := by rw [← hv]
        rw [h1, Equiv.apply_symm_apply]
      right_inv := by intro j; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem bal_surj {α : Type} {r k : ℕ} (x : α → Fin r) (hx : Bal x k) (hk : 0 < k) (t : Fin r) :
    ∃ v, x v = t := by
  have h := hx t
  have h2 : 0 < Nat.card {v // x v = t} := by rw [h]; exact hk
  obtain ⟨⟨v, hv⟩⟩ := (Nat.card_pos_iff.mp h2).1
  exact ⟨v, hv⟩

theorem ref_perm {α : Type} {r k : ℕ} (hk : 0 < k) (x₁ x : α → Fin r) (h₁ : Bal x₁ k) (h : Bal x k)
    (href : Ref x₁ x) : ∃ σ : Equiv.Perm (Fin r), x = σ ∘ x₁ := by
  choose u hu using bal_surj x₁ h₁ hk
  let g : Fin r → Fin r := fun t => x (u t)
  have hg : ∀ v, x v = g (x₁ v) := by
    intro v
    exact (href (u (x₁ v)) v (hu (x₁ v))).symm
  have hs : Function.Surjective g := by
    intro t
    obtain ⟨v, hv⟩ := bal_surj x h hk t
    exact ⟨x₁ v, by rw [← hg v, hv]⟩
  have hb : Function.Bijective g := hs.bijective_of_finite
  exact ⟨Equiv.ofBijective g hb, funext hg⟩

theorem card_fib {α : Type} [Fintype α] [DecidableEq α] {r k : ℕ} (y : α → Fin r) (hy : Bal y k) (t : Fin r) :
    (Finset.univ.filter (fun w => y w = t)).card = k := by
  rw [← hy t, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem ref_of_few {α : Type} [Fintype α] {r k : ℕ} (hk : 0 < k) (a : α → Fin (r + 1))
    (x x' : α → Fin r) (hx : Bal x k) (hx' : Bal x' k) (hax : Ref a x) (hax' : Ref a x') :
    Ref x x' := by
  classical
  by_contra hne
  rw [Ref] at hne
  simp only [not_forall] at hne
  obtain ⟨u, v, huv, hne'⟩ := hne
  have hP : ∀ w w', x w ≠ x u → x w' = x w → a w' = a w := by
    intro w w' hw hww'
    by_contra hab
    choose p hp using bal_surj x hx hk
    let p' : Fin r → α := fun t => if t = x u then u else if t = x w then w else p t
    have hp' : ∀ t, x (p' t) = t := by
      intro t
      simp only [p']
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · exact hp t
    have hpu : p' (x u) = u := by simp [p']
    have hpw : p' (x w) = w := by simp [p', hw]
    have f1 : ∀ t, a (p' t) = a v → False := by
      intro t h
      have h1 := hax _ _ h
      rw [hp', ← huv] at h1
      rw [h1, hpu] at h
      exact hne' (hax' u v h)
    have f2 : ∀ t, a (p' t) = a w' → False := by
      intro t h
      have h1 := hax _ _ h
      rw [hp', hww'] at h1
      rw [h1, hpw] at h
      exact hab h.symm
    have f3 : a v = a w' → False := by
      intro h
      have h1 := hax _ _ h
      rw [← huv, hww'] at h1
      exact hw h1.symm
    let φ : Fin r ⊕ Bool → Fin (r + 1) :=
      Sum.elim (fun t => a (p' t)) (fun b => bif b then a v else a w')
    have hφ : Function.Injective φ := by
      rintro (t1 | b1) (t2 | b2) h
      · have h0 : a (p' t1) = a (p' t2) := h
        have h1 := hax _ _ h0
        rw [hp', hp'] at h1
        rw [h1]
      · cases b2
        · exact (f2 t1 h).elim
        · exact (f1 t1 h).elim
      · cases b1
        · exact (f2 t2 h.symm).elim
        · exact (f1 t2 h.symm).elim
      · cases b1 <;> cases b2
        · rfl
        · exact (f3 h.symm).elim
        · exact (f3 h).elim
        · rfl
    have hc := Fintype.card_le_of_injective φ hφ
    simp at hc
  have hsub : Finset.univ.filter (fun w => x' w = x' u) ⊆ Finset.univ.filter (fun w => x w = x u) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hxw
    have hD : insert u (Finset.univ.filter (fun w' => x w' = x w)) ⊆
        Finset.univ.filter (fun w' => x' w' = x' u) := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have h1 := hP w z hxw hz
        rw [hax' z w h1]
        exact hw
    have hu : u ∉ Finset.univ.filter (fun w' => x w' = x w) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hxw h.symm
    have h3 := Finset.card_le_card hD
    rw [Finset.card_insert_of_notMem hu, card_fib x hx, card_fib x' hx'] at h3
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_fib x hx, card_fib x' hx'])
  have hv : v ∈ Finset.univ.filter (fun w => x w = x u) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact huv.symm
  rw [← heq] at hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hne' hv.symm

theorem comp_le_a {α : Type} [Fintype α] {r k : ℕ} (hk : 0 < k) (a : α → Fin (r + 1)) :
    Nat.card {x : α → Fin r // Bal x k ∧ Ref a x} ≤ r.factorial := by
  classical
  by_cases hne : Nonempty {x : α → Fin r // Bal x k ∧ Ref a x}
  · obtain ⟨x₁⟩ := hne
    have key : ∀ x : {x : α → Fin r // Bal x k ∧ Ref a x},
        ∃ σ : Equiv.Perm (Fin r), x.1 = σ ∘ x₁.1 := by
      intro x
      exact ref_perm hk x₁.1 x.1 x₁.2.1 x.2.1 (ref_of_few hk a x₁.1 x.1 x₁.2.1 x.2.1 x₁.2.2 x.2.2)
    choose σ hσ using key
    have hinj : Function.Injective σ := by
      intro x y h
      apply Subtype.ext
      rw [hσ x, hσ y, h]
    have h1 := Nat.card_le_card_of_injective σ hinj
    have h2 : Nat.card (Fin r) = r := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rwa [Nat.card_perm, h2] at h1
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem avg {α : Type} [Fintype α] {r k q K : ℕ} (A : Fin K → α → Fin q) (B c P D : ℕ)
    (h1 : Nat.card {x : α → Fin r // Bal x k} * P = D) (hD : 0 < D)
    (h2 : ∀ a : α → Fin q, Nat.card {x : α → Fin r // Bal x k ∧ Ref a x} * c ≤ B) :
    ∃ x : α → Fin r, Bal x k ∧ (D * c) * Nat.card {i : Fin K // Ref (A i) x} ≤ K * (B * P) := by
  classical
  by_contra hcon
  have hall : ∀ x : α → Fin r, Bal x k →
      K * (B * P) + 1 ≤ (D * c) * Nat.card {i : Fin K // Ref (A i) x} := by
    intro x hx
    by_contra h
    exact hcon ⟨x, hx, by omega⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (α → Fin r), S = Finset.univ.filter (fun x => Bal x k) := ⟨_, rfl⟩
  have hS : S.card = Nat.card {x : α → Fin r // Bal x k} := by
    rw [hSdef, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsc : ∀ x : α → Fin r, Nat.card {i : Fin K // Ref (A i) x} =
      (Finset.univ.filter (fun i => Ref (A i) x)).card := by
    intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hN : ∀ i, (S.filter (fun x => Ref (A i) x)).card =
      Nat.card {x : α → Fin r // Bal x k ∧ Ref (A i) x} := by
    intro i
    rw [hSdef, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  have hdc : ∑ x ∈ S, (Finset.univ.filter (fun i => Ref (A i) x)).card =
      ∑ i : Fin K, (S.filter (fun x => Ref (A i) x)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hlow : S.card * (K * (B * P) + 1) ≤
      (D * c) * ∑ x ∈ S, (Finset.univ.filter (fun i => Ref (A i) x)).card := by
    calc S.card * (K * (B * P) + 1) = ∑ _x ∈ S, (K * (B * P) + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, (D * c) * (Finset.univ.filter (fun i => Ref (A i) x)).card := by
          apply Finset.sum_le_sum
          intro x hx
          rw [hSdef, Finset.mem_filter] at hx
          have h3 := hall x hx.2
          rw [hsc] at h3
          exact h3
      _ = (D * c) * ∑ x ∈ S, (Finset.univ.filter (fun i => Ref (A i) x)).card := by
          rw [Finset.mul_sum]
  have hup : c * ∑ i : Fin K, (S.filter (fun x => Ref (A i) x)).card ≤ K * B := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin K, c * (S.filter (fun x => Ref (A i) x)).card ≤ ∑ _i : Fin K, B := by
          apply Finset.sum_le_sum
          intro i _
          rw [hN i, mul_comm]
          exact h2 (A i)
      _ = K * B := by simp
  rw [hdc] at hlow
  have e1 : (D * c) * ∑ i : Fin K, (S.filter (fun x => Ref (A i) x)).card ≤ D * (K * B) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left D hup
  have e2 : S.card * (K * (B * P) + 1) = D * (K * B) + S.card := by
    rw [← h1, ← hS]
    ring
  have e3 := le_trans hlow e1
  rw [e2] at e3
  have e4 : S.card = 0 := by omega
  rw [hS] at e4
  rw [e4] at h1
  omega

theorem fact_aux (m : ℕ) : ∀ d, (m + d).factorial ≤ m.factorial * (m + d) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (m + (d + 1)).factorial = (m + d + 1) * (m + d).factorial := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    have h2 : (m + d) ^ d ≤ (m + d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
    rw [h1]
    calc (m + d + 1) * (m + d).factorial
        ≤ (m + d + 1) * (m.factorial * (m + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + d + 1) * (m.factorial * (m + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = m.factorial * (m + (d + 1)) ^ (d + 1) := by
          rw [← Nat.add_assoc, pow_succ]
          ring

theorem fact_ineq (l m : ℕ) : l.factorial * (l + 1) ^ m ≤ m.factorial * (l + 1) ^ l := by
  rcases Nat.le_total l m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc l.factorial * (l + 1) ^ (l + d) = (l.factorial * (l + 1) ^ d) * (l + 1) ^ l := by
          rw [pow_add]
          ring
      _ ≤ (l + d).factorial * (l + 1) ^ l :=
          Nat.mul_le_mul_right _ Nat.factorial_mul_pow_le_factorial
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := fact_aux m d
    have h2 : (m + d) ^ d ≤ (m + d + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
    calc (m + d).factorial * (m + d + 1) ^ m
        ≤ (m.factorial * (m + d + 1) ^ d) * (m + d + 1) ^ m :=
          Nat.mul_le_mul_right _ (le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = m.factorial * (m + d + 1) ^ (m + d) := by
          rw [pow_add]
          ring

theorem prod_fact (r l : ℕ) (f : Fin r → ℕ) (hf : ∑ t, f t = r * l) :
    l.factorial ^ r ≤ ∏ t, (f t).factorial := by
  have h1 : ∏ t : Fin r, (l.factorial * (l + 1) ^ (f t)) ≤
      ∏ t : Fin r, ((f t).factorial * (l + 1) ^ l) :=
    Finset.prod_le_prod (fun t _ => fact_ineq l (f t))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, hf, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm l r] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

theorem card_le_fib {α : Type} [Fintype α] [DecidableEq α] {r k : ℕ} (y : α → Fin r) (hy : Bal y k)
    (t : Fin r) :
    (Finset.univ.filter (fun v => y v ≤ t)).card =
      (Finset.univ.filter (fun s : Fin r => s ≤ t)).card * k := by
  have H : ∀ v ∈ Finset.univ.filter (fun v => y v ≤ t), y v ∈ Finset.univ.filter (fun s : Fin r => s ≤ t) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv
  rw [Finset.card_eq_sum_card_fiberwise H]
  apply Finset.sum_const_nat
  intro s hs
  rw [Finset.filter_filter, ← card_fib y hy s]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    rw [h]
    exact ⟨(Finset.mem_filter.mp hs).2, rfl⟩

theorem mono_one_side {α : Type} [Fintype α] {q r k : ℕ} (τ : α → Fin q)
    (hτ : Function.Surjective τ) (p p' : Fin q → Fin r) (hp : Monotone p) (hp' : Monotone p')
    (hb : Bal (p ∘ τ) k) (hb' : Bal (p' ∘ τ) k) (i : Fin q) : ¬ p i < p' i := by
  classical
  intro hlt
  have hsub : Finset.univ.filter (fun v => (p' ∘ τ) v ≤ p i) ⊆
      Finset.univ.filter (fun v => (p ∘ τ) v ≤ p i) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hv ⊢
    rcases le_total (τ v) i with h | h
    · exact hp h
    · exact absurd (lt_of_lt_of_le hlt (le_trans (hp' h) hv)) (lt_irrefl _)
  obtain ⟨v₀, hv₀⟩ := hτ i
  have hmem : v₀ ∈ Finset.univ.filter (fun v => (p ∘ τ) v ≤ p i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hv₀]
    exact le_refl _
  have hnot : v₀ ∉ Finset.univ.filter (fun v => (p' ∘ τ) v ≤ p i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hv₀, not_le]
    exact hlt
  have hss : Finset.univ.filter (fun v => (p' ∘ τ) v ≤ p i) ⊂
      Finset.univ.filter (fun v => (p ∘ τ) v ≤ p i) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hmem)⟩
  have h3 := Finset.card_lt_card hss
  rw [card_le_fib _ hb, card_le_fib _ hb'] at h3
  exact lt_irrefl _ h3

theorem mono_unique {α : Type} [Fintype α] {q r k : ℕ} (a : α → Fin q) (ha : Function.Surjective a)
    (σ : Equiv.Perm (Fin q)) (g g' : Fin q → Fin r) (hm : Monotone (g ∘ σ)) (hm' : Monotone (g' ∘ σ))
    (hb : Bal (g ∘ a) k) (hb' : Bal (g' ∘ a) k) : g = g' := by
  have hτ : Function.Surjective (σ.symm ∘ a) := σ.symm.surjective.comp ha
  have e1 : (g ∘ σ) ∘ (σ.symm ∘ a) = g ∘ a := by
    funext v
    simp
  have e2 : (g' ∘ σ) ∘ (σ.symm ∘ a) = g' ∘ a := by
    funext v
    simp
  funext j
  have h1 := mono_one_side (σ.symm ∘ a) hτ (g ∘ σ) (g' ∘ σ) hm hm' (by rw [e1]; exact hb)
    (by rw [e2]; exact hb') (σ.symm j)
  have h2 := mono_one_side (σ.symm ∘ a) hτ (g' ∘ σ) (g ∘ σ) hm' hm (by rw [e2]; exact hb')
    (by rw [e1]; exact hb) (σ.symm j)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
  exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)

theorem mono_count {q r l : ℕ} (hq : q = r * l) (g : Fin q → Fin r) :
    l.factorial ^ r ≤ Nat.card {σ : Equiv.Perm (Fin q) // Monotone (g ∘ σ)} := by
  classical
  have hp : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  have hinj : Nat.card {π : Equiv.Perm (Fin q) // (g ∘ Tuple.sort g) ∘ π = g ∘ Tuple.sort g} ≤
      Nat.card {σ : Equiv.Perm (Fin q) // Monotone (g ∘ σ)} := by
    refine Nat.card_le_card_of_injective (fun π => ⟨Tuple.sort g * π.1, ?_⟩) ?_
    · have h0 : g ∘ ⇑(Tuple.sort g * π.1) = (g ∘ Tuple.sort g) ∘ π.1 := by
        funext v
        rfl
      rw [h0, π.2]
      exact hp
    · intro π π' h
      have h1 : Tuple.sort g * π.1 = Tuple.sort g * π'.1 := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel h1)
  refine le_trans ?_ hinj
  have h := DomMulAct.stabilizer_card (g ∘ Tuple.sort g)
  rw [← Nat.card_eq_fintype_card] at h
  rw [h]
  apply prod_fact r l (fun t => Fintype.card {i // (g ∘ Tuple.sort g) i = t})
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (g ∘ Tuple.sort g)),
    Fintype.card_fin, hq]

theorem comp_le_surj {α : Type} [Fintype α] {q r k l : ℕ} (hq : q = r * l) (a : α → Fin q)
    (ha : Function.Surjective a) :
    Nat.card {x : α → Fin r // Bal x k ∧ Ref a x} * l.factorial ^ r ≤ q.factorial := by
  classical
  have h1 : Nat.card {x : α → Fin r // Bal x k ∧ Ref a x} ≤
      Nat.card {g : Fin q → Fin r // Bal (g ∘ a) k} := by
    have hs : ∀ j, a (Function.surjInv ha j) = j := Function.surjInv_eq ha
    have hfac : ∀ x : {x : α → Fin r // Bal x k ∧ Ref a x},
        (x.1 ∘ Function.surjInv ha) ∘ a = x.1 := by
      intro x
      funext v
      exact x.2.2 _ _ (hs (a v))
    refine Nat.card_le_card_of_injective
      (fun x => ⟨x.1 ∘ Function.surjInv ha, by rw [hfac x]; exact x.2.1⟩) ?_
    intro x y h
    have h2 : x.1 ∘ Function.surjInv ha = y.1 ∘ Function.surjInv ha := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hfac x, ← hfac y, h2]
  have : Fintype {g : Fin q → Fin r // Bal (g ∘ a) k} := Fintype.ofFinite _
  have h2 : Nat.card (Σ g : {g : Fin q → Fin r // Bal (g ∘ a) k},
      {σ : Equiv.Perm (Fin q) // Monotone (g.1 ∘ σ)}) ≤ Nat.card (Equiv.Perm (Fin q)) := by
    refine Nat.card_le_card_of_injective (fun s => s.2.1) ?_
    rintro ⟨g, σ, hσ⟩ ⟨g', σ', hσ'⟩ h
    have h0 : σ = σ' := h
    subst h0
    have hg : g = g' := Subtype.ext (mono_unique a ha σ g.1 g'.1 hσ hσ' g.2 g'.2)
    subst hg
    rfl
  have hq2 : Nat.card (Fin q) = q := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_sigma, Nat.card_perm, hq2] at h2
  have h3 : ∑ _g : {g : Fin q → Fin r // Bal (g ∘ a) k}, l.factorial ^ r ≤
      ∑ g : {g : Fin q → Fin r // Bal (g ∘ a) k},
        Nat.card {σ : Equiv.Perm (Fin q) // Monotone (g.1 ∘ σ)} :=
    Finset.sum_le_sum (fun g _ => mono_count hq g.1)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h3
  exact le_trans (Nat.mul_le_mul_right _ h1) (le_trans h3 h2)

theorem refine_surj {α : Type} [Fintype α] [DecidableEq α] {q : ℕ} (hqa : q ≤ Fintype.card α) :
    ∀ (d : ℕ) (a : α → Fin q), (Finset.univ.filter (fun c : Fin q => ∀ w, a w ≠ c)).card ≤ d →
      ∃ a' : α → Fin q, Function.Surjective a' ∧ Ref a' a := by
  intro d
  induction d with
  | zero =>
    intro a h
    refine ⟨a, ?_, fun u v h => h⟩
    intro c
    by_contra hc
    have h1 : c ∈ Finset.univ.filter (fun c : Fin q => ∀ w, a w ≠ c) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      exact hc ⟨w, hw⟩
    have h2 := Finset.card_pos.mpr ⟨c, h1⟩
    omega
  | succ d ih =>
    intro a h
    by_cases hs : Function.Surjective a
    · exact ⟨a, hs, fun u v h => h⟩
    · have hex : ∃ j, ∀ w, a w ≠ j := by
        by_contra hc
        apply hs
        intro c
        by_contra hc2
        exact hc ⟨c, fun w hw => hc2 ⟨w, hw⟩⟩
      obtain ⟨j, hj⟩ := hex
      have hcard : ((Finset.univ : Finset (Fin q)).erase j).card < (Finset.univ : Finset α).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Finset.card_univ]
        have h0 : 0 < q := Fin.pos j
        omega
      obtain ⟨u, _, v, _, huv, hauv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
        (f := a) (fun w _ => Finset.mem_erase.mpr ⟨hj w, Finset.mem_univ _⟩)
      have hu : Function.update a u j u = j := Function.update_self u j a
      have hne : ∀ w, w ≠ u → Function.update a u j w = a w :=
        fun w hw => Function.update_of_ne hw j a
      have href : Ref (Function.update a u j) a := by
        intro w w' hww'
        by_cases h1 : w = u
        · by_cases h2 : w' = u
          · rw [h1, h2]
          · rw [h1, hu, hne w' h2] at hww'
            exact absurd hww'.symm (hj w')
        · by_cases h2 : w' = u
          · rw [h2, hu, hne w h1] at hww'
            exact absurd hww' (hj w)
          · rw [hne w h1, hne w' h2] at hww'
            exact hww'
      have hmiss : Finset.univ.filter (fun c : Fin q => ∀ w, Function.update a u j w ≠ c) ⊆
          (Finset.univ.filter (fun c : Fin q => ∀ w, a w ≠ c)).erase j := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [Finset.mem_erase]
        refine ⟨fun hcj => hc u (by rw [hu, hcj]), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hw
        by_cases h1 : w = u
        · have h2 : Function.update a u j v = c := by
            rw [hne v huv.symm, ← hauv, ← h1, hw]
          exact hc v h2
        · exact hc w (by rw [hne w h1, hw])
      have hjm : j ∈ Finset.univ.filter (fun c : Fin q => ∀ w, a w ≠ c) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj
      have hcard2 := Finset.card_le_card hmiss
      rw [Finset.card_erase_of_mem hjm] at hcard2
      obtain ⟨a', ha', hr'⟩ := ih (Function.update a u j) (by omega)
      exact ⟨a', ha', fun w w' h => href _ _ (hr' _ _ h)⟩

theorem comp_le_b {α : Type} [Fintype α] {q r k l : ℕ} (hq : q = r * l) (hqa : q ≤ Fintype.card α)
    (a : α → Fin q) :
    Nat.card {x : α → Fin r // Bal x k ∧ Ref a x} * l.factorial ^ r ≤ q.factorial := by
  classical
  obtain ⟨a', ha', hr'⟩ := refine_surj hqa _ a (le_refl _)
  refine le_trans (Nat.mul_le_mul_right _ ?_) (comp_le_surj (k := k) hq a' ha')
  refine Nat.card_le_card_of_injective
    (fun x => ⟨x.1, x.2.1, fun u v h => x.2.2 _ _ (hr' _ _ h)⟩) ?_
  intro x y h
  have h2 := congrArg Subtype.val h
  exact Subtype.ext h2

theorem perm_count {α : Type} [Fintype α] {q r k : ℕ} (a₀ : α → Fin q) (x : α → Fin r)
    (hx : Bal x k) :
    Nat.card {π : Equiv.Perm α // Ref (a₀ ∘ π) x} =
      Nat.card {y : α → Fin r // Bal y k ∧ Ref a₀ y} * k.factorial ^ r := by
  classical
  have hbal : ∀ π : Equiv.Perm α, Bal (x ∘ π.symm) k := fun π => bal_comp_perm x hx π.symm
  let e : {π : Equiv.Perm α // Ref (a₀ ∘ π) x} ≃
      Σ y : {y : α → Fin r // Bal y k ∧ Ref a₀ y}, {π : Equiv.Perm α // y.1 ∘ π = x} :=
    { toFun := fun π => ⟨⟨x ∘ π.1.symm, hbal π.1, by
          intro u v h
          have h1 := π.2 (π.1.symm u) (π.1.symm v) (by simpa using h)
          exact h1⟩, ⟨π.1, by funext v; simp⟩⟩
      invFun := fun s => ⟨s.2.1, by
          intro u v h
          have h1 := s.1.2.2 _ _ h
          have h2 := congrFun s.2.2 u
          have h3 := congrFun s.2.2 v
          simp only [Function.comp_apply] at h1 h2 h3
          rw [← h2, ← h3]
          exact h1⟩
      left_inv := by
        intro π
        rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨π, hπ⟩⟩
        have hyx : x ∘ π.symm = y := by
          rw [← hπ]
          funext v
          simp
        subst hyx
        rfl }
  have : Fintype {y : α → Fin r // Bal y k ∧ Ref a₀ y} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma]
  have h2 : ∀ y ∈ (Finset.univ : Finset {y : α → Fin r // Bal y k ∧ Ref a₀ y}),
      Nat.card {π : Equiv.Perm α // y.1 ∘ π = x} = k.factorial ^ r :=
    fun y _ => fib_card x y.1 hx y.2.1
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

theorem comp_eq_a {α : Type} [Fintype α] {q r k : ℕ} (hk : 0 < k) (hrq : r ≤ q) (y₀ : α → Fin r)
    (h₀ : Bal y₀ k) :
    Nat.card {y : α → Fin r // Bal y k ∧ Ref (Fin.castLE hrq ∘ y₀) y} = r.factorial := by
  have hsurj : Function.Surjective y₀ := fun t => bal_surj y₀ h₀ hk t
  have hbal : ∀ σ : Equiv.Perm (Fin r), Bal (σ ∘ y₀) k := by
    intro σ a
    rw [← h₀ (σ.symm a)]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)
    intro v
    show σ (y₀ v) = a ↔ y₀ v = σ.symm a
    rw [Equiv.eq_symm_apply]
  let F : Equiv.Perm (Fin r) → {y : α → Fin r // Bal y k ∧ Ref (Fin.castLE hrq ∘ y₀) y} :=
    fun σ => ⟨σ ∘ y₀, hbal σ, by
      intro u v h
      have h1 : y₀ u = y₀ v := Fin.castLE_injective hrq h
      show σ (y₀ u) = σ (y₀ v)
      rw [h1]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro σ σ' h
      have h1 := congrArg Subtype.val h
      apply Equiv.ext
      intro t
      obtain ⟨v, rfl⟩ := hsurj t
      exact congrFun h1 v
    · rintro ⟨y, hy, hr⟩
      have hr' : Ref y₀ y := by
        intro u v h
        apply hr u v
        show Fin.castLE hrq (y₀ u) = Fin.castLE hrq (y₀ v)
        rw [h]
      obtain ⟨σ, hσ⟩ := ref_perm hk y₀ y h₀ hy hr'
      exact ⟨σ, Subtype.ext hσ.symm⟩
  have hr2 : Nat.card (Fin r) = r := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_perm, hr2]

theorem comp_card {α : Type} [Fintype α] {q r k' : ℕ} (a₀ : α → Fin q) (h₀ : Bal a₀ k')
    (g : Fin q → Fin r) (t : Fin r) :
    Nat.card {v // (g ∘ a₀) v = t} = Nat.card {j // g j = t} * k' := by
  classical
  let e : {v // (g ∘ a₀) v = t} ≃ Σ j : {j // g j = t}, {v // a₀ v = j.1} :=
    { toFun := fun v => ⟨⟨a₀ v.1, v.2⟩, ⟨v.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by
        show g (a₀ s.2.1) = t
        rw [s.2.2]
        exact s.1.2⟩
      left_inv := by
        intro v
        rfl
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨v, hv⟩⟩
        dsimp only at hv
        subst hv
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have h2 : ∀ j ∈ (Finset.univ : Finset {j // g j = t}), Nat.card {v // a₀ v = j.1} = k' :=
    fun j _ => h₀ j.1
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

theorem comp_eq_b {α : Type} [Fintype α] {q r k' l : ℕ} (hk' : 0 < k') (a₀ : α → Fin q)
    (h₀ : Bal a₀ k') :
    Nat.card {y : α → Fin r // Bal y (k' * l) ∧ Ref a₀ y} =
      Nat.card {g : Fin q → Fin r // Bal g l} := by
  have hsurj : Function.Surjective a₀ := fun j => bal_surj a₀ h₀ hk' j
  have hiff : ∀ g : Fin q → Fin r, Bal (g ∘ a₀) (k' * l) ↔ Bal g l := by
    intro g
    constructor
    · intro h t
      have h1 := h t
      rw [comp_card a₀ h₀ g t] at h1
      have h2 : Nat.card {j // g j = t} * k' = l * k' := by rw [h1, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hk' h2
    · intro h t
      rw [comp_card a₀ h₀ g t, h t, mul_comm]
  let F : {g : Fin q → Fin r // Bal g l} → {y : α → Fin r // Bal y (k' * l) ∧ Ref a₀ y} :=
    fun g => ⟨g.1 ∘ a₀, (hiff g.1).mpr g.2, by
      intro u v h
      show g.1 (a₀ u) = g.1 (a₀ v)
      rw [h]⟩
  have hF : Function.Bijective F := by
    constructor
    · intro g g' h
      have h1 := congrArg Subtype.val h
      apply Subtype.ext
      funext j
      obtain ⟨v, rfl⟩ := hsurj j
      exact congrFun h1 v
    · rintro ⟨y, hy, hr⟩
      have hfac : (y ∘ Function.surjInv hsurj) ∘ a₀ = y := by
        funext v
        exact hr _ _ (Function.surjInv_eq hsurj (a₀ v))
      refine ⟨⟨y ∘ Function.surjInv hsurj, (hiff _).mp (by rw [hfac]; exact hy)⟩, ?_⟩
      exact Subtype.ext hfac
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

theorem part1 (n r q : ℕ) (hr : 2 ≤ r) (hrq : r ≤ q) (hqn : q ≤ n) (hrn : r ∣ n)
    (hcase : q = r + 1 ∨ (r ∣ q ∧ q ∣ n)) (K : ℕ) (A : Fin K → Fin n → Fin q) :
    ∃ x : Fin n → Fin r, Bal x (n / r) ∧
      (n.factorial * ((bC q r / r).factorial) ^ r) * Nat.card {i : Fin K // Ref (A i) x} ≤
        K * ((bC q r).factorial * ((n / r).factorial) ^ r) := by
  have hk : 0 < n / r := Nat.div_pos (le_trans hrq hqn) (by omega)
  have hn : n = r * (n / r) := (Nat.mul_div_cancel' hrn).symm
  obtain ⟨x₀, h₀⟩ := bal_exists n r (n / r) hn
  have hcn : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hF1 := bal_count x₀ h₀
  rw [hcn] at hF1
  have hbound : ∀ a : Fin n → Fin q,
      Nat.card {x : Fin n → Fin r // Bal x (n / r) ∧ Ref a x} * ((bC q r / r).factorial) ^ r ≤
        (bC q r).factorial := by
    rcases hcase with hq | ⟨hrq', hqn'⟩
    · subst hq
      intro a
      rw [bC_pos _ _ rfl, Nat.div_self (by omega)]
      simp only [Nat.factorial_one, one_pow, mul_one]
      exact comp_le_a hk a
    · have hne : ¬ q = r + 1 := by
        intro h
        subst h
        have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hrq'
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      intro a
      rw [bC_neg _ _ hne]
      exact comp_le_b (Nat.mul_div_cancel' hrq').symm (by rw [Fintype.card_fin]; exact hqn) a
  exact avg A (bC q r).factorial (((bC q r / r).factorial) ^ r) ((n / r).factorial ^ r) n.factorial
    hF1 (Nat.factorial_pos n) hbound

theorem part2 (n r q : ℕ) (hr : 2 ≤ r) (hrq : r ≤ q) (hqn : q ≤ n) (hrn : r ∣ n)
    (hcase : q = r + 1 ∨ (r ∣ q ∧ q ∣ n)) :
    ∃ (K : ℕ) (A : Fin K → Fin n → Fin q), 0 < K ∧ ∀ x : Fin n → Fin r, Bal x (n / r) →
      (n.factorial * ((bC q r / r).factorial) ^ r) * Nat.card {i : Fin K // Ref (A i) x} =
        K * ((bC q r).factorial * ((n / r).factorial) ^ r) := by
  have hk : 0 < n / r := Nat.div_pos (le_trans hrq hqn) (by omega)
  have hn : n = r * (n / r) := (Nat.mul_div_cancel' hrn).symm
  have hbase : ∃ a₀ : Fin n → Fin q,
      Nat.card {y : Fin n → Fin r // Bal y (n / r) ∧ Ref a₀ y} * ((bC q r / r).factorial) ^ r =
        (bC q r).factorial := by
    rcases hcase with hq | ⟨hrq', hqn'⟩
    · obtain ⟨y₀, h₀⟩ := bal_exists n r (n / r) hn
      refine ⟨Fin.castLE hrq ∘ y₀, ?_⟩
      rw [bC_pos _ _ hq, Nat.div_self (by omega), comp_eq_a hk hrq y₀ h₀]
      simp
    · have hne : ¬ q = r + 1 := by
        intro h
        subst h
        have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hrq'
        have h2 := Nat.le_of_dvd (by omega) h1
        omega
      have hq0 : 0 < q := by omega
      have hk' : 0 < n / q := Nat.div_pos hqn hq0
      have e1 : n = q * (n / q) := (Nat.mul_div_cancel' hqn').symm
      have e2 : q = r * (q / r) := (Nat.mul_div_cancel' hrq').symm
      obtain ⟨a₀, h₀⟩ := bal_exists n q (n / q) e1
      obtain ⟨g₀, hg₀⟩ := bal_exists q r (q / r) e2
      refine ⟨a₀, ?_⟩
      have hkk : n / r = (n / q) * (q / r) := by
        apply Nat.div_eq_of_eq_mul_right (by omega)
        calc n = q * (n / q) := e1
          _ = r * (q / r) * (n / q) := by rw [← e2]
          _ = r * ((n / q) * (q / r)) := by ring
      have hcq : Nat.card (Fin q) = q := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      have h3 := bal_count g₀ hg₀
      rw [hcq] at h3
      rw [bC_neg _ _ hne, hkk, comp_eq_b hk' a₀ h₀]
      exact h3
  obtain ⟨a₀, ha₀⟩ := hbase
  obtain ⟨e⟩ : Nonempty (Fin n.factorial ≃ Equiv.Perm (Fin n)) :=
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_perm, Fintype.card_fin])).symm⟩
  refine ⟨n.factorial, fun i => a₀ ∘ e i, Nat.factorial_pos n, ?_⟩
  intro x hx
  have h1 : Nat.card {i : Fin n.factorial // Ref ((fun i => a₀ ∘ e i) i) x} =
      Nat.card {π : Equiv.Perm (Fin n) // Ref (a₀ ∘ π) x} :=
    Nat.card_congr (Equiv.subtypeEquiv e (fun i => Iff.rfl))
  rw [h1, perm_count a₀ x hx, ← ha₀]
  ring

theorem bridge {ι : Type} [Fintype ι] (p : ι → Prop) (inst : DecidablePred p) :
    (@Finset.filter ι p inst Finset.univ).card = Nat.card {i // p i} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem bC_bridge (q r : ℕ) (inst : Decidable (q = r + 1)) :
    (@ite ℕ (q = r + 1) inst r q) = bC q r := by
  unfold bC
  by_cases h : q = r + 1 <;> simp [h]

end PEqualNP.Outside.L_lib_3166

theorem PEqualNP.Outside.L_lib_3166 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r q : Nat, 2 ≤ r → r ≤ q → q ≤ n → r ∣ n →
  (q = r+1 ∨ (r ∣ q ∧ q ∣ n)) →
  let V := Fin n
  let balanced := fun (x : V → Fin r) =>
    ∀ a, (Finset.univ.filter (fun v => x v = a)).card = n/r
  let score := fun {K : Nat} (A : Fin K → V → Fin q) (x : V → Fin r) =>
    (Finset.univ.filter (fun i => ∀ u v, A i u = A i v → x u = x v)).card
  let b := if q = r+1 then r else q
  let num := b.factorial * ((n/r).factorial)^r
  let den := n.factorial * ((b/r).factorial)^r
  (∀ (K : Nat) (A : Fin K → V → Fin q), 0 < K →
    ∃ x, balanced x ∧ den * score A x ≤ K * num) ∧
  (∃ (K : Nat) (A : Fin K → V → Fin q), 0 < K ∧
    ∀ x, balanced x → den * score A x = K * num)) := by
  intro n r q hr hrq hqn hrn hcase V balanced score b num den
  have hbal : ∀ x : Fin n → Fin r, balanced x ↔ PEqualNP.Outside.L_lib_3166.Bal x (n / r) := by
    intro x
    simp only [balanced, PEqualNP.Outside.L_lib_3166.bridge]
    rfl
  have hsc : ∀ (K : ℕ) (A : Fin K → Fin n → Fin q) (x : Fin n → Fin r),
      score A x = Nat.card {i : Fin K // PEqualNP.Outside.L_lib_3166.Ref (A i) x} := by
    intro K A x
    simp only [score, PEqualNP.Outside.L_lib_3166.bridge]
    rfl
  have hb : b = PEqualNP.Outside.L_lib_3166.bC q r :=
    PEqualNP.Outside.L_lib_3166.bC_bridge q r _
  constructor
  · intro K A _
    obtain ⟨x, hx, hle⟩ := PEqualNP.Outside.L_lib_3166.part1 n r q hr hrq hqn hrn hcase K A
    refine ⟨x, (hbal x).mpr hx, ?_⟩
    rw [hsc]
    simp only [den, num, hb]
    exact hle
  · obtain ⟨K, A, hK, hA⟩ := PEqualNP.Outside.L_lib_3166.part2 n r q hr hrq hqn hrn hcase
    refine ⟨K, A, hK, ?_⟩
    intro x hx
    rw [hsc]
    simp only [den, num, hb]
    exact hA x ((hbal x).mp hx)
