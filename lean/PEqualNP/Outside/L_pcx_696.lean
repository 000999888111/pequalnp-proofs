import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_696_aux

open Finset

def ec (r : Fin 3) (β : Bool) : Fin 3 := r + (if β then 2 else 1)

theorem ec_ne (r : Fin 3) (β : Bool) : ec r β ≠ r := by
  revert r β; decide

theorem ec_inj (r : Fin 3) (β γ : Bool) : ec r β = ec r γ ↔ β = γ := by
  revert r β γ; decide

theorem ec_surj (r c : Fin 3) (h : c ≠ r) : ec r (decide (c = ec r true)) = c := by
  revert r c; decide

theorem split3 (r : Fin 3) (φ : Fin 3 → ℕ) :
    ∑ c, φ c = φ r + (φ (ec r false) + φ (ec r true)) := by
  fin_cases r <;> simp [Fin.sum_univ_three, ec] <;> omega

theorem reidx3 {α : Type} [Fintype α] [DecidableEq α] (r : Fin 3) (F : (α → Fin 3) → ℕ) :
    ∑ g : α → Fin 3, (if ∀ x, g x ≠ r then F g else 0)
      = ∑ h : α → Bool, F (fun x => ec r (h x)) := by
  classical
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter (fun g : α → Fin 3 => ∀ x, g x ≠ r))
      = Finset.univ.image (fun h : α → Bool => fun x => ec r (h x)) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      refine ⟨fun x => decide (g x = ec r true), ?_⟩
      funext x
      exact ec_surj r (g x) (hg x)
    · rintro ⟨h, rfl⟩ x
      exact ec_ne r (h x)
  rw [himg, Finset.sum_image]
  intro h₁ _ h₂ _ heq
  funext x
  have := congrFun heq x
  exact (ec_inj r _ _).1 this

theorem reidxPort {n : ℕ} (H : (Fin n × Bool → Bool) → ℕ) :
    ∑ Q : Fin n × Bool → Bool, (if ∀ i, Q (i, false) ≠ Q (i, true) then H Q else 0)
      = ∑ z : Fin n → Bool, H (fun p => xor p.2 (z p.1)) := by
  classical
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter (fun Q : Fin n × Bool → Bool => ∀ i, Q (i, false) ≠ Q (i, true)))
      = Finset.univ.image (fun z : Fin n → Bool => fun p : Fin n × Bool => xor p.2 (z p.1)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hQ
      refine ⟨fun i => Q (i, false), ?_⟩
      funext p
      obtain ⟨i, s⟩ := p
      have := hQ i
      cases s <;> cases h1 : Q (i, false) <;> cases h2 : Q (i, true) <;> simp_all
    · rintro ⟨z, rfl⟩ i
      cases z i <;> simp
  rw [himg, Finset.sum_image]
  intro z₁ _ z₂ _ heq
  funext i
  have := congrFun heq (i, false)
  simpa using this

theorem sumP {k : ℕ} (G : (Fin (k+1) → Bool) → ℕ)
    (hG : ∀ P, P ≠ (fun _ => false) → P ≠ (fun _ => true) → G P = 1) :
    ∑ P, G P = (2^(k+1) - 2) + (G (fun _ => false) + G (fun _ => true)) := by
  classical
  have hne : (fun _ : Fin (k+1) => false) ≠ (fun _ => true) := by
    intro h; have := congrFun h 0; simp at this
  have m1 : (fun _ : Fin (k+1) => false) ∈ (Finset.univ : Finset (Fin (k+1) → Bool)) := Finset.mem_univ _
  have m2 : (fun _ : Fin (k+1) => true) ∈ (Finset.univ.erase (fun _ : Fin (k+1) => false)) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact Ne.symm hne
  rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2]
  have hrest : ∑ P ∈ ((Finset.univ.erase (fun _ : Fin (k+1) => false)).erase (fun _ => true)), G P
      = ∑ P ∈ ((Finset.univ.erase (fun _ : Fin (k+1) => false)).erase (fun _ => true)), 1 := by
    apply Finset.sum_congr rfl
    intro P hP
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hP
    exact hG P hP.2 hP.1
  rw [hrest, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem m2,
    Finset.card_erase_of_mem m1, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

theorem digit (B : ℕ) (hB : 0 < B) : ∀ (j K : ℕ) (N : ℕ → ℕ), (∀ k, N k < B) →
    (∀ k, K ≤ k → N k = 0) → (∑ k ∈ range K, N k * B^k) / B^j % B = N j := by
  intro j
  induction j with
  | zero =>
    intro K N hN hK
    cases K with
    | zero => simp [hK 0 le_rfl]
    | succ K =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.div_one]
      have : ∑ k ∈ range K, N (k+1) * B^(k+1) = B * ∑ k ∈ range K, N (k+1) * B^k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (hN 0)
  | succ j ih =>
    intro K N hN hK
    cases K with
    | zero => simp [hK (j+1) (Nat.zero_le _)]
    | succ K =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have : ∑ k ∈ range K, N (k+1) * B^(k+1) = B * ∑ k ∈ range K, N (k+1) * B^k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [this, pow_succ', ← Nat.div_div_eq_div_mul]
      have hd : (B * ∑ k ∈ range K, N (k+1) * B^k + N 0) / B = ∑ k ∈ range K, N (k+1) * B^k := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hN 0), zero_add]
      rw [hd]
      exact ih K (fun k => N (k+1)) (fun k => hN (k+1)) (fun k hk => hK (k+1) (by omega))

def EE {n m : ℕ} (a b t : ℕ) (lit : Fin m → Fin n → Bool → Bool) :
    Fin (a+1) ⊕ (Fin n × Bool) → Fin (b+1) ⊕ (Fin m × Fin t) → Prop :=
  Sum.elim (fun _ _ => True) (fun p => Sum.elim (fun _ => True) (fun v => lit v.1 p.1 p.2 = true))

open Classical in
theorem s1 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (Pp : Prop)
    (R : α → β → Prop) (g : α → Fin 3)
    {inst : ∀ g2 : β → Fin 3, Decidable (Pp ∧ ∀ y, ∀ x, R x y → g x ≠ g2 y)} :
    ∑ g2 : β → Fin 3, @ite _ (Pp ∧ ∀ y, ∀ x, R x y → g x ≠ g2 y) (inst g2) 1 0
      = (if Pp then 1 else 0) * ∏ y, ∑ c, (if ∀ x, R x y → g x ≠ c then 1 else 0) := by
  rw [Fintype.prod_sum]
  by_cases hP : Pp
  · simp only [hP, true_and, ite_true, one_mul]
    apply Finset.sum_congr rfl
    intro g2 _
    rw [Finset.prod_boole]
    by_cases h : ∀ y, ∀ x, R x y → g x ≠ g2 y <;> simp [h]
  · simp [hP]

theorem three (u v c1 c2 : Fin 3) (h : u ≠ v) (h1 : c1 ≠ u) (h2 : c1 ≠ v) (h3 : c2 ≠ u)
    (h4 : c2 ≠ v) : c1 = c2 := by
  revert u v c1 c2; decide

open Classical in
theorem inner {n m : ℕ} (a b t : ℕ) (hn : 0 < n) (lit : Fin m → Fin n → Bool → Bool)
    (g : Fin (a+1) ⊕ (Fin n × Bool) → Fin 3) :
    ∑ g2 : Fin (b+1) ⊕ (Fin m × Fin t) → Fin 3,
      (if (∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true))) ∧
          ∀ x y, EE a b t lit x y → g x ≠ g2 y then 1 else 0)
    = ∑ r : Fin 3, (if ∀ x, g x ≠ r then
        ((if ∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true)) then 1 else 0) *
          ∏ v : Fin m × Fin t, ∑ c : Fin 3,
            (if ∀ x, EE a b t lit x (Sum.inr v) → g x ≠ c then 1 else 0)) else 0) := by
  have hsw : ∀ g2 : Fin (b+1) ⊕ (Fin m × Fin t) → Fin 3,
      ((∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true))) ∧
          ∀ x y, EE a b t lit x y → g x ≠ g2 y) ↔
      ((∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true))) ∧
          ∀ y, ∀ x, EE a b t lit x y → g x ≠ g2 y) :=
    fun g2 => and_congr_right' forall_comm
  simp only [hsw]
  rw [s1]
  rw [Fintype.prod_sum_type]
  have hA : ∀ j : Fin (b+1), (∑ c : Fin 3, if (∀ x, EE a b t lit x (Sum.inl j) → g x ≠ c) then 1 else 0)
      = ∑ c : Fin 3, if (∀ x, g x ≠ c) then 1 else 0 := by
    intro j
    apply Finset.sum_congr rfl
    intro c _
    have : (∀ x, EE a b t lit x (Sum.inl j) → g x ≠ c) ↔ (∀ x, g x ≠ c) := by
      constructor
      · intro h x; apply h x; cases x <;> simp [EE]
      · intro h x _; exact h x
    simp only [this]
  simp only [hA, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hp : ∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true))
  · rw [if_pos hp, one_mul]
    have hle : (∑ c : Fin 3, if (∀ x, g x ≠ c) then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      apply Finset.card_le_one.2
      intro c1 h1 c2 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact three _ _ c1 c2 (hp ⟨0, hn⟩) (Ne.symm (h1 _)) (Ne.symm (h1 _)) (Ne.symm (h2 _))
        (Ne.symm (h2 _))
    have hpow : ∀ k : ℕ, ∀ s : ℕ, s ≤ 1 → s ^ (k+1) = s := by
      intro k s hs
      interval_cases s <;> simp
    rw [hpow b _ hle, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  · simp [hp]

theorem Wlem {n m : ℕ} (t : ℕ) (lit : Fin m → Fin n → Bool → Bool) (β : Bool) :
    ∑ z : Fin n → Bool, ∏ v : Fin m × Fin t,
      (1 + if ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ β then 1 else 0)
    = ∑ z : Fin n → Bool, 2^(t * (Finset.univ.filter (fun c => ∀ i, lit c i (z i) = false)).card) := by
  classical
  have key : ∀ (z : Fin n → Bool) (c : Fin m),
      (∀ p : Fin n × Bool, lit c p.1 p.2 = true → xor p.2 (z p.1) ≠ β) ↔
        ∀ i, lit c i (xor β (z i)) = false := by
    intro z c
    constructor
    · intro h i
      cases hc : lit c i (xor β (z i))
      · rfl
      · exfalso
        apply h (i, xor β (z i)) hc
        cases β <;> cases z i <;> rfl
    · rintro h ⟨i, s⟩ hl hx
      have hs : s = xor β (z i) := by
        cases s <;> cases β <;> cases hz : z i <;> simp_all
      rw [hs, h i] at hl
      exact Bool.false_ne_true hl
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z i => xor β (z i)
      invFun := fun z i => xor β (z i)
      left_inv := by intro z; funext i; cases β <;> simp
      right_inv := by intro z; funext i; cases β <;> simp }
  apply Fintype.sum_equiv e
  intro z
  rw [Fintype.prod_prod_type]
  simp only [key, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro c _
  show _ = 2 ^ (t * if ∀ i, lit c i (xor β (z i)) = false then 1 else 0)
  split_ifs <;> simp

theorem sumSplit {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (F : (α ⊕ β → Bool) → ℕ) :
    ∑ h, F h = ∑ P : α → Bool, ∑ Q : β → Bool, F (Sum.elim P Q) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bool)
  intro h
  simp [Equiv.sumArrowEquivProdArrow]

open Classical in
theorem perR {n m : ℕ} (a b t : ℕ) (lit : Fin m → Fin n → Bool → Bool) (r : Fin 3) :
    ∑ h : Fin (a+1) ⊕ (Fin n × Bool) → Bool,
      ((if ∀ i, ec r (h (Sum.inr (i,false))) ≠ ec r (h (Sum.inr (i,true))) then 1 else 0) *
        ∏ v : Fin m × Fin t, ∑ c : Fin 3,
          (if ∀ x, EE a b t lit x (Sum.inr v) → ec r (h x) ≠ c then 1 else 0))
    = (2^(a+1)-2) * 2^n +
      2 * ∑ z : Fin n → Bool, 2^(t * (Finset.univ.filter (fun c => ∀ i, lit c i (z i) = false)).card) := by
  have hB : ∀ (h : Fin (a+1) ⊕ (Fin n × Bool) → Bool) (v : Fin m × Fin t),
      (∑ c : Fin 3, if ∀ x, EE a b t lit x (Sum.inr v) → ec r (h x) ≠ c then 1 else 0)
      = 1 + ((if (∀ j, h (Sum.inl j) ≠ false) ∧
                ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → h (Sum.inr p) ≠ false then 1 else 0) +
             (if (∀ j, h (Sum.inl j) ≠ true) ∧
                ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → h (Sum.inr p) ≠ true then 1 else 0)) := by
    intro h v
    rw [split3 r]
    have h0 : (∀ x, EE a b t lit x (Sum.inr v) → ec r (h x) ≠ r) := fun x _ => ec_ne r (h x)
    have hβ : ∀ β, (∀ x, EE a b t lit x (Sum.inr v) → ec r (h x) ≠ ec r β) ↔
        ((∀ j, h (Sum.inl j) ≠ β) ∧
          ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → h (Sum.inr p) ≠ β) := by
      intro β
      simp only [ne_eq, ec_inj, Sum.forall, EE, Sum.elim_inl, Sum.elim_inr, true_implies]
    simp only [hβ]
    rw [if_pos h0]
  have hport : ∀ h : Fin (a+1) ⊕ (Fin n × Bool) → Bool,
      (∀ i, ec r (h (Sum.inr (i,false))) ≠ ec r (h (Sum.inr (i,true)))) ↔
        ∀ i, h (Sum.inr (i,false)) ≠ h (Sum.inr (i,true)) := by
    intro h; simp only [ne_eq, ec_inj]
  simp only [hB, hport]
  rw [sumSplit]
  trans ∑ P : Fin (a+1) → Bool, ∑ Q : Fin n × Bool → Bool,
      (if ∀ i, Q (i,false) ≠ Q (i,true) then 1 else 0) *
        ∏ v : Fin m × Fin t, (1 + ((if (∀ j, P j ≠ false) ∧
                ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → Q p ≠ false then 1 else 0) +
             (if (∀ j, P j ≠ true) ∧
                ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → Q p ≠ true then 1 else 0)))
  · rfl
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun Q _ => (Finset.mul_sum _ _ _).symm)]
  simp only [boole_mul]
  rw [reidxPort]
  have hz : ∀ z : Fin n → Bool, (∑ P : Fin (a+1) → Bool, ∏ v : Fin m × Fin t,
      (1 + ((if (∀ j, P j ≠ false) ∧
          ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ false then 1 else 0) +
        (if (∀ j, P j ≠ true) ∧
          ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ true then 1 else 0))))
      = (2^(a+1)-2) + ((∏ v : Fin m × Fin t, (1 + if ∀ p : Fin n × Bool,
            lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ true then 1 else 0)) +
          (∏ v : Fin m × Fin t, (1 + if ∀ p : Fin n × Bool,
            lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ false then 1 else 0))) := by
    intro z
    rw [sumP]
    · congr 2
      · apply Finset.prod_congr rfl
        intro v _
        by_cases hX : ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ true
        · rw [if_neg (fun h => h.1 0 rfl), if_pos ⟨fun _ => Bool.false_ne_true, hX⟩, if_pos hX]
        · rw [if_neg (fun h => h.1 0 rfl), if_neg (fun h => hX h.2), if_neg hX]
      · apply Finset.prod_congr rfl
        intro v _
        by_cases hX : ∀ p : Fin n × Bool, lit v.1 p.1 p.2 = true → xor p.2 (z p.1) ≠ false
        · rw [if_pos ⟨fun _ => Bool.noConfusion, hX⟩, if_neg (fun h => h.1 0 rfl), if_pos hX]
        · rw [if_neg (fun h => hX h.2), if_neg (fun h => h.1 0 rfl), if_neg hX]
    · intro P h1 h2
      apply Finset.prod_eq_one
      intro v _
      have a1 : ¬ ∀ j, P j ≠ false := by
        intro h; apply h2; funext j; simpa using h j
      have a2 : ¬ ∀ j, P j ≠ true := by
        intro h; apply h1; funext j; simpa using h j
      rw [if_neg (fun h => a1 h.1), if_neg (fun h => a2 h.1)]
      rfl
  rw [Finset.sum_congr rfl (fun z _ => hz z), Finset.sum_add_distrib, Finset.sum_add_distrib, Wlem, Wlem]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    smul_eq_mul]
  ring

open Classical in
theorem core {n m : ℕ} (a b t : ℕ) (hn : 0 < n) (lit : Fin m → Fin n → Bool → Bool) :
    (Finset.univ.filter (fun f : (Fin (a+1) ⊕ (Fin n × Bool) → Fin 3) ×
        (Fin (b+1) ⊕ (Fin m × Fin t) → Fin 3) =>
      (∀ i, f.1 (Sum.inr (i,false)) ≠ f.1 (Sum.inr (i,true))) ∧
        ∀ x y, EE a b t lit x y → f.1 x ≠ f.2 y)).card
    = 3 * ((2^(a+1)-2) * 2^n +
      2 * ∑ z : Fin n → Bool, 2^(t * (Finset.univ.filter (fun c => ∀ i, lit c i (z i) = false)).card)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  trans ∑ g : Fin (a+1) ⊕ (Fin n × Bool) → Fin 3, ∑ g2 : Fin (b+1) ⊕ (Fin m × Fin t) → Fin 3,
      (if (∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true))) ∧
          ∀ x y, EE a b t lit x y → g x ≠ g2 y then 1 else 0)
  · rfl
  rw [Finset.sum_congr rfl (fun g _ => inner a b t hn lit g), Finset.sum_comm]
  have hr : ∀ r : Fin 3, (∑ g : Fin (a+1) ⊕ (Fin n × Bool) → Fin 3, if ∀ x, g x ≠ r then
        ((if ∀ i, g (Sum.inr (i,false)) ≠ g (Sum.inr (i,true)) then 1 else 0) *
          ∏ v : Fin m × Fin t, ∑ c : Fin 3,
            (if ∀ x, EE a b t lit x (Sum.inr v) → g x ≠ c then 1 else 0)) else 0)
      = (2^(a+1)-2) * 2^n +
        2 * ∑ z : Fin n → Bool, 2^(t * (Finset.univ.filter (fun c => ∀ i, lit c i (z i) = false)).card) :=
    fun r => (reidx3 r _).trans (perR a b t lit r)
  rw [Finset.sum_congr rfl (fun r _ => hr r)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

def Wreal {n m : ℕ} (t : ℕ) (lit : Fin m → Fin n → Bool → Bool) : ℕ :=
  ∑ z : Fin n → Bool, 2^(t * (Finset.univ.filter (fun c => ∀ i, lit c i (z i) = false)).card)

theorem Weq {n m : ℕ} (t : ℕ) (lit : Fin m → Fin n → Bool → Bool) {inst : Fintype (Fin n → Bool)}
    {dp : ∀ z : Fin n → Bool, DecidablePred (fun c : Fin m => ∀ i, lit c i (z i) = false)} :
    ∑ z ∈ @Finset.univ _ inst,
      2^(t * (@Finset.filter _ (fun c => ∀ i, lit c i (z i) = false) (dp z) Finset.univ).card)
    = Wreal t lit := by
  obtain rfl : inst = @Pi.instFintype (Fin n) (fun _ => Bool) _ _ _ := Subsingleton.elim _ _
  apply Finset.sum_congr rfl
  intro z _
  congr 3
  ext c
  simp only [Finset.mem_filter]

theorem digitReal {n m t : ℕ} (htn : n < t) (bad : (Fin n → Bool) → ℕ) (hbad : ∀ z, bad z ≤ m)
    (j : ℕ) :
    (∑ z : Fin n → Bool, 2^(t * bad z)) / (2^t)^j % 2^t
      = (Finset.univ.filter (fun z => bad z = j)).card := by
  have hWsum : (∑ z : Fin n → Bool, 2^(t * bad z)) = ∑ k ∈ Finset.range (m+1),
      (Finset.univ.filter (fun z => bad z = k)).card * (2^t)^k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m+1)) (g := bad)
      (fun z _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hbad z)))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_congr rfl (fun z hz => by
      rw [(Finset.mem_filter.1 hz).2, pow_mul]), Finset.sum_const, smul_eq_mul]
  rw [hWsum]
  have hlt : 2^n < 2^t := Nat.pow_lt_pow_right (by norm_num) htn
  exact digit (2^t) (by positivity) j (m+1)
    (fun k => (Finset.univ.filter (fun z => bad z = k)).card)
    (fun k => lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hlt)
    (fun k hk => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz
      have := hbad z
      omega)

theorem digitW {n m t : ℕ} (htn : n < t) (bad : (Fin n → Bool) → ℕ) (hbad : ∀ z, bad z ≤ m)
    (j : ℕ) {inst : Fintype (Fin n → Bool)} {dp : ∀ k : ℕ, DecidablePred (fun z => bad z = k)} :
    (∑ z ∈ @Finset.univ _ inst, 2^(t * bad z)) / (2^t)^j % 2^t
      = (@Finset.filter _ (fun z => bad z = j) (dp j) (@Finset.univ _ inst)).card := by
  obtain rfl : inst = @Pi.instFintype (Fin n) (fun _ => Bool) _ _ _ := Subsingleton.elim _ _
  rw [digitReal htn bad hbad j]
  congr 1
  ext z
  simp only [Finset.mem_filter]

end PEqualNP.Outside.L_pcx_696_aux

theorem PEqualNP.Outside.L_pcx_696 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m t a b : ℕ, 0 < n → 0 < t →
  ∀ lit : Fin m → Fin n → Bool → Bool,
    let L := Fin (a+1) ⊕ (Fin n × Bool)
    let R := Fin (b+1) ⊕ (Fin m × Fin t)
    let E : L → R → Prop := Sum.elim (fun _ _ => True)
      (fun p => Sum.elim (fun _ => True) (fun v => lit v.1 p.1 p.2 = true))
    let port := fun (i : Fin n) (s : Bool) => (Sum.inr (i,s) : L)
    let good := fun f : (L → Fin 3) × (R → Fin 3) =>
      (∀ i, f.1 (port i false) ≠ f.1 (port i true)) ∧
      ∀ x y, E x y → f.1 x ≠ f.2 y
    let X : Finset L := Finset.univ
    let Y : Finset R := Finset.univ
    let words : Finset (Fin n → Bool) := Finset.univ
    let rows : Finset (Fin m) := Finset.univ
    let bad := fun z : Fin n → Bool =>
      (rows.filter (fun c => ∀ i, lit c i (z i) = false)).card
    let W := words.sum (fun z => (2:ℕ)^(t * bad z))
    let offset := 3 * (2^(a+1)-2) * 2^n
    let C := (Finset.univ.filter good).card
    X.card = a+1+2*n ∧ Y.card = b+1+m*t ∧
    (∀ x, (Y.filter (fun y => ¬ E x y)).card ≤ m*t) ∧
    (∀ y, (X.filter (fun x => ¬ E x y)).card ≤ 2*n) ∧
    C = offset + 6*W ∧
    (t > n → ∀ j : ℕ, (((C-offset)/6)/(2^t)^j) % (2^t) =
      (words.filter (fun z => bad z = j)).card) := by
  classical
  intro n m t a b hn ht lit L R E port good X Y words rows bad W offset C
  have hC : C = offset + 6 * W := by
    have h := PEqualNP.Outside.L_pcx_696_aux.core a b t hn lit
    have e1 : C = 3 * ((2^(a+1)-2) * 2^n + 2 * W) := by
      convert h using 4
      · exact Iff.rfl
      · exact PEqualNP.Outside.L_pcx_696_aux.Weq t lit
    rw [e1]
    show _ = 3 * (2^(a+1)-2) * 2^n + _
    ring
  refine ⟨?_, ?_, ?_, ?_, hC, ?_⟩
  · show (Finset.univ : Finset L).card = _
    simp [L, Finset.card_univ, Fintype.card_sum, Fintype.card_prod]
    ring
  · show (Finset.univ : Finset R).card = _
    simp [R, Finset.card_univ, Fintype.card_sum, Fintype.card_prod]
  · intro x
    calc _ ≤ (Finset.univ.image (Sum.inr : Fin m × Fin t → R)).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter] at hy
          cases y with
          | inl j =>
            exfalso; apply hy.2
            cases x <;> simp [E]
          | inr v => simp
      _ ≤ m * t := by
          refine Finset.card_image_le.trans ?_
          simp
  · intro y
    calc _ ≤ (Finset.univ.image (Sum.inr : Fin n × Bool → L)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter] at hx
          cases x with
          | inl j =>
            exfalso; apply hx.2
            simp [E]
          | inr v => simp
      _ ≤ 2 * n := by
          refine Finset.card_image_le.trans ?_
          simp [mul_comm]
  · intro htn j
    have h6 : (C - offset) / 6 = W := by
      rw [hC, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [h6]
    have hbad : ∀ z, bad z ≤ m := by
      intro z
      exact le_trans (Finset.card_le_card (fun c _ => Finset.mem_univ c)) (by simp)
    show (∑ z ∈ words, 2^(t * bad z)) / (2^t)^j % 2^t = _
    convert PEqualNP.Outside.L_pcx_696_aux.digitW htn bad hbad j
      (dp := fun k z => Classical.propDecidable _) using 2
