import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_681_aux

open Classical

abbrev W (n : ℕ) := Fin n → Fin 3
abbrev P := Equiv.Perm (Fin 3)

def act (n : ℕ) (s : P) (x : W n) : W n :=
  fun i => s (x i)

lemma act_one (n : ℕ) (x : W n) : act n 1 x = x := by
  funext i; rfl

lemma act_mul (n : ℕ) (s t : P) (x : W n) : act n (s * t) x = act n s (act n t x) := by
  funext i; rfl

lemma act_inv_left (n : ℕ) (s : P) (x : W n) : act n s⁻¹ (act n s x) = x := by
  funext i; simp [act]

lemma act_inv_right (n : ℕ) (s : P) (x : W n) : act n s (act n s⁻¹ x) = x := by
  funext i; simp [act]

def validExt {n h u : ℕ} (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u))
    (x : W n) (z : W h) (y : W u) : Prop :=
  ∀ v w, G.Adj v w → Sum.elim (Sum.elim x z) y v ≠ Sum.elim (Sum.elim x z) y w

noncomputable def count {n h u : ℕ} (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u))
    (x : W n) (z : W h) : ℕ :=
  (Finset.univ.filter (validExt G x z)).card

noncomputable def sym {l r : ℕ} (a : W l → ℕ) (b : W r → ℕ) (x : W l) (y : W r) : ℕ :=
  Finset.univ.sum (fun s : P => a (act l s x) * b (act r s y))

lemma validExt_act {n h u : ℕ} (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u))
    (s : P) (x : W n) (z : W h) (y : W u) :
    validExt G (act n s x) (act h s z) (act u s y) ↔ validExt G x z y := by
  constructor <;> intro hv v w hadj
  · have h1 := hv v w hadj
    rcases v with (v | v) | v <;> rcases w with (w | w) | w <;>
      simp [Sum.elim, act] at h1 ⊢ <;> exact h1
  · have h1 := hv v w hadj
    rcases v with (v | v) | v <;> rcases w with (w | w) | w <;>
      simp [Sum.elim, act] at h1 ⊢ <;> exact h1

lemma count_act {n h u : ℕ} (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u))
    (s : P) (x : W n) (z : W h) :
    count G (act n s x) (act h s z) = count G x z := by
  unfold count
  symm
  refine Finset.card_bij (fun y _ => act u s y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (validExt_act G s x z y).mpr hy
  · intro y₁ _ y₂ _ heq
    funext j
    exact s.injective (congrFun heq j)
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    refine ⟨act u s⁻¹ y', ?_, act_inv_right u s y'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := (validExt_act G s⁻¹ (act n s x) (act h s z) y').mpr hy'
    rwa [act_inv_left, act_inv_left] at h1

lemma fin3_third (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

lemma fin3_eq_of_ne_of_ne {a b c d : Fin 3} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

lemma fin3_ne_add_one (a : Fin 3) : a ≠ a + 1 := by
  fin_cases a <;> decide

lemma fin3_ne_add_two (a : Fin 3) : a ≠ a + 2 := by
  fin_cases a <;> decide

lemma fin3_eq_of_ne_adds {a b : Fin 3} (h1 : b ≠ a + 1) (h2 : b ≠ a + 2) : b = a := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma perm_of_inj_fin3 (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    ∃ σ : P, ∀ x, f x = σ x :=
  ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun _ => rfl⟩

lemma perm_eq_of_01 {σ₁ σ₂ : P} (h0 : σ₁ 0 = σ₂ 0) (h1 : σ₁ 1 = σ₂ 1) : σ₁ = σ₂ := by
  ext a
  fin_cases a
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · have h2 : σ₁ 2 = σ₂ 2 := by
      have hab : σ₁ 0 ≠ σ₁ 1 := fun h => absurd (σ₁.injective h) (by decide)
      have h10 : σ₁ 2 ≠ σ₁ 0 := fun h => absurd (σ₁.injective h) (by decide)
      have h11 : σ₁ 2 ≠ σ₁ 1 := fun h => absurd (σ₁.injective h) (by decide)
      have h20 : σ₂ 2 ≠ σ₁ 0 := by rw [h0]; exact fun h => absurd (σ₂.injective h) (by decide)
      have h21 : σ₂ 2 ≠ σ₁ 1 := by rw [h1]; exact fun h => absurd (σ₂.injective h) (by decide)
      exact fin3_eq_of_ne_of_ne hab h10 h11 h20 h21
    exact congrArg Fin.val h2

lemma exists_perm_01 (a b : Fin 3) (hab : a ≠ b) : ∃ σ : P, σ 0 = a ∧ σ 1 = b := by
  obtain ⟨c, hca, hcb⟩ := fin3_third a b
  let f : Fin 3 → Fin 3 := fun x =>
    match x with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hab
    · exact absurd hxy hca.symm
    · exact absurd hxy hab.symm
    · rfl
    · exact absurd hxy hcb.symm
    · exact absurd hxy hca
    · exact absurd hxy hcb
    · rfl
  obtain ⟨σ, hσ⟩ := perm_of_inj_fin3 f hf
  exact ⟨σ, (hσ 0).symm, (hσ 1).symm⟩

lemma card_perm_eval_zero (c : Fin 3) :
    (Finset.univ.filter (fun s : P => s 0 = c)).card = 2 := by
  fin_cases c <;> decide

lemma card_perm_inv_eval_zero (c : Fin 3) :
    (Finset.univ.filter (fun s : P => s⁻¹ 0 = c)).card = 2 := by
  fin_cases c <;> decide

lemma card_perm_fin3 : (Finset.univ : Finset P).card = 6 := by decide

lemma k3_prod_k3_row_const (φ : Fin 3 × Fin 3 → Fin 3)
    (hφ : ∀ a a' b b', a ≠ a' → b ≠ b' → φ (a, b) ≠ φ (a', b'))
    (a b₁ b₂ : Fin 3) (hb : b₁ ≠ b₂) (heq : φ (a, b₁) = φ (a, b₂)) :
    ∀ a' b b', φ (a', b) = φ (a', b') := by
  have avoid : ∀ (r s₁ s₂ : Fin 3), s₁ ≠ s₂ → φ (r, s₁) = φ (r, s₂) →
      ∀ r', r' ≠ r → ∀ b, φ (r', b) ≠ φ (r, s₁) := by
    intro r s₁ s₂ hs hseq r' hr' b
    by_cases h1 : b = s₁
    · subst h1
      rw [hseq]
      exact hφ r' r b s₂ hr' hs
    · exact hφ r' r b s₁ hr' h1
  set c₀ := φ (a, b₁) with hc₀
  have hnot_c₀ : ∀ r', r' ≠ a → ∀ b, φ (r', b) ≠ c₀ := avoid a b₁ b₂ hb heq
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Fin 3, a₁ ≠ a := by
    fin_cases a <;> decide
  obtain ⟨a₂, ha₂a, ha₂a₁⟩ : ∃ a₂ : Fin 3, a₂ ≠ a ∧ a₂ ≠ a₁ := fin3_third a a₁
  have hdup1 : ∃ s₁ s₂ : Fin 3, s₁ ≠ s₂ ∧ φ (a₁, s₁) = φ (a₁, s₂) := by
    have h0 := hnot_c₀ a₁ ha₁ 0
    have h1 := hnot_c₀ a₁ ha₁ 1
    have h2 := hnot_c₀ a₁ ha₁ 2
    by_cases e01 : φ (a₁, 0) = φ (a₁, 1)
    · exact ⟨0, 1, by decide, e01⟩
    · by_cases e02 : φ (a₁, 0) = φ (a₁, 2)
      · exact ⟨0, 2, by decide, e02⟩
      · refine ⟨1, 2, by decide, ?_⟩
        exact fin3_eq_of_ne_of_ne (Ne.symm h0) h1 (Ne.symm e01) h2 (Ne.symm e02)
  rcases hdup1 with ⟨s₁, s₂, hs, hseq⟩
  set c₁ := φ (a₁, s₁) with hc₁
  have hc₁₀ : c₁ ≠ c₀ := hnot_c₀ a₁ ha₁ s₁
  have hnot_c₁ : ∀ r', r' ≠ a₁ → ∀ b, φ (r', b) ≠ c₁ := avoid a₁ s₁ s₂ hs hseq
  have hrow_a₂ : ∀ b b', φ (a₂, b) = φ (a₂, b') := by
    intro b b'
    exact fin3_eq_of_ne_of_ne hc₁₀
      (hnot_c₁ a₂ ha₂a₁ b) (hnot_c₀ a₂ ha₂a b)
      (hnot_c₁ a₂ ha₂a₁ b') (hnot_c₀ a₂ ha₂a b')
  set c₂ := φ (a₂, 0) with hc₂
  have hc₂₀ : c₂ ≠ c₀ := hnot_c₀ a₂ ha₂a 0
  have hc₂₁ : c₂ ≠ c₁ := hnot_c₁ a₂ ha₂a₁ 0
  have hnot_c₂ : ∀ r', r' ≠ a₂ → ∀ b, φ (r', b) ≠ c₂ :=
    avoid a₂ 0 1 (by decide) (hrow_a₂ 0 1)
  have hrow_a₁ : ∀ b b', φ (a₁, b) = φ (a₁, b') := by
    intro b b'
    exact fin3_eq_of_ne_of_ne hc₂₀
      (hnot_c₂ a₁ (Ne.symm ha₂a₁) b) (hnot_c₀ a₁ ha₁ b)
      (hnot_c₂ a₁ (Ne.symm ha₂a₁) b') (hnot_c₀ a₁ ha₁ b')
  have hrow_a : ∀ b b', φ (a, b) = φ (a, b') := by
    intro b b'
    exact fin3_eq_of_ne_of_ne hc₂₁
      (hnot_c₂ a (Ne.symm ha₂a) b) (hnot_c₁ a (Ne.symm ha₁) b)
      (hnot_c₂ a (Ne.symm ha₂a) b') (hnot_c₁ a (Ne.symm ha₁) b')
  intro a' b b'
  by_cases ha' : a' = a
  · subst ha'; exact hrow_a b b'
  · by_cases ha'1 : a' = a₁
    · subst ha'1; exact hrow_a₁ b b'
    · have ha'2 : a' = a₂ := fin3_eq_of_ne_of_ne ha₁ ha'1 ha' ha₂a₁ ha₂a
      subst ha'2; exact hrow_a₂ b b'

lemma k3_prod_k3 (φ : Fin 3 × Fin 3 → Fin 3)
    (hφ : ∀ a a' b b', a ≠ a' → b ≠ b' → φ (a, b) ≠ φ (a', b')) :
    (∀ a b b', φ (a, b) = φ (a, b')) ∨ (∀ a a' b, φ (a, b) = φ (a', b)) := by
  by_cases hrow : ∃ a b₁ b₂, b₁ ≠ b₂ ∧ φ (a, b₁) = φ (a, b₂)
  · rcases hrow with ⟨a, b₁, b₂, hb, heq⟩
    exact Or.inl (k3_prod_k3_row_const φ hφ a b₁ b₂ hb heq)
  · by_cases hcol : ∃ b a₁ a₂, a₁ ≠ a₂ ∧ φ (a₁, b) = φ (a₂, b)
    · rcases hcol with ⟨b, a₁, a₂, ha, heq⟩
      right
      have hφ' : ∀ b b' a a', b ≠ b' → a ≠ a' → φ (a, b) ≠ φ (a', b') :=
        fun b b' a a' hb ha => hφ a a' b b' ha hb
      have hc := k3_prod_k3_row_const (fun p => φ (p.2, p.1)) hφ' b a₁ a₂ ha heq
      intro a a' b'
      exact hc b' a a'
    · exfalso
      have hrow_inj : ∀ a, Function.Injective (fun b => φ (a, b)) := by
        intro a b₁ b₂ heq
        by_contra hne
        exact hrow ⟨a, b₁, b₂, hne, heq⟩
      have hcol_inj : ∀ b, Function.Injective (fun a => φ (a, b)) := by
        intro b a₁ a₂ heq
        by_contra hne
        exact hcol ⟨b, a₁, a₂, hne, heq⟩
      have hrow_surj : ∀ a, Function.Surjective (fun b => φ (a, b)) :=
        fun a => (Finite.injective_iff_surjective).mp (hrow_inj a)
      obtain ⟨b₀, hb₀⟩ := hrow_surj 0 0
      obtain ⟨b₁, hb₁⟩ := hrow_surj 1 0
      have hbne : b₀ ≠ b₁ := by
        intro heq
        subst heq
        have : (0 : Fin 3) = 1 := hcol_inj b₀ (hb₀.trans hb₁.symm)
        exact absurd this (by decide)
      exact hφ 0 1 b₀ b₁ (by decide) hbne (hb₀.trans hb₁.symm)

def k3Adj (m : ℕ) (s s' : Fin m → Fin 3) : Prop :=
  ∀ k : Fin m, s k ≠ s' k

lemma k3_common_nbr (m : ℕ) (p q : Fin m → Fin 3) :
    ∃ r : Fin m → Fin 3, k3Adj m p r ∧ k3Adj m r q := by
  have h : ∀ k : Fin m, ∃ c : Fin 3, c ≠ p k ∧ c ≠ q k :=
    fun k => fin3_third (p k) (q k)
  choose r hr1 hr2 using h
  exact ⟨r, fun k => (hr1 k).symm, hr2⟩

lemma k3_rigidity : ∀ (m : ℕ), 0 < m →
    ∀ (c : (Fin m → Fin 3) → Fin 3),
      (∀ s s', k3Adj m s s' → c s ≠ c s') →
      ∃ (k : Fin m) (σ : P), ∀ s, c s = σ (s k) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ c hc
    by_cases hm : m = 0
    · subst hm
      have hinj : Function.Injective (fun a : Fin 3 => c (fun _ => a)) := by
        intro a b hab
        by_contra hne
        exact hc (fun _ => a) (fun _ => b) (fun _ => hne) hab
      obtain ⟨σ, hσ⟩ := perm_of_inj_fin3 (fun a => c (fun _ => a)) hinj
      refine ⟨0, σ, fun s => ?_⟩
      have hs : s = fun _ => s 0 := by
        funext i
        fin_cases i
        rfl
      rw [hs, hσ]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      let c' : (Fin m → Fin 3) → Fin 3 → Fin 3 := fun p z => c (Fin.snoc p z)
      have hEdge : ∀ p q : Fin m → Fin 3, k3Adj m p q →
          ((∀ b b', c' p b = c' p b') ∧ (∀ b b', c' q b = c' q b')) ∨
          ((∀ b, c' p b = c' q b) ∧ Function.Injective (c' p)) := by
        intro p q hpq
        obtain ⟨r, hpr, hrq⟩ := k3_common_nbr m p q
        let row : Fin 3 → (Fin m → Fin 3) := fun a =>
          match a with
          | ⟨0, _⟩ => p
          | ⟨1, _⟩ => q
          | ⟨2, _⟩ => r
        have hrowAdj : ∀ a a' : Fin 3, a ≠ a' → k3Adj m (row a) (row a') := by
          intro a a' haa'
          fin_cases a <;> fin_cases a'
          · exact absurd rfl haa'
          · exact hpq
          · exact hpr
          · exact fun k => (hpq k).symm
          · exact absurd rfl haa'
          · exact fun k => (hrq k).symm
          · exact fun k => (hpr k).symm
          · exact hrq
          · exact absurd rfl haa'
        have hφ : ∀ a a' b b' : Fin 3, a ≠ a' → b ≠ b' →
            c' (row a) b ≠ c' (row a') b' := by
          intro a a' b b' haa' hbb'
          apply hc
          intro k
          refine Fin.lastCases ?_ ?_ k
          · simpa using hbb'
          · intro i
            simpa using hrowAdj a a' haa' i
        rcases k3_prod_k3 (fun x => c' (row x.1) x.2) hφ with hconst | hcol
        · exact Or.inl ⟨hconst 0, hconst 1⟩
        · right
          refine ⟨fun b => hcol 0 1 b, ?_⟩
          intro b b' hbb'
          by_contra hne
          have := hφ 0 1 b b' (by decide) hne
          rw [← hcol 0 1 b'] at this
          exact this hbb'
      let p₀ : Fin m → Fin 3 := fun _ => 0
      by_cases hconst0 : ∀ b b', c' p₀ b = c' p₀ b'
      · have hall_const : ∀ p : Fin m → Fin 3, ∀ b b', c' p b = c' p b' := by
          intro p
          obtain ⟨r, hpr0, hrp⟩ := k3_common_nbr m p₀ p
          have hr_const : ∀ b b', c' r b = c' r b' := by
            rcases hEdge p₀ r hpr0 with ⟨_, hrc⟩ | ⟨_, hinj⟩
            · exact hrc
            · exfalso
              exact absurd (hinj (hconst0 0 1)) (by decide)
          rcases hEdge r p hrp with ⟨_, hpc⟩ | ⟨_, hinj⟩
          · exact hpc
          · exfalso
            exact absurd (hinj (hr_const 0 1)) (by decide)
        let d : (Fin m → Fin 3) → Fin 3 := fun p => c' p 0
        have hd : ∀ p q : Fin m → Fin 3, k3Adj m p q → d p ≠ d q := by
          intro p q hpq
          have h1 : c' p 0 ≠ c' q 1 := by
            apply hc
            intro k
            refine Fin.lastCases ?_ ?_ k
            · simp
            · intro i
              simpa using hpq i
          rw [hall_const q 1 0] at h1
          exact h1
        obtain ⟨k, σ, hkσ⟩ := ih hmpos d hd
        refine ⟨k.castSucc, σ, fun s => ?_⟩
        have hs : s = Fin.snoc (Fin.init s) (s (Fin.last m)) := (Fin.snoc_init_self s).symm
        calc
          c s = c' (Fin.init s) (s (Fin.last m)) := by conv_lhs => rw [hs]
          _ = c' (Fin.init s) 0 := hall_const (Fin.init s) (s (Fin.last m)) 0
          _ = d (Fin.init s) := rfl
          _ = σ (Fin.init s k) := hkσ (Fin.init s)
          _ = σ (s k.castSucc) := rfl
      · have hinj0 : Function.Injective (c' p₀) := by
          obtain ⟨r, hpr0, _⟩ := k3_common_nbr m p₀ p₀
          rcases hEdge p₀ r hpr0 with ⟨hc0, _⟩ | ⟨_, hinj⟩
          · exact absurd hc0 hconst0
          · exact hinj
        have hall_eq : ∀ p : Fin m → Fin 3, ∀ b, c' p b = c' p₀ b := by
          intro p b
          obtain ⟨r, hpr0, hrp⟩ := k3_common_nbr m p₀ p
          have h1 : ∀ z, c' p₀ z = c' r z := by
            rcases hEdge p₀ r hpr0 with ⟨hc0, _⟩ | ⟨heq, _⟩
            · exact absurd hc0 hconst0
            · exact heq
          have h2 : ∀ z, c' r z = c' p z := by
            rcases hEdge r p hrp with ⟨hrc, _⟩ | ⟨heq, _⟩
            · exfalso
              apply hconst0
              intro b₁ b₂
              rw [h1 b₁, h1 b₂]
              exact hrc b₁ b₂
            · exact heq
          exact (h2 b).symm.trans (h1 b).symm
        obtain ⟨σ, hσ⟩ := perm_of_inj_fin3 (c' p₀) hinj0
        refine ⟨Fin.last m, σ, fun s => ?_⟩
        have hs : s = Fin.snoc (Fin.init s) (s (Fin.last m)) := (Fin.snoc_init_self s).symm
        calc
          c s = c' (Fin.init s) (s (Fin.last m)) := by conv_lhs => rw [hs]
          _ = c' p₀ (s (Fin.last m)) := hall_eq (Fin.init s) (s (Fin.last m))
          _ = σ (s (Fin.last m)) := hσ (s (Fin.last m))

lemma k3_rigidity_unique (m : ℕ) {k₁ k₂ : Fin m} {σ₁ σ₂ : P}
    (heq : ∀ s : Fin m → Fin 3, σ₁ (s k₁) = σ₂ (s k₂)) :
    k₁ = k₂ ∧ σ₁ = σ₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    have h0 := heq (fun _ => 0)
    have h1 := heq (fun i => if i = k₂ then 1 else 0)
    simp [hne] at h1
    have h01 : σ₂ 0 = σ₂ 1 := h0.symm.trans h1
    exact absurd (σ₂.injective h01) (by decide)
  subst hk
  exact ⟨rfl, Equiv.ext fun a => heq (fun _ => a)⟩

def strShift {m : ℕ} (s : Fin m → Fin 3) (d : Fin 3) : Fin m → Fin 3 :=
  fun k => s k + d

lemma realizeHalfTable {n h : ℕ} (F : W n → W h → ℕ)
    (hF : ∀ (s : P) (x : W n) (z : W h), F (act n s x) (act h s z) = F x z) :
    ∃ (u : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u)),
      ∀ x z, count G x z = 6 * F x z := by
  let Idx := (Σ p : W n × W h, Fin (F p.1 p.2)) ⊕ Unit
  let m := Fintype.card Idx
  have hm : 0 < m := by
    have : Nonempty Idx := ⟨Sum.inr ()⟩
    exact Fintype.card_pos
  let eIdx : Fin m ≃ Idx := (Fintype.equivFin Idx).symm
  let isReal : Fin m → Bool := fun k =>
    match eIdx k with
    | Sum.inl _ => true
    | Sum.inr () => false
  let wordL : Fin m → W n := fun k =>
    match eIdx k with
    | Sum.inl p => p.1.1
    | Sum.inr () => fun _ => 0
  let wordH : Fin m → W h := fun k =>
    match eIdx k with
    | Sum.inl p => p.1.2
    | Sum.inr () => fun _ => 0
  let Str := Fin m → Fin 3
  let u := 3 ^ m + 2
  have hcard : Fintype.card (Fin u) = Fintype.card (Str ⊕ Fin 2) := by
    simp [u, Str, Fintype.card_sum, Fintype.card_pi, Fintype.card_fin]
  let eU : Fin u ≃ Str ⊕ Fin 2 := Fintype.equivOfCardEq hcard
  let eV : ((Fin n ⊕ Fin h) ⊕ Fin u) ≃ ((Fin n ⊕ Fin h) ⊕ (Str ⊕ Fin 2)) :=
    Equiv.sumCongr (Equiv.refl _) eU
  let pStr : (Fin n ⊕ Fin h) → Str := fun v k =>
    match v with
    | Sum.inl i => wordL k i
    | Sum.inr j => wordH k j
  let mStr : Fin 2 → Str := fun j k =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => if isReal k then 1 else 0
  let baseAdj : ((Fin n ⊕ Fin h) ⊕ (Str ⊕ Fin 2)) → ((Fin n ⊕ Fin h) ⊕ (Str ⊕ Fin 2)) → Prop :=
    fun a b =>
      match a, b with
      | Sum.inl v, Sum.inr (Sum.inl s) => s = strShift (pStr v) 1 ∨ s = strShift (pStr v) 2
      | Sum.inr (Sum.inl s), Sum.inl v => s = strShift (pStr v) 1 ∨ s = strShift (pStr v) 2
      | Sum.inr (Sum.inl s), Sum.inr (Sum.inl s') => k3Adj m s s'
      | Sum.inr (Sum.inr j), Sum.inr (Sum.inl s) => s = strShift (mStr j) 1 ∨ s = strShift (mStr j) 2
      | Sum.inr (Sum.inl s), Sum.inr (Sum.inr j) => s = strShift (mStr j) 1 ∨ s = strShift (mStr j) 2
      | Sum.inr (Sum.inr j), Sum.inr (Sum.inr j') => j ≠ j'
      | _, _ => False
  let G0 : SimpleGraph ((Fin n ⊕ Fin h) ⊕ (Str ⊕ Fin 2)) := {
    Adj := baseAdj
    symm := ⟨fun a b hab => by
      rcases a with v | (s | j) <;> rcases b with v' | (s' | j') <;> simp [baseAdj] at hab ⊢
      · exact hab
      · exact hab
      · exact fun k => (hab k).symm
      · exact hab
      · exact hab
      · exact Ne.symm hab⟩
    loopless := ⟨fun a ha => by
      rcases a with v | (s | j) <;> simp [baseAdj] at ha
      exact ha ⟨0, hm⟩ rfl⟩
  }
  let G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u) := G0.comap eV
  refine ⟨u, G, fun x z => ?_⟩
  have hbij : count G x z = (Finset.univ.filter (fun p : Fin m × P =>
      isReal p.1 = true ∧ act n p.2 (wordL p.1) = x ∧ act h p.2 (wordH p.1) = z)).card := by
    unfold count
    symm
    refine Finset.card_bij
      (fun (p : Fin m × P) _ =>
        fun i : Fin u => match eU i with
          | Sum.inl s => p.2 (s p.1)
          | Sum.inr j => p.2 (mStr j p.1)) ?_ ?_ ?_
    · intro ⟨k, σ⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hreal, hrenL, hrenH⟩
      intro a b hadj
      simp only [G, SimpleGraph.comap_adj, G0] at hadj
      have hcol : ∀ q, Sum.elim (Sum.elim x z)
          (fun i => match eU i with | Sum.inl s => σ (s k) | Sum.inr j => σ (mStr j k)) q =
          match eV q with
          | Sum.inl v => Sum.elim x z v
          | Sum.inr (Sum.inl s) => σ (s k)
          | Sum.inr (Sum.inr j) => σ (mStr j k) := by
        intro q
        cases q with
        | inl v => rfl
        | inr i =>
          change (match eU i with | Sum.inl s => σ (s k) | Sum.inr j => σ (mStr j k)) =
            match Sum.inr (eU i) with
            | Sum.inl v => Sum.elim x z v
            | Sum.inr (Sum.inl s) => σ (s k)
            | Sum.inr (Sum.inr j) => σ (mStr j k)
          cases eU i <;> rfl
      have hpin : ∀ v : Fin n ⊕ Fin h, Sum.elim x z v = σ (pStr v k) := by
        intro v
        cases v with
        | inl i => rw [← hrenL]; rfl
        | inr j => rw [← hrenH]; rfl
      rw [hcol a, hcol b]
      cases ha' : eV a with
      | inl v =>
        cases hb' : eV b with
        | inl v' => simp [baseAdj, ha', hb'] at hadj
        | inr rb =>
          cases rb with
          | inl s =>
            simp [baseAdj, ha', hb'] at hadj
            dsimp only
            rw [hpin v]
            rcases hadj with rfl | rfl
            · exact fun h0 => fin3_ne_add_one (pStr v k) (σ.injective h0)
            · exact fun h0 => fin3_ne_add_two (pStr v k) (σ.injective h0)
          | inr j => simp [baseAdj, ha', hb'] at hadj
      | inr ra =>
        cases ra with
        | inl s =>
          cases hb' : eV b with
          | inl v =>
            simp [baseAdj, ha', hb'] at hadj
            dsimp only
            rw [hpin v]
            rcases hadj with rfl | rfl
            · exact fun h0 => (fin3_ne_add_one (pStr v k)).symm (σ.injective h0)
            · exact fun h0 => (fin3_ne_add_two (pStr v k)).symm (σ.injective h0)
          | inr rb =>
            cases rb with
            | inl s' =>
              simp [baseAdj, ha', hb'] at hadj
              exact fun h0 => hadj k (σ.injective h0)
            | inr j =>
              simp [baseAdj, ha', hb'] at hadj
              rcases hadj with rfl | rfl
              · exact fun h0 => (fin3_ne_add_one (mStr j k)).symm (σ.injective h0)
              · exact fun h0 => (fin3_ne_add_two (mStr j k)).symm (σ.injective h0)
        | inr j =>
          cases hb' : eV b with
          | inl v => simp [baseAdj, ha', hb'] at hadj
          | inr rb =>
            cases rb with
            | inl s =>
              simp [baseAdj, ha', hb'] at hadj
              rcases hadj with rfl | rfl
              · exact fun h0 => fin3_ne_add_one (mStr j k) (σ.injective h0)
              · exact fun h0 => fin3_ne_add_two (mStr j k) (σ.injective h0)
            | inr j' =>
              simp [baseAdj, ha', hb'] at hadj
              intro h0
              have h1 := σ.injective h0
              fin_cases j <;> fin_cases j'
              · exact hadj rfl
              · simp [mStr, hreal] at h1
              · simp [mStr, hreal] at h1
              · exact hadj rfl
    · intro ⟨k₁, σ₁⟩ _ ⟨k₂, σ₂⟩ _ heq
      have hs : ∀ s : Str, σ₁ (s k₁) = σ₂ (s k₂) := by
        intro s
        have := congrFun heq (eU.symm (Sum.inl s))
        simpa using this
      obtain ⟨hk, hσ⟩ := k3_rigidity_unique m hs
      exact Prod.ext hk hσ
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let c : Str → Fin 3 := fun s => y (eU.symm (Sum.inl s))
      have hc : ∀ s s', k3Adj m s s' → c s ≠ c s' := by
        intro s s' hadj
        have h1 := hy (Sum.inr (eU.symm (Sum.inl s))) (Sum.inr (eU.symm (Sum.inl s')))
          (by simp [G, G0, eV, baseAdj, hadj])
        simpa [c] using h1
      obtain ⟨k, σ, hkσ⟩ := k3_rigidity m hm c hc
      have hy_str : ∀ s, y (eU.symm (Sum.inl s)) = σ (s k) := hkσ
      have hy_mk : ∀ j : Fin 2, y (eU.symm (Sum.inr j)) = σ (mStr j k) := by
        intro j
        have h1 : y (eU.symm (Sum.inr j)) ≠ σ (mStr j k + 1) := by
          have := hy (Sum.inr (eU.symm (Sum.inr j)))
            (Sum.inr (eU.symm (Sum.inl (strShift (mStr j) 1))))
            (by simp [G, G0, eV, baseAdj])
          simpa [hy_str, strShift] using this
        have h2 : y (eU.symm (Sum.inr j)) ≠ σ (mStr j k + 2) := by
          have := hy (Sum.inr (eU.symm (Sum.inr j)))
            (Sum.inr (eU.symm (Sum.inl (strShift (mStr j) 2))))
            (by simp [G, G0, eV, baseAdj])
          simpa [hy_str, strShift] using this
        have h1' : σ⁻¹ (y (eU.symm (Sum.inr j))) ≠ mStr j k + 1 := fun h0 =>
          h1 (by rw [← h0]; simp)
        have h2' : σ⁻¹ (y (eU.symm (Sum.inr j))) ≠ mStr j k + 2 := fun h0 =>
          h2 (by rw [← h0]; simp)
        have h3 := fin3_eq_of_ne_adds h1' h2'
        calc
          y (eU.symm (Sum.inr j)) = σ (σ⁻¹ (y (eU.symm (Sum.inr j)))) := by simp
          _ = σ (mStr j k) := by rw [h3]
      have hreal : isReal k = true := by
        have h01 := hy (Sum.inr (eU.symm (Sum.inr 0))) (Sum.inr (eU.symm (Sum.inr 1)))
          (by simp [G, G0, eV, baseAdj])
        simp only [Sum.elim_inr, hy_mk] at h01
        by_contra hnot
        have hfalse : isReal k = false := Bool.eq_false_iff.mpr hnot
        apply h01
        simp [mStr, hfalse]
      have hpin_eq : ∀ v : Fin n ⊕ Fin h, σ (pStr v k) = Sum.elim x z v := by
        intro v
        have h1 : Sum.elim x z v ≠ σ (pStr v k + 1) := by
          have := hy (Sum.inl v) (Sum.inr (eU.symm (Sum.inl (strShift (pStr v) 1))))
            (by simp [G, G0, eV, baseAdj])
          simpa [hy_str, strShift] using this
        have h2 : Sum.elim x z v ≠ σ (pStr v k + 2) := by
          have := hy (Sum.inl v) (Sum.inr (eU.symm (Sum.inl (strShift (pStr v) 2))))
            (by simp [G, G0, eV, baseAdj])
          simpa [hy_str, strShift] using this
        have h1' : σ⁻¹ (Sum.elim x z v) ≠ pStr v k + 1 := fun h0 => h1 (by rw [← h0]; simp)
        have h2' : σ⁻¹ (Sum.elim x z v) ≠ pStr v k + 2 := fun h0 => h2 (by rw [← h0]; simp)
        have h3 := fin3_eq_of_ne_adds h1' h2'
        calc
          σ (pStr v k) = σ (σ⁻¹ (Sum.elim x z v)) := by rw [← h3]
          _ = Sum.elim x z v := by simp
      have hrenL : act n σ (wordL k) = x := funext fun i => hpin_eq (Sum.inl i)
      have hrenH : act h σ (wordH k) = z := funext fun j => hpin_eq (Sum.inr j)
      refine ⟨(k, σ), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hreal, hrenL, hrenH⟩
      · funext i
        cases hi : eU i with
        | inl s =>
          have hi' : i = eU.symm (Sum.inl s) := by rw [← hi]; simp
          rw [hi', hy_str]
        | inr j =>
          have hi' : i = eU.symm (Sum.inr j) := by rw [← hi]; simp
          rw [hi', hy_mk]
  rw [hbij]
  have hcount :
      (Finset.univ.filter (fun p : Fin m × P =>
        isReal p.1 = true ∧ act n p.2 (wordL p.1) = x ∧ act h p.2 (wordH p.1) = z)).card =
      Finset.univ.sum (fun σ : P => F (act n σ⁻¹ x) (act h σ⁻¹ z)) := by
    calc
      (Finset.univ.filter (fun p : Fin m × P =>
          isReal p.1 = true ∧ act n p.2 (wordL p.1) = x ∧ act h p.2 (wordH p.1) = z)).card
        = Finset.univ.sum (fun σ : P =>
            (Finset.univ.filter (fun k : Fin m =>
              isReal k = true ∧ act n σ (wordL k) = x ∧ act h σ (wordH k) = z)).card) := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
            exact hp
          · intro p₁ _ p₂ _ heq
            cases p₁; cases p₂
            simp only [Sigma.mk.inj_iff] at heq
            rcases heq with ⟨rfl, h2⟩
            exact Prod.ext (eq_of_heq h2) rfl
          · intro q hq
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
            exact ⟨(q.2, q.1), by simp [hq], rfl⟩
      _ = Finset.univ.sum (fun σ : P => F (act n σ⁻¹ x) (act h σ⁻¹ z)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hbi : (Finset.univ.filter (fun k : Fin m =>
              isReal k = true ∧ act n σ (wordL k) = x ∧ act h σ (wordH k) = z)).card =
              Fintype.card (Fin (F (act n σ⁻¹ x) (act h σ⁻¹ z))) := by
            rw [← Finset.card_univ]
            symm
            refine Finset.card_bij
              (fun j _ => eIdx.symm (Sum.inl ⟨(act n σ⁻¹ x, act h σ⁻¹ z), j⟩)) ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp [isReal, wordL, wordH, act_inv_right]
            · intro j₁ _ j₂ _ heq
              have h1 := eIdx.symm.injective heq
              have h2 := Sum.inl.inj h1
              exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rcases hk with ⟨hreal, hrenL, hrenH⟩
              cases he : eIdx k with
              | inl p =>
                rcases p with ⟨⟨wL, wH⟩, j⟩
                have hwL : wL = act n σ⁻¹ x := by
                  have h1 : act n σ wL = x := by simpa [wordL, he] using hrenL
                  rw [← h1, act_inv_left]
                have hwH : wH = act h σ⁻¹ z := by
                  have h1 : act h σ wH = z := by simpa [wordH, he] using hrenH
                  rw [← h1, act_inv_left]
                subst hwL; subst hwH
                refine ⟨j, Finset.mem_univ _, ?_⟩
                rw [← he]; simp
              | inr _ => simp [isReal, he] at hreal
          rw [hbi, Fintype.card_fin]
  rw [hcount]
  calc
    Finset.univ.sum (fun σ : P => F (act n σ⁻¹ x) (act h σ⁻¹ z))
      = Finset.univ.sum (fun _ : P => F x z) :=
        Finset.sum_congr rfl fun σ _ => hF σ⁻¹ x z
    _ = 6 * F x z := by
        rw [Finset.sum_const, card_perm_fin3, smul_eq_mul]

def isConst (h : ℕ) (z : W h) : Prop :=
  ∃ c : Fin 3, z = fun _ => c

def isCanon (h : ℕ) (hh : 0 < h) (w : W h) : Prop :=
  w ⟨0, hh⟩ = 0 ∧ ∃ i : Fin h, w i = 1 ∧ ∀ j : Fin h, j < i → w j = 0

lemma canon_not_const {h : ℕ} (hh : 0 < h) {w : W h} (hw : isCanon h hh w) :
    ¬ isConst h w := by
  rintro ⟨c, hc⟩
  rcases hw with ⟨hw0, i, hwi, _⟩
  have h1 : w ⟨0, hh⟩ = c := congrFun hc ⟨0, hh⟩
  have h2 : w i = c := congrFun hc i
  rw [hw0] at h1
  rw [hwi] at h2
  exact absurd (h1.trans h2.symm) (by decide)

lemma nonconst_equiv_canon {h : ℕ} (hh : 0 < h) :
    Function.Bijective (fun p : { w : W h // isCanon h hh w } × P =>
      (⟨act h p.2 p.1.1, fun hc => by
        rcases hc with ⟨c, hc⟩
        apply canon_not_const hh p.1.2
        refine ⟨p.2⁻¹ c, funext fun i => ?_⟩
        have := congrFun hc i
        change p.2 (p.1.1 i) = c at this
        rw [← this]; simp⟩ : { z : W h // ¬ isConst h z })) := by
  constructor
  · rintro ⟨⟨w₁, hw₁⟩, σ₁⟩ ⟨⟨w₂, hw₂⟩, σ₂⟩ heq
    have hact : act h σ₁ w₁ = act h σ₂ w₂ := congrArg Subtype.val heq
    rcases hw₁ with ⟨hw₁0, i₁, hwi₁, hlt₁⟩
    rcases hw₂ with ⟨hw₂0, i₂, hwi₂, hlt₂⟩
    have hσ0 : σ₁ 0 = σ₂ 0 := by
      have := congrFun hact ⟨0, hh⟩
      simpa [act, hw₁0, hw₂0] using this
    have hi_le : i₁ ≤ i₂ := by
      by_contra hgt
      push Not at hgt
      have h2 := hlt₁ i₂ hgt
      have := congrFun hact i₂
      simp only [act, h2, hwi₂] at this
      rw [hσ0] at this
      exact absurd (σ₂.injective this) (by decide)
    have hi_ge : i₂ ≤ i₁ := by
      by_contra hgt
      push Not at hgt
      have h1 := hlt₂ i₁ hgt
      have := congrFun hact i₁
      simp only [act, h1, hwi₁] at this
      rw [← hσ0] at this
      exact absurd (σ₁.injective this) (by decide)
    have hi : i₁ = i₂ := le_antisymm hi_le hi_ge
    subst hi
    have hσ1 : σ₁ 1 = σ₂ 1 := by
      have := congrFun hact i₁
      simpa [act, hwi₁, hwi₂] using this
    have hσ : σ₁ = σ₂ := perm_eq_of_01 hσ0 hσ1
    subst hσ
    have hw : w₁ = w₂ := funext fun j => σ₁.injective (congrFun hact j)
    exact Prod.ext (Subtype.ext hw) rfl
  · rintro ⟨z, hz⟩
    have hex : ∃ n : ℕ, ∃ hn : n < h, z ⟨n, hn⟩ ≠ z ⟨0, hh⟩ := by
      by_contra hall
      push Not at hall
      apply hz
      exact ⟨z ⟨0, hh⟩, funext fun ⟨n, hn⟩ => hall n hn⟩
    let n₀ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    rcases hn₀_spec with ⟨hn₀_lt, hzne⟩
    have hmin : ∀ j : Fin h, j < ⟨n₀, hn₀_lt⟩ → z j = z ⟨0, hh⟩ := by
      intro ⟨j, hj⟩ hlt
      by_contra hne
      have hle : n₀ ≤ j := Nat.find_min' hex ⟨hj, hne⟩
      exact absurd hlt (not_lt.mpr hle)
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_01 (z ⟨0, hh⟩) (z ⟨n₀, hn₀_lt⟩) hzne.symm
    let w : W h := act h σ⁻¹ z
    have hw_canon : isCanon h hh w := by
      refine ⟨?_, ⟨n₀, hn₀_lt⟩, ?_, ?_⟩
      · change σ⁻¹ (z ⟨0, hh⟩) = 0
        rw [← hσ0]; simp
      · change σ⁻¹ (z ⟨n₀, hn₀_lt⟩) = 1
        rw [← hσ1]; simp
      · intro j hj
        change σ⁻¹ (z j) = 0
        rw [hmin j hj, ← hσ0]; simp
    refine ⟨(⟨w, hw_canon⟩, σ), Subtype.ext ?_⟩
    exact act_inv_right h σ z

lemma card_const {h : ℕ} (hh : 0 < h) :
    (Finset.univ.filter (isConst h)).card = 3 := by
  have hbi : (Finset.univ.filter (isConst h)).card = Fintype.card (Fin 3) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (c : Fin 3) _ => (fun _ : Fin h => c)) ?_ ?_ ?_
    · intro c _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨c, rfl⟩
    · intro c₁ _ c₂ _ heq
      exact congrFun heq ⟨0, hh⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨c, rfl⟩
      exact ⟨c, Finset.mem_univ _, rfl⟩
  rw [hbi, Fintype.card_fin]

lemma card_canon {h : ℕ} (hh : 0 < h) :
    Fintype.card { w : W h // isCanon h hh w } = (3 ^ h - 3) / 6 := by
  have h1 : Fintype.card ({ w : W h // isCanon h hh w } × P) =
      Fintype.card { z : W h // ¬ isConst h z } :=
    Fintype.card_of_bijective (nonconst_equiv_canon hh)
  rw [Fintype.card_prod] at h1
  have hP6 : Fintype.card P = 6 := by
    rw [← Finset.card_univ]
    exact card_perm_fin3
  rw [hP6] at h1
  have hnonconst : Fintype.card { z : W h // ¬ isConst h z } = 3 ^ h - 3 := by
    rw [Fintype.card_subtype]
    have hcompl : (Finset.univ.filter (fun z : W h => ¬ isConst h z)).card +
        (Finset.univ.filter (isConst h)).card = Fintype.card (W h) := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_univ
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        tauto
      · rw [Finset.disjoint_left]
        intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1 h2
    have hW : Fintype.card (W h) = 3 ^ h := by
      simp [W, Fintype.card_pi, Fintype.card_fin]
    rw [card_const hh, hW] at hcompl
    omega
  rw [hnonconst] at h1
  omega

lemma sym_const_eq {l r h : ℕ} (_hh : 0 < h) (a : W l → ℕ) (b : W r → ℕ)
    (ha : ∀ s : P, s 0 = 0 → ∀ x, a (act l s x) = a x)
    (hb : ∀ s : P, s 0 = 0 → ∀ y, b (act r s y) = b y)
    (x : W l) (y : W r) :
    sym a b x y = 2 * Finset.univ.sum (fun c : Fin 3 =>
      a (act l (Equiv.swap c 0) x) * b (act r (Equiv.swap c 0) y)) := by
  have hstep : ∀ s : P,
      a (act l s x) * b (act r s y) =
      a (act l (Equiv.swap (s⁻¹ 0) 0) x) * b (act r (Equiv.swap (s⁻¹ 0) 0) y) := by
    intro s
    let t : P := s * (Equiv.swap (s⁻¹ 0) 0)⁻¹
    have ht0 : t 0 = 0 := by
      change s ((Equiv.swap (s⁻¹ 0) 0)⁻¹ 0) = 0
      simp
    have hs : s = t * Equiv.swap (s⁻¹ 0) 0 := by simp [t]
    have h1 : a (act l s x) = a (act l (Equiv.swap (s⁻¹ 0) 0) x) := by
      have := ha t ht0 (act l (Equiv.swap (s⁻¹ 0) 0) x)
      rwa [← act_mul, ← hs] at this
    have h2 : b (act r s y) = b (act r (Equiv.swap (s⁻¹ 0) 0) y) := by
      have := hb t ht0 (act r (Equiv.swap (s⁻¹ 0) 0) y)
      rwa [← act_mul, ← hs] at this
    rw [h1, h2]
  calc
    sym a b x y
      = Finset.univ.sum (fun s : P =>
          a (act l (Equiv.swap (s⁻¹ 0) 0) x) * b (act r (Equiv.swap (s⁻¹ 0) 0) y)) :=
        Finset.sum_congr rfl fun s _ => hstep s
    _ = Finset.univ.sum (fun c : Fin 3 =>
          (Finset.univ.filter (fun s : P => s⁻¹ 0 = c)).sum (fun _ =>
            a (act l (Equiv.swap c 0) x) * b (act r (Equiv.swap c 0) y))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : P => s⁻¹ 0) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s hs => ?_
        have hsc : s⁻¹ 0 = c := (Finset.mem_filter.mp hs).2
        rw [hsc]
    _ = Finset.univ.sum (fun c : Fin 3 =>
          2 * (a (act l (Equiv.swap c 0) x) * b (act r (Equiv.swap c 0) y))) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_const, card_perm_inv_eval_zero c, smul_eq_mul]
    _ = 2 * Finset.univ.sum (fun c : Fin 3 =>
          a (act l (Equiv.swap c 0) x) * b (act r (Equiv.swap c 0) y)) := by
        rw [Finset.mul_sum]

lemma main_aux (l r h : ℕ) (T : W l → W r → ℕ) :
    let k := (3 ^ h - 3) / 6
    (∃ (u v D : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)), 0 < D ∧
      ∀ x y, D * T x y = Finset.univ.sum (fun z : W h =>
        count G x z * count H y z)) ↔
    ∃ (D : ℕ) (a : W l → ℕ) (b : W r → ℕ)
        (f : Fin k → W l → ℕ) (g : Fin k → W r → ℕ), 0 < D ∧
      (∀ s : P, h = 0 ∨ s 0 = 0 →
        (∀ x, a (act l s x) = a x) ∧ (∀ y, b (act r s y) = b y)) ∧
      ∀ x y, D * T x y = sym a b x y +
        Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y) := by
  intro k
  by_cases hh : h = 0
  · subst hh
    have hk0 : k = 0 := by decide
    constructor
    · rintro ⟨u, v, D, G, H, hD, hT⟩
      let z₀ : W 0 := Fin.elim0
      refine ⟨6 * D, fun x => count G x z₀, fun y => count H y z₀,
        fun i => Fin.elim0 (hk0 ▸ i), fun i => Fin.elim0 (hk0 ▸ i),
        by omega, ?_, ?_⟩
      · intro s _
        have hz : act 0 s z₀ = z₀ := funext fun i => Fin.elim0 i
        refine ⟨fun x => ?_, fun y => ?_⟩
        · simpa [hz] using count_act G s x z₀
        · simpa [hz] using count_act H s y z₀
      · intro x y
        have hsum0 : Finset.univ.sum (fun i : Fin k =>
            sym ((fun i => Fin.elim0 (hk0 ▸ i)) i) ((fun i => Fin.elim0 (hk0 ▸ i)) i) x y) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Fin.elim0 (hk0 ▸ i)
        rw [hsum0, add_zero]
        have hW0 : Finset.univ.sum (fun z : W 0 => count G x z * count H y z) =
            count G x z₀ * count H y z₀ := by
          have huniv : (Finset.univ : Finset (W 0)) = {z₀} := by
            ext z
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            funext i; exact Fin.elim0 i
          rw [huniv, Finset.sum_singleton]
        have hsym : sym (fun x => count G x z₀) (fun y => count H y z₀) x y =
            6 * (count G x z₀ * count H y z₀) := by
          unfold sym
          have hterm : ∀ s : P, count G (act l s x) z₀ * count H (act r s y) z₀ =
              count G x z₀ * count H y z₀ := by
            intro s
            have hz : act 0 s z₀ = z₀ := funext fun i => Fin.elim0 i
            conv_lhs => rw [← hz]
            rw [count_act G s x z₀, count_act H s y z₀]
          calc
            Finset.univ.sum (fun s : P => count G (act l s x) z₀ * count H (act r s y) z₀)
              = Finset.univ.sum (fun _ : P => count G x z₀ * count H y z₀) :=
                Finset.sum_congr rfl fun s _ => hterm s
            _ = 6 * (count G x z₀ * count H y z₀) := by
                rw [Finset.sum_const, card_perm_fin3, smul_eq_mul]
        rw [hsym, ← hW0, ← hT x y, mul_assoc]
    · rintro ⟨D, a, b, f, g, hD, hinv, hT⟩
      let A : W l → W 0 → ℕ := fun x _ => a x
      let B : W r → W 0 → ℕ := fun y _ => b y
      have hAinv : ∀ (s : P) (x : W l) (z : W 0), A (act l s x) (act 0 s z) = A x z :=
        fun s x _ => (hinv s (Or.inl rfl)).1 x
      have hBinv : ∀ (s : P) (y : W r) (z : W 0), B (act r s y) (act 0 s z) = B y z :=
        fun s y _ => (hinv s (Or.inl rfl)).2 y
      obtain ⟨u, G, hG⟩ := realizeHalfTable A hAinv
      obtain ⟨v, H, hH⟩ := realizeHalfTable B hBinv
      refine ⟨u, v, 6 * D, G, H, by omega, fun x y => ?_⟩
      have hW0 : Finset.univ.sum (fun z : W 0 => count G x z * count H y z) =
          (6 * a x) * (6 * b y) := by
        let z₀ : W 0 := Fin.elim0
        have huniv : (Finset.univ : Finset (W 0)) = {z₀} := by
          ext z
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext i; exact Fin.elim0 i
        rw [huniv, Finset.sum_singleton, hG x z₀, hH y z₀]
      have hsum0 : Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Fin.elim0 (hk0 ▸ i)
      have hsym : sym a b x y = 6 * (a x * b y) := by
        unfold sym
        calc
          Finset.univ.sum (fun s : P => a (act l s x) * b (act r s y))
            = Finset.univ.sum (fun _ : P => a x * b y) :=
              Finset.sum_congr rfl fun s _ => by
                rw [(hinv s (Or.inl rfl)).1 x, (hinv s (Or.inl rfl)).2 y]
          _ = 6 * (a x * b y) := by
              rw [Finset.sum_const, card_perm_fin3, smul_eq_mul]
      rw [hW0, mul_assoc, hT x y, hsum0, add_zero, hsym]
      ring
  · have hpos : 0 < h := Nat.pos_of_ne_zero hh
    let eCan : Fin k ≃ { w : W h // isCanon h hpos w } :=
      Fintype.equivOfCardEq (by simp [k, card_canon hpos])
    let eNonConst : (Fin k × P) ≃ { z : W h // ¬ isConst h z } :=
      (Equiv.prodCongr eCan (Equiv.refl P)).trans
        (Equiv.ofBijective _ (nonconst_equiv_canon hpos))
    have hsplit_Wh : ∀ F : W h → ℕ,
        Finset.univ.sum F =
        Finset.univ.sum (fun c : Fin 3 => F (fun _ => c)) +
        Finset.univ.sum (fun i : Fin k => Finset.univ.sum (fun s : P =>
          F (act h s (eCan i).1))) := by
      intro F
      have hpart : Finset.univ.sum F =
          (Finset.univ.filter (isConst h)).sum F +
          (Finset.univ.filter (fun z => ¬ isConst h z)).sum F := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hpart]
      congr 1
      · symm
        refine Finset.sum_bij (fun (c : Fin 3) _ => (fun _ : Fin h => c)) ?_ ?_ ?_ ?_
        · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl⟩⟩
        · intro c₁ _ c₂ _ heq; exact congrFun heq ⟨0, hpos⟩
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨c, rfl⟩
          exact ⟨c, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      · calc
          (Finset.univ.filter (fun z => ¬ isConst h z)).sum F
            = Finset.univ.sum (fun z : { z : W h // ¬ isConst h z } => F z.1) := by
              rw [Finset.sum_subtype (Finset.univ.filter (fun z => ¬ isConst h z))
                (p := fun z => ¬ isConst h z) (fun _ => by simp)]
          _ = Finset.univ.sum (fun p : Fin k × P => F (eNonConst p).1) := by
              symm
              exact Fintype.sum_equiv eNonConst _ _ fun _ => rfl
          _ = Finset.univ.sum (fun i : Fin k => Finset.univ.sum (fun s : P =>
                F (act h s (eCan i).1))) := by
              rw [Fintype.sum_prod_type]
              rfl
    constructor
    · rintro ⟨u, v, D, G, H, hD, hT⟩
      let z₀ : W h := fun _ => 0
      let a : W l → ℕ := fun x => count G x z₀
      let b : W r → ℕ := fun y => count H y z₀
      let f : Fin k → W l → ℕ := fun i x => 2 * count G x (eCan i).1
      let g : Fin k → W r → ℕ := fun i y => count H y (eCan i).1
      have ha_inv : ∀ s : P, s 0 = 0 → ∀ x, a (act l s x) = a x := by
        intro s hs0 x
        have hz : act h s z₀ = z₀ := funext fun _ => hs0
        change count G (act l s x) z₀ = count G x z₀
        conv_lhs => rw [← hz]
        exact count_act G s x z₀
      have hb_inv : ∀ s : P, s 0 = 0 → ∀ y, b (act r s y) = b y := by
        intro s hs0 y
        have hz : act h s z₀ = z₀ := funext fun _ => hs0
        change count H (act r s y) z₀ = count H y z₀
        conv_lhs => rw [← hz]
        exact count_act H s y z₀
      refine ⟨2 * D, a, b, f, g, by omega, ?_, ?_⟩
      · intro s hs
        rcases hs with h0 | hs0
        · exact absurd h0 hh
        · exact ⟨ha_inv s hs0, hb_inv s hs0⟩
      · intro x y
        rw [mul_assoc, hT x y, hsplit_Wh, mul_add]
        congr 1
        · rw [sym_const_eq hpos a b ha_inv hb_inv x y]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          have hz : act h (Equiv.swap c 0) (fun _ => c) = z₀ := by
            funext _; simp [act, z₀]
          change count G x (fun _ => c) * count H y (fun _ => c) =
            count G (act l (Equiv.swap c 0) x) z₀ * count H (act r (Equiv.swap c 0) y) z₀
          rw [← hz, count_act G, count_act H]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold sym
          calc
            2 * Finset.univ.sum (fun s : P =>
                count G x (act h s (eCan i).1) * count H y (act h s (eCan i).1))
              = Finset.univ.sum (fun s : P =>
                  2 * (count G x (act h s (eCan i).1) * count H y (act h s (eCan i).1))) := by
                rw [Finset.mul_sum]
            _ = Finset.univ.sum (fun s : P =>
                  (2 * count G (act l s⁻¹ x) (eCan i).1) * count H (act r s⁻¹ y) (eCan i).1) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have h1 := count_act G s⁻¹ x (act h s (eCan i).1)
                have h2 := count_act H s⁻¹ y (act h s (eCan i).1)
                rw [act_inv_left] at h1 h2
                rw [h1, h2, mul_assoc]
            _ = Finset.univ.sum (fun s : P => f i (act l s x) * g i (act r s y)) := by
                exact Fintype.sum_equiv (Equiv.inv P) _ _ fun _ => rfl
    · rintro ⟨D, a, b, f, g, hD, hinv, hT⟩
      have ha_inv : ∀ s : P, s 0 = 0 → ∀ x, a (act l s x) = a x :=
        fun s hs0 => (hinv s (Or.inr hs0)).1
      have hb_inv : ∀ s : P, s 0 = 0 → ∀ y, b (act r s y) = b y :=
        fun s hs0 => (hinv s (Or.inr hs0)).2
      let A : W l → W h → ℕ := fun x z =>
        if hz : isConst h z then
          2 * a (act l (Equiv.swap (z ⟨0, hpos⟩) 0) x)
        else
          let p := eNonConst.symm ⟨z, hz⟩
          f p.1 (act l p.2⁻¹ x)
      let B : W r → W h → ℕ := fun y z =>
        if hz : isConst h z then
          b (act r (Equiv.swap (z ⟨0, hpos⟩) 0) y)
        else
          let p := eNonConst.symm ⟨z, hz⟩
          g p.1 (act r p.2⁻¹ y)
      have hconst_act : ∀ (s : P) (z : W h), isConst h (act h s z) ↔ isConst h z := by
        intro s z
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨s⁻¹ c, funext fun i => ?_⟩
          have := congrFun hc i
          change s (z i) = c at this
          rw [← this]; simp
        · rintro ⟨c, hc⟩
          exact ⟨s c, funext fun i => by simp [act, hc]⟩
      have hnonconst_symm : ∀ (s : P) (z : W h) (hz : ¬ isConst h z),
          eNonConst.symm ⟨act h s z, fun h1 => hz ((hconst_act s z).mp h1)⟩ =
          ((eNonConst.symm ⟨z, hz⟩).1, s * (eNonConst.symm ⟨z, hz⟩).2) := by
        intro s z hz
        set p := eNonConst.symm ⟨z, hz⟩ with hp
        have hp_eq : (eNonConst p).1 = z := congrArg Subtype.val (eNonConst.apply_symm_apply ⟨z, hz⟩)
        apply eNonConst.injective
        apply Subtype.ext
        rw [eNonConst.apply_symm_apply]
        change act h s z = act h (s * p.2) (eCan p.1).1
        rw [act_mul, ← hp_eq]
        rfl
      have hA_inv : ∀ (s : P) (x : W l) (z : W h), A (act l s x) (act h s z) = A x z := by
        intro s x z
        by_cases hz : isConst h z
        · have hsz : isConst h (act h s z) := (hconst_act s z).mpr hz
          simp only [A, hz, hsz, dite_true]
          congr 1
          let c := z ⟨0, hpos⟩
          let t : P := Equiv.swap (s c) 0 * s * (Equiv.swap c 0)⁻¹
          have ht0 : t 0 = 0 := by
            change Equiv.swap (s c) 0 (s ((Equiv.swap c 0)⁻¹ 0)) = 0
            simp
          have hseq : Equiv.swap (s c) 0 * s = t * Equiv.swap c 0 := by simp [t]
          change a (act l (Equiv.swap (s c) 0) (act l s x)) = a (act l (Equiv.swap c 0) x)
          rw [← act_mul, hseq, act_mul, ha_inv t ht0]
        · have hnsz : ¬ isConst h (act h s z) := fun h1 => hz ((hconst_act s z).mp h1)
          simp only [A, hz, hnsz, dite_false]
          rw [hnonconst_symm s z hz]
          simp only [mul_inv_rev, act_mul, act_inv_left]
      have hB_inv : ∀ (s : P) (y : W r) (z : W h), B (act r s y) (act h s z) = B y z := by
        intro s y z
        by_cases hz : isConst h z
        · have hsz : isConst h (act h s z) := (hconst_act s z).mpr hz
          simp only [B, hz, hsz, dite_true]
          let c := z ⟨0, hpos⟩
          let t : P := Equiv.swap (s c) 0 * s * (Equiv.swap c 0)⁻¹
          have ht0 : t 0 = 0 := by
            change Equiv.swap (s c) 0 (s ((Equiv.swap c 0)⁻¹ 0)) = 0
            simp
          have hseq : Equiv.swap (s c) 0 * s = t * Equiv.swap c 0 := by simp [t]
          change b (act r (Equiv.swap (s c) 0) (act r s y)) = b (act r (Equiv.swap c 0) y)
          rw [← act_mul, hseq, act_mul, hb_inv t ht0]
        · have hnsz : ¬ isConst h (act h s z) := fun h1 => hz ((hconst_act s z).mp h1)
          simp only [B, hz, hnsz, dite_false]
          rw [hnonconst_symm s z hz]
          simp only [mul_inv_rev, act_mul, act_inv_left]
      obtain ⟨u, G, hG⟩ := realizeHalfTable A hA_inv
      obtain ⟨v, H, hH⟩ := realizeHalfTable B hB_inv
      refine ⟨u, v, 36 * D, G, H, by omega, fun x y => ?_⟩
      have hAB_sum : Finset.univ.sum (fun z : W h => A x z * B y z) = D * T x y := by
        rw [hsplit_Wh, hT x y]
        congr 1
        · rw [sym_const_eq hpos a b ha_inv hb_inv x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc : isConst h (fun _ : Fin h => c) := ⟨c, rfl⟩
          simp only [A, B, hc, dite_true, mul_assoc]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hterm : ∀ s : P, A x (act h s (eCan i).1) * B y (act h s (eCan i).1) =
              f i (act l s⁻¹ x) * g i (act r s⁻¹ y) := by
            intro s
            have hnc : ¬ isConst h (act h s (eCan i).1) := fun h1 =>
              canon_not_const hpos (eCan i).2 ((hconst_act s (eCan i).1).mp h1)
            have hsymm : eNonConst.symm ⟨act h s (eCan i).1, hnc⟩ = (i, s) := by
              apply eNonConst.injective
              apply Subtype.ext
              rw [eNonConst.apply_symm_apply]
              rfl
            simp only [A, B, hnc, dite_false, hsymm]
          calc
            Finset.univ.sum (fun s : P => A x (act h s (eCan i).1) * B y (act h s (eCan i).1))
              = Finset.univ.sum (fun s : P => f i (act l s⁻¹ x) * g i (act r s⁻¹ y)) :=
                Finset.sum_congr rfl fun s _ => hterm s
            _ = sym (f i) (g i) x y :=
                Fintype.sum_equiv (Equiv.inv P) _ _ fun _ => rfl
      calc
        36 * D * T x y = 36 * (D * T x y) := by ring
        _ = 36 * Finset.univ.sum (fun z : W h => A x z * B y z) := by rw [hAB_sum]
        _ = Finset.univ.sum (fun z : W h => (6 * A x z) * (6 * B y z)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ = Finset.univ.sum (fun z : W h => count G x z * count H y z) := by
            refine Finset.sum_congr rfl fun z _ => by rw [hG x z, hH y z]

noncomputable def lhsSumAux {l r h u v : ℕ}
    (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
    (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)) (x : W l) (y : W r) : ℕ :=
  Finset.univ.sum (fun z : W h => count G x z * count H y z)

noncomputable def rhsSumAux {l r k : ℕ}
    (a : W l → ℕ) (b : W r → ℕ) (f : Fin k → W l → ℕ) (g : Fin k → W r → ℕ)
    (x : W l) (y : W r) : ℕ :=
  sym a b x y + Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y)

lemma main_aux_wrapped (l r h : ℕ) (T : W l → W r → ℕ) :
    (∃ (u v D : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)), 0 < D ∧
      ∀ x y, D * T x y = lhsSumAux G H x y) ↔
    ∃ (D : ℕ) (a : W l → ℕ) (b : W r → ℕ)
        (f : Fin ((3 ^ h - 3) / 6) → W l → ℕ) (g : Fin ((3 ^ h - 3) / 6) → W r → ℕ), 0 < D ∧
      (∀ s : P, h = 0 ∨ s 0 = 0 →
        (∀ x, a (act l s x) = a x) ∧ (∀ y, b (act r s y) = b y)) ∧
      ∀ x y, D * T x y = rhsSumAux a b f g x y :=
  main_aux l r h T

end PEqualNP.Outside.L_pcx_681_aux

theorem PEqualNP.Outside.L_pcx_681 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ l r h : ℕ,
  let W := fun n : ℕ => Fin n → Fin 3
  let P := Equiv.Perm (Fin 3)
  let act := fun (n : ℕ) (s : P) (x : W n) (i : Fin n) => s (x i)
  let count := fun (n k : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin k))
      (x : W n) (z : W h) =>
    (Finset.univ.filter (fun y : W k =>
      let c := Sum.elim (Sum.elim x z) y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let sym := fun (a : W l → ℕ) (b : W r → ℕ) (x : W l) (y : W r) =>
    Finset.univ.sum (fun s : P => a (act l s x) * b (act r s y))
  let k := (3 ^ h - 3) / 6
  ∀ T : W l → W r → ℕ,
    (∃ (u v D : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)), 0 < D ∧
      ∀ x y, D * T x y = Finset.univ.sum (fun z : W h =>
        count l u G x z * count r v H y z)) ↔
    ∃ (D : ℕ) (a : W l → ℕ) (b : W r → ℕ)
        (f : Fin k → W l → ℕ) (g : Fin k → W r → ℕ), 0 < D ∧
      (∀ s : P, h = 0 ∨ s 0 = 0 →
        (∀ x, a (act l s x) = a x) ∧ (∀ y, b (act r s y) = b y)) ∧
      ∀ x y, D * T x y = sym a b x y +
        Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y) := by
  let _inst : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro l r h W P act count sym k T
  have hmain := PEqualNP.Outside.L_pcx_681_aux.main_aux_wrapped l r h T
  have hcnt_eq : ∀ (n u : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin u))
      (x : Fin n → Fin 3) (z : Fin h → Fin 3),
      count n u G x z = PEqualNP.Outside.L_pcx_681_aux.count G x z := by
    intro n u G x z
    unfold PEqualNP.Outside.L_pcx_681_aux.count PEqualNP.Outside.L_pcx_681_aux.validExt
    dsimp only [count]
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsym_eq : ∀ (a : (Fin l → Fin 3) → ℕ) (b : (Fin r → Fin 3) → ℕ)
      (x : Fin l → Fin 3) (y : Fin r → Fin 3),
      sym a b x y = PEqualNP.Outside.L_pcx_681_aux.sym a b x y := by
    intro a b x y
    unfold PEqualNP.Outside.L_pcx_681_aux.sym
    dsimp only [sym]
    exact Finset.sum_congr (by ext s; simp) fun s _ => rfl
  have hL :
      (∃ (u v D : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
          (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)), 0 < D ∧
        ∀ x y, D * T x y = Finset.univ.sum (fun z : W h =>
          count l u G x z * count r v H y z)) ↔
      (∃ (u v D : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin u))
          (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin v)), 0 < D ∧
        ∀ x y, D * T x y = PEqualNP.Outside.L_pcx_681_aux.lhsSumAux G H x y) := by
    refine exists_congr fun u => exists_congr fun v => exists_congr fun D =>
      exists_congr fun G => exists_congr fun H => and_congr_right fun _ =>
        forall_congr' fun x => forall_congr' fun y => ?_
    have hs : Finset.univ.sum (fun z : W h => count l u G x z * count r v H y z) =
        PEqualNP.Outside.L_pcx_681_aux.lhsSumAux G H x y := by
      unfold PEqualNP.Outside.L_pcx_681_aux.lhsSumAux
      exact Finset.sum_congr (by ext z; simp) fun z _ => by rw [hcnt_eq, hcnt_eq]
    rw [hs]
  have hR :
      (∃ (D : ℕ) (a : W l → ℕ) (b : W r → ℕ)
          (f : Fin k → W l → ℕ) (g : Fin k → W r → ℕ), 0 < D ∧
        (∀ s : P, h = 0 ∨ s 0 = 0 →
          (∀ x, a (act l s x) = a x) ∧ (∀ y, b (act r s y) = b y)) ∧
        ∀ x y, D * T x y = sym a b x y +
          Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y)) ↔
      (∃ (D : ℕ) (a : PEqualNP.Outside.L_pcx_681_aux.W l → ℕ)
          (b : PEqualNP.Outside.L_pcx_681_aux.W r → ℕ)
          (f : Fin ((3 ^ h - 3) / 6) → PEqualNP.Outside.L_pcx_681_aux.W l → ℕ)
          (g : Fin ((3 ^ h - 3) / 6) → PEqualNP.Outside.L_pcx_681_aux.W r → ℕ), 0 < D ∧
        (∀ s : PEqualNP.Outside.L_pcx_681_aux.P, h = 0 ∨ s 0 = 0 →
          (∀ x, a (PEqualNP.Outside.L_pcx_681_aux.act l s x) = a x) ∧
          (∀ y, b (PEqualNP.Outside.L_pcx_681_aux.act r s y) = b y)) ∧
        ∀ x y, D * T x y = PEqualNP.Outside.L_pcx_681_aux.rhsSumAux a b f g x y) := by
    refine exists_congr fun D => exists_congr fun a => exists_congr fun b =>
      exists_congr fun f => exists_congr fun g => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun x => forall_congr' fun y => ?_
    have hs : sym a b x y + Finset.univ.sum (fun i : Fin k => sym (f i) (g i) x y) =
        PEqualNP.Outside.L_pcx_681_aux.rhsSumAux a b f g x y := by
      unfold PEqualNP.Outside.L_pcx_681_aux.rhsSumAux
      rw [hsym_eq]
      congr 1
      exact Finset.sum_congr (by ext i; simp) fun i _ => hsym_eq (f i) (g i) x y
    rw [hs]
  exact hL.trans (hmain.trans hR.symm)
