import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_479_aux

open Equiv Finset

def E (q : ℕ) : Fin (2*q) ≃ Fin q ⊕ Fin q where
  toFun x := if h : x.val < q then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - q, by omega⟩
  invFun := Sum.elim (fun t => ⟨t.val, by omega⟩) (fun s => ⟨s.val + q, by omega⟩)
  left_inv x := by
    by_cases h : x.val < q
    · simp [h]
    · simp only [h, dite_false, Sum.elim_inr]
      ext; simp; omega
  right_inv y := by
    rcases y with t | s
    · simp [t.isLt]
    · simp

theorem lt_iff (q : ℕ) (x : Fin (2*q)) : x.val < q ↔ (E q x).isLeft = true := by
  by_cases h : x.val < q <;> simp [E, h]

def L (q : ℕ) (φ : Perm (Fin q ⊕ Fin q)) : Perm (Fin (2*q)) := (E q).trans (φ.trans (E q).symm)

theorem L_eq (q : ℕ) (φ : Perm (Fin q ⊕ Fin q)) (x y : Fin (2*q)) :
    L q φ x = y ↔ φ (E q x) = E q y := by
  simp only [L, Equiv.trans_apply]
  constructor
  · rintro rfl; simp
  · intro h; rw [h]; simp

theorem L_inj (q : ℕ) : Function.Injective (L q) := by
  intro a b h
  ext x
  have := congrArg (fun f => f ((E q).symm x)) h
  simpa [L] using this

def gr {V : Type} [Fintype V] [DecidableEq V] (σ : Perm V) : Finset (V × V) :=
  univ.filter (fun c => σ c.1 = c.2)

theorem mem_gr {V : Type} [Fintype V] [DecidableEq V] (σ : Perm V) (x y : V) :
    (x, y) ∈ gr σ ↔ σ x = y := by
  simp [gr]

theorem gr_inj {V : Type} [Fintype V] [DecidableEq V] : Function.Injective (gr (V := V)) := by
  intro a b h
  ext x
  have : (x, a x) ∈ gr b := h ▸ (mem_gr a x (a x)).2 rfl
  exact ((mem_gr b x (a x)).1 this).symm

theorem key_inj {V : Type} (s : V → Prop) (σ σ' ρ : Perm V)
    (hρ : ∀ x y, ρ x = y ↔ (((s x ↔ s y) ∧ σ x = y ∧ σ' x = y) ∨
      (¬(s x ↔ s y) ∧ (σ x = y ∨ σ' x = y))))
    (hR : ∀ x, s x → (s (σ x) ↔ s (σ' x))) : ρ = σ := by
  have h1 : ∀ x, ((s x ∧ s (σ x)) ∨ ¬(s x ↔ s (σ x))) → ρ x = σ x := by
    intro x hx
    by_cases hP : (s x ↔ s (σ x))
    · have hsx : s x ∧ s (σ x) := by tauto
      have h2 := (hρ x (ρ x)).1 rfl
      rcases h2 with ⟨_, h3, _⟩ | ⟨h3, h4⟩
      · exact h3.symm
      · have hs' := (hR x hsx.1).1 hsx.2
        rcases h4 with h4 | h4
        · exact h4.symm
        · exfalso; apply h3; rw [← h4]; tauto
    · exact (hρ x (σ x)).2 (Or.inr ⟨hP, Or.inl rfl⟩)
  ext x
  by_cases hsx : s x
  · by_cases hsy : s (σ x)
    · exact (h1 x (Or.inl ⟨hsx, hsy⟩))
    · exact (h1 x (Or.inr (by tauto)))
  · by_cases hsy : s (σ x)
    · exact (h1 x (Or.inr (by tauto)))
    · have h2 := (hρ x (ρ x)).1 rfl
      rcases h2 with ⟨_, h3, _⟩ | ⟨h3, h4⟩
      · exact h3.symm
      · rcases h4 with h4 | h4
        · exact h4.symm
        · exfalso
          have hy : s (ρ x) := by tauto
          set x0 := σ.symm (ρ x) with hx0
          have hσx0 : σ x0 = ρ x := by simp [hx0]
          have h5 : ρ x0 = σ x0 := by
            apply h1
            by_cases hs0 : s x0
            · left; exact ⟨hs0, hσx0 ▸ hy⟩
            · right; rw [hσx0]; tauto
          have : x0 = x := ρ.injective (h5.trans hσx0)
          rw [this] at hσx0
          exact hsy (hσx0 ▸ hy)

theorem exists_perm {α : Type} [Fintype α] [DecidableEq α] (A B : Finset α) (h : A.card = B.card) :
    ∃ τ : Perm α, ∀ x, x ∈ A ↔ τ x ∈ B := by
  have e1 : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq (by simp [h])
  have e2 : {x // ¬ x ∈ A} ≃ {x // ¬ x ∈ B} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h])
  refine ⟨Equiv.subtypeCongr e1 e2, fun x => ?_⟩
  by_cases hx : x ∈ A
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hx, true_iff]
    exact (e1 ⟨x, hx⟩).2
  · simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hx, false_iff]
    exact (e2 ⟨x, hx⟩).2

theorem tau_ex (q : ℕ) (U0 U : Finset (Fin q)) (h : U0.card = U.card) :
    ∃ τ : Perm (Fin q ⊕ Fin q), (∀ t, (τ (Sum.inl t)).isRight = true ↔ t ∈ U0) ∧
      (∀ s, (τ (Sum.inr s)).isRight = true ↔ s ∉ U) := by
  obtain ⟨τ, hτ⟩ := exists_perm (U0.disjSum Uᶜ) ((∅ : Finset (Fin q)).disjSum univ) (by
    rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_compl, h]
    have : U.card ≤ q := by simpa using Finset.card_le_univ U
    simp; omega)
  refine ⟨τ, fun t => ?_, fun s => ?_⟩
  · have := hτ (Sum.inl t)
    rcases hz : τ (Sum.inl t) with z | z <;> rw [hz] at this <;> simp at this <;> simp [this]
  · have := hτ (Sum.inr s)
    rcases hz : τ (Sum.inr s) with z | z <;> rw [hz] at this <;> simp at this <;> simp [this]

noncomputable def tauU (q : ℕ) (U0 U : Finset (Fin q)) : Perm (Fin q ⊕ Fin q) :=
  if h : U0.card = U.card then Classical.choose (tau_ex q U0 U h) else 1

theorem tauU_spec (q : ℕ) (U0 U : Finset (Fin q)) (h : U0.card = U.card) :
    (∀ t, (tauU q U0 U (Sum.inl t)).isRight = true ↔ t ∈ U0) ∧
      (∀ s, (tauU q U0 U (Sum.inr s)).isRight = true ↔ s ∉ U) := by
  rw [tauU, dite_eq_left h]; exact Classical.choose_spec (tau_ex q U0 U h)

theorem sumCongr_isLeft {α β : Type} (a : Perm α) (b : Perm β) (z : α ⊕ β) :
    (Equiv.sumCongr a b z).isLeft = z.isLeft := by
  cases z <;> simp

theorem E_L (q : ℕ) (φ : Perm (Fin q ⊕ Fin q)) (x : Fin (2*q)) : E q (L q φ x) = φ (E q x) := by
  simp [L]

abbrev Dom (q : ℕ) := Perm (Fin q) × Perm (Fin q) × {U // U ∈ powersetCard (q/2) (univ : Finset (Fin q))}

noncomputable def phi (q : ℕ) (U0 : Finset (Fin q)) (g : Dom q) : Perm (Fin q ⊕ Fin q) :=
  (tauU q U0 g.2.2.1).trans (Equiv.sumCongr g.1 g.2.1)

theorem phi_isRight (q : ℕ) (U0 : Finset (Fin q)) (hU0 : U0.card = q/2) (g : Dom q) :
    (∀ t, (phi q U0 g (Sum.inl t)).isRight = true ↔ t ∈ U0) ∧
      (∀ s, (phi q U0 g (Sum.inr s)).isRight = true ↔ s ∉ g.2.2.1) := by
  have hU : U0.card = g.2.2.1.card := by rw [hU0, (Finset.mem_powersetCard.1 g.2.2.2).2]
  obtain ⟨h1, h2⟩ := tauU_spec q U0 g.2.2.1 hU
  have hr : ∀ z, (phi q U0 g z).isRight = (tauU q U0 g.2.2.1 z).isRight := by
    intro z
    simp only [phi, Equiv.trans_apply]
    rcases tauU q U0 g.2.2.1 z with w | w <;> simp
  exact ⟨fun t => by rw [hr]; exact h1 t, fun s => by rw [hr]; exact h2 s⟩

theorem phi_inj (q : ℕ) (U0 : Finset (Fin q)) (hU0 : U0.card = q/2) :
    Function.Injective (phi q U0) := by
  rintro ⟨a, b, U, hU⟩ ⟨a', b', U', hU'⟩ h
  have hUU : U = U' := by
    ext s
    have e1 := (phi_isRight q U0 hU0 ⟨a, b, U, hU⟩).2 s
    have e2 := (phi_isRight q U0 hU0 ⟨a', b', U', hU'⟩).2 s
    rw [h] at e1
    simp only at e1 e2
    by_cases hs : s ∈ U <;> by_cases hs' : s ∈ U' <;> simp_all
  subst hUU
  have h2 : Equiv.sumCongr a b = Equiv.sumCongr a' b' := by
    ext z
    have := congrArg (fun f => f ((tauU q U0 U).symm z)) h
    simpa [phi] using this
  have ha : a = a' := by
    ext t; have := congrArg (fun f => f (Sum.inl t)) h2; simp at this; rw [this]
  have hb : b = b' := by
    ext t; have := congrArg (fun f => f (Sum.inr t)) h2; simp at this; rw [this]
  subst ha; subst hb; rfl

theorem card_Dom (q : ℕ) : Fintype.card (Dom q) = q.factorial ^ 2 * q.choose (q/2) := by
  simp [Dom, Fintype.card_perm]
  ring

theorem lower (q r b : ℕ) (F : Fin r → Finset (Finset (Fin (2*q) × Fin (2*q))))
    (hleg : ∀ i, ∀ X ∈ F i, ∃ σ : Perm (Fin (2*q)), ∀ x y, (x,y) ∈ X ↔ σ x = y)
    (hJ : ∀ i, ∀ X ∈ F i, ∀ Y ∈ F i, ∃ J ∈ F i, ∀ x y, (x,y) ∈ J ↔
       ((((x,y) ∈ X ∨ (x,y) ∈ Y) ∧ ¬(x.val < q ↔ y.val < q)) ∨
        ((x,y) ∈ X ∧ (x,y) ∈ Y ∧ (x.val < q ↔ y.val < q))))
    (hcov : ∀ σ : Perm (Fin (2*q)), b ≤ (univ.filter (fun i => gr σ ∈ F i)).card) :
    b * (q.factorial ^ 2 * q.choose (q/2)) ≤ r := by
  obtain ⟨U0, -, hU0⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin q))) (n := q/2)
    (by simp; omega)
  let f : Dom q → Finset (Fin (2*q) × Fin (2*q)) := fun g => gr (L q (phi q U0 g))
  have hf : Function.Injective f := fun g h e => phi_inj q U0 hU0 (L_inj q (gr_inj e))
  have hS : ∀ g h : Dom q, ∀ x : Fin (2*q), x.val < q →
      ((L q (phi q U0 g) x).val < q ↔ (L q (phi q U0 h) x).val < q) := by
    intro g h x hx
    rw [lt_iff, lt_iff, E_L, E_L]
    rw [lt_iff] at hx
    rcases hE : E q x with t | t
    · have e1 := (phi_isRight q U0 hU0 g).1 t
      have e2 := (phi_isRight q U0 hU0 h).1 t
      rcases hw : phi q U0 g (Sum.inl t) with w | w <;>
        rcases hw' : phi q U0 h (Sum.inl t) with w' | w' <;> simp_all
    · rw [hE] at hx; simp at hx
  set Ls := (univ : Finset (Dom q)).image f with hLs
  have hcard : Ls.card = q.factorial ^ 2 * q.choose (q/2) := by
    rw [hLs, Finset.card_image_of_injective _ hf, Finset.card_univ, card_Dom]
  have hone : ∀ i, (Ls.filter (fun X => X ∈ F i)).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro X hX Y hY
    simp only [Finset.mem_filter, hLs, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
    obtain ⟨⟨g, rfl⟩, hXF⟩ := hX
    obtain ⟨⟨h, rfl⟩, hYF⟩ := hY
    obtain ⟨J, hJF, hJm⟩ := hJ i _ hXF _ hYF
    obtain ⟨ρ, hρ⟩ := hleg i J hJF
    have k1 : ρ = L q (phi q U0 g) := by
      apply key_inj (fun x => x.val < q) _ (L q (phi q U0 h))
      · intro x y
        rw [← hρ, hJm]
        simp only [f, mem_gr]
        tauto
      · intro x hx; exact hS g h x hx
    have k2 : ρ = L q (phi q U0 h) := by
      apply key_inj (fun x => x.val < q) _ (L q (phi q U0 g))
      · intro x y
        rw [← hρ, hJm]
        simp only [f, mem_gr]
        tauto
      · intro x hx; exact hS h g x hx
    show f g = f h
    simp only [f]; rw [← k1, ← k2]
  have hsum : ∑ X ∈ Ls, (univ.filter (fun i => X ∈ F i)).card =
      ∑ i, (Ls.filter (fun X => X ∈ F i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc b * (q.factorial ^ 2 * q.choose (q/2)) = ∑ X ∈ Ls, b := by
        rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    _ ≤ ∑ X ∈ Ls, (univ.filter (fun i => X ∈ F i)).card := by
        apply Finset.sum_le_sum
        intro X hX
        simp only [hLs, Finset.mem_image, Finset.mem_univ, true_and] at hX
        obtain ⟨g, rfl⟩ := hX
        exact hcov _
    _ = ∑ i, (Ls.filter (fun X => X ∈ F i)).card := hsum
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum (fun i _ => hone i)
    _ = r := by simp

def swf {q : ℕ} (ε : Fin q → Bool) : Fin q ⊕ Fin q → Fin q ⊕ Fin q
  | Sum.inl t => if ε t then Sum.inr t else Sum.inl t
  | Sum.inr t => if ε t then Sum.inl t else Sum.inr t

theorem swf_inv {q : ℕ} (ε : Fin q → Bool) : Function.Involutive (swf ε) := by
  intro z
  rcases z with t | t <;> cases h : ε t <;> simp [swf, h]

def Sw {q : ℕ} (ε : Fin q → Bool) : Perm (Fin q ⊕ Fin q) := Function.Involutive.toPerm _ (swf_inv ε)

def cubeP (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) (ε : Fin q → Bool) :
    Perm (Fin q ⊕ Fin q) :=
  ((Equiv.sumCongr 1 p.1).symm.trans (Sw ε)).trans (Equiv.sumCongr p.2.1 p.2.2)

theorem cube_inl (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) (ε : Fin q → Bool)
    (t : Fin q) : cubeP q p ε (Sum.inl t) =
      if ε t then Sum.inr (p.2.2 t) else Sum.inl (p.2.1 t) := by
  cases h : ε t <;> simp [cubeP, Sw, swf, h, Equiv.Perm.one_symm]

theorem cube_inr (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) (ε : Fin q → Bool)
    (s : Fin q) : cubeP q p ε (Sum.inr s) =
      if ε (p.1.symm s) then Sum.inl (p.2.1 (p.1.symm s)) else Sum.inr (p.2.2 (p.1.symm s)) := by
  cases h : ε (p.1.symm s) <;> simp [cubeP, Sw, swf, h]

theorem cube_meet (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) (ε δ : Fin q → Bool)
    (z y : Fin q ⊕ Fin q) : cubeP q p (fun t => ε t && δ t) z = y ↔
      ((cubeP q p ε z = y ∧ cubeP q p δ z = y) ∧ ¬(z.isLeft = true ↔ y.isLeft = true)) ∨
      ((cubeP q p ε z = y ∨ cubeP q p δ z = y) ∧ (z.isLeft = true ↔ y.isLeft = true)) := by
  rcases z with t | s
  · simp only [cube_inl]
    cases ε t <;> cases δ t <;> rcases y with j | j <;> simp
  · simp only [cube_inr]
    cases ε (p.1.symm s) <;> cases δ (p.1.symm s) <;> rcases y with j | j <;> simp

theorem cube_join (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) (ε δ : Fin q → Bool)
    (z y : Fin q ⊕ Fin q) : cubeP q p (fun t => ε t || δ t) z = y ↔
      ((cubeP q p ε z = y ∨ cubeP q p δ z = y) ∧ ¬(z.isLeft = true ↔ y.isLeft = true)) ∨
      ((cubeP q p ε z = y ∧ cubeP q p δ z = y) ∧ (z.isLeft = true ↔ y.isLeft = true)) := by
  rcases z with t | s
  · simp only [cube_inl]
    cases ε t <;> cases δ t <;> rcases y with j | j <;> simp
  · simp only [cube_inr]
    cases ε (p.1.symm s) <;> cases δ (p.1.symm s) <;> rcases y with j | j <;> simp

theorem cube_inj (q : ℕ) (p : Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) :
    Function.Injective (cubeP q p) := by
  intro ε δ h
  funext t
  have := congrArg (fun f => f (Sum.inl t)) h
  simp only [cube_inl] at this
  cases h1 : ε t <;> cases h2 : δ t <;> simp_all

theorem key_cube (q : ℕ) (φ : Perm (Fin q ⊕ Fin q)) (π : Perm (Fin q))
    (hc : ∀ t, (φ (Sum.inl t)).isRight = true ↔ (φ (Sum.inr (π t))).isLeft = true) :
    ∃ p : Perm (Fin q) × Perm (Fin q), ∃ ε, cubeP q (π, p) ε = φ := by
  let ε : Fin q → Bool := fun t => (φ (Sum.inl t)).isRight
  let ψ : Perm (Fin q ⊕ Fin q) := (Sw ε).trans ((Equiv.sumCongr 1 π).trans φ)
  have hψ : Set.MapsTo ψ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨t, rfl⟩
    have hc' := hc t
    rw [Set.mem_range]
    cases hε : (φ (Sum.inl t)).isRight
    · have e : ψ (Sum.inl t) = φ (Sum.inl t) := by simp [ψ, Sw, swf, ε, hε]
      rw [e]
      rcases hz : φ (Sum.inl t) with w | w
      · exact ⟨w, rfl⟩
      · rw [hz] at hε; simp at hε
    · have e : ψ (Sum.inl t) = φ (Sum.inr (π t)) := by simp [ψ, Sw, swf, ε, hε]
      rw [e]
      have := hc'.1 hε
      rcases hz : φ (Sum.inr (π t)) with w | w
      · exact ⟨w, rfl⟩
      · rw [hz] at this; simp at this
  obtain ⟨⟨τ, ρ⟩, hτρ⟩ := MonoidHom.mem_range.1
    (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hψ)
  refine ⟨(τ, ρ), ε, ?_⟩
  rw [Equiv.Perm.sumCongrHom_apply] at hτρ
  change Equiv.sumCongr τ ρ = ψ at hτρ
  ext z
  simp only [cubeP, Equiv.trans_apply]
  rw [hτρ]
  simp only [ψ, Equiv.trans_apply]
  have : Sw ε (Sw ε ((Equiv.sumCongr 1 π).symm z)) = (Equiv.sumCongr 1 π).symm z :=
    swf_inv ε _
  rw [this]
  simp
  rcases z with z | z <;> rfl

theorem fact_le (q a : ℕ) (ha : a ≤ q) :
    (q/2).factorial * (q - q/2).factorial ≤ a.factorial * (q - a).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self q 2)
  have h3 : q.choose a ≤ q.choose (q/2) := Nat.choose_le_middle a q
  have h4 : 0 < q.choose (q/2) := Nat.choose_pos (Nat.div_le_self q 2)
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have : q.choose a * (a.factorial * (q - a).factorial) <
      q.choose (q/2) * ((q/2).factorial * (q - q/2).factorial) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) (Nat.mul_lt_mul_of_pos_left hlt h4)
  rw [← mul_assoc, ← mul_assoc, h1, h2] at this
  exact lt_irrefl _ this

theorem card_AB (q : ℕ) (φ : Perm (Fin q ⊕ Fin q)) :
    (univ.filter (fun t => (φ (Sum.inl t)).isRight = true)).card =
      (univ.filter (fun s => (φ (Sum.inr s)).isLeft = true)).card := by
  have h1 := Equiv.sum_comp φ (fun w => if w.isRight = true then 1 else 0)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ite_false, ite_true,
    Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h1
  have h2 : ∀ s : Fin q, (if (φ (Sum.inr s)).isRight = true then 1 else 0) +
      (if (φ (Sum.inr s)).isLeft = true then 1 else 0) = 1 := by
    intro s; rcases φ (Sum.inr s) with w | w <;> simp
  have h3 : ∑ s : Fin q, ((if (φ (Sum.inr s)).isRight = true then 1 else 0) +
      (if (φ (Sum.inr s)).isLeft = true then 1 else 0)) = q := by
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib] at h3
  rw [Finset.card_filter, Finset.card_filter]
  omega

theorem cardI (q : ℕ) : Fintype.card (Perm (Fin q) × Perm (Fin q) × Perm (Fin q)) =
    (q/2).factorial * (q - q/2).factorial * (q.factorial ^ 2 * q.choose (q/2)) := by
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self q 2)
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  calc q.factorial * (q.factorial * q.factorial)
      = q.factorial ^ 2 * (q.choose (q/2) * (q/2).factorial * (q - q/2).factorial) := by
        rw [h2]; ring
    _ = _ := by ring

theorem upper (q : ℕ) : ∃ F : Fin ((q/2).factorial * (q - q/2).factorial *
      (q.factorial ^ 2 * q.choose (q/2))) → Finset (Finset (Fin (2*q) × Fin (2*q))),
    (∀ i, ∀ X ∈ F i, ∃ σ : Perm (Fin (2*q)), ∀ x y, (x,y) ∈ X ↔ σ x = y) ∧
    (∀ i, ∀ X ∈ F i, ∀ Y ∈ F i,
      (∀ J : Finset (Fin (2*q) × Fin (2*q)), (∀ x y, (x,y) ∈ J ↔
        ((((x,y) ∈ X ∧ (x,y) ∈ Y) ∧ ¬(x.val < q ↔ y.val < q)) ∨
         (((x,y) ∈ X ∨ (x,y) ∈ Y) ∧ (x.val < q ↔ y.val < q)))) → J ∈ F i) ∧
      (∀ J : Finset (Fin (2*q) × Fin (2*q)), (∀ x y, (x,y) ∈ J ↔
        ((((x,y) ∈ X ∨ (x,y) ∈ Y) ∧ ¬(x.val < q ↔ y.val < q)) ∨
         (((x,y) ∈ X ∧ (x,y) ∈ Y) ∧ (x.val < q ↔ y.val < q)))) → J ∈ F i)) ∧
    (∀ σ : Perm (Fin (2*q)), (q/2).factorial * (q - q/2).factorial ≤
      (univ.filter (fun i => gr σ ∈ F i)).card) ∧
    ∀ i, (F i).card = 2^q := by
  let eI := (Fintype.equivFinOfCardEq (cardI q)).symm
  let F : Fin ((q/2).factorial * (q - q/2).factorial *
      (q.factorial ^ 2 * q.choose (q/2))) → Finset (Finset (Fin (2*q) × Fin (2*q))) :=
    fun i => (univ : Finset (Fin q → Bool)).image (fun ε => gr (L q (cubeP q (eI i) ε)))
  have memF : ∀ i X, X ∈ F i ↔ ∃ ε, gr (L q (cubeP q (eI i) ε)) = X := by
    intro i X; simp [F]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i X hX
    obtain ⟨ε, rfl⟩ := (memF i X).1 hX
    exact ⟨_, fun x y => mem_gr _ x y⟩
  · intro i X hX Y hY
    obtain ⟨ε, rfl⟩ := (memF i X).1 hX
    obtain ⟨δ, rfl⟩ := (memF i Y).1 hY
    constructor
    · intro J hJ
      refine (memF i J).2 ⟨fun t => ε t && δ t, ?_⟩
      ext ⟨x, y⟩
      rw [hJ, mem_gr, mem_gr, mem_gr, L_eq, L_eq, L_eq, lt_iff, lt_iff, cube_meet]
    · intro J hJ
      refine (memF i J).2 ⟨fun t => ε t || δ t, ?_⟩
      ext ⟨x, y⟩
      rw [hJ, mem_gr, mem_gr, mem_gr, L_eq, L_eq, L_eq, lt_iff, lt_iff, cube_join]
  · intro σ
    let φ : Perm (Fin q ⊕ Fin q) := ((E q).symm.trans σ).trans (E q)
    have hφ : L q φ = σ := by ext x; simp [L, φ]
    let A := univ.filter (fun t => (φ (Sum.inl t)).isRight = true)
    let B := univ.filter (fun s => (φ (Sum.inr s)).isLeft = true)
    obtain ⟨π0, hπ0⟩ := exists_perm A B (card_AB q φ)
    let πf : Perm {t // t ∈ A} × Perm {t // t ∉ A} → Perm (Fin q) :=
      fun γ => (Equiv.Perm.subtypeCongr γ.1 γ.2).trans π0
    have hπA : ∀ γ t, t ∈ A ↔ πf γ t ∈ B := by
      intro γ t
      simp only [πf, Equiv.trans_apply]
      rw [← hπ0]
      by_cases ht : t ∈ A
      · rw [Equiv.Perm.subtypeCongr.left_apply _ _ ht]; simp only [ht, true_iff]; exact (γ.1 _).2
      · rw [Equiv.Perm.subtypeCongr.right_apply _ _ ht]; simp only [ht, false_iff]; exact (γ.2 _).2
    have hc : ∀ γ t, (φ (Sum.inl t)).isRight = true ↔ (φ (Sum.inr (πf γ t))).isLeft = true := by
      intro γ t
      have := hπA γ t
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hπinj : Function.Injective πf := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : ∀ t, Equiv.Perm.subtypeCongr a b t = Equiv.Perm.subtypeCongr a' b' t := by
        intro t
        have := congrArg (fun f => π0.symm (f t)) h
        simpa [πf] using this
      have ha : a = a' := by
        ext ⟨t, ht⟩
        have := h' t
        rw [Equiv.Perm.subtypeCongr.left_apply _ _ ht,
          Equiv.Perm.subtypeCongr.left_apply _ _ ht] at this
        exact congrArg Fin.val this
      have hb : b = b' := by
        ext ⟨t, ht⟩
        have := h' t
        rw [Equiv.Perm.subtypeCongr.right_apply _ _ ht,
          Equiv.Perm.subtypeCongr.right_apply _ _ ht] at this
        exact congrArg Fin.val this
      rw [ha, hb]
    let g : Perm {t // t ∈ A} × Perm {t // t ∉ A} → Fin ((q/2).factorial * (q - q/2).factorial *
        (q.factorial ^ 2 * q.choose (q/2))) :=
      fun γ => eI.symm (πf γ, Classical.choose (key_cube q φ (πf γ) (hc γ)))
    have hg : Function.Injective g := by
      intro γ γ' h
      have := congrArg (fun i => (eI i).1) h
      simp only [g, Equiv.apply_symm_apply] at this
      exact hπinj this
    have hsub : (univ : Finset _).image g ⊆ univ.filter (fun i => gr σ ∈ F i) := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
      obtain ⟨γ, rfl⟩ := hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [memF]
      obtain ⟨ε, hε⟩ := Classical.choose_spec (key_cube q φ (πf γ) (hc γ))
      refine ⟨ε, ?_⟩
      simp only [g, Equiv.apply_symm_apply]
      rw [hε, hφ]
    have hA : A.card ≤ q := by simpa using Finset.card_le_univ A
    calc (q/2).factorial * (q - q/2).factorial ≤ A.card.factorial * (q - A.card).factorial :=
          fact_le q A.card hA
      _ = ((univ : Finset (Perm {t // t ∈ A} × Perm {t // t ∉ A})).image g).card := by
          rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_prod,
            Fintype.card_perm, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe,
            Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  · intro i
    simp only [F]
    rw [Finset.card_image_of_injective]
    · simp
    · intro ε δ h
      exact cube_inj q _ (L_inj q (gr_inj h))

end PEqualNP.Outside.L_pcx_479_aux

theorem PEqualNP.Outside.L_pcx_479 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat,
  let V := Fin (2*q)
  let Cell := V × V
  let P := Finset.univ.filter (fun e : Cell => (e.1.val < q ↔ e.2.val < q))
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let piece := fun (F : Finset (Finset Cell)) =>
    (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
  let covers := fun (b r : Nat) (F : Fin r → Finset (Finset Cell)) =>
    (∀ i, piece (F i)) ∧ ∀ X, legal X →
      b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card
  let W := q.factorial ^ 2 * q.choose (q / 2)
  let u := (q / 2).factorial * (q - q / 2).factorial
  (∀ (b r : Nat) (F : Fin r → Finset (Finset Cell)), covers b r F → b*W ≤ r) ∧
  (∃ F : Fin (u*W) → Finset (Finset Cell),
    covers u (u*W) F ∧ ∀ i, (F i).card = 2^q) := by
  intro q
  dsimp only
  refine ⟨fun b r F hF => ?_, ?_⟩
  · obtain ⟨hp, hc⟩ := hF
    apply PEqualNP.Outside.L_pcx_479_aux.lower q r b F (fun i => (hp i).1)
    · intro i X hX Y hY
      refine ⟨_, ((hp i).2 X hX Y hY).2, ?_⟩
      intro x y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    · intro σ
      have := hc (PEqualNP.Outside.L_pcx_479_aux.gr σ)
        ⟨σ, fun x y => PEqualNP.Outside.L_pcx_479_aux.mem_gr σ x y⟩
      convert this
  · obtain ⟨F, h1, h2, h3, h4⟩ := PEqualNP.Outside.L_pcx_479_aux.upper q
    refine ⟨F, ⟨fun i => ⟨h1 i, fun X hX Y hY => ⟨(h2 i X hX Y hY).1 _ ?_,
      (h2 i X hX Y hY).2 _ ?_⟩⟩, fun X hX => ?_⟩, h4⟩
    · intro x y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
    · intro x y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
    · obtain ⟨σ, hσ⟩ := hX
      have hXg : X = PEqualNP.Outside.L_pcx_479_aux.gr σ := by
        ext ⟨x, y⟩
        rw [hσ, PEqualNP.Outside.L_pcx_479_aux.mem_gr]
      subst hXg
      convert h3 σ
