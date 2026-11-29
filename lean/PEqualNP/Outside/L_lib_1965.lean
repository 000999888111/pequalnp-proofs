import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1965

open Finset

section core

variable {V : Type} [Fintype V] [DecidableEq V]

def Cl (μ τ : V → V) (X : Finset V) : Prop := ∀ x ∈ X, μ x ∈ X ∧ τ x ∈ X

def Conn (μ τ : V → V) : Prop := ∀ X : Finset V, Cl μ τ X → X = ∅ ∨ X = univ

def Sw (τ τ' : V → V) (a b c d : V) : Prop :=
  (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ' x = τ x) ∧
  τ' a = d ∧ τ' b = c ∧ τ' c = b ∧ τ' d = a ∧ τ a = b ∧ τ b = a ∧ τ c = d ∧ τ d = c ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem cl_compl {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x)
    {X : Finset V} (h : Cl μ τ X) : Cl μ τ Xᶜ := by
  intro x hx
  simp only [mem_compl] at hx ⊢
  constructor
  · intro h1; exact hx (by have := (h _ h1).1; rwa [hμ] at this)
  · intro h1; exact hx (by have := (h _ h1).2; rwa [hτ] at this)

theorem conn_of {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (a : V)
    (h : ∀ X, Cl μ τ X → a ∈ X → X = univ) : Conn μ τ := by
  intro X hX
  by_cases ha : a ∈ X
  · exact Or.inr (h X hX ha)
  · left
    have := h Xᶜ (cl_compl hμ hτ hX) (by simpa using ha)
    ext y; constructor
    · intro hy
      have : y ∈ Xᶜ := by rw [this]; exact mem_univ _
      exact absurd hy (by simpa using this)
    · intro hy; simp at hy

theorem even_cl (f : V → V) (hf : ∀ x, f (f x) = x) (hf' : ∀ x, f x ≠ x) :
    ∀ k, ∀ Y : Finset V, Y.card = k → (∀ x ∈ Y, f x ∈ Y) → Even k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Y hk hY
    rcases Y.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · subst h0; simp at hk; subst hk; exact ⟨0, rfl⟩
    · have hfx := hY x hx
      have hne : f x ≠ x := hf' x
      set Y' := (Y.erase x).erase (f x)
      have hc : Y'.card + 2 = k := by
        have h1 : f x ∈ Y.erase x := mem_erase.2 ⟨hne, hfx⟩
        rw [card_erase_of_mem h1, card_erase_of_mem hx]
        have : 1 ≤ Y.card := card_pos.2 ⟨x, hx⟩
        have : 2 ≤ Y.card := by
          have := card_le_card (show ({x, f x} : Finset V) ⊆ Y by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rw [card_pair (Ne.symm hne)] at this; exact this
        omega
      have hY' : ∀ z ∈ Y', f z ∈ Y' := by
        intro z hz
        simp only [Y', mem_erase] at hz ⊢
        refine ⟨?_, ?_, hY z hz.2.2⟩
        · intro h; apply hz.2.1; rw [← hf z, h, hf]
        · intro h; apply hz.1; rw [← h, hf]
      have := ih Y'.card (by omega) Y' rfl hY'
      rw [← hc]; exact this.add even_two

theorem col_count (f : V → V) (hf : ∀ x, f (f x) = x) (col : V → Bool)
    (hc : ∀ x, col (f x) = !col x) (Y : Finset V) (hY : ∀ x ∈ Y, f x ∈ Y) :
    (Y.filter (fun x => col x = true)).card = (Y.filter (fun x => col x = false)).card := by
  have inj : Set.InjOn f Set.univ := fun x _ y _ h => by rw [← hf x, h, hf]
  apply le_antisymm
  · apply card_le_card_of_injOn f
    · intro x hx
      simp only [coe_filter, Set.mem_setOf_eq] at hx
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hY x hx.1, by rw [hc, hx.2]; rfl⟩
    · exact fun x _ y _ h => inj trivial trivial h
  · apply card_le_card_of_injOn f
    · intro x hx
      simp only [coe_filter, Set.mem_setOf_eq] at hx
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hY x hx.1, by rw [hc, hx.2]; rfl⟩
    · exact fun x _ y _ h => inj trivial trivial h

theorem sw_inv {τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d) (hτ : ∀ x, τ (τ x) = x) :
    ∀ x, τ' (τ' x) = x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  intro x
  by_cases xa : x = a
  · subst xa; rw [h1, h4]
  by_cases xb : x = b
  · subst xb; rw [h2, h3]
  by_cases xc : x = c
  · subst xc; rw [h3, h2]
  by_cases xd : x = d
  · subst xd; rw [h4, h1]
  rw [h0 x xa xb xc xd]
  have ya : τ x ≠ a := fun e => xb (by rw [← h5, ← e, hτ])
  have yb : τ x ≠ b := fun e => xa (by rw [← h6, ← e, hτ])
  have yc : τ x ≠ c := fun e => xd (by rw [← h7, ← e, hτ])
  have yd : τ x ≠ d := fun e => xc (by rw [← h8, ← e, hτ])
  rw [h0 _ ya yb yc yd, hτ]

theorem connA {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d)
    (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (col : V → Bool)
    (hcμ : ∀ x, col (μ x) = !col x) (hcτ : ∀ x, col (τ x) = !col x)
    (hac : col a ≠ col c) (hC : Conn μ τ) : Conn μ τ' := by
  have hτ' := sw_inv h hτ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  apply conn_of hμ hτ' a
  intro X hX ha
  have hd : d ∈ X := by rw [← h1]; exact (hX a ha).2
  by_cases hb : b ∈ X
  · have hc : c ∈ X := by rw [← h2]; exact (hX b hb).2
    have : Cl μ τ X := by
      intro x hx
      refine ⟨(hX x hx).1, ?_⟩
      by_cases xa : x = a
      · subst xa; rw [h5]; exact hb
      by_cases xb : x = b
      · subst xb; rw [h6]; exact ha
      by_cases xc : x = c
      · subst xc; rw [h7]; exact hd
      by_cases xd : x = d
      · subst xd; rw [h8]; exact hc
      rw [← h0 x xa xb xc xd]; exact (hX x hx).2
    rcases hC X this with e | e
    · rw [e] at ha; simp at ha
    · exact e
  · exfalso
    have hc : c ∉ X := fun hc => hb (by rw [← h3]; exact (hX c hc).2)
    have hcd : col d = col a := by
      rw [← h7, hcτ]; revert hac; cases col a <;> cases col c <;> simp
    set Y := (X.erase a).erase d
    have hY : ∀ x ∈ Y, τ x ∈ Y := by
      intro x hx
      simp only [Y, mem_erase] at hx ⊢
      have xb : x ≠ b := fun e => hb (e ▸ hx.2.2)
      have xc : x ≠ c := fun e => hc (e ▸ hx.2.2)
      refine ⟨?_, ?_, ?_⟩
      · intro e; apply xc; rw [← h8, ← e, hτ]
      · intro e; apply xb; rw [← h5, ← e, hτ]
      · rw [← h0 x hx.2.1 xb xc hx.1]; exact (hX x hx.2.2).2
    have e1 := col_count μ hμ col hcμ X (fun x hx => (hX x hx).1)
    have e2 := col_count τ hτ col hcτ Y hY
    have hdX : d ∈ X.erase a := mem_erase.2 ⟨n3.symm, hd⟩
    have fY : ∀ p : Bool, Y.filter (fun x => col x = p) =
        ((X.filter (fun x => col x = p)).erase a).erase d := by
      intro p; simp only [Y, filter_erase]
    have k1 := fY (col a)
    have k2 := fY (!col a)
    have m1 : a ∈ X.filter (fun x => col x = col a) := mem_filter.2 ⟨ha, rfl⟩
    have m2 : d ∈ (X.filter (fun x => col x = col a)).erase a :=
      mem_erase.2 ⟨n3.symm, mem_filter.2 ⟨hd, hcd⟩⟩
    have ma : a ∉ X.filter (fun x => col x = !col a) := fun hm => by
      have := (mem_filter.1 hm).2; revert this; cases col a <;> simp
    have md : d ∉ X.filter (fun x => col x = !col a) := fun hm => by
      have := (mem_filter.1 hm).2; rw [hcd] at this; revert this; cases col a <;> simp
    have m3 : ((X.filter (fun x => col x = !col a)).erase a).erase d =
        X.filter (fun x => col x = !col a) := by
      rw [erase_eq_of_notMem ma, erase_eq_of_notMem md]
    rw [m3] at k2
    have c1 := card_erase_of_mem m1
    have c2 := card_erase_of_mem m2
    cases hca : col a
    · rw [hca] at k1 k2 c1 c2 m2
      simp only [Bool.not_false] at k2
      rw [k1, k2, c2, c1] at e2
      have : 2 ≤ (X.filter (fun x => col x = false)).card := by
        have := card_pos.2 ⟨d, m2⟩
        rw [c1] at this; omega
      omega
    · rw [hca] at k1 k2 c1 c2 m2
      simp only [Bool.not_true] at k2
      rw [k1, k2, c2, c1] at e2
      have : 2 ≤ (X.filter (fun x => col x = true)).card := by
        have := card_pos.2 ⟨d, m2⟩
        rw [c1] at this; omega
      omega

def pm (μ τ : V → V) (col : V → Bool) (t : Bool) (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hcμ : ∀ x, col (μ x) = !col x) (hcτ : ∀ x, col (τ x) = !col x) : Equiv.Perm V where
  toFun x := if col x = t then τ (μ x) else x
  invFun x := if col x = t then μ (τ x) else x
  left_inv x := by
    by_cases h : col x = t
    · have : col (τ (μ x)) = t := by rw [hcτ, hcμ, Bool.not_not, h]
      simp only [h, if_true, this, hτ, hμ]
    · simp only [h, if_false]
  right_inv x := by
    by_cases h : col x = t
    · have : col (μ (τ x)) = t := by rw [hcμ, hcτ, Bool.not_not, h]
      simp only [h, if_true, this, hτ, hμ]
    · simp only [h, if_false]

theorem pm_apply (μ τ : V → V) (col : V → Bool) (t : Bool) (hμ : ∀ x, μ (μ x) = x)
    (hτ : ∀ x, τ (τ x) = x) (hcμ : ∀ x, col (μ x) = !col x) (hcτ : ∀ x, col (τ x) = !col x)
    (x : V) : pm μ τ col t hμ hτ hcμ hcτ x = if col x = t then τ (μ x) else x := rfl

theorem bne_of {p q t : Bool} (h : p = !q) (hq : q = t) : p ≠ t := by
  subst hq; subst h; cases q <;> simp

theorem beq_of {p q t : Bool} (h : p = !q) (hq : q ≠ t) : p = t := by
  subst h; revert hq; cases q <;> cases t <;> simp

theorem pm_cycle (μ τ : V → V) (col : V → Bool) (t : Bool) (hμ : ∀ x, μ (μ x) = x)
    (hτ : ∀ x, τ (τ x) = x) (hcμ : ∀ x, col (μ x) = !col x) (hcτ : ∀ x, col (τ x) = !col x)
    (hC : Conn μ τ) (hV : 2 < Fintype.card V) (x0 : V) (hx0 : col x0 = t) :
    (pm μ τ col t hμ hτ hcμ hcτ).IsCycle ∧
      (pm μ τ col t hμ hτ hcμ hcτ).support = univ.filter (fun x => col x = t) := by
  classical
  set π := pm μ τ col t hμ hτ hcμ hcτ
  have hπ : ∀ x, π x = if col x = t then τ (μ x) else x := fun x => rfl
  have nofix : ∀ x, τ (μ x) ≠ x := by
    intro x hx
    have e : μ x = τ x := by rw [← hτ (μ x), hx]
    have : Cl μ τ {x, μ x} := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · simp [e]
      · simp [hμ, hx]
    rcases hC _ this with h | h
    · simp at h
    · have := card_le_card (show (univ : Finset V) ⊆ {x, μ x} by rw [h])
      have := card_le_two (a := x) (b := μ x)
      rw [card_univ] at *; omega
  have supp : π.support = univ.filter (fun x => col x = t) := by
    ext x
    rw [Equiv.Perm.mem_support, hπ]
    simp only [mem_filter, mem_univ, true_and]
    by_cases h : col x = t
    · rw [if_pos h]; exact iff_of_true (nofix x) h
    · rw [if_neg h]; exact iff_of_false (fun e => e rfl) h
  refine ⟨⟨x0, by rw [hπ, if_pos hx0]; exact nofix x0, ?_⟩, supp⟩
  intro y hy
  have hyt : col y = t := by
    by_contra h; apply hy; rw [hπ, if_neg h]
  let Z := univ.filter (fun v => if col v = t then π.SameCycle x0 v else π.SameCycle x0 (μ v))
  have hZ : Cl μ τ Z := by
    intro v hv
    simp only [Z, mem_filter, mem_univ, true_and] at hv ⊢
    by_cases hv1 : col v = t
    · rw [if_pos hv1] at hv
      have c1 : col (μ v) ≠ t := bne_of (hcμ v) hv1
      have c2 : col (τ v) ≠ t := bne_of (hcτ v) hv1
      rw [if_neg c1, if_neg c2, hμ]
      refine ⟨hv, ?_⟩
      have c3 : col (μ (τ v)) = t := by rw [hcμ, hcτ, Bool.not_not, hv1]
      have : π (μ (τ v)) = v := by rw [hπ, if_pos c3, hμ, hτ]
      rw [← Equiv.Perm.sameCycle_apply_right, this]; exact hv
    · rw [if_neg hv1] at hv
      have c1 : col (μ v) = t := beq_of (hcμ v) hv1
      have c2 : col (τ v) = t := beq_of (hcτ v) hv1
      rw [if_pos c1, if_pos c2]
      refine ⟨hv, ?_⟩
      have : π (μ v) = τ v := by rw [hπ, if_pos c1, hμ]
      rw [← this, Equiv.Perm.sameCycle_apply_right]; exact hv
  have hx0Z : x0 ∈ Z := by
    simp only [Z, mem_filter, mem_univ, true_and, if_pos hx0]
    exact Equiv.Perm.SameCycle.refl _ _
  rcases hC Z hZ with h | h
  · rw [h] at hx0Z; simp at hx0Z
  · have : y ∈ Z := by rw [h]; exact mem_univ _
    simp only [Z, mem_filter, mem_univ, true_and, if_pos hyt] at this
    exact this

theorem sw_fpf {τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d) (hτ' : ∀ x, τ x ≠ x) :
    ∀ x, τ' x ≠ x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  intro x
  by_cases xa : x = a
  · subst xa; rw [h1]; exact Ne.symm n3
  by_cases xb : x = b
  · subst xb; rw [h2]; exact Ne.symm n4
  by_cases xc : x = c
  · subst xc; rw [h3]; exact n4
  by_cases xd : x = d
  · subst xd; rw [h4]; exact n3
  rw [h0 x xa xb xc xd]; exact hτ' x

theorem claimB {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d)
    (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (col : V → Bool)
    (hcμ : ∀ x, col (μ x) = !col x) (hcτ : ∀ x, col (τ x) = !col x)
    (hac : col a = col c) (hC : Conn μ τ) (hV : 2 < Fintype.card V) : ¬ Conn μ τ' := by
  intro hC'
  have hτ' := sw_inv h hτ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  have cb : col b = !col a := by rw [← h5, hcτ]
  have cd : col d = !col a := by rw [← h7, hcτ, hac]
  have hcτ' : ∀ x, col (τ' x) = !col x := by
    intro x
    by_cases xa : x = a
    · subst xa; rw [h1, cd]
    by_cases xb : x = b
    · subst xb; rw [h2, cb, ← hac, Bool.not_not]
    by_cases xc : x = c
    · subst xc; rw [h3, cb, hac]
    by_cases xd : x = d
    · subst xd; rw [h4, cd, Bool.not_not]
    rw [h0 x xa xb xc xd, hcτ]
  have P := pm_cycle μ τ col (col a) hμ hτ hcμ hcτ hC hV a rfl
  have P' := pm_cycle μ τ' col (col a) hμ hτ' hcμ hcτ' hC' hV a rfl
  have heq : pm μ τ' col (col a) hμ hτ' hcμ hcτ' =
      Equiv.swap a c * pm μ τ col (col a) hμ hτ hcμ hcτ := by
    ext x
    rw [Equiv.Perm.mul_apply, pm_apply, pm_apply]
    by_cases hx : col x = col a
    · rw [if_pos hx, if_pos hx]
      have cm : col (μ x) = !col a := by rw [hcμ, hx]
      have ma : μ x ≠ a := fun e => by rw [e] at cm; revert cm; cases col a <;> simp
      have mc : μ x ≠ c := fun e => by rw [e, ← hac] at cm; revert cm; cases col a <;> simp
      by_cases mb : μ x = b
      · rw [mb, h2, h6, Equiv.swap_apply_left]
      by_cases md : μ x = d
      · rw [md, h4, h8, Equiv.swap_apply_right]
      rw [h0 _ ma mb mc md]
      have ta : τ (μ x) ≠ a := fun e => mb (by rw [← hτ (μ x), e, h5])
      have tc : τ (μ x) ≠ c := fun e => md (by rw [← hτ (μ x), e, h7])
      rw [Equiv.swap_apply_of_ne_of_ne ta tc]
    · rw [if_neg hx, if_neg hx]
      have xa : x ≠ a := fun e => hx (by rw [e])
      have xc : x ≠ c := fun e => hx (by rw [e, ← hac])
      rw [Equiv.swap_apply_of_ne_of_ne xa xc]
  have s1 := P.1.sign
  have s2 := P'.1.sign
  rw [P.2] at s1
  rw [P'.2, heq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap n2, s1] at s2
  have := units_ne_neg_self (-(-1 : ℤˣ) ^ (univ.filter (fun x => col x = col a)).card)
  rw [neg_one_mul] at s2
  exact this s2.symm

theorem colorEx {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hC : Conn μ τ) (a : V) :
    ∃ col : V → Bool, (∀ x, col (μ x) = !col x) ∧ (∀ x, col (τ x) = !col x) := by
  classical
  let M := Function.Involutive.toPerm μ hμ
  let T := Function.Involutive.toPerm τ hτ
  let σ := T * M
  have hσ : ∀ x, σ x = τ (μ x) := fun x => rfl
  have hM : ∀ x, M x = μ x := fun x => rfl
  have conj : M * σ * M⁻¹ = σ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hσ, hM]
    have : M⁻¹ (τ (μ x)) = μ (τ (μ x)) := by
      rw [Equiv.Perm.inv_eq_iff_eq, hM, hμ]
    rw [this, hμ, hτ, hμ]
  have cz : ∀ q : ℤ, M * σ ^ q = σ ^ (-q) * M := by
    intro q
    have := conj_zpow (i := q) (a := M) (b := σ)
    rw [conj, inv_zpow'] at this
    rw [this, inv_mul_cancel_right]
  have key : ∀ v, ¬ σ.SameCycle v (μ v) := by
    rintro v ⟨k, hk⟩
    obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
    · apply hμ' ((σ ^ q) v)
      have := congrArg (fun f : Equiv.Perm V => f v) (cz q)
      simp only [Equiv.Perm.mul_apply, hM] at this
      rw [this, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2; ring
    · have := congrArg (fun f : Equiv.Perm V => f v) (cz q)
      simp only [Equiv.Perm.mul_apply, hM] at this
      have e1 : μ ((σ ^ q) v) = (σ ^ (q + 1)) v := by
        rw [this, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
      apply hτ' (μ ((σ ^ q) v))
      rw [← hσ, e1, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
  let Z := univ.filter (fun v => σ.SameCycle a v ∨ σ.SameCycle a (μ v))
  have hZ : Cl μ τ Z := by
    intro v hv
    simp only [Z, mem_filter, mem_univ, true_and] at hv ⊢
    rw [hμ]
    refine ⟨hv.symm, ?_⟩
    rcases hv with h | h
    · right
      have : σ (μ (τ v)) = v := by rw [hσ, hμ, hτ]
      rw [← Equiv.Perm.sameCycle_apply_right, this]; exact h
    · left
      have : τ v = σ (μ v) := by rw [hσ, hμ]
      rw [this, Equiv.Perm.sameCycle_apply_right]; exact h
  have hall : ∀ v, σ.SameCycle a v ∨ σ.SameCycle a (μ v) := by
    rcases hC Z hZ with h | h
    · have : a ∈ Z := by
        simp only [Z, mem_filter, mem_univ, true_and]; exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
      rw [h] at this; simp at this
    · intro v
      have : v ∈ Z := by rw [h]; exact mem_univ _
      simpa [Z] using this
  have hm : ∀ x, decide (σ.SameCycle a (μ x)) = !decide (σ.SameCycle a x) := by
    intro x
    by_cases h1 : σ.SameCycle a x
    · have : ¬ σ.SameCycle a (μ x) := fun h2 => key x (h1.symm.trans h2)
      simp only [h1, this, decide_true, decide_false, Bool.not_true]
    · have := (hall x).resolve_left h1
      simp only [h1, this, decide_true, decide_false, Bool.not_false]
  refine ⟨fun v => decide (σ.SameCycle a v), hm, ?_⟩
  intro x
  have e : τ x = σ (μ x) := by rw [hσ, hμ]
  have e2 : decide (σ.SameCycle a (τ x)) = decide (σ.SameCycle a (μ x)) := by
    rw [e]; simp only [Equiv.Perm.sameCycle_apply_right]
  show decide (σ.SameCycle a (τ x)) = !decide (σ.SameCycle a x)
  rw [e2, hm]

def Mn (μ τ : V → V) (C : Finset V) : Prop := ∀ Y ⊆ C, Cl μ τ Y → Y.Nonempty → Y = C

theorem fail_avoid {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d) (hτ : ∀ x, τ (τ x) = x)
    (Z : Finset V) (hZ : Cl μ τ Z) (hne : Z.Nonempty) (hnu : Z ≠ univ) (ha : a ∉ Z) (hc : c ∉ Z) :
    ¬ Conn μ τ' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  intro hC
  have : Cl μ τ' Z := by
    intro x hx
    refine ⟨(hZ x hx).1, ?_⟩
    have xa : x ≠ a := fun e => ha (e ▸ hx)
    have xc : x ≠ c := fun e => hc (e ▸ hx)
    have xb : x ≠ b := fun e => ha (by rw [← h6, ← e]; exact (hZ x hx).2)
    have xd : x ≠ d := fun e => hc (by rw [← h8, ← e]; exact (hZ x hx).2)
    rw [h0 x xa xb xc xd]; exact (hZ x hx).2
  rcases hC Z this with e | e
  · rw [e] at hne; simp at hne
  · exact hnu e

theorem two_works {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d)
    (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτ'' : ∀ x, τ x ≠ x)
    (C : Finset V) (hC : Cl μ τ C) (m1 : Mn μ τ C) (m2 : Mn μ τ Cᶜ) (ha : a ∈ C) (hc : c ∉ C) :
    Conn μ τ' := by
  have hτ' := sw_inv h hτ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, n1, n2, n3, n4, n5, n6⟩ := h
  have hbC : b ∈ C := by rw [← h5]; exact (hC a ha).2
  have hdC : d ∉ C := fun hd => hc (by rw [← h8]; exact (hC d hd).2)
  apply conn_of hμ hτ' a
  intro X hX haX
  have hb : b ∈ X := by
    by_contra hb
    have e1 := even_cl μ hμ hμ' _ (X ∩ C) rfl (fun x hx => by
      rw [mem_inter] at hx ⊢; exact ⟨(hX x hx.1).1, (hC x hx.2).1⟩)
    have hYa : a ∈ X ∩ C := mem_inter.2 ⟨haX, ha⟩
    have e2 := even_cl τ hτ hτ'' _ ((X ∩ C).erase a) rfl (fun x hx => by
      rw [mem_erase, mem_inter] at hx ⊢
      have xb : x ≠ b := fun e => hb (e ▸ hx.2.1)
      have xc : x ≠ c := fun e => hc (e ▸ hx.2.2)
      have xd : x ≠ d := fun e => hdC (e ▸ hx.2.2)
      refine ⟨fun e => xb (by rw [← hτ x, e, h5]), ?_, (hC x hx.2.2).2⟩
      rw [← h0 x hx.1 xb xc xd]; exact (hX x hx.2.1).2)
    rw [card_erase_of_mem hYa] at e2
    have := card_pos.2 ⟨a, hYa⟩
    rcases e1 with ⟨r, hr⟩; rcases e2 with ⟨r2, hr2⟩; omega
  have hcX : c ∈ X := by rw [← h2]; exact (hX b hb).2
  have hdX : d ∈ X := by rw [← h1]; exact (hX a haX).2
  have s1 : X ∩ C = C := by
    apply m1 _ inter_subset_right _ ⟨a, mem_inter.2 ⟨haX, ha⟩⟩
    intro x hx
    rw [mem_inter] at hx
    refine ⟨mem_inter.2 ⟨(hX x hx.1).1, (hC x hx.2).1⟩, mem_inter.2 ⟨?_, (hC x hx.2).2⟩⟩
    by_cases xa : x = a
    · rw [xa, h5]; exact hb
    by_cases xb : x = b
    · rw [xb, h6]; exact haX
    have xc : x ≠ c := fun e => hc (e ▸ hx.2)
    have xd : x ≠ d := fun e => hdC (e ▸ hx.2)
    rw [← h0 x xa xb xc xd]; exact (hX x hx.1).2
  have hCc : Cl μ τ Cᶜ := cl_compl hμ hτ hC
  have s2 : X ∩ Cᶜ = Cᶜ := by
    apply m2 _ inter_subset_right _ ⟨c, mem_inter.2 ⟨hcX, mem_compl.2 hc⟩⟩
    intro x hx
    rw [mem_inter] at hx
    refine ⟨mem_inter.2 ⟨(hX x hx.1).1, (hCc x hx.2).1⟩, mem_inter.2 ⟨?_, (hCc x hx.2).2⟩⟩
    by_cases xc : x = c
    · rw [xc, h7]; exact hdX
    by_cases xd : x = d
    · rw [xd, h8]; exact hcX
    have xa : x ≠ a := fun e => (mem_compl.1 hx.2) (e ▸ ha)
    have xb : x ≠ b := fun e => (mem_compl.1 hx.2) (e ▸ hbC)
    rw [← h0 x xa xb xc xd]; exact (hX x hx.1).2
  ext y
  simp only [mem_univ, iff_true]
  by_cases hy : y ∈ C
  · have : y ∈ X ∩ C := by rw [s1]; exact hy
    exact (mem_inter.1 this).1
  · have : y ∈ X ∩ Cᶜ := by rw [s2]; exact mem_compl.2 hy
    exact (mem_inter.1 this).1

theorem twoC {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d)
    (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (hτ : ∀ x, τ (τ x) = x) (hτ'' : ∀ x, τ x ≠ x)
    (C : Finset V) (hC : Cl μ τ C) (hne : C.Nonempty) (hnu : C ≠ univ)
    (m1 : Mn μ τ C) (m2 : Mn μ τ Cᶜ) : Conn μ τ' ↔ (a ∈ C ↔ c ∉ C) := by
  have hCc : Cl μ τ Cᶜ := cl_compl hμ hτ hC
  constructor
  · intro hc'
    by_cases ha : a ∈ C <;> by_cases hc : c ∈ C <;> simp only [ha, hc, true_iff, not_true,
      not_false_eq_true, iff_true, iff_false]
    · apply fail_avoid h hτ Cᶜ hCc ?_ ?_ (by simpa using ha) (by simpa using hc) hc'
      · rw [nonempty_iff_ne_empty]; intro e; apply hnu; rw [← compl_compl C, e]; simp
      · intro e; obtain ⟨x, hx⟩ := hne; have : x ∈ Cᶜ := by rw [e]; exact mem_univ _
        exact (mem_compl.1 this) hx
    · exact fail_avoid h hτ C hC hne hnu ha hc hc'
  · intro hac
    by_cases ha : a ∈ C
    · exact two_works h hμ hμ' hτ hτ'' C hC m1 m2 ha (hac.1 ha)
    · have hc : c ∈ C := by by_contra hc; exact ha (hac.2 hc)
      exact two_works h hμ hμ' hτ hτ'' Cᶜ hCc m2 (by rw [compl_compl]; exact m1)
        (mem_compl.2 ha) (by simpa using hc)

noncomputable def comp (μ τ : V → V) (x : V) : Finset V := by
  classical
  exact univ.filter (fun y => ∀ X : Finset V, Cl μ τ X → x ∈ X → y ∈ X)

theorem mem_comp (μ τ : V → V) (x y : V) :
    y ∈ comp μ τ x ↔ ∀ X : Finset V, Cl μ τ X → x ∈ X → y ∈ X := by
  classical
  unfold comp; simp only [mem_filter, mem_univ, true_and]

theorem comp_cl {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (x : V) :
    Cl μ τ (comp μ τ x) := by
  intro y hy
  rw [mem_comp] at hy
  rw [mem_comp, mem_comp]
  exact ⟨fun X hX hx => (hX y (hy X hX hx)).1, fun X hX hx => (hX y (hy X hX hx)).2⟩

theorem comp_min {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (x : V) :
    Mn μ τ (comp μ τ x) := by
  intro Y hY hcl hne
  apply Subset.antisymm hY
  have hx : x ∈ Y := by
    by_contra hx
    obtain ⟨y, hy⟩ := hne
    have := (mem_comp μ τ x y).1 (hY hy) Yᶜ (cl_compl hμ hτ hcl) (mem_compl.2 hx)
    exact (mem_compl.1 this) hy
  intro y hy
  exact (mem_comp μ τ x y).1 hy Y hcl hx

theorem noThree {μ τ τ' : V → V} {a b c d : V} (h : Sw τ τ' a b c d)
    (hμ : ∀ x, μ (μ x) = x) (hτ : ∀ x, τ (τ x) = x) (hN : ¬ Conn μ τ)
    (hT : ∀ C : Finset V, Cl μ τ C → C.Nonempty → C ≠ univ → Mn μ τ C → Mn μ τ Cᶜ → False) :
    ¬ Conn μ τ' := by
  set A := comp μ τ a
  have hA := comp_cl hμ hτ a
  have haA : a ∈ A := (mem_comp μ τ a a).2 (fun X _ hx => hx)
  have hAu : A ≠ univ := by
    intro e; apply hN
    apply conn_of hμ hτ a
    intro X hX hx
    apply eq_univ_of_forall; intro y
    exact (mem_comp μ τ a y).1 (e.symm ▸ mem_univ y : y ∈ A) X hX hx
  have hAc := cl_compl hμ hτ hA
  have hAcne : Aᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro e; apply hAu; rw [← compl_compl A, e]; simp
  have hAcu : Aᶜ ≠ univ := by
    intro e; have : a ∈ Aᶜ := by rw [e]; exact mem_univ _
    exact (mem_compl.1 this) haA
  by_cases hc : c ∈ A
  · exact fail_avoid h hτ Aᶜ hAc hAcne hAcu (by simpa using haA) (by simpa using hc)
  · set B := comp μ τ c
    have hB := comp_cl hμ hτ c
    have hcB : c ∈ B := (mem_comp μ τ c c).2 (fun X _ hx => hx)
    have hBA : B ⊆ Aᶜ := fun y hy => (mem_comp μ τ c y).1 hy Aᶜ hAc (mem_compl.2 hc)
    by_cases hU : Aᶜ ⊆ B
    · have : Aᶜ = B := Subset.antisymm hU hBA
      exact (hT A hA ⟨a, haA⟩ hAu (comp_min hμ hτ a) (by rw [this]; exact comp_min hμ hτ c)).elim
    · have hZ : Cl μ τ (Aᶜ ∩ Bᶜ) := by
        have := cl_compl hμ hτ hB
        intro x hx; rw [mem_inter] at hx
        exact ⟨mem_inter.2 ⟨(hAc x hx.1).1, (this x hx.2).1⟩,
          mem_inter.2 ⟨(hAc x hx.1).2, (this x hx.2).2⟩⟩
      apply fail_avoid h hτ _ hZ
      · rw [not_subset] at hU; obtain ⟨y, hy1, hy2⟩ := hU
        exact ⟨y, mem_inter.2 ⟨hy1, mem_compl.2 hy2⟩⟩
      · intro e; have : a ∈ Aᶜ ∩ Bᶜ := by rw [e]; exact mem_univ _
        exact (mem_compl.1 (mem_inter.1 this).1) haA
      · intro e; exact (mem_compl.1 (mem_inter.1 e).1) haA
      · intro e; exact (mem_compl.1 (mem_inter.1 e).2) hcB

theorem gfun {m : ℕ} {μ τ : V → V} (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ'' : ∀ x, τ x ≠ x) (hV : 2 < Fintype.card V)
    (ts : Fin m → V → V) (a b c d : Fin m → V) (nx : Fin m → Fin m)
    (hs : ∀ i, Sw τ (ts i) (a i) (b i) (c i) (d i)) (hca : ∀ i, c i = a (nx i)) :
    ∃ g : Fin m → Bool, ∀ i, Conn μ (ts i) ↔ g i ≠ g (nx i) := by
  classical
  by_cases hC : Conn μ τ
  · obtain ⟨x0⟩ : Nonempty V := by
      rw [← Fintype.card_pos_iff]; omega
    obtain ⟨col, hcμ, hcτ⟩ := colorEx hμ hμ' hτ hτ'' hC x0
    refine ⟨fun k => col (a k), fun i => ?_⟩
    show Conn μ (ts i) ↔ col (a i) ≠ col (a (nx i))
    rw [← hca]
    constructor
    · intro h1 h2; exact claimB (hs i) hμ hτ col hcμ hcτ h2 hC hV h1
    · intro h1; exact connA (hs i) hμ hτ col hcμ hcτ h1 hC
  · by_cases hT : ∃ C : Finset V, Cl μ τ C ∧ C.Nonempty ∧ C ≠ univ ∧ Mn μ τ C ∧ Mn μ τ Cᶜ
    · obtain ⟨C, h1, h2, h3, h4, h5⟩ := hT
      refine ⟨fun k => decide (a k ∈ C), fun i => ?_⟩
      rw [twoC (hs i) hμ hμ' hτ hτ'' C h1 h2 h3 h4 h5]
      show (a i ∈ C ↔ c i ∉ C) ↔ decide (a i ∈ C) ≠ decide (a (nx i) ∈ C)
      rw [← hca]
      by_cases p : a i ∈ C <;> by_cases q : c i ∈ C <;> simp [p, q]
    · refine ⟨fun _ => false, fun i => ?_⟩
      simp only [ne_eq, not_true_eq_false, iff_false]
      exact noThree (hs i) hμ hτ hC (fun C h1 h2 h3 h4 h5 => hT ⟨C, h1, h2, h3, h4, h5⟩)

end core

theorem parity {m : ℕ} (g : Fin m → Bool) (nx : Fin m → Fin m) (hnx : Function.Injective nx) :
    (univ.filter (fun i => g i ≠ g (nx i))).card % 2 = 0 := by
  have hb : Function.Bijective nx := ⟨hnx, Finite.surjective_of_injective hnx⟩
  have e1 : (univ.filter (fun i => g (nx i) = true)).card = (univ.filter (fun i => g i = true)).card := by
    apply card_bij (fun i _ => nx i)
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
    · intro i _ j _ e; exact hnx e
    · intro j hj
      obtain ⟨i, rfl⟩ := hb.2 j
      exact ⟨i, by simpa using hj, rfl⟩
  have s1 : (univ.filter (fun i => g i = true)).card =
      (univ.filter (fun i => g i = true ∧ g (nx i) = true)).card +
      (univ.filter (fun i => g i = true ∧ g (nx i) = false)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
      cases g i <;> cases g (nx i) <;> simp
    · rw [disjoint_filter]; intro i _ h1 h2; rw [h1.2] at h2; simp at h2
  have s2 : (univ.filter (fun i => g (nx i) = true)).card =
      (univ.filter (fun i => g i = true ∧ g (nx i) = true)).card +
      (univ.filter (fun i => g i = false ∧ g (nx i) = true)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
      cases g i <;> cases g (nx i) <;> simp
    · rw [disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; simp at h2
  have s3 : (univ.filter (fun i => g i ≠ g (nx i))).card =
      (univ.filter (fun i => g i = true ∧ g (nx i) = false)).card +
      (univ.filter (fun i => g i = false ∧ g (nx i) = true)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
      cases g i <;> cases g (nx i) <;> simp
    · rw [disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; simp at h2
  omega

section tl

variable {n m K : ℕ}

def Nx (x y : Fin n) : Prop := y.val = (x.val + 1) % n

def Shp (P : Fin K → Finset (Fin n)) : Prop :=
  ∀ j, (P j).card ≤ 1 ∨ ∃ x y, Nx x y ∧ P j = {x, y}

def One (P : Fin K → Finset (Fin n)) : Prop := ∀ x j j', x ∈ P j → x ∈ P j' → j = j'

def W3 (w : Fin n → Fin m) (P : Fin K → Finset (Fin n)) : Prop :=
  ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
    U.image π ≠ U.image ρ →
    2 ≤ (univ.filter (fun j => ((U.image π) ∩ P j).card % 2 ≠ ((U.image ρ) ∩ P j).card % 2)).card

def Sing (P : Fin K → Finset (Fin n)) (s0 t0 : Fin n) : Prop :=
  ∀ x, (∃ j, P j = {x}) ↔ (x = s0 ∨ x = t0)

theorem one_card (P : Fin K → Finset (Fin n)) (h : One P) (x : Fin n) :
    (univ.filter (fun j => x ∈ P j)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact h x a b ha hb

theorem cover (w : Fin n → Fin m) (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x)
    (hw : ∀ x, w (μ x) = w x) (P : Fin K → Finset (Fin n)) (h3 : W3 w P) (h2 : One P) :
    ∀ x, ∃ j, x ∈ P j := by
  intro x
  by_contra hx
  push_neg at hx
  let M := Function.Involutive.toPerm μ hμ
  have := h3 {x} 1 M (fun _ => rfl) hw (by
    simp only [image_singleton, Equiv.Perm.one_apply, ne_eq, singleton_inj]
    exact fun e => hμ' x e.symm)
  simp only [image_singleton, Equiv.Perm.one_apply] at this
  have sub : univ.filter (fun j => (({x} : Finset (Fin n)) ∩ P j).card % 2 ≠
      (({M x} : Finset (Fin n)) ∩ P j).card % 2) ⊆ univ.filter (fun j => μ x ∈ P j) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_contra hm
    apply hj
    have e1 : ({x} : Finset (Fin n)) ∩ P j = ∅ := by
      ext z; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hx j
    have e2 : ({M x} : Finset (Fin n)) ∩ P j = ∅ := by
      ext z; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact hm
    rw [e1, e2]
  have := (card_le_card sub).trans (one_card P h2 (μ x))
  omega

theorem sum_mod2 {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) % 2 = (s.filter (fun i => f i % 2 = 1)).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases h : f a % 2 = 1
    · rw [if_pos h, card_insert_of_notMem (fun hm => ha (mem_filter.1 hm).1)]; omega
    · rw [if_neg h]; omega

theorem img_filter (w : Fin n → Fin m) (U : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπ : ∀ x, w (π x) = w x) (c : Fin m) :
    ((U.image π).filter (fun x => w x = c)).card = (U.filter (fun x => w x = c)).card := by
  have : (U.image π).filter (fun x => w x = c) = (U.filter (fun x => w x = c)).image π := by
    ext z
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by rw [← hπ y]; exact h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rw [hπ y]; exact h⟩
  rw [this, card_image_of_injective _ π.injective]

theorem pair_filter (w : Fin n → Fin m) (μ : Fin n → Fin n) (hμ' : ∀ x, μ x ≠ x)
    (hw : ∀ x, w (μ x) = w x) (hcl : ∀ x y, w x = w y → y = x ∨ y = μ x) (A : Finset (Fin n))
    (x : Fin n) : (A.filter (fun z => w z = w x)) = A ∩ {x, μ x} := by
  ext z
  simp only [mem_filter, mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, hcl x z h.symm⟩
  · rintro ⟨hz, rfl | rfl⟩
    · exact ⟨hz, rfl⟩
    · exact ⟨hz, hw x⟩

theorem card_pair_inter (A : Finset (Fin n)) (x y : Fin n) (hxy : x ≠ y) :
    (A ∩ {x, y}).card = (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
  rw [show A ∩ {x, y} = ({x, y} : Finset (Fin n)).filter (· ∈ A) by ext; simp [and_comm]]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [filter_insert, filter_singleton, hx, hy, hxy]

theorem nx_ne {a b : Fin n} (hn : 2 ≤ n) (h : Nx a b) : a ≠ b := by
  intro e; subst e; unfold Nx at h
  have := a.isLt
  by_cases h1 : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · have : a.val + 1 = n := by omega
    rw [this, Nat.mod_self] at h; omega

theorem tl_fwd (hn : 2 ≤ n) (w : Fin n → Fin m) (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x)
    (hμ' : ∀ x, μ x ≠ x) (hw : ∀ x, w (μ x) = w x) (hcl : ∀ x y, w x = w y → y = x ∨ y = μ x)
    (P : Fin K → Finset (Fin n)) (h1 : Shp P) (h2 : One P) (h3 : W3 w P) (s0 t0 : Fin n)
    (hS : Sing P s0 t0) (τ' : Fin n → Fin n) (hτ' : ∀ x, τ' (τ' x) = x) (hst : τ' s0 = t0)
    (hF : ∀ j x y, P j = {x, y} → Nx x y → τ' x = y) : Conn μ τ' := by
  have main : ∀ X : Finset (Fin n), Cl μ τ' X → s0 ∉ X → X = ∅ := by
    intro X hX hs
    have ht : t0 ∉ X := fun ht => hs (by rw [← hτ' s0, hst]; exact (hX t0 ht).2)
    by_contra hne
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
    let U := X.filter (fun x => x.val < (μ x).val)
    let M := Function.Involutive.toPerm μ hμ
    have hM : ∀ x, M x = μ x := fun _ => rfl
    have hU : ∀ z ∈ X, (z ∈ U ↔ z ∉ U.image M) := by
      intro z hz
      simp only [U, mem_filter, mem_image, hM]
      constructor
      · rintro ⟨_, h⟩ ⟨u, ⟨_, hu⟩, rfl⟩; rw [hμ] at h; omega
      · intro h
        refine ⟨hz, ?_⟩
        by_contra h'
        apply h
        refine ⟨μ z, ⟨(hX z hz).1, ?_⟩, hμ z⟩
        rw [hμ]
        have : (μ z).val ≠ z.val := fun e => hμ' z (Fin.ext e)
        omega
    have hsub : ∀ z ∈ U.image M, z ∈ X := by
      intro z hz
      simp only [U, mem_image, mem_filter, hM] at hz
      obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hz
      exact (hX u hu).1
    have hsubU : ∀ z ∈ U, z ∈ X := fun z hz => (mem_filter.1 hz).1
    have := h3 U 1 M (fun _ => rfl) hw (by
      rw [show U.image (1 : Equiv.Perm (Fin n)) = U by simp]
      intro e
      by_cases hyU : y ∈ U
      · have := (hU y hy).1 hyU; rw [← e] at this; exact this hyU
      · have := (hU y hy).2
        have h4 : y ∈ U.image M := by by_contra h5; exact hyU (this h5)
        rw [← e] at h4; exact hyU h4)
    rw [show U.image (1 : Equiv.Perm (Fin n)) = U by simp] at this
    have hempty : univ.filter (fun j => (U ∩ P j).card % 2 ≠ ((U.image M) ∩ P j).card % 2) = ∅ := by
      apply filter_eq_empty_iff.2
      intro j _
      rcases h1 j with hc | ⟨a, b, hab, he⟩
      · have : ∀ z ∈ P j, z ∉ X := by
          intro z hz
          have : P j = {z} := by
            rw [card_le_one] at hc
            ext u; simp only [mem_singleton]
            exact ⟨fun hu => hc u hu z hz, fun hu => hu ▸ hz⟩
          rcases (hS z).1 ⟨j, this⟩ with rfl | rfl
          · exact hs
          · exact ht
        have e1 : U ∩ P j = ∅ := by
          ext z; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hz hz'; exact this z hz' (hsubU z hz)
        have e2 : U.image M ∩ P j = ∅ := by
          ext z; simp only [mem_inter, notMem_empty, iff_false, not_and]
          intro hz hz'; exact this z hz' (hsub z hz)
        rw [e1, e2]; simp
      · have hb : τ' a = b := hF j a b he hab
        have hab' : a ≠ b := nx_ne hn hab
        have hba : τ' b = a := by rw [← hb, hτ']
        rw [he]
        by_cases ha : a ∈ X
        · have hbX : b ∈ X := by rw [← hb]; exact (hX a ha).2
          have k1 := hU a ha
          have k2 := hU b hbX
          rw [card_pair_inter _ _ _ hab', card_pair_inter _ _ _ hab']
          have r1 : a ∈ U.image M ↔ ¬ a ∈ U :=
            ⟨fun h hh => (k1.1 hh) h, fun h => by by_contra h'; exact h (k1.2 h')⟩
          have r2 : b ∈ U.image M ↔ ¬ b ∈ U :=
            ⟨fun h hh => (k2.1 hh) h, fun h => by by_contra h'; exact h (k2.2 h')⟩
          by_cases p1 : a ∈ U <;> by_cases p2 : b ∈ U <;>
            simp only [r1, r2, p1, p2, not_true_eq_false, not_false_eq_true, if_true, if_false] <;>
            omega
        · have hbX : b ∉ X := fun hbX => ha (by rw [← hba]; exact (hX b hbX).2)
          rw [card_pair_inter _ _ _ hab', card_pair_inter _ _ _ hab']
          have q1 : a ∉ U := fun h => ha (hsubU a h)
          have q2 : b ∉ U := fun h => hbX (hsubU b h)
          have q3 : a ∉ U.image M := fun h => ha (hsub a h)
          have q4 : b ∉ U.image M := fun h => hbX (hsub b h)
          simp [q1, q2, q3, q4]
    rw [hempty] at this; simp at this
  intro X hX
  by_cases hs : s0 ∈ X
  · right
    have := main Xᶜ (cl_compl hμ hτ' hX) (by simpa using hs)
    ext z; simp only [mem_univ, iff_true]
    by_contra hz
    have : z ∈ Xᶜ := mem_compl.2 hz
    rw [main Xᶜ (cl_compl hμ hτ' hX) (by simpa using hs)] at this; simp at this
  · exact Or.inl (main X hX hs)

theorem tl_back (w : Fin n → Fin m) (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x)
    (hμ' : ∀ x, μ x ≠ x) (hw : ∀ x, w (μ x) = w x) (hcl : ∀ x y, w x = w y → y = x ∨ y = μ x)
    (P : Fin K → Finset (Fin n)) (s0 t0 : Fin n)
    (hS0 : ∀ j, s0 ∈ P j → P j = {s0}) (hT0 : ∀ j, t0 ∈ P j → P j = {t0})
    (τ' : Fin n → Fin n) (hblk : ∀ j x y, x ∈ P j → y ∈ P j → x ≠ y → τ' x = y)
    (hcov : ∀ x, ∃ j, x ∈ P j) (h2 : One P) (hsing : ∀ j x, P j = {x} → x = s0 ∨ x = t0)
    (hC : Conn μ τ') : W3 w P := by
  intro U π ρ hπ hρ hne
  set A := U.image π
  set B := U.image ρ
  set Y := (A \ B) ∪ (B \ A)
  have hY : ∀ x, x ∈ Y ↔ (x ∈ A ↔ x ∉ B) := by
    intro x; simp only [Y, mem_union, mem_sdiff]; tauto
  have sat : ∀ x ∈ Y, μ x ∈ Y := by
    intro x hx
    have c1 : (A ∩ {x, μ x}).card = (B ∩ {x, μ x}).card := by
      rw [← pair_filter w μ hμ' hw hcl A x, ← pair_filter w μ hμ' hw hcl B x]
      exact (img_filter w U π hπ (w x)).trans (img_filter w U ρ hρ (w x)).symm
    rw [card_pair_inter _ _ _ (hμ' x).symm, card_pair_inter _ _ _ (hμ' x).symm] at c1
    rw [hY] at hx ⊢
    by_cases p1 : x ∈ A <;> by_cases p2 : μ x ∈ A <;> by_cases p3 : x ∈ B <;>
      by_cases p4 : μ x ∈ B <;> simp only [p1, p2, p3, p4, if_true, if_false] at c1 <;>
      first | omega | tauto
  have par : ∀ j, ((A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) ↔ (Y ∩ P j).card % 2 = 1 := by
    intro j
    have e1 : A ∩ P j = ((A \ B) ∩ P j) ∪ ((A ∩ B) ∩ P j) := by
      ext z; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have e2 : B ∩ P j = ((B \ A) ∩ P j) ∪ ((A ∩ B) ∩ P j) := by
      ext z; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have e3 : Y ∩ P j = ((A \ B) ∩ P j) ∪ ((B \ A) ∩ P j) := by
      ext z; simp only [Y, mem_inter, mem_union, mem_sdiff]; tauto
    have d1 : Disjoint ((A \ B) ∩ P j) ((A ∩ B) ∩ P j) := by
      rw [disjoint_left]; intro z h1 h3; simp only [mem_inter, mem_sdiff] at h1 h3; tauto
    have d2 : Disjoint ((B \ A) ∩ P j) ((A ∩ B) ∩ P j) := by
      rw [disjoint_left]; intro z h1 h3; simp only [mem_inter, mem_sdiff] at h1 h3; tauto
    have d3 : Disjoint ((A \ B) ∩ P j) ((B \ A) ∩ P j) := by
      rw [disjoint_left]; intro z h1 h3; simp only [mem_inter, mem_sdiff] at h1 h3; tauto
    rw [e1, e2, e3, card_union_of_disjoint d1, card_union_of_disjoint d2,
      card_union_of_disjoint d3]
    omega
  have hfe : univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
      univ.filter (fun j => (Y ∩ P j).card % 2 = 1) := by
    ext j; simp only [mem_filter, mem_univ, true_and]; exact par j
  rw [hfe]
  have hYne : Y.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    apply hne
    ext z
    have := hY z
    rw [h0] at this
    simp only [notMem_empty, false_iff] at this
    tauto
  have one : 1 ≤ (univ.filter (fun j => (Y ∩ P j).card % 2 = 1)).card := by
    by_contra h0
    have hall : ∀ j, (Y ∩ P j).card % 2 = 0 := by
      intro j
      by_contra h5
      apply h0
      have : j ∈ univ.filter (fun j => (Y ∩ P j).card % 2 = 1) := by
        simp only [mem_filter, mem_univ, true_and]; omega
      have := card_pos.2 ⟨j, this⟩; omega
    have nS : ∀ z, (z = s0 ∨ z = t0) → z ∉ Y := by
      intro z hz hzY
      obtain ⟨j, hj⟩ := hcov z
      have : P j = {z} := by rcases hz with rfl | rfl; exact hS0 j hj; exact hT0 j hj
      have := hall j
      rw [‹P j = {z}›, inter_singleton_of_mem hzY] at this
      simp at this
    have hcl' : Cl μ τ' Y := by
      intro x hx
      refine ⟨sat x hx, ?_⟩
      obtain ⟨j, hj⟩ := hcov x
      have hxS : ¬ (x = s0 ∨ x = t0) := fun h => nS x h hx
      have hPx : P j ≠ {x} := fun h => hxS (hsing j x h)
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ P j, y ≠ x := by
        by_contra h6; push_neg at h6
        apply hPx; ext z; simp only [mem_singleton]
        exact ⟨fun hz => h6 z hz, fun hz => hz ▸ hj⟩
      have ty : τ' x = y := hblk j x y hj hy hyx.symm
      have hP : P j = {x, y} := by
        ext z; simp only [mem_insert, mem_singleton]
        constructor
        · intro hz
          by_cases hzx : z = x
          · exact Or.inl hzx
          · right; rw [← hblk j x z hj hz (Ne.symm hzx), ty]
        · rintro (rfl | rfl) <;> assumption
      have := hall j
      rw [hP, card_pair_inter _ _ _ hyx.symm] at this
      rw [ty]
      by_contra hyY
      simp only [hx, hyY, if_true, if_false] at this
      omega
    rcases hC Y hcl' with h7 | h7
    · rw [h7] at hYne; simp at hYne
    · exact nS s0 (Or.inl rfl) (by rw [h7]; exact mem_univ _)
  have hsum : ∑ j, (Y ∩ P j).card = Y.card := by
    have : ∀ j, (Y ∩ P j).card = ∑ x ∈ Y, if x ∈ P j then 1 else 0 := by
      intro j; rw [← card_filter, filter_mem_eq_inter]
    simp only [this]
    rw [sum_comm, card_eq_sum_ones]
    apply sum_congr rfl
    intro x _
    rw [← card_filter]
    obtain ⟨j, hj⟩ := hcov x
    have : univ.filter (fun i => x ∈ P i) = {j} := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h2 x i j h hj, fun h => h ▸ hj⟩
    rw [this, card_singleton]
  have hev := even_cl μ hμ hμ' _ Y rfl sat
  have hm2 := sum_mod2 univ (fun j => (Y ∩ P j).card)
  rw [hsum] at hm2
  rcases hev with ⟨r, hr⟩
  omega

end tl

section fin

variable {n m : ℕ}

def vt (x : Fin n) (q : ℕ) : Fin n := ⟨(x.val + q) % n, Nat.mod_lt _ x.pos⟩

theorem md {x n : ℕ} (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem vt_val (x : Fin n) (q : ℕ) (hq : q ≤ n) :
    (vt x q).val = if x.val + q < n then x.val + q else x.val + q - n := by
  have := x.isLt
  exact md (by omega)

theorem vt_eq (x : Fin n) {q r : ℕ} (hq : q < n) (hr : r < n) : vt x q = vt x r ↔ q = r := by
  constructor
  · intro h
    have h2 := congrArg Fin.val h
    rw [vt_val x q hq.le, vt_val x r hr.le] at h2
    have := x.isLt
    split_ifs at h2 <;> omega
  · rintro rfl; rfl

theorem vt_vt (x : Fin n) (q r : ℕ) : vt (vt x q) r = vt x (q + r) := by
  apply Fin.ext; simp only [vt]; rw [Nat.mod_add_mod, add_assoc]

theorem vt_zero (x : Fin n) : vt x 0 = x := by
  apply Fin.ext; simp only [vt, add_zero]; exact Nat.mod_eq_of_lt x.isLt

theorem vt_add_n (x : Fin n) (q : ℕ) : vt x (q + n) = vt x q := by
  apply Fin.ext; simp only [vt]; rw [← add_assoc, Nat.add_mod_right]

theorem vt_surj (x y : Fin n) : ∃ q < n, vt x q = y := by
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.val ≤ y.val
  · refine ⟨y.val - x.val, by omega, Fin.ext ?_⟩
    rw [vt_val x _ (by omega)]; split_ifs <;> omega
  · refine ⟨y.val + n - x.val, by omega, Fin.ext ?_⟩
    rw [vt_val x _ (by omega)]; split_ifs <;> omega

theorem nx_vt (x : Fin n) (q : ℕ) (y : Fin n) : Nx (vt x q) y ↔ y = vt x (q + 1) := by
  unfold Nx
  constructor
  · intro h; apply Fin.ext; rw [h]; simp only [vt]; rw [Nat.mod_add_mod, add_assoc]
  · rintro rfl; simp only [vt]; rw [Nat.mod_add_mod, add_assoc]

theorem vt_eq_mod (x : Fin n) (a b : ℕ) : vt x a = vt x b ↔ a % n = b % n := by
  constructor
  · intro h
    have := congrArg Fin.val h; simp only [vt] at this
    exact Nat.ModEq.add_left_cancel' x.val this
  · intro h; apply Fin.ext; simp only [vt]; exact Nat.ModEq.add_left x.val h

theorem nx_vt' (x : Fin n) {r : ℕ} (hr : 1 ≤ r) (u : Fin n) : Nx u (vt x r) ↔ u = vt x (r - 1) := by
  obtain ⟨q, hq, rfl⟩ := vt_surj x u
  rw [nx_vt, vt_eq_mod, vt_eq_mod]
  constructor
  · intro h
    have : (q + 1) % n = ((r - 1) + 1) % n := by rw [show r - 1 + 1 = r by omega]; exact h.symm
    exact Nat.ModEq.add_right_cancel' 1 this
  · intro h
    have := Nat.ModEq.add_right 1 h
    rw [show r - 1 + 1 = r by omega] at this; exact this.symm

theorem vt_eq2 (x : Fin n) {a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    vt x a = vt x b ↔ (if a < n then a else a - n) = (if b < n then b else b - n) := by
  rw [vt_eq_mod, md ha, md hb]

def tau (s : ℕ) (x : Fin n) : Fin n := if (x.val + s) % 2 = 0 then vt x 1 else vt x (n - 1)

theorem tau_vt (hn : n % 2 = 0) (h2 : 2 ≤ n) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (q : ℕ) : tau s (vt p q) = if q % 2 = 0 then vt p (q + 1) else vt p (q + n - 1) := by
  have key : ((vt p q).val + s) % 2 = 0 ↔ q % 2 = 0 := by
    simp only [vt]
    have := Nat.mod_mod_of_dvd (p.val + q) (show 2 ∣ n from Nat.dvd_of_mod_eq_zero hn)
    omega
  unfold tau
  rw [vt_vt, vt_vt, show q + (n - 1) = q + n - 1 by omega]
  by_cases hq : q % 2 = 0
  · rw [if_pos (key.2 hq), if_pos hq]
  · rw [if_neg (fun h => hq (key.1 h)), if_neg hq]

def p0 (s : ℕ) (h2 : 2 ≤ n) : Fin n := ⟨s % 2, by omega⟩

theorem p0_par (s : ℕ) (h2 : 2 ≤ n) : ((p0 s h2 : Fin n).val + s) % 2 = 0 := by
  simp only [p0]; omega

theorem tau_inv (hn : n % 2 = 0) (h2 : 2 ≤ n) (s : ℕ) : ∀ x : Fin n, tau s (tau s x) = x := by
  intro x
  obtain ⟨q, hq, rfl⟩ := vt_surj (p0 s h2) x
  have T := tau_vt hn h2 (p0 s h2) s (p0_par s h2)
  rw [T q]
  by_cases h : q % 2 = 0
  · rw [if_pos h, T, if_neg (by omega), show q + 1 + n - 1 = q + n by omega, vt_add_n]
  · rw [if_neg h, T, if_pos (by omega), show q + n - 1 + 1 = q + n by omega, vt_add_n]

theorem tau_ne (hn : n % 2 = 0) (h2 : 2 ≤ n) (s : ℕ) : ∀ x : Fin n, tau s x ≠ x := by
  intro x
  obtain ⟨q, hq, rfl⟩ := vt_surj (p0 s h2) x
  rw [tau_vt hn h2 (p0 s h2) s (p0_par s h2)]
  split_ifs with h
  · rw [Ne, vt_eq2 _ (by omega) (by omega)]; split_ifs <;> omega
  · rw [Ne, vt_eq2 _ (by omega) (by omega)]; split_ifs <;> omega

def tsw (s : ℕ) (p : Fin n) (x : Fin n) : Fin n :=
  if x = vt p 0 then vt p 3 else if x = vt p 3 then vt p 0 else
  if x = vt p 1 then vt p 2 else if x = vt p 2 then vt p 1 else tau s x

theorem sw_tsw (hn : n % 2 = 0) (h6 : 6 ≤ n) (s : ℕ) (p : Fin n) (hp : (p.val + s) % 2 = 0) :
    Sw (tau s) (tsw s p) (vt p 0) (vt p 1) (vt p 2) (vt p 3) := by
  have d : ∀ a b, a < n → b < n → a ≠ b → vt p a ≠ vt p b := fun a b ha hb hab e =>
    hab ((vt_eq p ha hb).1 e)
  have d01 := d 0 1 (by omega) (by omega) (by omega)
  have d02 := d 0 2 (by omega) (by omega) (by omega)
  have d03 := d 0 3 (by omega) (by omega) (by omega)
  have d12 := d 1 2 (by omega) (by omega) (by omega)
  have d13 := d 1 3 (by omega) (by omega) (by omega)
  have d23 := d 2 3 (by omega) (by omega) (by omega)
  have T := tau_vt hn (by omega) p s hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d01, d02, d03, d12, d13, d23⟩
  · intro x h0 h1 h2 h3; unfold tsw; rw [if_neg h0, if_neg h3, if_neg h1, if_neg h2]
  · unfold tsw; rw [if_pos rfl]
  · unfold tsw; rw [if_neg d01.symm, if_neg d13, if_pos rfl]
  · unfold tsw; rw [if_neg d02.symm, if_neg d23, if_neg d12.symm, if_pos rfl]
  · unfold tsw; rw [if_neg d03.symm, if_pos rfl]
  · rw [T, if_pos (by norm_num)]
  · rw [T, if_neg (by norm_num), show 1 + n - 1 = 0 + n by omega, vt_add_n]
  · rw [T, if_pos (by norm_num)]
  · rw [T, if_neg (by norm_num), show 3 + n - 1 = 2 + n by omega, vt_add_n]

theorem three {K : ℕ} (P : Fin K → Finset (Fin n)) (h : Shp P) (j : Fin K) (x y z : Fin n)
    (hx : x ∈ P j) (hy : y ∈ P j) (hz : z ∈ P j) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    False := by
  rcases h j with hc | ⟨a, b, _, he⟩
  · rw [card_le_one] at hc; exact hxy (hc x hx y hy)
  · rw [he] at hx hy hz
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp_all

def PB {K : ℕ} (P : Fin K → Finset (Fin n)) (p : Fin n) (q : ℕ) : Prop :=
  ∃ j, vt p q ∈ P j ∧ vt p (q + 1) ∈ P j

theorem sing_two {K : ℕ} (P : Fin K → Finset (Fin n)) (h2 : One P) (s0 t0 : Fin n)
    (hS : Sing P s0 t0) (z z' : Fin n) (hz : z = s0 ∨ z = t0) (j : Fin K) (h1 : z ∈ P j)
    (h3 : z' ∈ P j) (hne : z ≠ z') : False := by
  obtain ⟨j0, hj0⟩ := (hS z).2 hz
  have : j = j0 := h2 z j j0 h1 (by rw [hj0]; exact mem_singleton_self z)
  subst this
  rw [hj0, mem_singleton] at h3
  exact hne h3.symm

theorem forced {K : ℕ} (hn : n % 2 = 0) (h6 : 6 ≤ n) (P : Fin K → Finset (Fin n))
    (h1 : Shp P) (h2 : One P) (hcov : ∀ x, ∃ j, x ∈ P j) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3)
    (hS : Sing P (vt p 0) (vt p e)) :
    ∀ j x y, P j = {x, y} → Nx x y → ∃ q < n, x = vt p q ∧ y = vt p (q + 1) ∧
      ((q % 2 = 0 ∧ q ≠ 0 ∧ ¬ (e = 3 ∧ q = 2)) ∨ (e = 3 ∧ q = 1)) := by
  have d : ∀ a b, a < 2 * n → b < 2 * n → (if a < n then a else a - n) ≠
      (if b < n then b else b - n) → vt p a ≠ vt p b := fun a b ha hb hab e =>
    hab ((vt_eq2 p ha hb).1 e)
  have nb : ∀ r, 1 ≤ r → r < n → ¬ (vt p r = vt p 0 ∨ vt p r = vt p e) → PB P p r ∨ PB P p (r - 1) := by
    intro r hr1 hr hrS
    obtain ⟨j, hj⟩ := hcov (vt p r)
    rcases h1 j with hc | ⟨u, v, huv, hE⟩
    · exfalso; apply hrS; apply (hS (vt p r)).1; refine ⟨j, ?_⟩
      ext z; simp only [mem_singleton]
      rw [card_le_one] at hc
      exact ⟨fun hz => hc z hz _ hj, fun hz => hz ▸ hj⟩
    · rw [hE, mem_insert, mem_singleton] at hj
      rcases hj with hj | hj
      · left; refine ⟨j, ?_, ?_⟩
        · rw [hE, hj]; exact mem_insert_self _ _
        · rw [← hj, nx_vt] at huv; rw [hE, huv]; simp
      · right; refine ⟨j, ?_, ?_⟩
        · rw [← hj, nx_vt' p hr1] at huv; rw [hE, ← huv]; simp
        · rw [hE, show r - 1 + 1 = r by omega, hj]; simp
  have ind : ∀ k, e + 2 * k < n → ¬ PB P p (e + 2 * k) := by
    intro k
    induction k with
    | zero =>
      rintro _ ⟨j, hj1, hj2⟩
      exact sing_two P h2 _ _ hS _ _ (Or.inr rfl) j hj1 hj2
        (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
    | succ k ih =>
      intro hk ⟨j, hj1, hj2⟩
      have hr : ¬ (vt p (e + 2 * k + 1) = vt p 0 ∨ vt p (e + 2 * k + 1) = vt p e) := by
        rintro (h | h)
        · exact d _ _ (by omega) (by omega) (by split_ifs <;> omega) h
        · exact d _ _ (by omega) (by omega) (by split_ifs <;> omega) h
      rcases nb (e + 2 * k + 1) (by omega) (by omega) hr with h | h
      · obtain ⟨j', hj1', hj2'⟩ := h
        have e1 : e + 2 * k + 1 + 1 = e + 2 * (k + 1) := by ring
        rw [e1] at hj2'
        have := h2 _ j j' hj1 hj2'
        subst this
        exact three P h1 j _ _ _ hj1' hj1 hj2
          (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
          (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
          (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
      · exact ih (by omega) (by rw [show e + 2 * k + 1 - 1 = e + 2 * k by omega] at h; exact h)
  intro j x y hE hxy
  obtain ⟨q, hq, rfl⟩ := vt_surj p x
  rw [nx_vt] at hxy
  subst hxy
  refine ⟨q, hq, rfl, rfl, ?_⟩
  have hPB : PB P p q := ⟨j, by rw [hE]; simp, by rw [hE]; simp⟩
  obtain ⟨j, hj1, hj2⟩ := hPB
  by_cases hq2 : q % 2 = 0
  · left
    refine ⟨hq2, ?_, ?_⟩
    · rintro rfl
      exact sing_two P h2 _ _ hS _ _ (Or.inl rfl) j hj1 hj2
        (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
    · rintro ⟨rfl, rfl⟩
      exact sing_two P h2 _ _ hS _ _ (Or.inr rfl) j hj2 hj1
        (d _ _ (by omega) (by omega) (by split_ifs <;> omega))
  · by_cases hq1 : e = 3 ∧ q = 1
    · exact Or.inr hq1
    · exfalso
      have : e ≤ q := by omega
      obtain ⟨k, hk⟩ : ∃ k, q = e + 2 * k := ⟨(q - e) / 2, by omega⟩
      subst hk
      exact ind k hq ⟨j, hj1, hj2⟩

theorem mem_vt1 (x : Fin n) {q a : ℕ} (hq : q < n) (ha : a < n) :
    vt x q ∈ ({vt x a} : Finset (Fin n)) ↔ q = a := by
  rw [mem_singleton, vt_eq x hq ha]

theorem mem_vt2 (x : Fin n) {q a b : ℕ} (hq : q < n) (ha : a < n) (hb : b < n) :
    vt x q ∈ ({vt x a, vt x b} : Finset (Fin n)) ↔ q = a ∨ q = b := by
  rw [mem_insert, mem_singleton, vt_eq x hq ha, vt_eq x hq hb]

def Pc (p : Fin n) (e : ℕ) (j : Fin (m + 1)) : Finset (Fin n) :=
  if j.val = 0 then {vt p 0} else if j.val = 1 then {vt p e} else
  if e = 3 ∧ j.val = 2 then {vt p 1, vt p 2} else {vt p (2 * j.val - 2), vt p (2 * j.val - 1)}

def bi (e q : ℕ) : ℕ :=
  if q = 0 then 0 else if q = e then 1 else if e = 3 ∧ (q = 1 ∨ q = 2) then 2 else q / 2 + 1

theorem mem_Pc (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) {q : ℕ}
    (hq : q < n) (j : Fin (m + 1)) : vt p q ∈ Pc p e j ↔ j.val = bi e q := by
  have hj := j.isLt
  unfold Pc
  split_ifs <;> (first | rw [mem_vt1 p hq] | rw [mem_vt2 p hq]) <;> (try unfold bi) <;>
    (try split_ifs) <;> omega

theorem bi_lt (hnm : n = 2 * m) (hm : 3 ≤ m) (e : ℕ) (he : e = 1 ∨ e = 3) {q : ℕ} (hq : q < n) :
    bi e q < m + 1 := by
  unfold bi; split_ifs <;> omega

theorem pc_one (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) :
    One (Pc (m := m) p e) := by
  intro x j j' h1 h2
  obtain ⟨q, hq, rfl⟩ := vt_surj p x
  rw [mem_Pc hnm hm p e he hq] at h1 h2
  exact Fin.ext (h1.trans h2.symm)

theorem pc_cov (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) :
    ∀ x, ∃ j, x ∈ Pc (m := m) p e j := by
  intro x
  obtain ⟨q, hq, rfl⟩ := vt_surj p x
  exact ⟨⟨bi e q, bi_lt hnm hm e he hq⟩, (mem_Pc hnm hm p e he hq _).2 rfl⟩

theorem pc_shp (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) :
    Shp (Pc (m := m) p e) := by
  intro j
  unfold Pc
  split_ifs with h0 h1 h2
  · left; rw [card_singleton]
  · left; rw [card_singleton]
  · right; exact ⟨vt p 1, vt p 2, (nx_vt p 1 _).2 rfl, rfl⟩
  · right
    refine ⟨vt p (2 * j.val - 2), vt p (2 * j.val - 1), (nx_vt p _ _).2 ?_, rfl⟩
    rw [show 2 * j.val - 2 + 1 = 2 * j.val - 1 by omega]

theorem pc_s0 (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) :
    ∀ j, vt p 0 ∈ Pc (m := m) p e j → Pc (m := m) p e j = {vt p 0} := by
  intro j hj
  rw [mem_Pc hnm hm p e he (by omega)] at hj
  unfold bi at hj; simp only [if_true] at hj
  unfold Pc; rw [if_pos hj]

theorem pc_t0 (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) :
    ∀ j, vt p e ∈ Pc (m := m) p e j → Pc (m := m) p e j = {vt p e} := by
  intro j hj
  rw [mem_Pc hnm hm p e he (by omega)] at hj
  have : j.val = 1 := by rw [hj]; unfold bi; split_ifs <;> omega
  unfold Pc; rw [if_neg (by omega), if_pos this]

theorem pc_sing (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (e : ℕ) (he : e = 1 ∨ e = 3) :
    Sing (Pc (m := m) p e) (vt p 0) (vt p e) := by
  intro x
  constructor
  · rintro ⟨j, hj⟩
    unfold Pc at hj
    split_ifs at hj with h0 h1 h2
    · left; exact (singleton_inj.1 hj).symm
    · right; exact (singleton_inj.1 hj).symm
    · exfalso
      have := congrArg card hj
      rw [card_singleton, card_pair (fun e => by have := (vt_eq p (by omega) (by omega)).1 e; omega)] at this
      omega
    · exfalso
      have := congrArg card hj
      rw [card_singleton, card_pair (fun e => by have := (vt_eq p (by omega) (by omega)).1 e; omega)] at this
      omega
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by unfold Pc; simp⟩
    · exact ⟨⟨1, by omega⟩, by unfold Pc; simp⟩

theorem tau_pair (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    {q r : ℕ} (hq : q < n) (hr : r < n) (hqr : q / 2 = r / 2) (hne : q ≠ r) :
    tau s (vt p q) = vt p r := by
  rw [tau_vt (by omega) (by omega) p s hp]
  split_ifs with h
  · congr 1; omega
  · rw [show q + n - 1 = (q - 1) + n by omega, vt_add_n]; congr 1; omega

theorem possB (hnm : n = 2 * m) (hm : 3 ≤ m) (w : Fin n → Fin m) (μ : Fin n → Fin n)
    (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (hw : ∀ x, w (μ x) = w x)
    (hcl : ∀ x y, w x = w y → y = x ∨ y = μ x) (s : ℕ) (p : Fin n) (hp : (p.val + s) % 2 = 0) :
    (∃ P : Fin (m + 1) → Finset (Fin n), Shp P ∧ One P ∧ W3 w P ∧ Sing P (vt p 0) (vt p 1)) ↔
      Conn μ (tau s) := by
  have T := tau_vt (by omega) (by omega) p s hp
  constructor
  · rintro ⟨P, h1, h2, h3, h4⟩
    have hcov := cover w μ hμ hμ' hw P h3 h2
    have F := forced (by omega) (by omega) P h1 h2 hcov p 1 (Or.inl rfl) h4
    apply tl_fwd (by omega) w μ hμ hμ' hw hcl P h1 h2 h3 _ _ h4 (tau s)
      (tau_inv (by omega) (by omega) s)
    · rw [T, if_pos (by norm_num)]
    · intro j x y hE hxy
      obtain ⟨q, hq, rfl, rfl, hc⟩ := F j x y hE hxy
      rw [T, if_pos (by omega)]
  · intro hC
    refine ⟨Pc p 1, pc_shp hnm hm p 1, pc_one hnm hm p 1 (Or.inl rfl), ?_,
      pc_sing hnm hm p 1 (Or.inl rfl)⟩
    apply tl_back w μ hμ hμ' hw hcl _ (vt p 0) (vt p 1) (pc_s0 hnm hm p 1 (Or.inl rfl))
      (pc_t0 hnm hm p 1 (Or.inl rfl)) (tau s) _ (pc_cov hnm hm p 1 (Or.inl rfl))
      (pc_one hnm hm p 1 (Or.inl rfl)) _ hC
    · intro j x y hx hy hxy
      obtain ⟨q, hq, rfl⟩ := vt_surj p x
      obtain ⟨r, hr, rfl⟩ := vt_surj p y
      rw [mem_Pc hnm hm p 1 (Or.inl rfl) hq] at hx
      rw [mem_Pc hnm hm p 1 (Or.inl rfl) hr] at hy
      have hqr : q ≠ r := fun e => hxy (by rw [e])
      apply tau_pair hnm hm p s hp hq hr _ hqr
      rw [hx] at hy; unfold bi at hy; split_ifs at hy <;> omega
    · intro j x hj
      exact ((pc_sing hnm hm p 1 (Or.inl rfl)) x).1 ⟨j, hj⟩

theorem possS (hnm : n = 2 * m) (hm : 3 ≤ m) (w : Fin n → Fin m) (μ : Fin n → Fin n)
    (hμ : ∀ x, μ (μ x) = x) (hμ' : ∀ x, μ x ≠ x) (hw : ∀ x, w (μ x) = w x)
    (hcl : ∀ x y, w x = w y → y = x ∨ y = μ x) (s : ℕ) (p : Fin n) (hp : (p.val + s) % 2 = 0) :
    (∃ P : Fin (m + 1) → Finset (Fin n), Shp P ∧ One P ∧ W3 w P ∧ Sing P (vt p 0) (vt p 3)) ↔
      Conn μ (tsw s p) := by
  have T := tau_vt (by omega) (by omega) p s hp
  have SW := sw_tsw (by omega) (by omega) s p hp
  have hinv := sw_inv SW (tau_inv (by omega) (by omega) s)
  have off : ∀ q, 4 ≤ q → q < n → tsw s p (vt p q) = tau s (vt p q) := by
    intro q h4 hq
    have d : ∀ a, a < 4 → vt p q ≠ vt p a := fun a ha e =>
      by have := (vt_eq p hq (by omega)).1 e; omega
    exact SW.1 _ (d 0 (by omega)) (d 1 (by omega)) (d 2 (by omega)) (d 3 (by omega))
  constructor
  · rintro ⟨P, h1, h2, h3, h4⟩
    have hcov := cover w μ hμ hμ' hw P h3 h2
    have F := forced (by omega) (by omega) P h1 h2 hcov p 3 (Or.inr rfl) h4
    apply tl_fwd (by omega) w μ hμ hμ' hw hcl P h1 h2 h3 _ _ h4 (tsw s p) hinv SW.2.1
    intro j x y hE hxy
    obtain ⟨q, hq, rfl, rfl, hc⟩ := F j x y hE hxy
    rcases hc with ⟨h5, h6, h7⟩ | ⟨_, rfl⟩
    · have h8 : q ≠ 2 := fun e => h7 ⟨rfl, e⟩
      rw [off q (by omega) hq, T, if_pos h5]
    · exact SW.2.2.1
  · intro hC
    refine ⟨Pc p 3, pc_shp hnm hm p 3, pc_one hnm hm p 3 (Or.inr rfl), ?_,
      pc_sing hnm hm p 3 (Or.inr rfl)⟩
    apply tl_back w μ hμ hμ' hw hcl _ (vt p 0) (vt p 3) (pc_s0 hnm hm p 3 (Or.inr rfl))
      (pc_t0 hnm hm p 3 (Or.inr rfl)) (tsw s p) _ (pc_cov hnm hm p 3 (Or.inr rfl))
      (pc_one hnm hm p 3 (Or.inr rfl)) _ hC
    · intro j x y hx hy hxy
      obtain ⟨q, hq, rfl⟩ := vt_surj p x
      obtain ⟨r, hr, rfl⟩ := vt_surj p y
      rw [mem_Pc hnm hm p 3 (Or.inr rfl) hq] at hx
      rw [mem_Pc hnm hm p 3 (Or.inr rfl) hr] at hy
      have hqr : q ≠ r := fun e => hxy (by rw [e])
      rw [hx] at hy
      unfold bi at hy
      by_cases hq4 : 4 ≤ q
      · rw [off q hq4 hq]
        apply tau_pair hnm hm p s hp hq hr _ hqr
        split_ifs at hy <;> omega
      · have : (q = 1 ∧ r = 2) ∨ (q = 2 ∧ r = 1) := by split_ifs at hy <;> omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact SW.2.2.1
        · exact SW.2.2.2.1
    · intro j x hj
      exact ((pc_sing hnm hm p 3 (Or.inr rfl)) x).1 ⟨j, hj⟩

end fin

section cons

variable {n m : ℕ}

def off (p x : Fin n) : ℕ := (x.val + n - p.val) % n

theorem off_lt (p x : Fin n) : off p x < n := Nat.mod_lt _ p.pos

theorem vt_off (p x : Fin n) : vt p (off p x) = x := by
  apply Fin.ext
  have hx := x.isLt; have hp := p.isLt
  show (p.val + off p x) % n = x.val
  unfold off
  rw [Nat.add_mod_mod, show p.val + (x.val + n - p.val) = x.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hx]

theorem off_vt (p : Fin n) {q : ℕ} (hq : q < n) : off p (vt p q) = q := by
  have := (vt_eq p (off_lt p (vt p q)) hq).1 (vt_off p (vt p q))
  exact this

def tix (hnm : n = 2 * m) (p x : Fin n) : Fin m := ⟨off p x / 2, by have := off_lt p x; omega⟩

def ent (o : Fin m → Bool) (k : Fin m) : ℕ := if o k then 1 else 0

def cw (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool) (x : Fin n) :
    Fin m :=
  if off p x % 2 = ent o (tix hnm p x) then nxt.symm (tix hnm p x) else tix hnm p x

theorem tix_vt (hnm : n = 2 * m) (p : Fin n) (k : Fin m) (b : ℕ) (hb : b < 2) :
    tix hnm p (vt p (2 * k.val + b)) = k := by
  apply Fin.ext
  show off p (vt p (2 * k.val + b)) / 2 = k.val
  rw [off_vt p (by have := k.isLt; omega)]; omega

theorem off_vt2 (hnm : n = 2 * m) (p : Fin n) (k : Fin m) (b : ℕ) (hb : b < 2) :
    off p (vt p (2 * k.val + b)) = 2 * k.val + b := off_vt p (by have := k.isLt; omega)

theorem ent_lt (o : Fin m → Bool) (k : Fin m) : ent o k < 2 := by unfold ent; split_ifs <;> omega

theorem cw_en (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (k : Fin m) : cw hnm p nxt o (vt p (2 * k.val + ent o k)) = nxt.symm k := by
  unfold cw
  rw [tix_vt hnm p k _ (ent_lt o k), off_vt2 hnm p k _ (ent_lt o k), if_pos]
  have := ent_lt o k; omega

theorem cw_ex (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (k : Fin m) : cw hnm p nxt o (vt p (2 * k.val + (1 - ent o k))) = k := by
  unfold cw
  rw [tix_vt hnm p k _ (by omega), off_vt2 hnm p k _ (by omega), if_neg]
  have := ent_lt o k; omega

theorem cw_iff (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (x : Fin n) (c : Fin m) : cw hnm p nxt o x = c ↔
      (x = vt p (2 * c.val + (1 - ent o c)) ∨ x = vt p (2 * (nxt c).val + ent o (nxt c))) := by
  obtain ⟨q, hq, rfl⟩ := vt_surj p x
  have hk : (tix hnm p (vt p q)).val = q / 2 := by
    show off p (vt p q) / 2 = q / 2; rw [off_vt p hq]
  have hc := c.isLt; have hnc := (nxt c).isLt
  have e1 := ent_lt o c; have e2 := ent_lt o (nxt c)
  rw [vt_eq p hq (by omega), vt_eq p hq (by omega)]
  unfold cw
  rw [off_vt p hq]
  generalize tix hnm p (vt p q) = K at *
  have e3 := ent_lt o K
  split_ifs with h
  · rw [Equiv.symm_apply_eq]
    constructor
    · rintro rfl; right; omega
    · rintro (h1 | h1)
      · exfalso
        have : K = c := Fin.ext (by omega)
        rw [this] at h; omega
      · exact Fin.ext (by omega)
  · constructor
    · rintro rfl; left; omega
    · rintro (h1 | h1)
      · exact Fin.ext (by omega)
      · exfalso
        have : K = nxt c := Fin.ext (by omega)
        rw [this] at h; omega

theorem cw_paired (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (c : Fin m) : (univ.filter (fun x => cw hnm p nxt o x = c)).card = 2 := by
  have : univ.filter (fun x => cw hnm p nxt o x = c) =
      {vt p (2 * c.val + (1 - ent o c)), vt p (2 * (nxt c).val + ent o (nxt c))} := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact cw_iff hnm p nxt o x c
  rw [this, card_pair]
  have hc := c.isLt; have hnc := (nxt c).isLt
  have e1 := ent_lt o c; have e2 := ent_lt o (nxt c)
  rw [Ne, vt_eq p (by omega) (by omega)]
  intro h
  have : nxt c = c := Fin.ext (by omega)
  rw [this] at h; omega

theorem mu_ex (w : Fin n → Fin m) (h : ∀ c, (univ.filter (fun x => w x = c)).card = 2) :
    ∃ μ : Fin n → Fin n, (∀ x, μ (μ x) = x) ∧ (∀ x, μ x ≠ x) ∧ (∀ x, w (μ x) = w x) ∧
      (∀ x y, w x = w y → y = x ∨ y = μ x) := by
  have : ∀ x, ∃ y, y ≠ x ∧ w y = w x ∧ ∀ z, w x = w z → z = x ∨ z = y := by
    intro x
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (h (w x))
    have hx : x ∈ univ.filter (fun z => w z = w x) := by simp
    rw [he, mem_insert, mem_singleton] at hx
    have ha : w a = w x := by
      have : a ∈ univ.filter (fun z => w z = w x) := by rw [he]; simp
      simpa using this
    have hb : w b = w x := by
      have : b ∈ univ.filter (fun z => w z = w x) := by rw [he]; simp
      simpa using this
    have hz : ∀ z, w x = w z → z = a ∨ z = b := by
      intro z hz
      have : z ∈ univ.filter (fun z => w z = w x) := by simp [hz]
      rw [he, mem_insert, mem_singleton] at this; exact this
    rcases hx with rfl | rfl
    · exact ⟨b, hab.symm, hb, hz⟩
    · exact ⟨a, hab, ha, fun z hz' => (hz z hz').symm⟩
  choose μ h1 h2 h3 using this
  have inv : ∀ x, μ (μ x) = x := by
    intro x
    rcases h3 x (μ (μ x)) (by rw [h2, h2]) with e | e
    · exact e
    · exact absurd e (h1 (μ x))
  refine ⟨μ, inv, h1, h2, fun x y hxy => h3 x y hxy⟩

end cons

section cons2

variable {n m : ℕ}

theorem tau_b (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (k : Fin m) (b : ℕ) (hb : b < 2) : tau s (vt p (2 * k.val + b)) = vt p (2 * k.val + (1 - b)) := by
  rw [tau_vt (by omega) (by omega) p s hp]
  have := k.isLt
  split_ifs with h
  · congr 1; omega
  · rw [show 2 * k.val + b + n - 1 = 2 * k.val + (1 - b) + n by omega, vt_add_n]

theorem vt_split (hnm : n = 2 * m) (p x : Fin n) :
    ∃ k : Fin m, ∃ b < 2, x = vt p (2 * k.val + b) ∧ tix hnm p x = k := by
  obtain ⟨q, hq, rfl⟩ := vt_surj p x
  refine ⟨⟨q / 2, by omega⟩, q % 2, Nat.mod_lt _ (by norm_num), by congr 1; simp only; omega, ?_⟩
  apply Fin.ext; show off p (vt p q) / 2 = q / 2; rw [off_vt p hq]

theorem me (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (μ : Fin n → Fin n) (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (k : Fin m) : μ (vt p (2 * k.val + (1 - ent o k))) = vt p (2 * (nxt k).val + ent o (nxt k)) := by
  have h1 := cw_ex hnm p nxt o k
  have h2 := cw_en hnm p nxt o (nxt k)
  rw [Equiv.symm_apply_apply] at h2
  rcases hcl _ _ (h1.trans h2.symm) with e | e
  · exfalso
    have hk := k.isLt; have hnk := (nxt k).isLt
    have e1 := ent_lt o k; have e2 := ent_lt o (nxt k)
    have := (vt_eq p (by omega) (by omega)).1 e
    have h3 : nxt k = k := Fin.ext (by omega)
    rw [h3] at this; omega
  · exact e.symm

theorem tile_mem (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (μ : Fin n → Fin n) (Y : Finset (Fin n)) (hY : Cl μ (tau s) Y) (x : Fin n) (hx : x ∈ Y) :
    ∀ b < 2, vt p (2 * (tix hnm p x).val + b) ∈ Y := by
  obtain ⟨k, b0, hb0, rfl, hk⟩ := vt_split hnm p x
  rw [hk]
  intro b hb
  by_cases e : b = b0
  · subst e; exact hx
  · have := (hY _ hx).2
    rw [tau_b hnm hm p s hp k b0 hb0] at this
    rw [show b = 1 - b0 by omega]; exact this

theorem tile_next (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool) (μ : Fin n → Fin n)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (Y : Finset (Fin n)) (hY : Cl μ (tau s) Y) (k : Fin m) (hk : ∀ b < 2, vt p (2 * k.val + b) ∈ Y) :
    ∀ b < 2, vt p (2 * (nxt k).val + b) ∈ Y := by
  have h1 := hk _ (show 1 - ent o k < 2 by omega)
  have h2 := (hY _ h1).1
  rw [me hnm p nxt o μ hcl k] at h2
  have := tile_mem hnm hm p s hp μ Y hY _ h2
  rw [tix_vt hnm p _ _ (ent_lt o _)] at this
  exact this

theorem tile_iter (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool) (μ : Fin n → Fin n)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (Y : Finset (Fin n)) (hY : Cl μ (tau s) Y) (k : Fin m) (hk : ∀ b < 2, vt p (2 * k.val + b) ∈ Y) :
    ∀ j : ℕ, ∀ b < 2, vt p (2 * ((nxt ^ j) k).val + b) ∈ Y := by
  intro j
  induction j with
  | zero => simpa using hk
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact tile_next hnm hm p s hp nxt o μ hcl Y hY _ ih

theorem me' (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (k : Fin m) : μ (vt p (2 * k.val + ent o k)) =
      vt p (2 * (nxt.symm k).val + (1 - ent o (nxt.symm k))) := by
  have := me hnm p nxt o μ hcl (nxt.symm k)
  rw [Equiv.apply_symm_apply] at this
  rw [← this, hμ]

def XK (hnm : n = 2 * m) (p : Fin n) (K : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter (fun x => tix hnm p x ∈ K)

theorem xk_cl (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool) (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (K : Finset (Fin m)) (hK : ∀ k, k ∈ K ↔ nxt k ∈ K) : Cl μ (tau s) (XK hnm p K) := by
  intro x hx
  simp only [XK, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨k, b, hb, rfl, hk⟩ := vt_split hnm p x
  rw [hk] at hx
  constructor
  · by_cases e : b = ent o k
    · subst e
      rw [me' hnm p nxt o μ hμ hcl k, tix_vt hnm p _ _ (by omega)]
      rw [hK, Equiv.apply_symm_apply]; exact hx
    · rw [show b = 1 - ent o k by have := ent_lt o k; omega, me hnm p nxt o μ hcl k,
        tix_vt hnm p _ _ (ent_lt o _)]
      exact (hK k).1 hx
  · rw [tau_b hnm hm p s hp k b hb, tix_vt hnm p _ _ (by omega)]; exact hx

theorem xk_mn (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool) (μ : Fin n → Fin n)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (K : Finset (Fin m)) (htr : ∀ k ∈ K, ∀ k' ∈ K, ∃ j : ℕ, (nxt ^ j) k = k') :
    Mn μ (tau s) (XK hnm p K) := by
  intro Y hYK hY hne
  apply Subset.antisymm hYK
  obtain ⟨y, hy⟩ := hne
  have hy0 : tix hnm p y ∈ K := by
    have := hYK hy; simp only [XK, mem_filter, mem_univ, true_and] at this; exact this
  have T0 := tile_mem hnm hm p s hp μ Y hY y hy
  intro x hx
  simp only [XK, mem_filter, mem_univ, true_and] at hx
  obtain ⟨j, hj⟩ := htr _ hy0 _ hx
  have := tile_iter hnm hm p s hp nxt o μ hcl Y hY _ T0 j
  rw [hj] at this
  obtain ⟨k, b, hb, rfl, hk⟩ := vt_split hnm p x
  rw [hk] at this
  exact this b hb

def ecol (hnm : n = 2 * m) (p : Fin n) (o : Fin m → Bool) (x : Fin n) : Bool :=
  decide (off p x % 2 = ent o (tix hnm p x))

theorem ecol_vt (hnm : n = 2 * m) (p : Fin n) (o : Fin m → Bool) (k : Fin m) (b : ℕ) (hb : b < 2) :
    ecol hnm p o (vt p (2 * k.val + b)) = decide (b = ent o k) := by
  unfold ecol
  rw [off_vt2 hnm p k b hb, tix_vt hnm p k b hb]
  congr 1; apply propext; omega

theorem ecol_tau (hnm : n = 2 * m) (hm : 3 ≤ m) (p : Fin n) (s : ℕ) (hp : (p.val + s) % 2 = 0)
    (o : Fin m → Bool) (x : Fin n) : ecol hnm p o (tau s x) = !ecol hnm p o x := by
  obtain ⟨k, b, hb, rfl, _⟩ := vt_split hnm p x
  rw [tau_b hnm hm p s hp k b hb, ecol_vt hnm p o k _ (by omega), ecol_vt hnm p o k b hb]
  have := ent_lt o k
  by_cases h : b = ent o k
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem ecol_mu (hnm : n = 2 * m) (p : Fin n) (nxt : Equiv.Perm (Fin m)) (o : Fin m → Bool)
    (μ : Fin n → Fin n) (hμ : ∀ x, μ (μ x) = x)
    (hcl : ∀ x y, cw hnm p nxt o x = cw hnm p nxt o y → y = x ∨ y = μ x)
    (x : Fin n) : ecol hnm p o (μ x) = !ecol hnm p o x := by
  obtain ⟨k, b, hb, rfl, _⟩ := vt_split hnm p x
  have := ent_lt o k
  by_cases e : b = ent o k
  · subst e
    rw [me' hnm p nxt o μ hμ hcl k, ecol_vt hnm p o _ _ (by omega), ecol_vt hnm p o k _ (ent_lt o k)]
    have := ent_lt o (nxt.symm k)
    rw [decide_eq_true rfl, decide_eq_false (by omega)]; rfl
  · rw [show b = 1 - ent o k by omega, me hnm p nxt o μ hcl k, ecol_vt hnm p o _ _ (ent_lt o _),
      ecol_vt hnm p o k _ (by omega)]
    rw [decide_eq_true rfl, decide_eq_false (by omega)]; rfl

theorem list_tr {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (x y : α) (hx : x ∈ l)
    (hy : y ∈ l) : ∃ j : ℕ, (l.formPerm ^ j) x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hy
  refine ⟨i' + l.length - i, ?_⟩
  rw [List.formPerm_pow_apply_getElem l hl _ _ hi]
  congr 1
  rw [show i + (i' + l.length - i) = i' + l.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hi']

theorem two_tr {α : Type} [DecidableEq α] (l l' : List α) (hl : l.Nodup)
    (hd : ∀ x, x ∈ l → x ∉ l') (x y : α) (hx : x ∈ l) (hy : y ∈ l) :
    ∃ j : ℕ, ((l.formPerm * l'.formPerm) ^ j) x = y := by
  obtain ⟨j, hj⟩ := list_tr l hl x y hx hy
  refine ⟨j, ?_⟩
  rw [← hj]
  have : ∀ j : ℕ, ((l.formPerm * l'.formPerm) ^ j) x = (l.formPerm ^ j) x ∧ (l.formPerm ^ j) x ∈ l := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1,
        List.formPerm_apply_of_notMem (hd _ ih.2)]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  exact (this j).1

end cons2

theorem two_tr2 {α : Type} [DecidableEq α] (l l' : List α) (hl' : l'.Nodup)
    (hd : ∀ x, x ∈ l' → x ∉ l) (x y : α) (hx : x ∈ l') (hy : y ∈ l') :
    ∃ j : ℕ, ((l.formPerm * l'.formPerm) ^ j) x = y := by
  obtain ⟨j, hj⟩ := list_tr l' hl' x y hx hy
  refine ⟨j, ?_⟩
  rw [← hj]
  have : ∀ j : ℕ, ((l.formPerm * l'.formPerm) ^ j) x = (l'.formPerm ^ j) x ∧ (l'.formPerm ^ j) x ∈ l' := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1,
        List.formPerm_apply_of_notMem (hd _ (List.formPerm_apply_mem_of_mem ih.2))]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  exact (this j).1

theorem vt_shift {n : ℕ} (a s q : ℕ) (h1 : a + s < n) (h2 : s < n) :
    vt (⟨a + s, h1⟩ : Fin n) q = vt (⟨s, h2⟩ : Fin n) (a + q) := by
  apply Fin.ext; simp only [vt]; congr 1; ring

theorem conn_univ {n : ℕ} {μ τ : Fin n → Fin n} (h : Mn μ τ univ) : Conn μ τ := by
  intro X hX
  rcases X.eq_empty_or_nonempty with e | e
  · exact Or.inl e
  · exact Or.inr (h X (subset_univ _) hX e)

theorem not_conn {n : ℕ} {μ τ : Fin n → Fin n} (X : Finset (Fin n)) (hX : Cl μ τ X) (x y : Fin n)
    (hx : x ∈ X) (hy : y ∉ X) : ¬ Conn μ τ := by
  intro hC
  rcases hC X hX with e | e
  · rw [e] at hx; simp at hx
  · rw [e] at hy; simp at hy

theorem dne (a b : ℕ) : (decide (a % 2 = 1) ≠ decide (b % 2 = 1)) ↔ (a + b) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h1, h2] <;> omega

theorem ochg {m : ℕ} (hm : 1 ≤ m) (T : Finset (Fin m)) (hT : T.card % 2 = 0) (i : Fin m) :
    (decide ((T.filter (fun t => t.val < i.val)).card % 2 = 1) ≠
      decide ((T.filter (fun t => t.val < ((i.val + 1) % m))).card % 2 = 1)) ↔ i ∈ T := by
  have key : (T.filter (fun t => t.val < i.val)).card + (if i ∈ T then 1 else 0) =
      (T.filter (fun t => t.val ≤ i.val)).card := by
    have e : T.filter (fun t => t.val ≤ i.val) =
        (T.filter (fun t => t.val < i.val)) ∪ (T.filter (fun t => t = i)) := by
      ext t; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge t.val i.val with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, Fin.ext (by omega)⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, le_refl _⟩
    rw [e, card_union_of_disjoint, filter_eq']
    · split_ifs <;> simp
    · rw [disjoint_filter]; intro t _ h1 h2; rw [h2] at h1; omega
  rw [dne]
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi]
    have : T.filter (fun t => t.val < i.val + 1) = T.filter (fun t => t.val ≤ i.val) := by
      ext t; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [this, ← key]
    by_cases h : i ∈ T
    · rw [if_pos h]; simp only [h, iff_true]; omega
    · rw [if_neg h]; simp only [h, iff_false]; omega
  · have hi2 : i.val + 1 = m := by have := i.isLt; omega
    rw [hi2, Nat.mod_self]
    have e0 : T.filter (fun t => t.val < 0) = ∅ := by
      ext t; simp
    have e1 : T.filter (fun t => t.val ≤ i.val) = T := by
      ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro _; have := t.isLt; omega
    rw [e1] at key
    rw [e0, card_empty, add_zero]
    by_cases h : i ∈ T
    · rw [if_pos h] at key; simp only [h, iff_true]; omega
    · rw [if_neg h] at key; simp only [h, iff_false]; omega

theorem main :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat), 3 ≤ m →
  let n := 2*m
  let Col := Finset (Fin n)
  let ListOfScans := Fin (m+1) → Col
  let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
  let next := fun x y : Fin n => y.val = (x.val+1) % n
  let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x,y}) ∧
    (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      let A := U.image (fun x => π x)
      let B := U.image (fun x => ρ x)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let possible := fun (w : Fin n → Fin m) (S : Col) =>
    ∃ P, works w P ∧ (Finset.univ.filter (fun x : Fin n => ∃ j, P j = {x})) = S
  let sites := fun a len : Nat => Finset.univ.filter (fun z : Fin n =>
    z.val = a % n ∨ z.val = (a+len) % n)
  ∀ (side : Fin 2) (flag : Bool) (T : Finset (Fin m)),
    (∃ w, paired w ∧ (possible w (sites side.val 1) ↔ flag = true) ∧
      ∀ i : Fin m, possible w (sites (2*i.val+side.val) 3) ↔ i ∈ T) ↔
      T.card % 2 = 0 := by
  intro m hm n Col ListOfScans paired next works possible sites side flag T
  have hnm : n = 2 * m := rfl
  set s := side.val with hsdef
  have hs : s < 2 := side.isLt
  have hposs : ∀ (w : Fin n → Fin m) (p : Fin n) (len : ℕ), len < n →
      (possible w (sites p.val len) ↔ ∃ P : Fin (m + 1) → Finset (Fin n),
        Shp P ∧ One P ∧ W3 w P ∧ Sing P (vt p 0) (vt p len)) := by
    intro w p len hlen
    have hS : ∀ x : Fin n, (x.val = p.val % n ∨ x.val = (p.val + len) % n) ↔
        (x = vt p 0 ∨ x = vt p len) := by
      intro x
      rw [Fin.ext_iff, Fin.ext_iff]
      simp only [vt, add_zero]
    constructor
    · rintro ⟨P, ⟨h1, h2, h3⟩, h4⟩
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro j
        rcases h1 j with h | ⟨x, y, hxy, he⟩
        · exact Or.inl h
        · right; refine ⟨x, y, hxy, ?_⟩; rw [he]; congr!
      · intro x j j' hj hj'
        have := h2 x
        rw [card_le_one] at this
        exact this j (by simp [hj]) j' (by simp [hj'])
      · intro U π ρ hπ hρ hne
        have := h3 U π ρ hπ hρ (by convert hne using 2)
        convert this
      · intro x
        rw [← hS x]
        have := congrArg (fun F : Finset (Fin n) => x ∈ F) h4
        simp only [sites, mem_filter, mem_univ, true_and] at this
        exact Iff.of_eq this
    · rintro ⟨P, h1, h2, h3, h4⟩
      refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j
        rcases h1 j with h | ⟨x, y, hxy, he⟩
        · exact Or.inl h
        · right; refine ⟨x, y, hxy, ?_⟩; rw [he]; congr!
      · intro x
        rw [card_le_one]
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact h2 x a b ha hb
      · intro U π ρ hπ hρ A B hne
        have := h3 U π ρ hπ hρ (by convert hne using 2)
        convert this
      · ext x
        simp only [sites, mem_filter, mem_univ, true_and]
        rw [hS x]; exact h4 x
  have hpb : s < n := by omega
  let pb : Fin n := ⟨s, hpb⟩
  have pbp : (pb.val + s) % 2 = 0 := by simp only [pb]; omega
  let pi : Fin m → Fin n := fun i => ⟨2 * i.val + s, by have := i.isLt; omega⟩
  have pip : ∀ i, ((pi i).val + s) % 2 = 0 := by intro i; simp only [pi]; omega
  have pis : ∀ i q, vt (pi i) q = vt pb (2 * i.val + q) := by
    intro i q; exact vt_shift (2 * i.val) s q _ hpb
  let nx : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnx : Function.Injective nx := by
    intro i j e
    have := congrArg Fin.val e; simp only [nx] at this
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    rw [md (by omega), md (by omega)] at this
    split_ifs at this <;> omega
  have hca : ∀ i, vt (pi i) 2 = vt (pi (nx i)) 0 := by
    intro i
    rw [pis, pis, vt_eq_mod]
    simp only [nx]
    have hi := i.isLt
    by_cases h : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]; ring_nf
    · rw [show i.val + 1 = m by omega, Nat.mod_self]
      rw [show 2 * i.val + 2 = 0 + n by omega, Nat.add_mod_right]
  have SW : ∀ i, Sw (tau s) (tsw s (pi i)) (vt (pi i) 0) (vt (pi i) 1) (vt (pi i) 2) (vt (pi i) 3) :=
    fun i => sw_tsw (by omega) (by omega) s (pi i) (pip i)
  have hV : 2 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have tinv := tau_inv (n := n) (by omega) (by omega) s
  have tne := tau_ne (n := n) (by omega) (by omega) s
  have EQ : ∀ (w : Fin n → Fin m) (μ : Fin n → Fin n), (∀ x, μ (μ x) = x) → (∀ x, μ x ≠ x) →
      (∀ x, w (μ x) = w x) → (∀ x y, w x = w y → y = x ∨ y = μ x) →
      (possible w (sites s 1) ↔ Conn μ (tau s)) ∧
      (∀ i : Fin m, possible w (sites (2 * i.val + s) 3) ↔ Conn μ (tsw s (pi i))) := by
    intro w μ h1 h2 h3 h4
    constructor
    · rw [show s = pb.val from rfl, hposs w pb 1 (by omega)]
      exact possB hnm hm w μ h1 h2 h3 h4 s pb pbp
    · intro i
      rw [show 2 * i.val + s = (pi i).val from rfl, hposs w (pi i) 3 (by omega)]
      exact possS hnm hm w μ h1 h2 h3 h4 s (pi i) (pip i)
  constructor
  · rintro ⟨w, hpw, hb, hsw⟩
    obtain ⟨μ, h1, h2, h3, h4⟩ := mu_ex w (fun c => by have := hpw c; convert this)
    obtain ⟨E1, E2⟩ := EQ w μ h1 h2 h3 h4
    obtain ⟨g, hg⟩ := gfun h1 h2 tinv tne hV (fun i => tsw s (pi i)) (fun i => vt (pi i) 0)
      (fun i => vt (pi i) 1) (fun i => vt (pi i) 2) (fun i => vt (pi i) 3) nx SW hca
    have : T = univ.filter (fun i => g i ≠ g (nx i)) := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      rw [← hsw i, E2 i]; exact hg i
    rw [this]; exact parity g nx hnx
  · intro hT
    let o : Fin m → Bool := fun k => decide ((T.filter (fun t => t.val < k.val)).card % 2 = 1)
    have och : ∀ i, o i ≠ o (nx i) ↔ i ∈ T := fun i => ochg (by omega) T hT i
    have tix0 : ∀ (k : Fin m), tix hnm pb (vt pb (2 * k.val + 0)) = k :=
      fun k => tix_vt hnm pb k 0 (by norm_num)
    cases flag with
    | true =>
      let nxt : Equiv.Perm (Fin m) := (univ : Finset (Fin m)).toList.formPerm
      let w := cw hnm pb nxt o
      obtain ⟨μ, h1, h2, h3, h4⟩ := mu_ex w (cw_paired hnm pb nxt o)
      obtain ⟨E1, E2⟩ := EQ w μ h1 h2 h3 h4
      refine ⟨w, fun c => by have := cw_paired hnm pb nxt o c; convert this, ?_, ?_⟩
      · have M := xk_mn hnm hm pb s pbp nxt o μ h4 univ (fun k _ k' _ =>
          list_tr _ (nodup_toList _) k k' (by simp) (by simp))
        have : XK hnm pb (univ : Finset (Fin m)) = univ := by
          ext x; simp [XK]
        rw [this] at M
        rw [E1]; simp only [iff_true]; exact conn_univ M
      · have M := xk_mn hnm hm pb s pbp nxt o μ h4 univ (fun k _ k' _ =>
          list_tr _ (nodup_toList _) k k' (by simp) (by simp))
        have : XK hnm pb (univ : Finset (Fin m)) = univ := by
          ext x; simp [XK]
        rw [this] at M
        have C := conn_univ M
        have cm := ecol_mu hnm pb nxt o μ h1 h4
        have ct := ecol_tau hnm hm pb s pbp o
        intro i
        rw [E2 i, ← och i]
        have ea : ecol hnm pb o (vt (pi i) 0) = !o i := by
          rw [pis, ecol_vt hnm pb o i 0 (by norm_num)]; unfold ent; cases o i <;> rfl
        have ec : ecol hnm pb o (vt (pi i) 2) = !o (nx i) := by
          rw [hca, pis, ecol_vt hnm pb o (nx i) 0 (by norm_num)]; unfold ent; cases o (nx i) <;> rfl
        constructor
        · intro hc e
          apply claimB (SW i) h1 tinv (ecol hnm pb o) cm ct _ C hV hc
          rw [ea, ec, e]
        · intro hne
          apply connA (SW i) h1 tinv (ecol hnm pb o) cm ct _ C
          rw [ea, ec]; intro e; apply hne
          revert e; cases o i <;> cases o (nx i) <;> simp
    | false =>
      by_cases hT0 : T = ∅
      · subst hT0
        let w := cw hnm pb 1 (fun _ => false)
        obtain ⟨μ, h1, h2, h3, h4⟩ := mu_ex w (cw_paired hnm pb 1 (fun _ => false))
        obtain ⟨E1, E2⟩ := EQ w μ h1 h2 h3 h4
        refine ⟨w, fun c => by have := cw_paired hnm pb 1 (fun _ => false) c; convert this, ?_, ?_⟩
        · rw [E1]
          simp only [Bool.false_eq_true, iff_false]
          let k1 : Fin m := ⟨1, by omega⟩
          let k0 : Fin m := ⟨0, by omega⟩
          apply not_conn (XK hnm pb {k0}) (xk_cl hnm hm pb s pbp 1 _ μ h1 h4 {k0} (fun k => by simp))
            (vt pb (2 * k0.val + 0)) (vt pb (2 * k1.val + 0))
          · simp only [XK, mem_filter, mem_univ, true_and, tix0, mem_singleton]
          · simp only [XK, mem_filter, mem_univ, true_and, tix0, mem_singleton]
            intro e; have := congrArg Fin.val e; simp [k1, k0] at this
        · intro i
          rw [E2 i]
          simp only [notMem_empty, iff_false]
          let j : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ (by omega)⟩
          have hi := i.isLt
          have hj1 : j ≠ i := by
            intro e; have := congrArg Fin.val e; simp only [j] at this
            rw [md (by omega)] at this; split_ifs at this <;> omega
          have hj2 : j ≠ nx i := by
            intro e; have := congrArg Fin.val e; simp only [j, nx] at this
            rw [md (by omega), md (by omega)] at this; split_ifs at this <;> omega
          apply fail_avoid (SW i) tinv (XK hnm pb {j})
            (xk_cl hnm hm pb s pbp 1 _ μ h1 h4 {j} (fun k => by simp))
          · exact ⟨vt pb (2 * j.val + 0), by simp only [XK, mem_filter, mem_univ, true_and, tix0,
              mem_singleton]⟩
          · intro e
            have : vt pb (2 * i.val + 0) ∈ XK hnm pb {j} := by rw [e]; exact mem_univ _
            simp only [XK, mem_filter, mem_univ, true_and, tix0, mem_singleton] at this
            exact hj1 this.symm
          · rw [pis]; simp only [XK, mem_filter, mem_univ, true_and, tix0, mem_singleton]
            exact fun e => hj1 e.symm
          · rw [hca, pis]; simp only [XK, mem_filter, mem_univ, true_and, tix0, mem_singleton]
            exact fun e => hj2 e.symm
      · let A : Finset (Fin m) := univ.filter (fun k => o k = false)
        let B : Finset (Fin m) := univ.filter (fun k => o k = true)
        let nxt : Equiv.Perm (Fin m) := A.toList.formPerm * B.toList.formPerm
        have dAB : ∀ x, x ∈ A.toList → x ∉ B.toList := by
          intro x h1 h2; rw [mem_toList] at h1 h2
          simp only [A, B, mem_filter, mem_univ, true_and] at h1 h2; rw [h1] at h2; simp at h2
        have dBA : ∀ x, x ∈ B.toList → x ∉ A.toList := fun x h1 h2 => dAB x h2 h1
        have hK : ∀ k, k ∈ A ↔ nxt k ∈ A := by
          intro k
          have hAB : ∀ k, k ∈ A ∨ k ∈ B := by
            intro k; simp only [A, B, mem_filter, mem_univ, true_and]; cases o k <;> simp
          have nAB : ∀ k, k ∈ A → k ∉ B := fun k h1 h2 => dAB k (mem_toList.2 h1) (mem_toList.2 h2)
          rcases hAB k with h | h
          · have e1 : B.toList.formPerm k = k :=
              List.formPerm_apply_of_notMem (fun h' => nAB k h (mem_toList.1 h'))
            have : nxt k ∈ A := by
              show A.toList.formPerm (B.toList.formPerm k) ∈ A
              rw [e1, ← mem_toList]; exact List.formPerm_apply_mem_of_mem (mem_toList.2 h)
            exact ⟨fun _ => this, fun _ => h⟩
          · have e1 : B.toList.formPerm k ∈ B := mem_toList.1 (List.formPerm_apply_mem_of_mem (mem_toList.2 h))
            have e2 : nxt k = B.toList.formPerm k := by
              show A.toList.formPerm (B.toList.formPerm k) = _
              exact List.formPerm_apply_of_notMem (fun h' => nAB _ (mem_toList.1 h') e1)
            have : nxt k ∉ A := by rw [e2]; exact fun h' => nAB _ h' e1
            exact ⟨fun h' => absurd h' (fun h'' => nAB k h'' h), fun h' => absurd h' this⟩
        let w := cw hnm pb nxt (fun _ => false)
        obtain ⟨μ, h1, h2, h3, h4⟩ := mu_ex w (cw_paired hnm pb nxt (fun _ => false))
        obtain ⟨E1, E2⟩ := EQ w μ h1 h2 h3 h4
        have hC := xk_cl hnm hm pb s pbp nxt _ μ h1 h4 A hK
        have mA := xk_mn hnm hm pb s pbp nxt (fun _ => false) μ h4 A (fun k hk k' hk' =>
          two_tr _ _ (nodup_toList _) dAB k k' (mem_toList.2 hk) (mem_toList.2 hk'))
        have hcomp : (XK hnm pb A)ᶜ = XK hnm pb B := by
          ext x; simp only [XK, A, B, mem_compl, mem_filter, mem_univ, true_and]
          cases o (tix hnm pb x) <;> simp
        have mB : Mn μ (tau s) (XK hnm pb A)ᶜ := by
          rw [hcomp]
          exact xk_mn hnm hm pb s pbp nxt (fun _ => false) μ h4 B (fun k hk k' hk' =>
            two_tr2 _ _ (nodup_toList _) dBA k k' (mem_toList.2 hk) (mem_toList.2 hk'))
        obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.2 hT0
        have hot := (och t).2 ht
        obtain ⟨ka, hka, kb, hkb⟩ : ∃ ka, o ka = false ∧ ∃ kb, o kb = true := by
          revert hot; cases h5 : o t <;> cases h6 : o (nx t) <;> intro hot <;> simp at hot
          · exact ⟨t, h5, nx t, h6⟩
          · exact ⟨nx t, h6, t, h5⟩
        have inA : ∀ k : Fin m, vt pb (2 * k.val + 0) ∈ XK hnm pb A ↔ o k = false := by
          intro k; simp only [XK, A, mem_filter, mem_univ, true_and, tix0]
        refine ⟨w, fun c => by have := cw_paired hnm pb nxt (fun _ => false) c; convert this, ?_, ?_⟩
        · rw [E1]
          simp only [Bool.false_eq_true, iff_false]
          apply not_conn _ hC (vt pb (2 * ka.val + 0)) (vt pb (2 * kb.val + 0))
          · rw [inA]; exact hka
          · rw [inA, hkb]; simp
        · intro i
          rw [E2 i, twoC (SW i) h1 h2 tinv tne _ hC ⟨_, (inA ka).2 hka⟩
            (fun e => by have := (inA kb).1 (by rw [e]; exact mem_univ _); rw [hkb] at this; simp at this)
            mA mB, hca, pis, pis, inA, inA, ← och i]
          cases o i <;> cases o (nx i) <;> simp

end PEqualNP.Outside.L_lib_1965

theorem PEqualNP.Outside.L_lib_1965 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : Nat), 3 ≤ m →
  let n := 2*m
  let Col := Finset (Fin n)
  let ListOfScans := Fin (m+1) → Col
  let paired := fun w : Fin n → Fin m => ∀ a, (Finset.univ.filter (fun i => w i = a)).card = 2
  let next := fun x y : Fin n => y.val = (x.val+1) % n
  let works := fun (w : Fin n → Fin m) (P : ListOfScans) =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, next x y ∧ P j = {x,y}) ∧
    (∀ x : Fin n, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)),
      (∀ x, w (π x) = w x) → (∀ x, w (ρ x) = w x) →
      let A := U.image (fun x => π x)
      let B := U.image (fun x => ρ x)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let possible := fun (w : Fin n → Fin m) (S : Col) =>
    ∃ P, works w P ∧ (Finset.univ.filter (fun x : Fin n => ∃ j, P j = {x})) = S
  let sites := fun a len : Nat => Finset.univ.filter (fun z : Fin n =>
    z.val = a % n ∨ z.val = (a+len) % n)
  ∀ (side : Fin 2) (flag : Bool) (T : Finset (Fin m)),
    (∃ w, paired w ∧ (possible w (sites side.val 1) ↔ flag = true) ∧
      ∀ i : Fin m, possible w (sites (2*i.val+side.val) 3) ↔ i ∈ T) ↔
      T.card % 2 = 0 :=
  PEqualNP.Outside.L_lib_1965.main
