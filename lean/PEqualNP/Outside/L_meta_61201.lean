import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61201

section Gen
variable {N P T : Type} [Fintype N] [DecidableEq N]

def MajC (R : T → (P → Bool) → Bool → Prop) : Prop :=
  ∀ i a b d x y z, R i a x → R i b y → R i d z →
    R i (fun p => (a p && b p) || (a p && d p) || (b p && d p)) ((x && y) || (x && z) || (y && z))

def Sv (view : T → Finset P) (live : T → Prop) (s : N → P → Bool) : Prop :=
  ∀ g : N → T → Bool, ∃ R : T → (P → Bool) → Bool → Prop, MajC R ∧
    ∀ i, live i → ∀ u z, (∃ w, R i w z ∧ ∀ p ∈ view i, w p = s u p) ↔ z = g u i

def Pv (view : T → Finset P) (live : T → Prop) (s : N → P → Bool) : Prop :=
  ∀ i, live i → ∀ u, ∃ p ∈ view i, ∀ u', u' ≠ u → s u' p ≠ s u p

theorem maj_bool : ∀ a b d x y z t g : Bool, (a = t → x = g) → (b = t → y = g) → (d = t → z = g) →
    ((a && b) || (a && d) || (b && d)) = t → ((x && y) || (x && z) || (y && z)) = g := by decide

theorem pv_sv (view : T → Finset P) (live : T → Prop) (s : N → P → Bool) :
    Pv view live s → Sv view live s := by
  intro h g
  refine ⟨fun i w z => ∀ u, ∀ p ∈ view i, (∀ u', u' ≠ u → s u' p ≠ s u p) → w p = s u p → z = g u i,
    ?_, ?_⟩
  · intro i a b d x y z ha hb hd u p hp hpr hw
    exact maj_bool _ _ _ _ _ _ _ _ (ha u p hp hpr) (hb u p hp hpr) (hd u p hp hpr) hw
  · intro i hi u z
    constructor
    · rintro ⟨w, hw, hag⟩
      obtain ⟨p, hp, hpr⟩ := h i hi u
      exact hw u p hp hpr (hag p hp)
    · rintro rfl
      refine ⟨s u, ?_, fun p _ => rfl⟩
      intro u' p hp hpr he
      by_cases huu : u = u'
      · rw [huu]
      · exact absurd he (hpr u huu)

theorem sv_pv [DecidableEq P] (hN : ∀ u : N, ∃ u', u' ≠ u) (view : T → Finset P) (live : T → Prop)
    (s : N → P → Bool) : Sv view live s → Pv view live s := by
  intro h i hi u
  by_contra hne
  push_neg at hne
  obtain ⟨R, hR, hR2⟩ := h (fun u' _ => decide (u' = u))
  have h0 : ∃ w0, R i w0 true ∧ ∀ p ∈ view i, w0 p = s u p := (hR2 i hi u true).2 (by simp)
  have hf : ∀ u', u' ≠ u → ∃ w, R i w false ∧ ∀ p ∈ view i, w p = s u' p :=
    fun u' hu' => (hR2 i hi u' false).2 (by simp [hu'])
  obtain ⟨w0, hw0, hw0a⟩ := h0
  have key : ∀ S : Finset P, S ⊆ view i → ∃ w, R i w false ∧ ∀ p ∈ S, w p = s u p := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hS
      by_cases h2 : 1 < S.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
        obtain ⟨w1, hw1, hw1a⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
          ((Finset.erase_subset _ _).trans hS)
        obtain ⟨w2, hw2, hw2a⟩ := ih (S.erase b) (Finset.erase_ssubset hb)
          ((Finset.erase_subset _ _).trans hS)
        refine ⟨_, hR i w1 w2 w0 false false true hw1 hw2 hw0, ?_⟩
        intro p hp
        show ((w1 p && w2 p) || (w1 p && w0 p) || (w2 p && w0 p)) = s u p
        by_cases hpa : p = a
        · subst hpa
          rw [hw2a p (Finset.mem_erase.2 ⟨hab, hp⟩), hw0a p (hS hp)]
          cases s u p <;> cases w1 p <;> rfl
        · rw [hw1a p (Finset.mem_erase.2 ⟨hpa, hp⟩)]
          by_cases hpb : p = b
          · subst hpb; rw [hw0a p (hS hp)]; cases s u p <;> cases w2 p <;> rfl
          · rw [hw2a p (Finset.mem_erase.2 ⟨hpb, hp⟩)]; cases s u p <;> cases w0 p <;> rfl
      · push Not at h2
        by_cases hSn : S.Nonempty
        · obtain ⟨p, hp⟩ := hSn
          obtain ⟨u', hu', hsu⟩ := hne p (hS hp)
          obtain ⟨w, hw, hwa⟩ := hf u' hu'
          refine ⟨w, hw, fun p' hp' => ?_⟩
          rw [Finset.card_le_one.1 h2 p' hp' p hp, hwa p (hS hp), hsu]
        · obtain ⟨u', hu'⟩ := hN u
          obtain ⟨w, hw, _⟩ := hf u' hu'
          refine ⟨w, hw, fun p' hp' => absurd ⟨p', hp'⟩ hSn⟩
  obtain ⟨w, hw, hwa⟩ := key (view i) (subset_refl _)
  have := (hR2 i hi u false).1 ⟨w, hw, hwa⟩
  simp at this

theorem priv_unique (h3 : ∀ u1 u2 : N, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2) (col : N → Bool) (u1 u2 : N)
    (h1 : ∀ u', u' ≠ u1 → col u' ≠ col u1) (h2 : ∀ u', u' ≠ u2 → col u' ≠ col u2) : u1 = u2 := by
  by_contra hne
  obtain ⟨u3, h31, h32⟩ := h3 u1 u2
  have a := h1 u3 h31
  have b := h2 u3 h32
  have c := h1 u2 (Ne.symm hne)
  generalize col u1 = a1 at a b c
  generalize col u2 = a2 at a b c
  generalize col u3 = a3 at a b c
  revert a b c; revert a1 a2 a3; decide

theorem odd_of_priv [DecidableEq P] (h3 : ∀ u1 u2 : N, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2) (V : Finset P)
    (hc : V.card = Fintype.card N) (s : N → P → Bool)
    (h : ∀ u, ∃ p ∈ V, ∀ u', u' ≠ u → s u' p ≠ s u p) :
    ∀ p ∈ V, ∃ n, ∀ u', u' ≠ n → s u' p ≠ s n p := by
  choose pr hpr1 hpr2 using h
  have hinj : Function.Injective pr := fun a b hab =>
    priv_unique h3 (fun u => s u (pr a)) a b (hpr2 a) (by rw [hab]; exact hpr2 b)
  have hsub : Finset.univ.image pr ⊆ V := by
    intro p hp
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hp
    exact hpr1 n
  have heq : Finset.univ.image pr = V := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hc])
  intro p hp
  rw [← heq] at hp
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hp
  exact ⟨n, hpr2 n⟩

def Phi (o : P → Bool) (π : P → N) : N → P → Bool := fun u p => if u = π p then !(o p) else o p

theorem phi_priv (h3 : ∀ u1 u2 : N, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2) (o : P → Bool) (π : P → N) (p : P)
    (u : N) : (∀ u', u' ≠ u → Phi o π u' p ≠ Phi o π u p) ↔ π p = u := by
  have hp : ∀ u', u' ≠ π p → Phi o π u' p ≠ Phi o π (π p) p := by
    intro u' hu'
    simp only [Phi, if_pos rfl, if_neg hu']
    cases o p <;> decide
  constructor
  · intro h
    exact priv_unique h3 (fun u => Phi o π u p) _ _ hp h
  · rintro rfl; exact hp

theorem phi_inj (h3 : ∀ u1 u2 : N, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2) (o o' : P → Bool) (π π' : P → N)
    (h : Phi o π = Phi o' π') : o = o' ∧ π = π' := by
  have hπ : π = π' := by
    funext p
    have a := (phi_priv h3 o π p (π p)).2 rfl
    have b := (phi_priv h3 o' π' p (π' p)).2 rfl
    rw [← h] at b
    exact (phi_priv h3 o π p (π' p)).1 b
  subst hπ
  refine ⟨?_, rfl⟩
  funext p
  obtain ⟨u, hu, _⟩ := h3 (π p) (π p)
  have := congrFun (congrFun h u) p
  simp only [Phi, if_neg hu] at this
  exact this


theorem count_s [Fintype P] [DecidableEq P] (h3 : ∀ u1 u2 : N, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2)
    (view : T → Finset P) (live : T → Prop)
    (cover : ∀ p, ∃ i, live i ∧ p ∈ view i) (hcard : ∀ i, live i → (view i).card = Fintype.card N)
    (NM : (N → P → Bool) → Prop) (NP : (P → N) → Prop) (hNM : ∀ o π, NM (Phi o π) ↔ NP π)
    {d1 : DecidablePred (fun s : N → P → Bool => Sv view live s ∧ NM s)}
    {d2 : DecidablePred (fun π : P → N => (∀ i, live i → ∀ u, ∃ p ∈ view i, π p = u) ∧ NP π)} :
    (Finset.univ.filter (fun s : N → P → Bool => Sv view live s ∧ NM s)).card =
      2 ^ Fintype.card P * (Finset.univ.filter
        (fun π : P → N => (∀ i, live i → ∀ u, ∃ p ∈ view i, π p = u) ∧ NP π)).card := by
  have hN : ∀ u : N, ∃ u', u' ≠ u := fun u => by
    obtain ⟨u3, h, _⟩ := h3 u u
    exact ⟨u3, h⟩
  have hpv : ∀ (o : P → Bool) (π : P → N), Pv view live (Phi o π) ↔ ∀ i, live i → ∀ u, ∃ p ∈ view i, π p = u := by
    intro o π; unfold Pv; simp only [phi_priv h3]
  have key : Finset.univ.filter (fun s : N → P → Bool => Sv view live s ∧ NM s) =
      (Finset.univ ×ˢ Finset.univ.filter
        (fun π : P → N => (∀ i, live i → ∀ u, ∃ p ∈ view i, π p = u) ∧ NP π)).image
        (fun x => Phi x.1 x.2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨hs, hn⟩
      have hp := sv_pv hN view live s hs
      have hodd : ∀ p, ∃ n, ∀ u', u' ≠ n → s u' p ≠ s n p := by
        intro p
        obtain ⟨i, hi, hp'⟩ := cover p
        exact odd_of_priv h3 (view i) (hcard i hi) s (hp i hi) p hp'
      choose π hπ using hodd
      have hrep : Phi (fun p => !(s (π p) p)) π = s := by
        funext u p
        simp only [Phi]
        split_ifs with h
        · subst h; simp
        · have := hπ p u h
          revert this; cases s u p <;> cases s (π p) p <;> simp
      refine ⟨fun p => !(s (π p) p), π, ⟨?_, ?_⟩, hrep⟩
      · rw [← hrep] at hp; exact (hpv _ _).1 hp
      · rw [← hrep] at hn; exact (hNM _ _).1 hn
    · rintro ⟨o, π, ⟨hg, hnp⟩, rfl⟩
      exact ⟨pv_sv view live _ ((hpv o π).2 hg), (hNM o π).2 hnp⟩
  rw [key, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool]
  intro x _ y _ hxy
  obtain ⟨h1, h2⟩ := phi_inj h3 _ _ _ _ hxy
  exact Prod.ext h1 h2

end Gen

section Cnt

theorem inj_of {α β : Type} [Fintype α] [DecidableEq β] (τ : α → β) (S : Finset β)
    (h : ∀ u, (∃ k, τ k = u) ↔ u ∈ S) (hS : S.card = Fintype.card α) : Function.Injective τ := by
  have him : Finset.univ.image τ = S := by ext u; simp [h u]
  have : (Finset.univ.image τ).card = (Finset.univ : Finset α).card := by
    rw [him, hS, Finset.card_univ]
  intro a b hab
  exact Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_univ a))
    (Finset.mem_coe.2 (Finset.mem_univ b)) hab

theorem core_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Finset β) (hS : S.card = Fintype.card α)
    {d : DecidablePred (fun τ : α → β => ∀ u, (∃ k, τ k = u) ↔ u ∈ S)} :
    (Finset.univ.filter (fun τ : α → β => ∀ u, (∃ k, τ k = u) ↔ u ∈ S)).card =
      (Fintype.card α).factorial := by
  rw [← Fintype.card_subtype]
  have e : {τ : α → β // ∀ u, (∃ k, τ k = u) ↔ u ∈ S} ≃ (α ↪ S) :=
    { toFun := fun τ => ⟨fun k => ⟨τ.1 k, (τ.2 _).1 ⟨k, rfl⟩⟩, fun a b hab =>
          inj_of τ.1 S τ.2 hS (congrArg Subtype.val hab)⟩
      invFun := fun f => ⟨fun k => (f k).1, fun u => by
          constructor
          · rintro ⟨k, rfl⟩; exact (f k).2
          · intro hu
            have hb := (Fintype.bijective_iff_injective_and_card f).2
              ⟨f.injective, by rw [Fintype.card_coe, hS]⟩
            obtain ⟨k, hk⟩ := hb.2 ⟨u, hu⟩
            exact ⟨k, congrArg Subtype.val hk⟩⟩
      left_inv := fun τ => rfl
      right_inv := fun f => by ext k; rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, hS,
    Nat.descFactorial_self]

theorem edge_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hc : Fintype.card α + 1 = Fintype.card β) (a : β)
    {d : DecidablePred (fun τ : α → β => ∀ u, (∃ k, τ k = u) ∨ a = u)} :
    (Finset.univ.filter (fun τ : α → β => ∀ u, (∃ k, τ k = u) ∨ a = u)).card =
      (Fintype.card α).factorial := by
  have heq : Finset.univ.filter (fun τ : α → β => ∀ u, (∃ k, τ k = u) ∨ a = u) =
      Finset.univ.filter (fun τ : α → β => ∀ u, (∃ k, τ k = u) ↔ u ∈ Finset.univ.erase a) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro h
      have ha : ¬ ∃ k, τ k = a := by
        rintro ⟨k0, hk0⟩
        have hs : Function.Surjective τ := by
          intro u
          rcases h u with h1 | h1
          · exact h1
          · exact ⟨k0, hk0.trans h1⟩
        have := Fintype.card_le_of_surjective τ hs
        omega
      intro u
      constructor
      · rintro ⟨k, rfl⟩ hka
        exact ha ⟨k, hka⟩
      · intro hu
        rcases h u with h1 | h1
        · exact h1
        · exact absurd h1.symm hu
    · intro h u
      by_cases hau : a = u
      · exact Or.inr hau
      · exact Or.inl ((h u).2 (Ne.symm hau))
  rw [heq, core_count]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

theorem vert_count {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] (hc : Fintype.card α = Fintype.card β) (E : Finset ι) (key : ι → α)
    (val : ι → β) (hk : Set.InjOn key E) (hv : Set.InjOn val E)
    {d : DecidablePred (fun σ : α → β => (∀ u, ∃ k, σ k = u) ∧ ∀ e ∈ E, σ (key e) = val e)} :
    (Finset.univ.filter (fun σ : α → β => (∀ u, ∃ k, σ k = u) ∧ ∀ e ∈ E, σ (key e) = val e)).card =
      (Fintype.card α - E.card).factorial := by
  set K := E.image key with hK
  set V := E.image val with hV
  have hKc : K.card = E.card := Finset.card_image_of_injOn hk
  have hVc : V.card = E.card := Finset.card_image_of_injOn hv
  have hα' : Fintype.card {k // k ∉ K} = Fintype.card α - E.card := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun k => k ∉ K) = Finset.univ \ K by
      ext; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hKc]
  have hS : (Finset.univ \ V).card = Fintype.card {k // k ∉ K} := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hVc, hα', hc]
  rw [← hα', ← core_count (Finset.univ \ V) hS (d := fun τ => Classical.propDecidable _)]
  have inv : ∀ e ∈ E, ∀ h : ∃ e' ∈ E, key e' = key e, Classical.choose h = e := by
    intro e he h
    exact hk (Classical.choose_spec h).1 he (Classical.choose_spec h).2
  apply Finset.card_bij (fun σ _ => fun k : {k // k ∉ K} => σ k.1)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨hs, hp⟩ := hσ
    have hinj : Function.Injective σ :=
      ((Fintype.bijective_iff_surjective_and_card σ).2 ⟨hs, hc⟩).1
    intro u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hV, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hkK⟩, rfl⟩ ⟨e, he, hue⟩
      apply hkK
      rw [hK, Finset.mem_image]
      exact ⟨e, he, hinj ((hp e he).trans hue)⟩
    · intro hu
      obtain ⟨k, rfl⟩ := hs u
      refine ⟨⟨k, fun hkK => ?_⟩, rfl⟩
      rw [hK, Finset.mem_image] at hkK
      obtain ⟨e, he, rfl⟩ := hkK
      exact hu ⟨e, he, (hp e he).symm⟩
  · intro σ1 h1 σ2 h2 h12
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    funext k
    by_cases hkK : k ∈ K
    · rw [hK, Finset.mem_image] at hkK
      obtain ⟨e, he, rfl⟩ := hkK
      rw [h1.2 e he, h2.2 e he]
    · exact congrFun h12 ⟨k, hkK⟩
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨fun k => if h : ∃ e ∈ E, key e = k then val (Classical.choose h) else
      τ ⟨k, fun hk' => h (Finset.mem_image.1 hk')⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hkey : ∀ e ∈ E, key e ∈ K := fun e he => Finset.mem_image.2 ⟨e, he, rfl⟩
      constructor
      · intro u
        by_cases huV : u ∈ V
        · rw [hV, Finset.mem_image] at huV
          obtain ⟨e, he, rfl⟩ := huV
          exact ⟨key e, by rw [dif_pos ⟨e, he, rfl⟩, inv e he]⟩
        · obtain ⟨k, hk'⟩ := (hτ u).2 (by simp [huV])
          refine ⟨k.1, ?_⟩
          have hn : ¬ ∃ e ∈ E, key e = k.1 := fun h' => k.2 (Finset.mem_image.2 h')
          rw [dif_neg hn, hk']
      · intro e he
        rw [dif_pos ⟨e, he, rfl⟩, inv e he]
    · funext k
      have hn : ¬ ∃ e ∈ E, key e = k.1 := fun h' => k.2 (Finset.mem_image.2 h')
      exact dif_neg hn

end Cnt

section Lay

def enc (q v m : ℕ) : (Fin v × Fin q) ⊕ (Fin m × Fin (q - 1)) ≃ Fin (q * v + (q - 1) * m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

def pV (q v m : ℕ) (x : Fin v) (k : Fin q) : Fin (q * v + (q - 1) * m) :=
  enc q v m (Sum.inl (x, k))

def pE (q v m : ℕ) (e : Fin m) (j : Fin (q - 1)) : Fin (q * v + (q - 1) * m) :=
  enc q v m (Sum.inr (e, j))

theorem pV_val (q v m : ℕ) (x : Fin v) (k : Fin q) : (pV q v m x k).val = q * x.val + k.val := by
  simp [pV, enc, finProdFinEquiv]
  ring

theorem pE_val (q v m : ℕ) (e : Fin m) (j : Fin (q - 1)) :
    (pE q v m e j).val = q * v + (q - 1) * e.val + j.val := by
  simp [pE, enc, finProdFinEquiv]
  ring

theorem pV_inj {q v m : ℕ} {x x' : Fin v} {k k' : Fin q} :
    pV q v m x k = pV q v m x' k' ↔ x = x' ∧ k = k' := by
  unfold pV; rw [(enc q v m).apply_eq_iff_eq]; simp

theorem pE_inj {q v m : ℕ} {e e' : Fin m} {j j' : Fin (q - 1)} :
    pE q v m e j = pE q v m e' j' ↔ e = e' ∧ j = j' := by
  unfold pE; rw [(enc q v m).apply_eq_iff_eq]; simp

theorem pV_ne_pE {q v m : ℕ} (x : Fin v) (k : Fin q) (e : Fin m) (j : Fin (q - 1)) :
    pV q v m x k ≠ pE q v m e j := by
  unfold pV pE; rw [Ne, (enc q v m).apply_eq_iff_eq]; simp

theorem pin_cases {q v m : ℕ} (p : Fin (q * v + (q - 1) * m)) :
    (∃ x k, p = pV q v m x k) ∨ ∃ e j, p = pE q v m e j := by
  obtain ⟨z, rfl⟩ := (enc q v m).surjective p
  rcases z with ⟨x, k⟩ | ⟨e, j⟩
  · exact Or.inl ⟨x, k, rfl⟩
  · exact Or.inr ⟨e, j, rfl⟩

theorem pV_lt (q v m : ℕ) (x : Fin v) (k : Fin q) : (pV q v m x k).val < q * v := by
  rw [pV_val]
  have := Nat.mul_le_mul_left q (show x.val + 1 ≤ v from x.isLt)
  rw [Nat.mul_add, Nat.mul_one] at this
  have := k.isLt
  omega

theorem pE_ge (q v m : ℕ) (e : Fin m) (j : Fin (q - 1)) : q * v ≤ (pE q v m e j).val := by
  rw [pE_val]; omega

theorem slot (L a x x' k : ℕ) (hk : k < L) :
    (a + L * x ≤ a + L * x' + k ∧ a + L * x' + k < a + L * x + L) ↔ x' = x := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x' x with h | h | h
    · have := Nat.mul_le_mul_left L (show x' + 1 ≤ x by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left L (show x + 1 ≤ x' by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · rintro rfl; omega

theorem slot0 (L x x' k : ℕ) (hk : k < L) :
    (L * x ≤ L * x' + k ∧ L * x' + k < L * x + L) ↔ x' = x := by
  have := slot L 0 x x' k hk
  simp only [Nat.zero_add] at this
  exact this

def sock {m v : ℕ} (tail head : Fin m → Fin v) (x : Fin v) (e : Fin m) : ℕ :=
  (Finset.univ.filter (fun e' : Fin m => e' < e ∧ (tail e' = x ∨ head e' = x))).card

theorem sock_lt {q m v : ℕ} (tail head : Fin m → Fin v)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    {x : Fin v} {e : Fin m} (h : tail e = x ∨ head e = x) : sock tail head x e < q := by
  have hsub : Finset.univ.filter (fun e' : Fin m => e' < e ∧ (tail e' = x ∨ head e' = x)) ⊂
      Finset.univ.filter (fun e' => tail e' = x ∨ head e' = x) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨e, by simp [h], by simp⟩
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      exact he'.2
  exact lt_of_lt_of_le (Finset.card_lt_card hsub) (hdeg x)

theorem sock_strict {m v : ℕ} (tail head : Fin m → Fin v) {x : Fin v} {e e' : Fin m}
    (h' : tail e' = x ∨ head e' = x) (hlt : e' < e) : sock tail head x e' < sock tail head x e := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨e', by simp [hlt, h'], by simp⟩
  · intro e'' he''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'' ⊢
    exact ⟨he''.1.trans hlt, he''.2⟩

theorem sock_inj {m v : ℕ} (tail head : Fin m → Fin v) {x : Fin v} {e e' : Fin m}
    (h : tail e = x ∨ head e = x) (h' : tail e' = x ∨ head e' = x)
    (hs : sock tail head x e = sock tail head x e') : e = e' := by
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · have := sock_strict tail head h h1; omega
  · exact h1
  · have := sock_strict tail head h' h1; omega

def sk (q : ℕ) (hq : 0 < q) {m v : ℕ} (tail head : Fin m → Fin v) (x : Fin v) (e : Fin m) :
    Fin q := ⟨sock tail head x e % q, Nat.mod_lt _ hq⟩

theorem sk_inj {q : ℕ} {hq : 0 < q} {m v : ℕ} {tail head : Fin m → Fin v}
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    {x : Fin v} {e e' : Fin m}
    (h : tail e = x ∨ head e = x) (h' : tail e' = x ∨ head e' = x)
    (hs : sk q hq tail head x e = sk q hq tail head x e') : e = e' := by
  have h1 := sock_lt tail head hdeg h
  have h2 := sock_lt tail head hdeg h'
  have := congrArg Fin.val hs
  simp only [sk, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  exact sock_inj tail head h h' this

def ts (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    Fin (q * v + (q - 1) * m) := pV q v m (tail e) (sk q hq tail head (tail e) e)

def hs (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    Fin (q * v + (q - 1) * m) := pV q v m (head e) (sk q hq tail head (head e) e)

theorem ts_inj {q v m : ℕ} {hq : 0 < q} {tail head : Fin m → Fin v}
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q) :
    Function.Injective (ts q v m hq tail head) := by
  intro e e' h
  obtain ⟨h1, h2⟩ := pV_inj.1 h
  rw [h1] at h2
  exact sk_inj hdeg (Or.inl h1) (Or.inl rfl) h2

theorem hs_inj {q v m : ℕ} {hq : 0 < q} {tail head : Fin m → Fin v}
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q) :
    Function.Injective (hs q v m hq tail head) := by
  intro e e' h
  obtain ⟨h1, h2⟩ := pV_inj.1 h
  rw [h1] at h2
  exact sk_inj hdeg (Or.inr h1) (Or.inr rfl) h2

theorem ts_ne_hs {q v m : ℕ} {hq : 0 < q} {tail head : Fin m → Fin v}
    (hl : ∀ e, tail e ≠ head e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    (e e' : Fin m) : ts q v m hq tail head e ≠ hs q v m hq tail head e' := by
  intro h
  obtain ⟨h1, h2⟩ := pV_inj.1 h
  rw [h1] at h2
  have := sk_inj hdeg (Or.inl h1) (Or.inr rfl) h2
  subst this
  exact hl e h1

def start (q v m : ℕ) : Sum (Fin (v + m)) (Fin m) → ℕ :=
  Sum.elim (fun b => if b.val < v then q * b.val else q * v + (q - 1) * (b.val - v))
    (fun e => q * v + (q - 1) * e.val)

def extra (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) :
    Sum (Fin (v + m)) (Fin m) → Finset (Fin (q * v + (q - 1) * m)) :=
  Sum.elim (fun b => if h : b.val < v then ∅ else
      {ts q v m hq tail head ⟨b.val - v, by have := b.isLt; omega⟩})
    (fun e => {hs q v m hq tail head e})

def blk (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (i : Sum (Fin (v + m)) (Fin m)) :
    Finset (Fin (q * v + (q - 1) * m)) :=
  Finset.univ.filter (fun p => start q v m i ≤ p.val ∧
    p.val < start q v m i + (q - (extra q v m hq tail head i).card))

def vw (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (i : Sum (Fin (v + m)) (Fin m)) :
    Finset (Fin (q * v + (q - 1) * m)) := blk q v m hq tail head i ∪ extra q v m hq tail head i

theorem b_cases {v m : ℕ} (b : Fin (v + m)) :
    (∃ x : Fin v, b = Fin.castAdd m x) ∨ ∃ e : Fin m, b = Fin.natAdd v e :=
  Fin.addCases (fun x => Or.inl ⟨x, rfl⟩) (fun e => Or.inr ⟨e, rfl⟩) b

theorem extra_V (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (x : Fin v) :
    extra q v m hq tail head (Sum.inl (Fin.castAdd m x)) = ∅ := by
  simp [extra]

theorem extra_B (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    extra q v m hq tail head (Sum.inl (Fin.natAdd v e)) = {ts q v m hq tail head e} := by
  simp only [extra, Sum.elim_inl, Fin.val_natAdd]
  rw [dif_neg (by omega)]
  congr 2
  ext
  simp

theorem extra_T (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    extra q v m hq tail head (Sum.inr e) = {hs q v m hq tail head e} := rfl

theorem start_V (q v m : ℕ) (x : Fin v) :
    start q v m (Sum.inl (Fin.castAdd m x)) = q * x.val := by
  simp [start]

theorem start_B (q v m : ℕ) (e : Fin m) :
    start q v m (Sum.inl (Fin.natAdd v e)) = q * v + (q - 1) * e.val := by
  simp [start]

theorem start_T (q v m : ℕ) (e : Fin m) :
    start q v m (Sum.inr e) = q * v + (q - 1) * e.val := rfl

theorem blk_V (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (x : Fin v) :
    blk q v m hq tail head (Sum.inl (Fin.castAdd m x)) = Finset.univ.image (pV q v m x) := by
  ext p
  simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, extra_V,
    start_V, Finset.card_empty, Nat.sub_zero]
  rcases pin_cases p with ⟨x', k, rfl⟩ | ⟨e, j, rfl⟩
  · rw [pV_val, slot0 q x.val x'.val k.val k.isLt]
    constructor
    · intro h
      exact ⟨k, by rw [Fin.ext h]⟩
    · rintro ⟨a, ha⟩
      exact congrArg Fin.val (pV_inj.1 ha).1.symm
  · have h1 := pE_ge q v m e j
    have h2 := Nat.mul_le_mul_left q (show x.val + 1 ≤ v from x.isLt)
    rw [Nat.mul_add, Nat.mul_one] at h2
    constructor
    · intro h; omega
    · rintro ⟨a, ha⟩; exact absurd ha (pV_ne_pE _ _ _ _)

theorem blk_E (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m)
    (i : Sum (Fin (v + m)) (Fin m)) (hi : start q v m i = q * v + (q - 1) * e.val)
    (hc : (extra q v m hq tail head i).card = 1) :
    blk q v m hq tail head i = Finset.univ.image (pE q v m e) := by
  ext p
  simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hi, hc]
  rcases pin_cases p with ⟨x', k, rfl⟩ | ⟨e', j, rfl⟩
  · have h1 := pV_lt q v m x' k
    constructor
    · intro h; omega
    · rintro ⟨a, ha⟩; exact absurd ha.symm (pV_ne_pE _ _ _ _)
  · rw [pE_val, slot (q - 1) (q * v) e.val e'.val j.val j.isLt]
    constructor
    · intro h
      exact ⟨j, by rw [Fin.ext h]⟩
    · rintro ⟨a, ha⟩
      exact congrArg Fin.val (pE_inj.1 ha).1.symm

theorem blk_B (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    blk q v m hq tail head (Sum.inl (Fin.natAdd v e)) = Finset.univ.image (pE q v m e) :=
  blk_E q v m hq tail head e _ (start_B q v m e) (by rw [extra_B, Finset.card_singleton])

theorem blk_T (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    blk q v m hq tail head (Sum.inr e) = Finset.univ.image (pE q v m e) :=
  blk_E q v m hq tail head e _ (start_T q v m e) (by rw [extra_T, Finset.card_singleton])

theorem vw_V (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (x : Fin v) :
    vw q v m hq tail head (Sum.inl (Fin.castAdd m x)) = Finset.univ.image (pV q v m x) := by
  rw [vw, blk_V, extra_V, Finset.union_empty]

theorem vw_B (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    vw q v m hq tail head (Sum.inl (Fin.natAdd v e)) =
      Finset.univ.image (pE q v m e) ∪ {ts q v m hq tail head e} := by
  rw [vw, blk_B, extra_B]

theorem vw_T (q v m : ℕ) (hq : 0 < q) (tail head : Fin m → Fin v) (e : Fin m) :
    vw q v m hq tail head (Sum.inr e) =
      Finset.univ.image (pE q v m e) ∪ {hs q v m hq tail head e} := by
  rw [vw, blk_T, extra_T]

end Lay

section Str

theorem filt_eq {α : Type} [Fintype α] (p : α → Prop) (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 Finset.univ = @Finset.filter α p d2 Finset.univ := by
  ext; simp only [Finset.mem_filter]

theorem ext_cases {q v m : ℕ} {hq : 0 < q} {tail head : Fin m → Fin v}
    {i : Sum (Fin (v + m)) (Fin m)} {p : Fin (q * v + (q - 1) * m)}
    (h : p ∈ extra q v m hq tail head i) :
    (∃ e, i = Sum.inl (Fin.natAdd v e) ∧ p = ts q v m hq tail head e) ∨
      (∃ e, i = Sum.inr e ∧ p = hs q v m hq tail head e) := by
  rcases i with b | e
  · rcases b_cases b with ⟨x, rfl⟩ | ⟨e, rfl⟩
    · rw [extra_V] at h; simp at h
    · rw [extra_B, Finset.mem_singleton] at h
      exact Or.inl ⟨e, rfl, h⟩
  · rw [extra_T, Finset.mem_singleton] at h
    exact Or.inr ⟨e, rfl, h⟩

theorem S3 {q v m : ℕ} {hq : 0 < q} {tail head : Fin m → Fin v} (hl : ∀ e, tail e ≠ head e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q) :
    ∀ i j p, p ∈ extra q v m hq tail head i → p ∈ extra q v m hq tail head j → i = j := by
  intro i j p hi hj
  rcases ext_cases hi with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
    rcases ext_cases hj with ⟨e', rfl, h⟩ | ⟨e', rfl, h⟩
  · rw [ts_inj hdeg h]
  · exact absurd h (ts_ne_hs hl hdeg e e')
  · exact absurd h.symm (ts_ne_hs hl hdeg e' e)
  · rw [hs_inj hdeg h]

theorem S2 {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v) (i : Sum (Fin (v + m)) (Fin m)) :
    (extra q v m hq tail head i).card ≤ 1 ∧
      Disjoint (extra q v m hq tail head i) (blk q v m hq tail head i) ∧
      (vw q v m hq tail head i).card = q := by
  have hinjV : ∀ x : Fin v, Function.Injective (pV q v m x) := fun x a b h => (pV_inj.1 h).2
  have hinjE : ∀ e : Fin m, Function.Injective (pE q v m e) := fun e a b h => (pE_inj.1 h).2
  rcases i with b | e
  · rcases b_cases b with ⟨x, rfl⟩ | ⟨e, rfl⟩
    · rw [extra_V, vw_V, Finset.card_image_of_injective _ (hinjV x)]
      simp
    · rw [extra_B, blk_B, vw_B]
      have hd : Disjoint {ts q v m hq tail head e} (Finset.univ.image (pE q v m e)) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨a, _, ha⟩
        exact pV_ne_pE _ _ _ _ ha.symm
      refine ⟨by simp, hd, ?_⟩
      rw [Finset.card_union_of_disjoint hd.symm, Finset.card_image_of_injective _ (hinjE e)]
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
      omega
  · rw [extra_T, blk_T, vw_T]
    have hd : Disjoint {hs q v m hq tail head e} (Finset.univ.image (pE q v m e)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨a, _, ha⟩
      exact pV_ne_pE _ _ _ _ ha.symm
    refine ⟨by simp, hd, ?_⟩
    rw [Finset.card_union_of_disjoint hd.symm, Finset.card_image_of_injective _ (hinjE e)]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    omega

theorem S4a {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (p : Fin (q * v + (q - 1) * m)) : ∃ b : Fin (v + m), p ∈ vw q v m hq tail head (Sum.inl b) := by
  rcases pin_cases p with ⟨x, k, rfl⟩ | ⟨e, j, rfl⟩
  · exact ⟨Fin.castAdd m x, by rw [vw_V]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  · exact ⟨Fin.natAdd v e, by
      rw [vw_B]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem S4b {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v) (hl : ∀ e, tail e ≠ head e)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    (view : Sum (Fin (v + m)) (Fin m) → Finset (Fin (q * v + (q - 1) * m)))
    (hv : ∀ i, view i = vw q v m hq tail head i) (p : Fin (q * v + (q - 1) * m))
    {d : DecidablePred (fun i => p ∈ view i)} :
    (Finset.univ.filter (fun i => p ∈ view i)).card ≤ 2 := by
  rcases pin_cases p with ⟨x, k, rfl⟩ | ⟨e, j, rfl⟩
  · have hsub : Finset.univ.filter (fun i => pV q v m x k ∈ view i) ⊆
        insert (Sum.inl (Fin.castAdd m x))
          (Finset.univ.filter (fun i => pV q v m x k ∈ extra q v m hq tail head i)) := by
      intro i hi
      have h := (Finset.mem_filter.1 hi).2
      rw [hv] at h
      rcases i with b | e'
      · rcases b_cases b with ⟨x', rfl⟩ | ⟨e', rfl⟩
        · rw [vw_V, Finset.mem_image] at h
          obtain ⟨a, _, ha⟩ := h
          rw [(pV_inj.1 ha).1]
          exact Finset.mem_insert_self _ _
        · rw [vw_B, Finset.mem_union, Finset.mem_image] at h
          rcases h with ⟨a, _, ha⟩ | h
          · exact absurd ha.symm (pV_ne_pE _ _ _ _)
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            rw [extra_B]; exact h
      · rw [vw_T, Finset.mem_union, Finset.mem_image] at h
        rcases h with ⟨a, _, ha⟩ | h
        · exact absurd ha.symm (pV_ne_pE _ _ _ _)
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
          rw [extra_T]; exact h
    have h1 : (Finset.univ.filter (fun i => pV q v m x k ∈ extra q v m hq tail head i)).card ≤ 1 :=
      Finset.card_le_one.2 (fun a ha b hb =>
        S3 hl hdeg a b _ (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  · have hsub : Finset.univ.filter (fun i => pE q v m e j ∈ view i) ⊆
        {Sum.inl (Fin.natAdd v e), Sum.inr e} := by
      intro i hi
      have h := (Finset.mem_filter.1 hi).2
      rw [hv] at h
      rcases i with b | e'
      · rcases b_cases b with ⟨x', rfl⟩ | ⟨e', rfl⟩
        · rw [vw_V, Finset.mem_image] at h
          obtain ⟨a, _, ha⟩ := h
          exact absurd ha (pV_ne_pE _ _ _ _)
        · rw [vw_B, Finset.mem_union, Finset.mem_image] at h
          rcases h with ⟨a, _, ha⟩ | h
          · rw [(pE_inj.1 ha).1]
            exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton] at h
            exact absurd h.symm (pV_ne_pE _ _ _ _)
      · rw [vw_T, Finset.mem_union, Finset.mem_image] at h
        rcases h with ⟨a, _, ha⟩ | h
        · rw [(pE_inj.1 ha).1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton] at h
          exact absurd h.symm (pV_ne_pE _ _ _ _)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

end Str

section Cnt2

theorem prod_count {X Y : Type} [Fintype X] [Fintype Y] (C : X → Prop) (D : X → Y → Prop)
    {dC : DecidablePred C} {dD : ∀ x, DecidablePred (D x)} (K : ℕ)
    (hK : ∀ x, C x → (Finset.univ.filter (D x)).card = K)
    {d : DecidablePred (fun z : X × Y => C z.1 ∧ D z.1 z.2)} :
    (Finset.univ.filter (fun z : X × Y => C z.1 ∧ D z.1 z.2)).card =
      (Finset.univ.filter C).card * K := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.card_eq_sum_ones (Finset.univ.filter C),
    Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : C x
  · rw [if_pos hx, one_mul, ← hK x hx, Finset.card_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : D x y
    · rw [if_pos ⟨hx, hy⟩, if_pos hy]
    · rw [if_neg (fun h => hy h.2), if_neg hy]
  · rw [if_neg hx, zero_mul]
    exact Finset.sum_eq_zero (fun y _ => if_neg (fun h => hx h.1))

theorem pi_count {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (Q : I → Y → Prop) {dQ : ∀ i, DecidablePred (Q i)}
    {d : DecidablePred (fun τ : I → Y => ∀ i, Q i (τ i))} :
    (Finset.univ.filter (fun τ : I → Y => ∀ i, Q i (τ i))).card =
      ∏ i, (Finset.univ.filter (Q i)).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext τ
  simp [Fintype.mem_piFinset]

theorem missing {q : ℕ} (hq : 0 < q) (τ : Fin (q - 1) → Fin q) (a b : Fin q)
    (ha : ∀ u, (∃ j, τ j = u) ∨ a = u) (hb : ∀ u, (∃ j, τ j = u) ∨ b = u) : a = b := by
  by_contra hab
  have hs : Function.Surjective τ := by
    intro u
    rcases ha u with h | h
    · exact h
    · rcases hb u with h' | h'
      · exact h'
      · exact absurd (h.trans h'.symm) hab
  have := Fintype.card_le_of_surjective τ hs
  simp only [Fintype.card_fin] at this
  omega

def Th (q v m : ℕ) : (Fin (q * v + (q - 1) * m) → Fin q) ≃
    (Fin v → Fin q → Fin q) × (Fin m → Fin (q - 1) → Fin q) :=
  ((enc q v m).arrowCongr (Equiv.refl (Fin q))).symm.trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.curry _ _ _)))

theorem Th_fst (q v m : ℕ) (π : Fin (q * v + (q - 1) * m) → Fin q) (x : Fin v) (k : Fin q) :
    (Th q v m π).1 x k = π (pV q v m x k) := rfl

theorem Th_snd (q v m : ℕ) (π : Fin (q * v + (q - 1) * m) → Fin q) (e : Fin m) (j : Fin (q - 1)) :
    (Th q v m π).2 e j = π (pE q v m e j) := rfl

theorem all_T {v m : ℕ} (A : Finset (Fin m)) (Q : Sum (Fin (v + m)) (Fin m) → Prop) :
    (∀ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i → Q i) ↔
      (∀ x, Q (Sum.inl (Fin.castAdd m x))) ∧ (∀ e, Q (Sum.inl (Fin.natAdd v e))) ∧
        ∀ e ∈ A, Q (Sum.inr e) := by
  constructor
  · intro h
    exact ⟨fun x => h _ trivial, fun e => h _ trivial, fun e he => h _ he⟩
  · rintro ⟨h1, h2, h3⟩ i hi
    rcases i with b | e
    · rcases b_cases b with ⟨x, rfl⟩ | ⟨e, rfl⟩
      · exact h1 x
      · exact h2 e
    · exact h3 e hi

theorem ex_img {α β γ : Type} [Fintype α] [DecidableEq β] (g : α → β) (π : β → γ) (u : γ) :
    (∃ p ∈ Finset.univ.image g, π p = u) ↔ ∃ k, π (g k) = u := by
  simp

theorem ex_img1 {α β γ : Type} [Fintype α] [DecidableEq β] (g : α → β) (a : β) (π : β → γ)
    (u : γ) : (∃ p ∈ Finset.univ.image g ∪ {a}, π p = u) ↔ (∃ k, π (g k) = u) ∨ π a = u := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨k, rfl⟩ | rfl, h⟩
    · exact Or.inl ⟨k, h⟩
    · exact Or.inr h
  · rintro (⟨k, h⟩ | h)
    · exact ⟨g k, Or.inl ⟨k, rfl⟩, h⟩
    · exact ⟨a, Or.inr rfl, h⟩

def VX (q : ℕ) (hq : 0 < q) {m v : ℕ} (tail head : Fin m → Fin v) (E : Fin v → Finset (Fin m))
    (f : Fin m → Fin q) (x : Fin v) (σx : Fin q → Fin q) : Prop :=
  (∀ u, ∃ k, σx k = u) ∧ ∀ e ∈ E x, σx (sk q hq tail head x e) = f e

def EX {q : ℕ} (a : Fin q) (τe : Fin (q - 1) → Fin q) : Prop := ∀ u, (∃ j, τe j = u) ∨ a = u

theorem gp_iff {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (view : Sum (Fin (v + m)) (Fin m) → Finset (Fin (q * v + (q - 1) * m)))
    (hv : ∀ i, view i = vw q v m hq tail head i) (A : Finset (Fin m))
    (E : Fin v → Finset (Fin m)) (hE : ∀ x e, e ∈ E x ↔ e ∈ A ∧ (tail e = x ∨ head e = x))
    (f : Fin m → Fin q) (π : Fin (q * v + (q - 1) * m) → Fin q) :
    ((∀ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i → ∀ u, ∃ p ∈ view i, π p = u) ∧
      ∀ e ∈ A, π (ts q v m hq tail head e) = f e) ↔
    ((∀ x, VX q hq tail head E f x ((Th q v m π).1 x)) ∧
      ∀ e, EX ((Th q v m π).1 (tail e) (sk q hq tail head (tail e) e)) ((Th q v m π).2 e)) := by
  rw [all_T]
  simp only [hv, vw_V, vw_B, vw_T, ex_img, ex_img1, VX, EX, Th_fst, Th_snd, ts, hs]
  constructor
  · rintro ⟨⟨hV, hB, hT⟩, hN⟩
    refine ⟨fun x => ⟨hV x, fun e he => ?_⟩, hB⟩
    rw [hE] at he
    obtain ⟨heA, hinc⟩ := he
    rcases hinc with hx | hx
    · subst hx; exact hN e heA
    · subst hx
      exact (missing hq (fun j => π (pE q v m e j)) _ _ (hT e heA) (hB e)).trans (hN e heA)
  · rintro ⟨hV, hB⟩
    have hN : ∀ e ∈ A, π (pV q v m (tail e) (sk q hq tail head (tail e) e)) = f e :=
      fun e he => (hV (tail e)).2 e ((hE _ _).2 ⟨he, Or.inl rfl⟩)
    have hH : ∀ e ∈ A, π (pV q v m (head e) (sk q hq tail head (head e) e)) = f e :=
      fun e he => (hV (head e)).2 e ((hE _ _).2 ⟨he, Or.inr rfl⟩)
    refine ⟨⟨fun x => (hV x).1, hB, fun e he u => ?_⟩, hN⟩
    rcases hB e u with h | h
    · exact Or.inl h
    · exact Or.inr ((hH e he).trans ((hN e he).symm.trans h))

end Cnt2

section Fin3

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_union_g {α : Type} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem card_univ_filter_eq {α : Type} (p : α → Prop) (F1 F2 : Fintype α)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 (@Finset.univ α F1)).card =
      (@Finset.filter α p d2 (@Finset.univ α F2)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem vx_count {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    (A : Finset (Fin m)) (E : Fin v → Finset (Fin m))
    (hE : ∀ x e, e ∈ E x ↔ e ∈ A ∧ (tail e = x ∨ head e = x)) (f : Fin m → Fin q) (x : Fin v)
    (hP : Set.InjOn f ↑(E x)) :
    (@Finset.filter _ (VX q hq tail head E f x) (fun _ => Classical.propDecidable _)
      Finset.univ).card = (q - (E x).card).factorial := by
  have hk : Set.InjOn (sk q hq tail head x) ↑(E x) := by
    intro e he e' he' h
    exact sk_inj hdeg ((hE x e).1 (Finset.mem_coe.1 he)).2
      ((hE x e').1 (Finset.mem_coe.1 he')).2 h
  have h := vert_count (α := Fin q) (β := Fin q) (ι := Fin m) rfl
    (E x) (sk q hq tail head x) f hk hP
    (d := fun _ => Classical.propDecidable _)
  rw [Fintype.card_fin] at h
  exact h

theorem vx_zero {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    (A : Finset (Fin m)) (E : Fin v → Finset (Fin m))
    (hE : ∀ x e, e ∈ E x ↔ e ∈ A ∧ (tail e = x ∨ head e = x)) (f : Fin m → Fin q) (x : Fin v)
    (hP : ¬ Set.InjOn f ↑(E x)) :
    (@Finset.filter _ (VX q hq tail head E f x) (fun _ => Classical.propDecidable _)
      Finset.univ).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro σx hσx
  obtain ⟨hs, hp⟩ := (mem_filter_g.1 hσx).2
  apply hP
  intro e he e' he' hfe
  have hinj : Function.Injective σx :=
    ((Fintype.bijective_iff_surjective_and_card σx).2 ⟨hs, rfl⟩).1
  have he1 := Finset.mem_coe.1 he
  have he2 := Finset.mem_coe.1 he'
  have h1 := hp e he1
  have h2 := hp e' he2
  exact sk_inj hdeg ((hE x e).1 he1).2 ((hE x e').1 he2).2
    (hinj (h1.trans (hfe.trans h2.symm)))

theorem cv_count {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (E : Fin v → Finset (Fin m)) (f : Fin m → Fin q) :
    (@Finset.filter _ (fun σ : Fin v → Fin q → Fin q => ∀ x, VX q hq tail head E f x (σ x))
      (fun _ => Classical.propDecidable _) Finset.univ).card =
    ∏ x, (@Finset.filter _ (VX q hq tail head E f x) (fun _ => Classical.propDecidable _)
      Finset.univ).card :=
  pi_count (fun x σx => VX q hq tail head E f x σx) (dQ := fun _ _ => Classical.propDecidable _)

theorem de_count {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (σ : Fin v → Fin q → Fin q) :
    (@Finset.filter _ (fun τ : Fin m → Fin (q - 1) → Fin q =>
      ∀ e, EX (σ (tail e) (sk q hq tail head (tail e) e)) (τ e))
      (fun _ => Classical.propDecidable _) Finset.univ).card = (q - 1).factorial ^ m := by
  have hE : ∀ e : Fin m, (@Finset.filter _ (EX (σ (tail e) (sk q hq tail head (tail e) e)))
      (fun _ => Classical.propDecidable _) Finset.univ).card = (q - 1).factorial := by
    intro e
    have h := edge_count (α := Fin (q - 1)) (β := Fin q) (by simp only [Fintype.card_fin]; omega)
      (σ (tail e) (sk q hq tail head (tail e) e)) (d := fun _ => Classical.propDecidable _)
    rw [Fintype.card_fin] at h
    exact h
  refine (pi_count (fun e τe => EX (σ (tail e) (sk q hq tail head (tail e) e)) τe)
    (dQ := fun _ _ => Classical.propDecidable _)).trans ?_
  rw [Finset.prod_congr rfl (fun e _ => hE e), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem count_pi {q v m : ℕ} (hq : 0 < q) (tail head : Fin m → Fin v)
    (view : Sum (Fin (v + m)) (Fin m) → Finset (Fin (q * v + (q - 1) * m)))
    (hv : ∀ i, view i = vw q v m hq tail head i) (A : Finset (Fin m))
    (E : Fin v → Finset (Fin m)) (hE : ∀ x e, e ∈ E x ↔ e ∈ A ∧ (tail e = x ∨ head e = x))
    (f : Fin m → Fin q)
    {d2 : DecidablePred (fun π : Fin (q * v + (q - 1) * m) → Fin q =>
      (∀ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i →
        ∀ u, ∃ p ∈ view i, π p = u) ∧ ∀ e ∈ A, π (ts q v m hq tail head e) = f e)} :
    (Finset.univ.filter (fun π : Fin (q * v + (q - 1) * m) → Fin q =>
      (∀ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i →
        ∀ u, ∃ p ∈ view i, π p = u) ∧ ∀ e ∈ A, π (ts q v m hq tail head e) = f e)).card =
    (@Finset.filter _ (fun σ : Fin v → Fin q → Fin q => ∀ x, VX q hq tail head E f x (σ x))
      (fun _ => Classical.propDecidable _) Finset.univ).card * (q - 1).factorial ^ m := by
  refine (Finset.card_equiv (Th q v m)
    (t := @Finset.filter _ (fun ρ : (Fin v → Fin q → Fin q) × (Fin m → Fin (q - 1) → Fin q) =>
      (∀ x, VX q hq tail head E f x (ρ.1 x)) ∧
        ∀ e, EX (ρ.1 (tail e) (sk q hq tail head (tail e) e)) (ρ.2 e))
      (fun _ => Classical.propDecidable _) Finset.univ) (fun π => ?_)).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact gp_iff hq tail head view hv A E hE f π
  · exact prod_count (fun σ : Fin v → Fin q → Fin q => ∀ x, VX q hq tail head E f x (σ x))
      (fun (σ : Fin v → Fin q → Fin q) (τ : Fin m → Fin (q - 1) → Fin q) =>
        ∀ e, EX (σ (tail e) (sk q hq tail head (tail e) e)) (τ e)) _
      (fun σ _ => de_count hq tail head σ)
      (dC := fun _ => Classical.propDecidable _) (dD := fun _ _ => Classical.propDecidable _)

theorem count_main {q v m : ℕ} (hq3 : 3 ≤ q) (hq : 0 < q) (tail head : Fin m → Fin v)
    (hdeg : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q)
    (view : Sum (Fin (v + m)) (Fin m) → Finset (Fin (q * v + (q - 1) * m)))
    (hv : ∀ i, view i = vw q v m hq tail head i) (A : Finset (Fin m)) (f : Fin m → Fin q)
    {F : Fintype (Fin q → Fin (q * v + (q - 1) * m) → Bool)}
    {d1 : DecidablePred (fun s : Fin q → Fin (q * v + (q - 1) * m) → Bool =>
      Sv view (Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A)) s ∧
      ∀ e ∈ A, ∀ a, a ≠ f e → s a (ts q v m hq tail head e) ≠ s (f e) (ts q v m hq tail head e))}
    {dI : ∀ x : Fin v, DecidablePred (fun e : Fin m => tail e = x ∨ head e = x)}
    {dP : Decidable (∀ x : Fin v,
      Set.InjOn f ↑(@Finset.filter _ (fun e => tail e = x ∨ head e = x) (dI x) A))} :
    (@Finset.filter _ (fun s : Fin q → Fin (q * v + (q - 1) * m) → Bool =>
      Sv view (Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A)) s ∧
      ∀ e ∈ A, ∀ a, a ≠ f e → s a (ts q v m hq tail head e) ≠
        s (f e) (ts q v m hq tail head e)) d1 (@Finset.univ _ F)).card =
    if (∀ x : Fin v,
      Set.InjOn f ↑(@Finset.filter _ (fun e => tail e = x ∨ head e = x) (dI x) A))
    then 2 ^ (q * v + (q - 1) * m) * (q - 1).factorial ^ m *
      ∏ x : Fin v,
        (q - (@Finset.filter _ (fun e => tail e = x ∨ head e = x) (dI x) A).card).factorial
    else 0 := by
  have h3 : ∀ u1 u2 : Fin q, ∃ u3, u3 ≠ u1 ∧ u3 ≠ u2 := by
    intro u1 u2
    have hc : 0 < ((Finset.univ.erase u1).erase u2).card := by
      have a1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase u1) (a := u2)
      have a2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin q))) (a := u1)
      simp only [Finset.card_univ, Fintype.card_fin] at a2
      omega
    obtain ⟨u3, hu3⟩ := Finset.card_pos.1 hc
    simp only [Finset.mem_erase] at hu3
    exact ⟨u3, hu3.2.1, hu3.1⟩
  have cover : ∀ p, ∃ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i ∧
      p ∈ view i := by
    intro p
    obtain ⟨b, hb⟩ := S4a hq tail head p
    exact ⟨Sum.inl b, trivial, by rw [hv]; exact hb⟩
  have hcard : ∀ i, Sum.elim (fun _ : Fin (v + m) => True) (fun e => e ∈ A) i →
      (view i).card = Fintype.card (Fin q) := by
    intro i _
    rw [hv, Fintype.card_fin]
    exact (S2 hq tail head i).2.2
  have hNM : ∀ (o : Fin (q * v + (q - 1) * m) → Bool) (π : Fin (q * v + (q - 1) * m) → Fin q),
      (∀ e ∈ A, ∀ a, a ≠ f e → Phi o π a (ts q v m hq tail head e) ≠
        Phi o π (f e) (ts q v m hq tail head e)) ↔ ∀ e ∈ A, π (ts q v m hq tail head e) = f e := by
    intro o π
    simp only [phi_priv h3]
  have hE : ∀ x e, e ∈ (fun x => @Finset.filter _ (fun e => tail e = x ∨ head e = x) (dI x) A) x ↔
      e ∈ A ∧ (tail e = x ∨ head e = x) := fun x e => Finset.mem_filter
  refine (card_univ_filter_eq _ F _ d1 _).trans ((count_s h3 view _ cover hcard
    (fun s => ∀ e ∈ A, ∀ a, a ≠ f e → s a (ts q v m hq tail head e) ≠
      s (f e) (ts q v m hq tail head e))
    (fun π => ∀ e ∈ A, π (ts q v m hq tail head e) = f e) hNM
    (d1 := fun _ => Classical.propDecidable _)
    (d2 := fun _ => Classical.propDecidable _)).trans ?_)
  rw [Fintype.card_fin, count_pi hq tail head view hv A _ hE f, cv_count hq tail head _ f]
  by_cases hP : ∀ x : Fin v,
      Set.InjOn f ↑(@Finset.filter _ (fun e => tail e = x ∨ head e = x) (dI x) A)
  · rw [if_pos hP]
    rw [Finset.prod_congr rfl (fun x _ => vx_count hq tail head hdeg A _ hE f x (hP x))]
    ring
  · rw [if_neg hP]
    obtain ⟨x, hx⟩ := not_forall.1 hP
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (vx_zero hq tail head hdeg A _ hE f x hx)]
    simp

end Fin3
end PEqualNP.Outside.L_meta_61201

theorem PEqualNP.Outside.L_meta_61201 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ q v m : Nat, 3 ≤ q → ∀ tail head : Fin m → Fin v,
  (∀ e, tail e ≠ head e) →
  let incident := fun x e => tail e = x ∨ head e = x
  let degree := fun (A : Finset (Fin m)) (x : Fin v) => (A.filter (incident x)).card
  (∀ x, degree Finset.univ x ≤ q) →
  let c := q * v + (q - 1) * m
  let P := Fin c
  let B := Fin (v + m)
  let T := Sum B (Fin m)
  let N := Fin q
  let maj := fun a b d : Bool => (a && b) || (a && d) || (b && d)
  ∃ (rep : Fin m → P) (start : T → Nat) (extra : T → Finset P),
    let block := fun i : T => Finset.univ.filter (fun p : P =>
      start i ≤ p.val ∧ p.val < start i + (q - (extra i).card))
    let view := fun i : T => block i ∪ extra i
    let serves := fun (A : Finset (Fin m)) (s : N → P → Bool) =>
      let live := fun i : T => Sum.elim (fun _ : B => True) (fun e => e ∈ A) i
      ∀ g : N → T → Bool, ∃ R : T → (P → Bool) → Bool → Prop,
        (∀ i a b d x y z, R i a x → R i b y → R i d z →
          R i (fun p => maj (a p) (b p) (d p)) (maj x y z)) ∧
        ∀ i, live i → ∀ u z, (∃ w, R i w z ∧ ∀ p ∈ view i, w p = s u p) ↔ z = g u i
    let names := fun (A : Finset (Fin m)) (s : N → P → Bool) (f : Fin m → N) =>
      ∀ e ∈ A, ∀ a, a ≠ f e → s a (rep e) ≠ s (f e) (rep e)
    Function.Injective rep ∧
    (∀ i, (extra i).card ≤ 1 ∧ Disjoint (extra i) (block i) ∧ (view i).card = q) ∧
    (∀ i j p, p ∈ extra i → p ∈ extra j → i = j) ∧
    (∀ p : P, (∃ b : B, p ∈ view (Sum.inl b)) ∧
      (Finset.univ.filter (fun i : T => p ∈ view i)).card ≤ 2) ∧
    ∀ (A : Finset (Fin m)) (f : Fin m → N),
      let proper := ∀ x : Fin v, Set.InjOn f (↑(A.filter (incident x)) : Set (Fin m))
      (Finset.univ.filter (fun s : N → P → Bool => serves A s ∧ names A s f)).card =
        if proper then 2 ^ c * (q - 1).factorial ^ m *
          (∏ x : Fin v, (q - degree A x).factorial) else 0) := by
  intro q v m hq3 tail head hl incident degree hdeg c P B T N maj
  have hq : 0 < q := by omega
  have hdeg' : ∀ x, (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card ≤ q := by
    intro x
    have e : degree Finset.univ x =
        (Finset.univ.filter (fun e => tail e = x ∨ head e = x)).card :=
      congrArg Finset.card (PEqualNP.Outside.L_meta_61201.filt_eq _ _ _)
    rw [← e]
    exact hdeg x
  refine ⟨PEqualNP.Outside.L_meta_61201.ts q v m hq tail head,
    PEqualNP.Outside.L_meta_61201.start q v m,
    PEqualNP.Outside.L_meta_61201.extra q v m hq tail head, ?_⟩
  intro block view serves names
  have hb : ∀ i, block i = PEqualNP.Outside.L_meta_61201.blk q v m hq tail head i :=
    fun i => PEqualNP.Outside.L_meta_61201.filt_eq _ _ _
  have hv : ∀ i, view i = PEqualNP.Outside.L_meta_61201.vw q v m hq tail head i := by
    intro i
    ext p
    have h1 : p ∈ view i ↔
        p ∈ block i ∨ p ∈ PEqualNP.Outside.L_meta_61201.extra q v m hq tail head i :=
      PEqualNP.Outside.L_meta_61201.mem_union_g
    have h2 : p ∈ PEqualNP.Outside.L_meta_61201.vw q v m hq tail head i ↔
        p ∈ PEqualNP.Outside.L_meta_61201.blk q v m hq tail head i ∨
          p ∈ PEqualNP.Outside.L_meta_61201.extra q v m hq tail head i :=
      PEqualNP.Outside.L_meta_61201.mem_union_g
    rw [h1, h2, hb]
  refine ⟨PEqualNP.Outside.L_meta_61201.ts_inj hdeg', fun i => ?_,
    PEqualNP.Outside.L_meta_61201.S3 hl hdeg', fun p => ⟨?_,
      PEqualNP.Outside.L_meta_61201.S4b hq tail head hl hdeg' view hv p⟩, fun A f => ?_⟩
  · rw [hb, hv]
    exact PEqualNP.Outside.L_meta_61201.S2 hq tail head i
  · obtain ⟨b, hb'⟩ := PEqualNP.Outside.L_meta_61201.S4a hq tail head p
    exact ⟨b, by rw [hv]; exact hb'⟩
  · intro proper
    exact PEqualNP.Outside.L_meta_61201.count_main hq3 hq tail head hdeg' view hv A f
