import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2899

def med (m a b c : Fin 3) : Fin 3 := if a = b ∨ a = c then a else if b = c then b else m

theorem maj (m a b c u : Fin 3) (h : med m a b c = u) (hu : u ≠ m) :
    (a = u ∧ b = u) ∨ (a = u ∧ c = u) ∨ (b = u ∧ c = u) := by
  unfold med at h
  split_ifs at h with h1 h2
  · rcases h1 with h1 | h1
    · exact Or.inl ⟨h, h1 ▸ h⟩
    · exact Or.inr (Or.inl ⟨h, h1 ▸ h⟩)
  · exact Or.inr (Or.inr ⟨h, h2 ▸ h⟩)
  · exact absurd h.symm hu

theorem closed (p q a b c x y z : Fin 3)
    (h1 : a ≠ x ∨ a = p ∨ a = q) (h2 : b ≠ y ∨ b = p ∨ b = q) (h3 : c ≠ z ∨ c = p ∨ c = q) :
    med p a b c ≠ med q x y z ∨ med p a b c = p ∨ med p a b c = q := by
  by_cases hp : med p a b c = p
  · exact Or.inr (Or.inl hp)
  by_cases hq : med p a b c = q
  · exact Or.inr (Or.inr hq)
  refine Or.inl fun he => ?_
  generalize hu : med p a b c = u at hp hq he
  have key : ∀ k l : Fin 3, k = u → l = u → (k ≠ l ∨ k = p ∨ k = q) → False := by
    intro k l hk hl h
    subst k l
    rcases h with h | h | h
    · exact h rfl
    · exact hp h
    · exact hq h
  have A := maj p a b c u hu hp
  have B := maj q x y z u he.symm hq
  rcases A with ⟨A1, A2⟩ | ⟨A1, A2⟩ | ⟨A1, A2⟩ <;>
    rcases B with ⟨B1, B2⟩ | ⟨B1, B2⟩ | ⟨B1, B2⟩ <;>
    first
      | exact key a x (by assumption) (by assumption) h1
      | exact key b y (by assumption) (by assumption) h2
      | exact key c z (by assumption) (by assumption) h3

theorem med_map (f : Fin 3 ≃ Fin 3) (q x y z : Fin 3) :
    f (med q x y z) = med (f q) (f x) (f y) (f z) := by
  unfold med
  simp only [apply_ite f, f.injective.eq_iff]

theorem ok_iff {n : Nat} (H : Finset (Fin n × Fin 3)) (m : Fin n → Fin 3) (i j : Fin n)
    (f : Fin 3 ≃ Fin 3) :
    (∃ T : Fin 3 → Fin 3 → Prop, (∀ a b, b ≠ f a → T a b) ∧
      (∀ a, T a (f a) → (i,a) ∈ H ∨ (j,f a) ∈ H) ∧
      ∀ a b c x y z, T a x → T b y → T c z →
        T (med (m i) a b c) (med (m j) x y z)) ↔
    ((i, m i) ∈ H ∨ (j, f (m i)) ∈ H) ∧ ((i, f.symm (m j)) ∈ H ∨ (j, m j) ∈ H) := by
  constructor
  · rintro ⟨T, h1, h2, h3⟩
    have n1 : ∀ p : Fin 3, p + 1 ≠ p := by decide
    have n2 : ∀ p : Fin 3, p + 2 ≠ p := by decide
    have n3 : ∀ p : Fin 3, p ≠ p + 1 := by decide
    have n4 : ∀ p : Fin 3, p ≠ p + 2 := by decide
    have d : ∀ p : Fin 3, med p (p+1) (p+2) p = p := by decide
    have e : ∀ q p : Fin 3, med q p p (p+1) = p := by
      intro q p; simp [med]
    have off : ∀ a b : Fin 3, a ≠ b → T a (f b) := fun a b h =>
      h1 a (f b) (fun hh => h (f.injective hh).symm)
    constructor
    · apply h2
      have := h3 (m i + 1) (m i + 2) (m i) (f (m i)) (f (m i)) (f (m i + 1))
        (off _ _ (n1 _)) (off _ _ (n2 _)) (off _ _ (n3 _))
      have hm := med_map f (f.symm (m j)) (m i) (m i) (m i + 1)
      rw [e, f.apply_symm_apply] at hm
      rwa [d, ← hm] at this
    · have hq : T (f.symm (m j)) (f (f.symm (m j))) := by
        generalize hr : f.symm (m j) = r
        have := h3 r r (r + 1) (f (r+1)) (f (r+2)) (f r)
          (off _ _ (n3 _)) (off _ _ (n4 _)) (off _ _ (n1 _))
        have hm := med_map f r (r+1) (r+2) r
        have hfr : f r = m j := by rw [← hr, f.apply_symm_apply]
        rw [d, hfr] at hm
        rw [e, hfr, ← hm, ← hfr] at this
        exact this
      have := h2 _ hq
      rwa [f.apply_symm_apply] at this
  · rintro ⟨hp, hq⟩
    refine ⟨fun a b => b ≠ f a ∨ a = m i ∨ a = f.symm (m j), fun a b h => Or.inl h, ?_, ?_⟩
    · intro a ha
      rcases ha with ha | rfl | rfl
      · exact absurd rfl ha
      · exact hp
      · rwa [f.apply_symm_apply]
    · intro a b c x y z h1 h2 h3
      have conv : ∀ u v : Fin 3, v ≠ f u ↔ u ≠ f.symm v := by
        intro u v
        constructor
        · intro h hh; apply h; rw [hh, f.apply_symm_apply]
        · intro h hh; apply h; rw [hh, f.symm_apply_apply]
      simp only [conv] at h1 h2 h3 ⊢
      rw [med_map f.symm]
      exact closed _ _ _ _ _ _ _ _ h1 h2 h3

end PEqualNP.Outside.L_lib_2899

theorem PEqualNP.Outside.L_lib_2899 : (∀ n : Nat, let I := Fin n
  let C := Fin 3
  let med := fun (m a b c : C) => if a = b ∨ a = c then a else if b = c then b else m
  let ok := fun (H : Finset (I × C)) (m : I → C) (i j : I) (f : C ≃ C) =>
    ∃ T : C → C → Prop, (∀ a b, b ≠ f a → T a b) ∧
      (∀ a, T a (f a) → (i,a) ∈ H ∨ (j,f a) ∈ H) ∧
      ∀ a b c x y z, T a x → T b y → T c z →
        T (med (m i) a b c) (med (m j) x y z)
  ∀ (E : Finset (I × I)) (g : I → I → (C ≃ C)), (∀ e ∈ E, e.1 < e.2) →
    let fits := fun H => ∃ m, ∀ e ∈ E, ok H m e.1 e.2 (g e.1 e.2)
    ∀ D : Finset I, (∀ e ∈ E, e.1 ∈ D ∨ e.2 ∈ D) →
      (∃ H, fits H ∧ (∀ p ∈ H, p.1 ∈ D) ∧ H.card ≤ 3*D.card-2) ∧
      ((∃ x : I → C, ∀ e ∈ E, x e.2 ≠ g e.1 e.2 (x e.1)) ↔
        ∃ H, fits H ∧ (∀ p ∈ H, p.1 ∈ D) ∧ H.card ≤ 2*D.card ∧ ∃ y : I → C,
          (∀ i ∈ D, (i,y i) ∉ H) ∧
          ∀ e ∈ E, e.1 ∈ D → e.2 ∈ D → y e.2 ≠ g e.1 e.2 (y e.1))) := by
  intro n I C med ok E g hE fits D hD
  have hok : ∀ H m i j f, ok H m i j f ↔
      ((i, m i) ∈ H ∨ (j, f (m i)) ∈ H) ∧ ((i, f.symm (m j)) ∈ H ∨ (j, m j) ∈ H) :=
    fun H m i j f => PEqualNP.Outside.L_lib_2899.ok_iff H m i j f
  constructor
  · rcases D.eq_empty_or_nonempty with hD0 | ⟨d, hd⟩
    · refine ⟨∅, ⟨fun _ => (0 : Fin 3), fun e he => ?_⟩, by simp, by simp⟩
      have := hD e he
      simp [hD0] at this
    · let H : Finset (I × C) :=
        (D ×ˢ (Finset.univ : Finset (Fin 3))) \ {(d, (1 : Fin 3)), (d, (2 : Fin 3))}
      have hmem : ∀ (v : I) (c : Fin 3), (v, c) ∈ H ↔ v ∈ D ∧ (v = d → c = 0) := by
        intro v c
        have h3 : ∀ c : Fin 3, c = 0 ↔ c ≠ 1 ∧ c ≠ 2 := by decide
        simp only [H, Finset.mem_sdiff, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h3 c]
        tauto
      let m : I → C := fun v =>
        if v ∈ D then (0 : Fin 3)
        else if (v, d) ∈ E then (g v d).symm (0 : Fin 3) else g d v (0 : Fin 3)
      have h0 : ∀ v ∈ D, (v, m v) ∈ H := by
        intro v hv
        rw [hmem]
        exact ⟨hv, fun _ => if_pos hv⟩
      refine ⟨H, ⟨m, fun e he => ?_⟩, ?_, ?_⟩
      · rw [hok]
        obtain ⟨i, j⟩ := e
        dsimp only
        by_cases hi : i ∈ D
        · by_cases hj : j ∈ D
          · exact ⟨Or.inl (h0 i hi), Or.inr (h0 j hj)⟩
          · refine ⟨Or.inl (h0 i hi), Or.inl ?_⟩
            rw [hmem]
            refine ⟨hi, fun hid => ?_⟩
            subst hid
            have hjE : (j, i) ∉ E := fun h => lt_asymm (hE _ h) (hE _ he)
            have hmj : m j = g i j (0 : Fin 3) := by
              simp only [m, if_neg hj, if_neg hjE]
            rw [hmj]
            exact (g i j).symm_apply_apply _
        · have hj : j ∈ D := (hD _ he).resolve_left hi
          refine ⟨Or.inr ?_, Or.inr (h0 j hj)⟩
          rw [hmem]
          refine ⟨hj, fun hjd => ?_⟩
          subst hjd
          have hmi : m i = (g i j).symm (0 : Fin 3) := by
            simp only [m, if_neg hi, if_pos he]
          rw [hmi]
          exact (g i j).apply_symm_apply _
      · intro p hp
        exact ((hmem p.1 p.2).1 hp).1
      · have hsub : ({(d, (1 : Fin 3)), (d, (2 : Fin 3))} : Finset (I × Fin 3)) ⊆
            D ×ˢ (Finset.univ : Finset (Fin 3)) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [hd]
        have h2 : ({(d, (1 : Fin 3)), (d, (2 : Fin 3))} : Finset (I × Fin 3)).card = 2 := by
          rw [Finset.card_pair]
          simp
        have : H.card = D.card * 3 - 2 := by
          show (_ \ _ : Finset (I × Fin 3)).card = _
          rw [Finset.card_sdiff_of_subset hsub, h2, Finset.card_product, Finset.card_univ,
            Fintype.card_fin]
        omega
  · constructor
    · rintro ⟨x, hx⟩
      let H : Finset (I × C) :=
        (D ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun p => p.2 ≠ x p.1)
      have hmem : ∀ (v : I) (c : Fin 3), (v, c) ∈ H ↔ v ∈ D ∧ c ≠ x v := by
        intro v c
        simp [H]
      have n1 : ∀ c : Fin 3, c + 1 ≠ c := by decide
      let m : I → C := fun v => if v ∈ D then ((x v : Fin 3) + 1 : Fin 3) else x v
      have h0 : ∀ v ∈ D, (v, m v) ∈ H := by
        intro v hv
        rw [hmem]
        refine ⟨hv, ?_⟩
        simp only [m, if_pos hv]
        exact n1 _
      refine ⟨H, ⟨m, fun e he => ?_⟩, ?_, ?_, x, ?_, fun e he _ _ => hx e he⟩
      · rw [hok]
        have hxe := hx e he
        obtain ⟨i, j⟩ := e
        dsimp only at hxe ⊢
        by_cases hi : i ∈ D
        · by_cases hj : j ∈ D
          · exact ⟨Or.inl (h0 i hi), Or.inr (h0 j hj)⟩
          · refine ⟨Or.inl (h0 i hi), Or.inl ?_⟩
            rw [hmem]
            refine ⟨hi, fun h => hxe ?_⟩
            have hmj : m j = x j := if_neg hj
            rw [← h, hmj]
            exact ((g i j).apply_symm_apply _).symm
        · have hj : j ∈ D := (hD _ he).resolve_left hi
          refine ⟨Or.inr ?_, Or.inr (h0 j hj)⟩
          rw [hmem]
          have hmi : m i = x i := if_neg hi
          rw [hmi]
          exact ⟨hj, fun h => hxe h.symm⟩
      · intro p hp
        exact ((hmem p.1 p.2).1 hp).1
      · have hsub : D.image (fun v => (v, x v)) ⊆ D ×ˢ (Finset.univ : Finset (Fin 3)) := by
          intro p hp
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
          simp [hv]
        have hH : H ⊆ (D ×ˢ (Finset.univ : Finset (Fin 3))) \ D.image (fun v => (v, x v)) := by
          intro p hp
          obtain ⟨v, c⟩ := p
          have h := (hmem v c).1 hp
          refine Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨h.1, Finset.mem_univ _⟩, fun hc => ?_⟩
          obtain ⟨w, _, hw⟩ := Finset.mem_image.1 hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
          exact h.2 rfl
        have h1 := Finset.card_le_card hH
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective D
          (f := fun v => (v, x v)) (fun a b h => congrArg Prod.fst h),
          Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
        omega
      · intro i _ h
        exact ((hmem _ _).1 h).2 rfl
    · rintro ⟨H, ⟨m, hm⟩, hsupp, _, y, hy, hyE⟩
      refine ⟨fun v => if v ∈ D then y v else m v, fun e he => ?_⟩
      have h := (hok _ _ _ _ _).1 (hm e he)
      have hyEe := hyE e he
      obtain ⟨i, j⟩ := e
      dsimp only at h hyEe ⊢
      have out : ∀ v c, v ∉ D → (v, c) ∉ H := fun v c hv hc => hv (hsupp _ hc)
      by_cases hi : i ∈ D
      · by_cases hj : j ∈ D
        · rw [if_pos hi, if_pos hj]
          exact hyEe hi hj
        · rw [if_pos hi, if_neg hj]
          intro hc
          rcases h.2 with h2 | h2
          · rw [hc] at h2
            have hs : (g i j).symm (g i j (y i)) = y i := (g i j).symm_apply_apply _
            rw [hs] at h2
            exact hy i hi h2
          · exact out _ _ hj h2
      · have hj : j ∈ D := (hD _ he).resolve_left hi
        rw [if_neg hi, if_pos hj]
        intro hc
        rcases h.1 with h1 | h1
        · exact out _ _ hi h1
        · rw [← hc] at h1
          exact hy j hj h1
