import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2898

def med3 (m a b c : Fin 3) : Fin 3 := if a = b ∨ a = c then a else if b = c then b else m

lemma med3_map (f : Fin 3 ≃ Fin 3) (m a b c : Fin 3) :
    med3 (f m) (f a) (f b) (f c) = f (med3 m a b c) := by
  unfold med3
  simp only [f.injective.eq_iff]
  split_ifs <;> rfl

lemma closed_id : ∀ s t a b c x y z : Fin 3,
    (x ≠ a ∨ (a = s ∧ x = s) ∨ (a = t ∧ x = t)) →
    (y ≠ b ∨ (b = s ∧ y = s) ∨ (b = t ∧ y = t)) →
    (z ≠ c ∨ (c = s ∧ z = s) ∨ (c = t ∧ z = t)) →
    (med3 t x y z ≠ med3 s a b c ∨ (med3 s a b c = s ∧ med3 t x y z = s) ∨
      (med3 s a b c = t ∧ med3 t x y z = t)) := by
  decide

lemma fin_facts : ∀ s t : Fin 3, s + 1 ≠ s ∧ s ≠ s + 1 ∧ s ≠ s + 2 ∧ s + 2 ≠ s ∧
    med3 s s (s + 1) (s + 2) = s ∧ med3 t (s + 1) s s = s ∧
    med3 s (t + 1) t t = t ∧ med3 t t (t + 1) (t + 2) = t := by
  decide

lemma forced (T : Fin 3 → Fin 3 → Prop) (s t : Fin 3)
    (h1 : ∀ a b, b ≠ a → T a b)
    (h3 : ∀ a b c x y z, T a x → T b y → T c z → T (med3 s a b c) (med3 t x y z)) :
    T s s ∧ T t t := by
  obtain ⟨d1, d2, d3, -, e1, e2, -, -⟩ := fin_facts s t
  obtain ⟨d1', d2', -, d4', -, -, e3, e4⟩ := fin_facts t t
  constructor
  · have := h3 s (s + 1) (s + 2) (s + 1) s s (h1 _ _ d1) (h1 _ _ d2) (h1 _ _ d3)
    rwa [e1, e2] at this
  · have := h3 (t + 1) t t t (t + 1) (t + 2) (h1 _ _ d2') (h1 _ _ d1') (h1 _ _ d4')
    have e3' : med3 s (t + 1) t t = t := (fin_facts s t).2.2.2.2.2.2.1
    rwa [e3', e4] at this

lemma edge (P Q : Fin 3 → Prop) (s t : Fin 3) (f : Fin 3 ≃ Fin 3) :
    (∃ T : Fin 3 → Fin 3 → Prop, (∀ a b, b ≠ f a → T a b) ∧
      (∀ a, T a (f a) → P a ∨ Q (f a)) ∧
      ∀ a b c x y z, T a x → T b y → T c z → T (med3 s a b c) (med3 t x y z)) ↔
    ((P s ∨ Q (f s)) ∧ (P (f.symm t) ∨ Q t)) := by
  obtain ⟨t, rfl⟩ := f.surjective t
  simp only [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨T, h1, h2, h3⟩
    have hf := forced (fun a b => T a (f b)) s t
      (fun a b hab => h1 a (f b) (fun h => hab (f.injective h)))
      (fun a b c x y z hx hy hz => by
        have := h3 _ _ _ _ _ _ hx hy hz
        rwa [med3_map] at this)
    exact ⟨h2 s hf.1, h2 t hf.2⟩
  · rintro ⟨hs, ht⟩
    refine ⟨fun a b => b ≠ f a ∨ (a = s ∧ b = f s) ∨ (a = t ∧ b = f t),
      fun a b h => Or.inl h, ?_, ?_⟩
    · rintro a (h | ⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact absurd rfl h
      · exact hs
      · exact ht
    · have cv : ∀ a x, (f x ≠ f a ∨ (a = s ∧ f x = f s) ∨ (a = t ∧ f x = f t)) ↔
          (x ≠ a ∨ (a = s ∧ x = s) ∨ (a = t ∧ x = t)) := by
        intro a x; simp only [ne_eq, f.injective.eq_iff]
      intro a b c x y z hx hy hz
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      obtain ⟨z, rfl⟩ := f.surjective z
      show _ ∨ _ ∨ _
      rw [med3_map]
      exact (cv _ _).2 (closed_id s t a b c x y z ((cv _ _).1 hx) ((cv _ _).1 hy)
        ((cv _ _).1 hz))

end PEqualNP.Outside.L_lib_2898

open PEqualNP.Outside.L_lib_2898 in
theorem PEqualNP.Outside.L_lib_2898 : (∀ n : Nat, let I := Fin n
  let C := Fin 3
  let med := fun (m a b c : C) => if a = b ∨ a = c then a else if b = c then b else m
  let ok := fun (H : Finset (I × C)) (m : I → C) (i j : I) (f : C ≃ C) =>
    ∃ T : C → C → Prop, (∀ a b, b ≠ f a → T a b) ∧
      (∀ a, T a (f a) → (i,a) ∈ H ∨ (j,f a) ∈ H) ∧
      ∀ a b c x y z, T a x → T b y → T c z →
        T (med (m i) a b c) (med (m j) x y z)
  ∀ (E : Finset (I × I)) (g : I → I → (C ≃ C)), (∀ e ∈ E, e.1 < e.2) →
    let fits := fun H => ∃ m, ∀ e ∈ E, ok H m e.1 e.2 (g e.1 e.2)
    ∀ H, fits H ↔ ∀ i : I, (∃ a, (i,a) ∈ H) ∨ ∃ a : C,
      (∀ j, (i,j) ∈ E → (j,g i j a) ∈ H) ∧
      (∀ j, (j,i) ∈ E → (j,(g j i).symm a) ∈ H)) := by
  intro n I C med ok E g _ fits H
  have key : ∀ (m : Fin n → Fin 3) (i j : Fin n) (f : Fin 3 ≃ Fin 3), ok H m i j f ↔
      (((i, m i) ∈ H ∨ (j, f (m i)) ∈ H) ∧ ((i, f.symm (m j)) ∈ H ∨ (j, m j) ∈ H)) :=
    fun m i j f => edge (fun a => (i, a) ∈ H) (fun b => (j, b) ∈ H) (m i) (m j) f
  show (∃ m, ∀ e ∈ E, ok H m e.1 e.2 (g e.1 e.2)) ↔ _
  constructor
  · rintro ⟨m, hm⟩ i
    by_cases hi : ∃ a, (i, a) ∈ H
    · exact Or.inl hi
    · push_neg at hi
      refine Or.inr ⟨m i, fun j hj => ?_, fun j hj => ?_⟩
      · exact ((key m i j _).1 (hm (i, j) hj)).1.resolve_left (hi _)
      · exact ((key m j i _).1 (hm (j, i) hj)).2.resolve_right (hi _)
  · intro h
    have h' : ∀ i : Fin n, ∃ a : Fin 3, (i, a) ∈ H ∨
        ((∀ j, (i,j) ∈ E → (j,g i j a) ∈ H) ∧ (∀ j, (j,i) ∈ E → (j,(g j i).symm a) ∈ H)) := by
      intro i
      rcases h i with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨a, Or.inl ha⟩
      · exact ⟨a, Or.inr ha⟩
    choose m hm using h'
    refine ⟨m, ?_⟩
    rintro ⟨i, j⟩ he
    refine (key m i j _).2 ⟨?_, ?_⟩
    · rcases hm i with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (h1.1 j he)
    · rcases hm j with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (h1.2 i he)
