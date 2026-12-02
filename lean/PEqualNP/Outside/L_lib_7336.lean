import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7336 : (∀ (n s : ℕ) (F : (Fin n → Bool) → Bool) (gate : ∀ i : Fin s, (Fin n → Bool) → (Fin i.val → Bool) → Bool) (C : (Fin n → Bool) → (Fin s → Bool) → Bool) (taux : (Fin n → Bool) → (Fin s → Bool) → (Fin n → Bool)) (taue : (Fin n → Bool) → (Fin s → Bool) → (Fin s → Bool)), let Fext : (Fin n → Bool) → (Fin s → Bool) → Prop := fun x e => F x = true ∧ ∀ i : Fin s, e i = gate i x (fun j : Fin i.val => e ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩); (∀ x y : Fin n → Bool, F x = true → F y = true → x = y) → (∀ (x : Fin n → Bool) (e : Fin s → Bool), Fext x e → C x e = false → Fext (taux x e) (taue x e) ∧ C (taux x e) (taue x e) = true) → (∀ (x y : Fin n → Bool) (ex ey : Fin s → Bool), Fext x ex → Fext y ey → x = y ∧ ex = ey) ∧ (∀ (x : Fin n → Bool) (e : Fin s → Bool), Fext x e → C x e = true)) := by
  intro n s F gate C taux taue
  dsimp only
  intro huniq hred
  have part1 : ∀ (x y : Fin n → Bool) (ex ey : Fin s → Bool),
      (F x = true ∧ ∀ i : Fin s, ex i = gate i x (fun j : Fin i.val => ex ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) →
      (F y = true ∧ ∀ i : Fin s, ey i = gate i y (fun j : Fin i.val => ey ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) →
      x = y ∧ ex = ey := by
    intro x y ex ey hx hy
    obtain ⟨hFx, hex⟩ := hx
    obtain ⟨hFy, hey⟩ := hy
    have hxy := huniq x y hFx hFy
    subst hxy
    refine ⟨rfl, ?_⟩
    have key : ∀ m : ℕ, ∀ i : Fin s, i.val = m → ex i = ey i := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        rw [hex i, hey i]
        congr 1
        funext j
        exact ih j.val (by have := j.isLt; omega) _ rfl
    funext i
    exact key i.val i rfl
  refine ⟨part1, ?_⟩
  intro x e hF
  by_contra hC
  have hC' : C x e = false := by simpa using hC
  obtain ⟨hF2, hC2⟩ := hred x e hF hC'
  obtain ⟨h1, h2⟩ := part1 _ _ _ _ hF2 hF
  rw [h1, h2] at hC2
  rw [hC2] at hC'
  simp at hC'
