import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1719_aux

theorem rect {n m : ℕ} (A : Fin n → Fin m → Prop) (P P' : Fin n → ℕ) (Q Q' : Fin m → ℕ)
    (hA : ∀ x y, A x y ↔ (P x = Q y ∨ P' x = Q' y)) (x0 : Fin n) (hx0 : ∀ y, A x0 y)
    (y0 : Fin m) (hy0 : ∀ x, A x y0) (h00 : P x0 = Q y0) :
    ∀ x z y w, (∃ y, ¬ A x y) → (∃ y, ¬ A z y) → (∃ x, ¬ A x y) → (∃ x, ¬ A x w) →
      A x y → A z y → A z w → A x w := by
  have F1 : ∀ y, Q y = Q y0 ∨ Q' y = P' x0 := by
    intro y
    rcases (hA x0 y).1 (hx0 y) with h | h
    · exact Or.inl (h.symm.trans h00)
    · exact Or.inr h.symm
  have F2 : ∀ x, P x = Q y0 ∨ P' x = Q' y0 := fun x => (hA x y0).1 (hy0 x)
  have F3 : ∀ x, (∃ y, ¬ A x y) → P x = Q y0 → P' x ≠ P' x0 := by
    rintro x ⟨y1, hy1⟩ hPx hP'x
    rw [hA] at hy1
    rcases F1 y1 with h | h
    · exact hy1 (Or.inl (hPx.trans h.symm))
    · exact hy1 (Or.inr (hP'x.trans h.symm))
  have F4 : ∀ y, (∃ x, ¬ A x y) → Q y = Q y0 → Q' y ≠ Q' y0 := by
    rintro y ⟨x1, hx1⟩ hQy hQ'y
    rw [hA] at hx1
    rcases F2 x1 with h | h
    · exact hx1 (Or.inl (h.trans hQy.symm))
    · exact hx1 (Or.inr (h.trans hQ'y.symm))
  have T : ∀ x y, (∃ y, ¬ A x y) → (∃ x, ¬ A x y) → A x y → (P x = Q y0 ↔ Q y = Q y0) := by
    intro x y hx hy hxy
    rw [hA] at hxy
    constructor
    · intro hPx
      rcases hxy with h | h
      · rw [← h, hPx]
      · rcases F1 y with h1 | h1
        · exact h1
        · exact absurd (h.trans h1) (F3 x hx hPx)
    · intro hQy
      rcases hxy with h | h
      · rw [h, hQy]
      · rcases F2 x with h1 | h1
        · exact h1
        · exact absurd (h.symm.trans h1) (F4 y hy hQy)
  intro x z y w hx hz hy hw hxy hzy hzw
  have t1 := T x y hx hy hxy
  have t2 := T z y hz hy hzy
  have t3 := T z w hz hw hzw
  rw [hA] at hxy hzy hzw ⊢
  by_cases hPx : P x = Q y0
  · have hQw : Q w = Q y0 := t3.1 (t2.2 (t1.1 hPx))
    exact Or.inl (hPx.trans hQw.symm)
  · have hQy : Q y ≠ Q y0 := fun h => hPx (t1.2 h)
    have hPz : P z ≠ Q y0 := fun h => hQy (t2.1 h)
    have hQw : Q w ≠ Q y0 := fun h => hPz (t3.2 h)
    have a1 := (F2 x).resolve_left hPx
    have a2 := (F2 z).resolve_left hPz
    have a3 := (F1 y).resolve_left hQy
    have a4 := (F1 w).resolve_left hQw
    omega

theorem construct {n m : ℕ} (A : Fin n → Fin m → Prop)
    (hrect : ∀ x z y w, (∃ y, ¬ A x y) → (∃ y, ¬ A z y) → (∃ x, ¬ A x y) → (∃ x, ¬ A x w) →
      A x y → A z y → A z w → A x w) :
    ∃ L : Fin 2 → Fin n → ℕ, ∃ R : Fin 2 → Fin m → ℕ, ∀ x y, A x y ↔ ∃ i, L i x = R i y := by
  classical
  let row := fun x => ∃ y, ¬ A x y
  let col := fun y => ∃ x, ¬ A x y
  let N : Fin n → Finset (Fin m) := fun x => Finset.univ.filter (fun y => col y ∧ A x y)
  let e := Fintype.equivFin (Finset (Fin m))
  let code : Fin n → ℕ := fun x => 2 * (e (N x)).val + 2
  let L : Fin 2 → Fin n → ℕ := fun i x =>
    if i = 0 then (if row x then code x else 1) else (if row x then 0 else 1)
  let R : Fin 2 → Fin m → ℕ := fun i y => if i = 0 then
      (if col y then (if h : ∃ z, row z ∧ A z y then code (Classical.choose h) else 0) else 1)
    else (if col y then 1 else 0)
  refine ⟨L, R, fun x y => ?_⟩
  rw [Fin.exists_fin_two]
  have sameN : ∀ x z y, row x → row z → col y → A x y → A z y → N x = N z := by
    intro x z y hx hz hy hxy hzy
    ext w
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hxw⟩
      exact ⟨hw, hrect z x y w hz hx hy hw hzy hxy hxw⟩
    · rintro ⟨hw, hzw⟩
      exact ⟨hw, hrect x z y w hx hz hy hw hxy hzy hzw⟩
  by_cases hx : row x
  · by_cases hy : col y
    · have hL0 : L 0 x = code x := by simp [L, hx]
      have hL1 : L 1 x = 0 := by simp [L, hx]
      have hR1 : R 1 y = 1 := by simp [R, hy]
      rw [hL0, hL1, hR1]
      constructor
      · intro hxy
        left
        have h : ∃ z, row z ∧ A z y := ⟨x, hx, hxy⟩
        have hR0 : R 0 y = code (Classical.choose h) := by simp [R, hy, h]
        rw [hR0]
        obtain ⟨hz1, hz2⟩ := Classical.choose_spec h
        simp only [code]
        rw [sameN x (Classical.choose h) y hx hz1 hy hxy hz2]
      · rintro (h0 | h0)
        · by_cases h : ∃ z, row z ∧ A z y
          · have hR0 : R 0 y = code (Classical.choose h) := by simp [R, hy, h]
            rw [hR0] at h0
            obtain ⟨hz1, hz2⟩ := Classical.choose_spec h
            have hN : N x = N (Classical.choose h) := by
              have : (e (N x)).val = (e (N (Classical.choose h))).val := by
                simp only [code] at h0
                omega
              exact e.injective (Fin.ext this)
            have hmem : y ∈ N (Classical.choose h) := by simp [N, hy, hz2]
            rw [← hN] at hmem
            simp only [N, Finset.mem_filter] at hmem
            exact hmem.2.2
          · have hR0 : R 0 y = 0 := by simp [R, hy, h]
            rw [hR0] at h0
            simp only [code] at h0
            omega
        · omega
    · have hAy : A x y := by
        by_contra hc
        exact hy ⟨x, hc⟩
      have hL1 : L 1 x = 0 := by simp [L, hx]
      have hR1 : R 1 y = 0 := by simp [R, hy]
      exact ⟨fun _ => Or.inr (hL1.trans hR1.symm), fun _ => hAy⟩
  · have hAx : A x y := by
      by_contra hc
      exact hx ⟨y, hc⟩
    refine ⟨fun _ => ?_, fun _ => hAx⟩
    by_cases hy : col y
    · right
      simp [L, R, hx, hy]
    · left
      simp [L, R, hx, hy]

end PEqualNP.Outside.L_lib_1719_aux

theorem PEqualNP.Outside.L_lib_1719 : (∀ (n m : Nat) (A : Fin n → Fin m → Prop),
  (∃ x, ∀ y, A x y) → (∃ y, ∀ x, A x y) →
  let row := fun x => ∃ y, ¬ A x y
  let col := fun y => ∃ x, ¬ A x y
  (∃ L : Fin 2 → Fin n → Nat, ∃ R : Fin 2 → Fin m → Nat,
    ∀ x y, A x y ↔ ∃ i, L i x = R i y) ↔
    ∀ x z y w, row x → row z → col y → col w →
      A x y → A z y → A z w → A x w) := by
  intro n m A hx0 hy0 row col
  obtain ⟨x0, hx0⟩ := hx0
  obtain ⟨y0, hy0⟩ := hy0
  constructor
  · rintro ⟨L, R, hLR⟩
    have hA2 : ∀ x y, A x y ↔ (L 0 x = R 0 y ∨ L 1 x = R 1 y) := fun x y => (hLR x y).trans Fin.exists_fin_two
    rcases (hA2 x0 y0).1 (hx0 y0) with h | h
    · exact PEqualNP.Outside.L_lib_1719_aux.rect A (L 0) (L 1) (R 0) (R 1) hA2 x0 hx0 y0 hy0 h
    · exact PEqualNP.Outside.L_lib_1719_aux.rect A (L 1) (L 0) (R 1) (R 0) (fun x y => (hA2 x y).trans or_comm) x0 hx0 y0 hy0 h
  · intro hrect
    exact PEqualNP.Outside.L_lib_1719_aux.construct A hrect
