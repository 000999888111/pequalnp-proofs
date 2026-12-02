import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7414 : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) (p c : Fin n) (used : Fin n → Bool),
  used p = false →
  M p c = (1 : ZMod 2) →
  let M1 : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of (fun r j : Fin n =>
      if used r = false ∧ r ≠ p ∧ M r c = (1 : ZMod 2) then M r j + M p j else M r j)
  M1.det = M.det ∧
  M1 p c = (1 : ZMod 2) ∧
  (∀ r : Fin n, used r = false → r ≠ p → M1 r c = (0 : ZMod 2)) ∧
  (∀ j : Fin n, (∀ r : Fin n, used r = false → M r j = (0 : ZMod 2)) →
    ∀ r : Fin n, used r = false → M1 r j = (0 : ZMod 2)) := by
  intro n M p c used hp hc
  let R := Finset.univ.filter (fun r : Fin n => used r = false ∧ r ≠ p ∧ M r c = 1)
  let B (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of (fun r j => if r ∈ S then M r j + M p j else M r j)
  have hdet (S : Finset (Fin n)) (hpS : p ∉ S) : (B S).det = M.det := by
    induction S using Finset.induction_on with
    | empty =>
      have heq : B ∅ = M := by ext r j; simp [B]
      rw [heq]
    | insert r S hr ih =>
      have hpr : p ≠ r := fun h => hpS (Finset.mem_insert.mpr (Or.inl h))
      have hpOld : p ∉ S := fun h => hpS (Finset.mem_insert.mpr (Or.inr h))
      have heq : B (insert r S) = (B S).updateRow r ((B S) r + (B S) p) := by
        ext u j
        by_cases hu : u = r
        · subst u
          simp [B, hr, hpOld, Matrix.updateRow_self]
        · simp [B, hu, Matrix.updateRow_ne]
      rw [heq, Matrix.det_updateRow_add_self _ hpr.symm, ih hpOld]
  have hpR : p ∉ R := by simp [R]
  have hRows : (Matrix.of (fun r j : Fin n =>
        if used r = false ∧ r ≠ p ∧ M r c = (1 : ZMod 2) then M r j + M p j else M r j)) = B R := by
    ext r j
    simp [B, R]
  dsimp only
  rw [hRows]
  refine ⟨hdet R hpR, by simpa [B, hpR] using hc, ?_, ?_⟩
  · intro r hr hrp
    have choices : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases choices (M r c) with hzero | hone
    · simp [B, R, hzero]
    · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
      simp [B, R, hr, hrp, hone, hc, hsum]
  · intro j hz r hr
    simp [B, hz r hr, hz p hp]
