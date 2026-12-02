import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7319 : (let hammingWeight (v : Fin 4 → Bool) : ℕ := ((Finset.univ : Finset (Fin 4)).filter (fun i : Fin 4 => v i = true)).card
let mu (v : Fin 4 → Bool) : ℚ :=
  if hammingWeight v = 0 then (0 : ℚ)
  else if hammingWeight v = 1 then (3 : ℚ) / 32
  else if hammingWeight v = 2 then (2 : ℚ) / 32
  else if hammingWeight v = 3 then (1 : ℚ) / 32
  else (4 : ℚ) / 32
let walsh (S : Finset (Fin 4)) (v : Fin 4 → Bool) : ℚ :=
  Finset.prod S (fun k : Fin 4 => if v k = true then (-1 : ℚ) else (1 : ℚ))
let evalF2 (coeff : Finset (Fin 4) → ZMod 2) (v : Fin 4 → Bool) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun T : Finset (Fin 4) =>
    coeff T * Finset.prod T (fun j : Fin 4 => if v j = true then (1 : ZMod 2) else (0 : ZMod 2)))
(mu (fun _ : Fin 4 => false) = (0 : ℚ)) ∧
(∀ y : Fin 4 → Bool, (∃ a : Fin 4, y a = true) → (0 : ℚ) < mu y) ∧
(Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) mu = (1 : ℚ)) ∧
(∀ U : Finset (Fin 4), (U.card = 1 ∨ U.card = 2 ∨ U.card = 4) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh U z) = (0 : ℚ)) ∧
(∀ V : Finset (Fin 4), V.card = 3 →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh V z) = (-1 : ℚ) / 4) ∧
(∀ c : Finset (Fin 4) → ZMod 2,
  (∀ R : Finset (Fin 4), 3 < R.card → c R = (0 : ZMod 2)) →
  (∀ p : Fin 4 → Bool, (0 : ℚ) < mu p → evalF2 c p = (0 : ZMod 2)) →
  ∀ Q : Finset (Fin 4), c Q = (0 : ZMod 2)) ∧
(∀ nu : (Fin 4 → Bool) → ℚ,
  nu (fun _ : Fin 4 => false) = (0 : ℚ) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) nu = (1 : ℚ) →
  (∀ W : Finset (Fin 4), (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q : Fin 4 → Bool => nu q * walsh W q) = (0 : ℚ)) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun r : Fin 4 → Bool => nu r * walsh (Finset.univ : Finset (Fin 4)) r) = (-1 : ℚ))) := by
  intro hammingWeight mu walsh evalF2

  have ind : ∀ (P : Finset (Fin 4)) (T : Finset (Fin 4)),
      (Finset.prod T (fun j : Fin 4 => if (decide (j ∈ P)) = true then (1 : ZMod 2) else (0 : ZMod 2))) =
        if T ⊆ P then 1 else 0 := by
    decide
  refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · have h : ∀ y : Fin 4 → Bool, (∃ a : Fin 4, y a = true) → (0 : ℚ) < mu y := by decide +kernel
    exact h
  · have h : ∀ U : Finset (Fin 4), (U.card = 1 ∨ U.card = 2 ∨ U.card = 4) →
        Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh U z) = (0 : ℚ) := by
      decide +kernel
    exact h
  · have h : ∀ V : Finset (Fin 4), V.card = 3 →
        Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh V z) = (-1 : ℚ) / 4 := by
      decide +kernel
    exact h
  · intro c hc hz Q

    have hsum : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun p => evalF2 c p) = c Finset.univ := by
      have k : ∀ T : Finset (Fin 4), Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun p : Fin 4 → Bool =>
          Finset.prod T (fun j : Fin 4 => if p j = true then (1 : ZMod 2) else (0 : ZMod 2))) =
          if T = Finset.univ then 1 else 0 := by decide
      show Finset.sum _ (fun p => Finset.sum _ (fun T => c T * _)) = _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, k]
      simp
    have hpos : ∀ p : Fin 4 → Bool, p ≠ (fun _ => false) → (0 : ℚ) < mu p := by decide +kernel
    have hall : ∀ p : Fin 4 → Bool, evalF2 c p = 0 := by
      have hu : c Finset.univ = 0 := hc _ (by decide)
      have h0 : evalF2 c (fun _ => false) = 0 := by
        have e := hsum
        rw [hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin 4 => false))] at e
        rw [Finset.sum_eq_zero (fun p hp => hz p (hpos p (Finset.ne_of_mem_erase hp))), add_zero] at e
        exact e
      intro p
      by_cases hp : p = (fun _ => false)
      · rw [hp]; exact h0
      · exact hz p (hpos p hp)

    have kq : ∀ T Q : Finset (Fin 4), Finset.sum (Finset.univ.filter (fun P : Finset (Fin 4) => P ⊆ Q))
        (fun P => (if T ⊆ P then (1 : ZMod 2) else 0)) = if T = Q then 1 else 0 := by decide
    have inv : c Q = Finset.sum (Finset.univ.filter (fun P : Finset (Fin 4) => P ⊆ Q))
        (fun P => evalF2 c (fun j => decide (j ∈ P))) := by
      show _ = Finset.sum _ (fun P => Finset.sum _ (fun T => c T * _))
      simp_rw [ind]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, kq]
      simp
    rw [inv]
    exact Finset.sum_eq_zero (fun P _ => hall _)
  · intro nu h0 h1 hW
    have pr : ∀ x : Fin 4 → Bool, Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun S => walsh S x) =
        if x = (fun _ => false) then 16 else 0 := by decide +kernel
    have tot : Finset.sum (Finset.univ : Finset (Finset (Fin 4)))
        (fun S => Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh S q)) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, pr]
      simp [h0]
    have card3 : ∀ S : Finset (Fin 4), S ≠ ∅ → S ≠ Finset.univ → (S.card = 1 ∨ S.card = 2 ∨ S.card = 3) := by
      decide
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin 4))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (Finset.univ : Finset (Fin 4))⟩)]
      at tot
    rw [Finset.sum_eq_zero (fun S hS => hW S (card3 S (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hS))
      (Finset.ne_of_mem_erase hS))), add_zero] at tot
    have e0 : Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q => nu q * walsh ∅ q) = 1 := by
      simp [walsh, h1]
    rw [e0] at tot
    linarith
