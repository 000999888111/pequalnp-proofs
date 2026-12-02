import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7357

def stp : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

theorem p1 : ∀ a b : Fin 3, stp b a = -stp a b := by decide

theorem p2 : ∀ c0 c1 c2 c3 : Fin 3, c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c0 →
    stp c0 c1 + stp c1 c2 + stp c2 c3 + stp c3 c0 = 0 := by decide

theorem podd : ∀ a b : Fin 3, a ≠ b → stp a b % 2 = 1 := by decide

theorem shift (m : ℕ) (f : ℕ → ℤ) (hf : ∀ i, f (i + m) = f i) :
    (Finset.range m).sum (fun i => f (i + 1)) = (Finset.range m).sum f := by
  have h1 := Finset.sum_range_succ f m
  have h2 := Finset.sum_range_succ' f m
  have h3 : f m = f 0 := by simpa using hf 0
  linarith

def D2 (w : ℕ × ℕ → ℕ × ℕ → ℤ) (m a b : ℕ) : ℤ :=
  (Finset.range m).sum (fun i => w (a, i) (b, i + 1) + w (b, i) (a, i + 1))

section
variable (m : ℕ) (w : ℕ × ℕ → ℕ × ℕ → ℤ) (hA : ∀ u v, w v u = -w u v)
  (hP : ∀ l i u, w (l, i + m) u = w (l, i) u)
include hA hP

theorem per2 (a : ℕ × ℕ) (l i : ℕ) : w a (l, i + m) = w a (l, i) := by
  rw [hA (l, i + m) a, hP, ← hA]

theorem sh (a b : ℕ) : (Finset.range m).sum (fun i => w (a, i + 1) (b, i + 2)) = (Finset.range m).sum (fun i => w (a, i) (b, i + 1)) :=
  shift m (fun i => w (a, i) (b, i + 1)) (fun i => by
    show w (a, i + m) (b, i + m + 1) = w (a, i) (b, i + 1)
    rw [show i + m + 1 = i + 1 + m by omega, hP, per2 m w hA hP])

theorem negsum (f g : ℕ → ℕ × ℕ) : (Finset.range m).sum (fun i => w (f i) (g i)) = -(Finset.range m).sum (fun i => w (g i) (f i)) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hA _ _)

theorem layerG (a b c : ℕ) :
    (Finset.range m).sum (fun i => w (a, i + 1) (b, i + 2) + w (b, i + 2) (c, i + 1) + w (c, i + 1) (b, i) + w (b, i) (a, i + 1))
      = D2 w m a b - D2 w m b c := by
  have e1 := sh m w hA hP a b
  have e2 := sh m w hA hP c b
  have e3 := negsum m w hA hP (fun i => (b, i + 2)) (fun i => (c, i + 1))
  have e4 := negsum m w hA hP (fun i => (c, i + 1)) (fun i => (b, i))
  simp only [Finset.sum_add_distrib, D2] at *
  linarith

theorem baseG :
    (Finset.range m).sum (fun i => w (0, i) (0, i + 1) + w (0, i + 1) (0, i + 2) + w (0, i + 2) (1, i + 1) + w (1, i + 1) (0, i))
      = 2 * (Finset.range m).sum (fun i => w (0, i) (0, i + 1)) - D2 w m 0 1 := by
  have e1 := sh m w hA hP 0 0
  have e2 := sh m w hA hP 1 0
  have e3 := negsum m w hA hP (fun i => (0, i + 2)) (fun i => (1, i + 1))
  have e4 := negsum m w hA hP (fun i => (1, i + 1)) (fun i => (0, i))
  simp only [Finset.sum_add_distrib, D2] at *
  linarith

theorem apexG (a b : ℕ) (A : ℕ × ℕ) :
    (Finset.range m).sum (fun i => w (a, i + 1) (b, i + 2) + w (b, i + 2) A + w A (b, i) + w (b, i) (a, i + 1))
      = D2 w m a b := by
  have e1 := sh m w hA hP a b
  have s1 : (Finset.range m).sum (fun i => w (b, i + 1) A) = (Finset.range m).sum (fun i => w (b, i) A) :=
    shift m (fun i => w (b, i) A) (fun i => hP b i A)
  have s2 : (Finset.range m).sum (fun i => w (b, i + 2) A) = (Finset.range m).sum (fun i => w (b, i + 1) A) :=
    shift m (fun i => w (b, i + 1) A) (fun i => by
      show w (b, i + m + 1) A = w (b, i + 1) A
      rw [show i + m + 1 = i + 1 + m by omega, hP])
  have e3 := negsum m w hA hP (fun _ => A) (fun i => (b, i))
  simp only [Finset.sum_add_distrib, D2] at *
  linarith

theorem tele (t : ℕ) :
    (Finset.range m).sum (fun i => w (0, i) (0, i + 1) + w (0, i + 1) (0, i + 2) + w (0, i + 2) (1, i + 1) + w (1, i + 1) (0, i))
    + (Finset.range t).sum (fun k => (Finset.range m).sum (fun i => w (k, i + 1) (k + 1, i + 2) + w (k + 1, i + 2) (k + 2, i + 1) + w (k + 2, i + 1) (k + 1, i) + w (k + 1, i) (k, i + 1)))
    + (Finset.range m).sum (fun i => w (t, i + 1) (t + 1, i + 2) + w (t + 1, i + 2) (t + 2, 0) + w (t + 2, 0) (t + 1, i) + w (t + 1, i) (t, i + 1))
    = 2 * (Finset.range m).sum (fun i => w (0, i) (0, i + 1)) := by
  rw [baseG m w hA hP, apexG m w hA hP t (t + 1) (t + 2, 0)]
  have hl : (Finset.range t).sum (fun k => (Finset.range m).sum (fun i => w (k, i + 1) (k + 1, i + 2) + w (k + 1, i + 2) (k + 2, i + 1) + w (k + 2, i + 1) (k + 1, i) + w (k + 1, i) (k, i + 1)))
      = D2 w m 0 1 - D2 w m t (t + 1) := by
    have h := Finset.sum_range_sub' (fun k => D2 w m k (k + 1)) t
    rw [← h]
    exact Finset.sum_congr rfl (fun k _ => layerG m w hA hP k (k + 1) (k + 2))
  rw [hl]
  ring

end

theorem p4 : ∀ (m t : ℕ), m % 2 = 1 → ¬ ∃ c : ℕ × ℕ → Fin 3, (∀ l i, c (l, i + m) = c (l, i)) ∧
    (∀ i, c (0, i) ≠ c (0, i + 1)) ∧
    (∀ k ≤ t, ∀ i, c (k, i) ≠ c (k + 1, i + 1) ∧ c (k, i + 1) ≠ c (k + 1, i)) ∧
    (∀ i, c (t + 1, i) ≠ c (t + 2, 0)) := by
  rintro m t hm ⟨c, hper, h2, h3, h4⟩
  have h := tele m (fun u v => stp (c u) (c v)) (fun u v => p1 _ _)
    (fun l i u => by show stp (c (l, i + m)) (c u) = stp (c (l, i)) (c u); rw [hper]) t
  have z1 : (Finset.range m).sum (fun i => stp (c (0, i)) (c (0, i + 1)) + stp (c (0, i + 1)) (c (0, i + 2)) + stp (c (0, i + 2)) (c (1, i + 1)) + stp (c (1, i + 1)) (c (0, i))) = 0 :=
    Finset.sum_eq_zero (fun i _ => p2 _ _ _ _ (h2 i) (h2 (i + 1)) ((h3 0 (Nat.zero_le _) (i + 1)).2)
      (Ne.symm (h3 0 (Nat.zero_le _) i).1))
  have z2 : (Finset.range t).sum (fun k => (Finset.range m).sum (fun i => stp (c (k, i + 1)) (c (k + 1, i + 2)) + stp (c (k + 1, i + 2)) (c (k + 2, i + 1)) + stp (c (k + 2, i + 1)) (c (k + 1, i)) + stp (c (k + 1, i)) (c (k, i + 1)))) = 0 :=
    Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (fun i _ => by
      have hk' : k < t := Finset.mem_range.1 hk
      exact p2 _ _ _ _ ((h3 k (by omega) (i + 1)).1) ((h3 (k + 1) (by omega) (i + 1)).2)
        (Ne.symm (h3 (k + 1) (by omega) i).1) (Ne.symm (h3 k (by omega) i).2)))
  have z3 : (Finset.range m).sum (fun i => stp (c (t, i + 1)) (c (t + 1, i + 2)) + stp (c (t + 1, i + 2)) (c (t + 2, 0)) + stp (c (t + 2, 0)) (c (t + 1, i)) + stp (c (t + 1, i)) (c (t, i + 1))) = 0 :=
    Finset.sum_eq_zero (fun i _ => p2 _ _ _ _ ((h3 t (le_refl _) (i + 1)).1) (h4 (i + 2))
      (Ne.symm (h4 i)) (Ne.symm (h3 t (le_refl _) i).2))
  rw [z1, z2, z3] at h
  have hs : (Finset.range m).sum (fun i => stp (c (0, i)) (c (0, i + 1))) = 0 := by linarith
  have hmod : ((Finset.range m).sum (fun i => stp (c (0, i)) (c (0, i + 1)))) % 2 = (m : ℤ) % 2 := by
    rw [Finset.sum_int_mod]
    rw [Finset.sum_congr rfl (fun i _ => podd _ _ (h2 i))]
    simp
  rw [hs] at hmod
  omega

end PEqualNP.Outside.L_lib_7357

theorem PEqualNP.Outside.L_lib_7357 :
  (let step : Fin 3 → Fin 3 → ℤ := fun a b => if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1; (∀ a b : Fin 3, step b a = -step a b) ∧ (∀ c0 c1 c2 c3 : Fin 3, c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c0 → step c0 c1 + step c1 c2 + step c2 c3 + step c3 c0 = 0) ∧ (∀ (m t : ℕ) (w : ℕ × ℕ → ℕ × ℕ → ℤ), (∀ u v, w v u = -w u v) → (∀ l i u, w (l, i + m) u = w (l, i) u) → let cyc4 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun a b c d => w a b + w b c + w c d + w d a; (Finset.range m).sum (fun i => cyc4 (0, i) (0, i + 1) (0, i + 2) (1, i + 1)) + (Finset.range t).sum (fun k => (Finset.range m).sum (fun i => cyc4 (k, i + 1) (k + 1, i + 2) (k + 2, i + 1) (k + 1, i))) + (Finset.range m).sum (fun i => cyc4 (t, i + 1) (t + 1, i + 2) (t + 2, 0) (t + 1, i)) = 2 * (Finset.range m).sum (fun i => w (0, i) (0, i + 1))) ∧ (∀ (m t : ℕ), m % 2 = 1 → ¬ ∃ c : ℕ × ℕ → Fin 3, (∀ l i, c (l, i + m) = c (l, i)) ∧ (∀ i, c (0, i) ≠ c (0, i + 1)) ∧ (∀ k ≤ t, ∀ i, c (k, i) ≠ c (k + 1, i + 1) ∧ c (k, i + 1) ≠ c (k + 1, i)) ∧ (∀ i, c (t + 1, i) ≠ c (t + 2, 0)))) :=
  ⟨PEqualNP.Outside.L_lib_7357.p1, PEqualNP.Outside.L_lib_7357.p2,
    fun m t w hA hP => PEqualNP.Outside.L_lib_7357.tele m w hA hP t, PEqualNP.Outside.L_lib_7357.p4⟩
