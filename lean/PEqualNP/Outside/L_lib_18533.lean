import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18533 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
let e3dot : ZMod 3 → ZMod 3 → ZMod 3 → ℤ := fun a b c =>
  u1 a * (u1 b * u1 c - 3 * u2 b * u2 c) - 3 * u2 a * (u1 b * u2 c + u2 b * u1 c);
(∀ cw ca cb : ZMod 3, ca ≠ cw → cb ≠ cw →
  (ca ≠ cb → e3dot cw ca cb = 8) ∧ (ca = cb → e3dot cw ca cb = -4)) ∧
(∀ (m : ℕ) (cw : ZMod 3) (pa pb : Fin m → ZMod 3),
  (∀ i : Fin m, pa i ≠ cw ∧ pb i ≠ cw) →
  let sSame : ℕ := (Finset.univ.filter (fun i : Fin m => pa i = pb i)).card;
  let sDiff : ℕ := (Finset.univ.filter (fun i : Fin m => pa i ≠ pb i)).card;
  let tot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun i => e3dot cw (pa i) (pb i));
  tot = 8 * (sDiff : ℤ) - 4 * (sSame : ℤ) ∧
  (0 < tot ↔ sSame < 2 * sDiff) ∧
  (tot = 0 ↔ sSame = 2 * sDiff))) := by
  intro u1 u2 e3dot
  have c1 : ∀ cw ca cb : ZMod 3, ca ≠ cw → cb ≠ cw →
      (ca ≠ cb → e3dot cw ca cb = 8) ∧ (ca = cb → e3dot cw ca cb = -4) := by
    simp only [e3dot, u1, u2]
    decide
  refine ⟨c1, ?_⟩
  intro m cw pa pb hp
  dsimp only
  have hterm : ∀ i, e3dot cw (pa i) (pb i) = if pa i = pb i then -4 else 8 := by
    intro i
    split_ifs with h
    · exact (c1 cw (pa i) (pb i) (hp i).1 (hp i).2).2 h
    · exact (c1 cw (pa i) (pb i) (hp i).1 (hp i).2).1 h
  have htot : (Finset.univ : Finset (Fin m)).sum (fun i => e3dot cw (pa i) (pb i))
      = 8 * ((Finset.univ.filter (fun i : Fin m => pa i ≠ pb i)).card : ℤ)
        - 4 * ((Finset.univ.filter (fun i : Fin m => pa i = pb i)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, ne_eq]
    ring
  refine ⟨htot, ?_, ?_⟩
  · rw [htot]
    constructor <;> intro h <;> omega
  · rw [htot]
    constructor <;> intro h <;> omega
