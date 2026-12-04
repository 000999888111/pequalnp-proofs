import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_15313_aux

theorem nonzero_distinct_sum :
    ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → y ≠ x → x + y = 0 := by
  first
  | decide
  | intro x y
    fin_cases x <;> fin_cases y <;> decide

theorem triangle_sum (A B W sa sb sab : ZMod 3)
    (ha : A - W ≠ sa) (hb : B - W ≠ sb)
    (hab : B - A ≠ sab) (hs : sab = sb - sa) :
    A + B + W = sa + sb := by
  have hne : B - W - sb ≠ A - W - sa := by
    intro heq
    apply hab
    linear_combination heq - hs
  have hsum : (A - W - sa) + (B - W - sb) = 0 :=
    nonzero_distinct_sum (A - W - sa) (B - W - sb)
      (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb) hne
  have hthree : (3 : ZMod 3) = 0 := by decide
  have hzero : (3 : ZMod 3) * W = 0 := by
    rw [hthree, zero_mul]
  linear_combination hsum + hzero

end PEqualNP.Outside.L_lib_15313_aux

theorem PEqualNP.Outside.L_lib_15313 : (∀ (n : ℕ) (c : Fin n → ZMod 3) (a b w1 w2 : Fin n) (sa1 sb1 sa2 sb2 sab : ZMod 3),
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a + c b + c w1 = sa1 + sb1) ∧
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a - c w2 ≠ sa2 → c b - c w2 ≠ sb2 → sab = sb2 - sa2 →
    c w2 - c w1 = (sa2 + sb2) - (sa1 + sb1)) ∧
  (c a - c w1 ≠ sa1 → c b - c w1 ≠ sb1 → c b - c a ≠ sab → sab = sb1 - sa1 →
    c a - c w2 ≠ sa2 → c b - c w2 ≠ sb2 → sab = sb2 - sa2 →
    c w2 - c w1 ≠ (sa2 + sb2) - (sa1 + sb1) → False)) := by
  intro n c a b w1 w2 sa1 sb1 sa2 sb2 sab
  have first_sum :=
    PEqualNP.Outside.L_lib_15313_aux.triangle_sum (c a) (c b) (c w1) sa1 sb1 sab
  have propagate (ha1 : c a - c w1 ≠ sa1) (hb1 : c b - c w1 ≠ sb1)
      (hab : c b - c a ≠ sab) (hs1 : sab = sb1 - sa1)
      (ha2 : c a - c w2 ≠ sa2) (hb2 : c b - c w2 ≠ sb2)
      (hs2 : sab = sb2 - sa2) :
      c w2 - c w1 = (sa2 + sb2) - (sa1 + sb1) := by
    have h1 := first_sum ha1 hb1 hab hs1
    have h2 :=
      PEqualNP.Outside.L_lib_15313_aux.triangle_sum (c a) (c b) (c w2) sa2 sb2 sab
        ha2 hb2 hab hs2
    linear_combination h2 - h1
  refine ⟨first_sum, propagate, ?_⟩
  intro ha1 hb1 hab hs1 ha2 hb2 hs2 hne
  exact hne (propagate ha1 hb1 hab hs1 ha2 hb2 hs2)
