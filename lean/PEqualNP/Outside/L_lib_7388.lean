import Mathlib

namespace PEqualNP.Outside.L_lib_7388_aux

private def eqSign (a b : Fin 3) : ℤ := if a = b then 1 else -1

private lemma fiveSigns : ∀ a b c d e : Fin 3,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
    eqSign e b + eqSign a c + eqSign b d + eqSign c e + eqSign d a = -1 := by
  decide +kernel

private def sign (c : ZMod 5 → Fin 3) (i : ZMod 5) : ℤ :=
  eqSign (c (i - 1)) (c (i + 1))

private lemma row (c : ZMod 5 → Fin 3) (h : ∀ i, c i ≠ c (i + 1)) :
    sign c 0 + sign c 1 + sign c 2 + sign c 3 + sign c 4 = -1 :=
  fiveSigns (c 0) (c 1) (c 2) (c 3) (c 4) (h 0) (h 1) (h 2) (h 3) (h 4)

end PEqualNP.Outside.L_lib_7388_aux

open PEqualNP.Outside.L_lib_7388_aux in
theorem PEqualNP.Outside.L_lib_7388 : ¬ (∃ (n : ℕ) (cs : Fin n → ZMod 5 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 5, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 5,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 5, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)) := by
  rintro ⟨n, cs, hn, proper, balanced, _⟩
  have hz (i : ZMod 5) : ∑ k : Fin n, sign (cs k) i = 0 := balanced i
  have hs : (∑ k : Fin n, (sign (cs k) 0 + sign (cs k) 1 + sign (cs k) 2 +
      sign (cs k) 3 + sign (cs k) 4)) = ∑ _k : Fin n, (-1 : ℤ) :=
    Finset.sum_congr rfl (fun k _ => row (cs k) (proper k))
  have hzero : (0 : ℤ) = -(n : ℤ) := by
    simpa [Finset.sum_add_distrib, hz, nsmul_eq_mul] using hs
  omega
