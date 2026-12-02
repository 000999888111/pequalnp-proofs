import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7332_aux

theorem teleIte {R : Type} [CommRing R] : ∀ (n : ℕ) (f g : Fin n → R),
    Finset.univ.sum (fun v : Fin n => (Finset.univ.prod (fun u : Fin n => if u < v then f u else 1))
      * (f v - g v) * (Finset.univ.prod (fun u : Fin n => if v < u then g u else 1)))
    = Finset.univ.prod f - Finset.univ.prod g := by
  intro n
  induction n with
  | zero => intro f g; simp
  | succ n ih =>
    intro f g
    have ih' := ih (fun i => f (Fin.castSucc i)) (fun i => g (Fin.castSucc i))
    have hl : ∀ i : Fin n, ¬ (Fin.last n < Fin.castSucc i) := fun i => not_lt.mpr (Fin.le_last _)
    simp only [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_lt_last, hl, lt_irrefl, if_true, if_false, mul_one,
      Finset.prod_const_one] at ih' ⊢
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ih']
    ring

theorem tele {R : Type} [CommRing R] (n : ℕ) (f g : Fin n → R) :
    Finset.univ.sum (fun v : Fin n => (Finset.univ.filter (fun u : Fin n => u < v)).prod f
      * (f v - g v) * (Finset.univ.filter (fun u : Fin n => v < u)).prod g)
    = Finset.univ.prod f - Finset.univ.prod g := by
  simp only [Finset.prod_filter]
  exact teleIte n f g

end PEqualNP.Outside.L_lib_7332_aux

theorem PEqualNP.Outside.L_lib_7332 : ∀ {R : Type} [CommRing R] (n m q : ℕ) (src tgt : Fin m → Fin n) (z : Fin m → R) (c : Fin n → R), let bal : Fin n → R := fun v => (Finset.univ.filter (fun e : Fin m => tgt e = v)).prod (fun e => z e) * (Finset.univ.filter (fun e : Fin m => src e = v)).prod (fun e => z e ^ q); 1 - Finset.univ.prod (fun v : Fin n => c v) = Finset.univ.sum (fun e : Fin m => (1 - z e ^ (q + 1)) * (Finset.univ.filter (fun e2 : Fin m => e < e2)).prod (fun e2 => z e2 ^ (q + 1))) + Finset.univ.sum (fun v : Fin n => (Finset.univ.filter (fun u : Fin n => u < v)).prod (fun u => bal u) * (bal v - c v) * (Finset.univ.filter (fun u : Fin n => v < u)).prod (fun u => c u)) := by
  intro R _ n m q src tgt z c bal
  have hbal : Finset.univ.prod bal = Finset.univ.prod (fun e => z e ^ (q + 1)) := by
    simp only [bal, Finset.prod_mul_distrib]
    rw [Finset.prod_fiberwise Finset.univ tgt (fun e => z e),
      Finset.prod_fiberwise Finset.univ src (fun e => z e ^ q), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    ring
  have h1 := PEqualNP.Outside.L_lib_7332_aux.tele m (fun _ => (1 : R)) (fun e => z e ^ (q + 1))
  have h2 := PEqualNP.Outside.L_lib_7332_aux.tele n bal c
  simp only [Finset.prod_const_one, one_mul] at h1
  rw [h1, h2, hbal]
  ring
