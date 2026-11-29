import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_125

theorem key (F : Type) [Field F] (x y p0 p1 q0 q1 r0 r1 s0 s1 : F)
    (E00 : x * p0 * q0 + y * r0 * s0 = 1) (E01 : x * p0 * q1 + y * r0 * s1 = 0)
    (E11 : x * p1 * q1 + y * r1 * s1 = 1) :
    x * y * (p0 * q0 * r1 * s1 - p0 * q1 * r1 * s0 - p1 * q0 * r0 * s1 + p1 * q1 * r0 * s0) = 1 := by
  linear_combination (x * p1 * q1 + y * r1 * s1) * E00 + E11 - (x * p1 * q0 + y * r1 * s0) * E01

theorem W (F : Type) [Field F] (x y u v p0 p1 q0 q1 r0 r1 s0 s1 : F)
    (E00 : x * p0 * q0 + y * r0 * s0 = 1) (E01 : x * p0 * q1 + y * r0 * s1 = 0)
    (E11 : x * p1 * q1 + y * r1 * s1 = 1)
    (Z00 : u * p0 * q0 + v * r0 * s0 = 0) (Z01 : u * p0 * q1 + v * r0 * s1 = 0)
    (Z10 : u * p1 * q0 + v * r1 * s0 = 0) (Z11 : u * p1 * q1 + v * r1 * s1 = 0) :
    u = 0 := by
  have hk := key F x y p0 p1 q0 q1 r0 r1 s0 s1 E00 E01 E11
  have hz : u * v * (p0 * q0 * r1 * s1 - p0 * q1 * r1 * s0 - p1 * q0 * r0 * s1 + p1 * q1 * r0 * s0) = 0 := by
    linear_combination (u * p1 * q1 + v * r1 * s1) * Z00 - (u * p1 * q0 + v * r1 * s0) * Z01
  have huv : u * v = 0 := by
    linear_combination x * y * hz - u * v * hk
  by_contra hu
  have hv : v = 0 := (mul_eq_zero.1 huv).resolve_left hu
  subst hv
  have h00 : p0 * q0 = 0 := by
    have h : u * (p0 * q0) = 0 := by linear_combination Z00
    exact (mul_eq_zero.1 h).resolve_left hu
  have h01 : p0 * q1 = 0 := by
    have h : u * (p0 * q1) = 0 := by linear_combination Z01
    exact (mul_eq_zero.1 h).resolve_left hu
  have h10 : p1 * q0 = 0 := by
    have h : u * (p1 * q0) = 0 := by linear_combination Z10
    exact (mul_eq_zero.1 h).resolve_left hu
  have h11 : p1 * q1 = 0 := by
    have h : u * (p1 * q1) = 0 := by linear_combination Z11
    exact (mul_eq_zero.1 h).resolve_left hu
  have h10' : (1 : F) = 0 := by
    linear_combination (-1 : F) * hk + x * y * r1 * s1 * h00 - x * y * r1 * s0 * h01
      - x * y * r0 * s1 * h10 + x * y * r0 * s0 * h11
  exact one_ne_zero h10'

theorem main (F : Type) [Field F] :
    ¬ PEqualNP.RiffleRank.RiffleRankLe 2 (PEqualNP.RiffleRank.pairId (Fin 2) F) := by
  rintro ⟨g, hg, hsum⟩
  have hg' : ∀ i, ∃ (A : Fin 2 → F) (C D : Fin 2 → Fin 2 → F),
      ∀ a b c d : Fin 2, g i a b c d = A a * C b c * D b d := hg
  choose A C D hACD using hg'
  have hs : ∀ a b c d : Fin 2, PEqualNP.RiffleRank.pairId (Fin 2) F a b c d =
      A 0 a * C 0 b c * D 0 b d + A 1 a * C 1 b c * D 1 b d := by
    intro a b c d
    rw [hsum a b c d, Fin.sum_univ_two, hACD, hACD]
  have e1 : ∀ c : Fin 2, PEqualNP.RiffleRank.pairId (Fin 2) F 1 1 c c = 1 := by
    intro c
    simp [PEqualNP.RiffleRank.pairId]
  have e2 : PEqualNP.RiffleRank.pairId (Fin 2) F 1 1 0 1 = 0 := by
    simp [PEqualNP.RiffleRank.pairId]
  have e3 : ∀ c d : Fin 2, PEqualNP.RiffleRank.pairId (Fin 2) F 0 1 c d = 0 := by
    intro c d
    simp [PEqualNP.RiffleRank.pairId]
  have e4 : PEqualNP.RiffleRank.pairId (Fin 2) F 0 0 0 0 = 1 := by
    simp [PEqualNP.RiffleRank.pairId]
  have hu : A 0 0 = 0 :=
    W F (A 0 1) (A 1 1) (A 0 0) (A 1 0) (C 0 1 0) (C 0 1 1) (D 0 1 0) (D 0 1 1)
      (C 1 1 0) (C 1 1 1) (D 1 1 0) (D 1 1 1)
      ((hs 1 1 0 0).symm.trans (e1 0)) ((hs 1 1 0 1).symm.trans e2)
      ((hs 1 1 1 1).symm.trans (e1 1))
      ((hs 0 1 0 0).symm.trans (e3 0 0)) ((hs 0 1 0 1).symm.trans (e3 0 1))
      ((hs 0 1 1 0).symm.trans (e3 1 0)) ((hs 0 1 1 1).symm.trans (e3 1 1))
  have hv : A 1 0 = 0 :=
    W F (A 1 1) (A 0 1) (A 1 0) (A 0 0) (C 1 1 0) (C 1 1 1) (D 1 1 0) (D 1 1 1)
      (C 0 1 0) (C 0 1 1) (D 0 1 0) (D 0 1 1)
      (by linear_combination (hs 1 1 0 0).symm.trans (e1 0))
      (by linear_combination (hs 1 1 0 1).symm.trans e2)
      (by linear_combination (hs 1 1 1 1).symm.trans (e1 1))
      (by linear_combination (hs 0 1 0 0).symm.trans (e3 0 0))
      (by linear_combination (hs 0 1 0 1).symm.trans (e3 0 1))
      (by linear_combination (hs 0 1 1 0).symm.trans (e3 1 0))
      (by linear_combination (hs 0 1 1 1).symm.trans (e3 1 1))
  have hfin := (hs 0 0 0 0).symm.trans e4
  rw [hu, hv] at hfin
  simp at hfin

end PEqualNP.Outside.L_gct_125

theorem PEqualNP.Outside.L_gct_125 : ∀ (F : Type) [Field F], ¬ PEqualNP.RiffleRank.RiffleRankLe 2 (PEqualNP.RiffleRank.pairId (Fin 2) F) :=
  PEqualNP.Outside.L_gct_125.main
