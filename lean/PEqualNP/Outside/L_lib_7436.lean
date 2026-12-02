import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7436_aux

open PEqualNP.UniformTemplate

def T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 50, PEqualNP.UniformTemplate.Rule.prev 51, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.prev 56, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 8, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 6 2, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 27 9, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.and 23 29, PEqualNP.UniformTemplate.Rule.and 21 5, PEqualNP.UniformTemplate.Rule.or 2 31, PEqualNP.UniformTemplate.Rule.or 32 30, PEqualNP.UniformTemplate.Rule.and 25 9, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.and 21 23, PEqualNP.UniformTemplate.Rule.and 37 8, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 39 36, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 33 41, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 40 43, PEqualNP.UniformTemplate.Rule.or 42 44, PEqualNP.UniformTemplate.Rule.ex 2 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.not 47, PEqualNP.UniformTemplate.Rule.and 17 48, PEqualNP.UniformTemplate.Rule.or 1 49, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.and 40 47, PEqualNP.UniformTemplate.Rule.and 5 40, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.or 4 55, PEqualNP.UniformTemplate.Rule.not 56]

theorem iter_add (n r m : Nat) (rules : List Rule) :
    ∀ (a b : Nat) (s : List Nat), iter n r m rules (a + b) s = iter n r m rules b (iter n r m rules a s) := by
  intro a
  induction a with
  | zero => intro b s; simp [iter]
  | succ a ih =>
    intro b s
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iter]
    exact ih b (round n r m rules s)

theorem iter_fix (n r m : Nat) (rules : List Rule) (s : List Nat) (h : round n r m rules s = s) :
    ∀ k, iter n r m rules k s = s := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter]; rw [h]; exact ih

def chkK (n m k : Nat) : Bool :=
  decide (k ≤ T.length * n ^ 3) &&
    (round n 3 m T (iter n 3 m T k (T.map fun _ => 0)) == iter n 3 m T k (T.map fun _ => 0)) &&
    ((getRel (iter n 3 m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ 3) - 1) == threeCol n m)

theorem answer_eqK (n m k : Nat) (h : chkK n m k = true) : answer n 3 m T = threeCol n m := by
  unfold chkK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hk, hfix⟩, hval⟩ := h
  have e : answer n 3 m T =
      (getRel (iter n 3 m T (T.length * n ^ 3) (T.map fun _ => 0)) T.length == 2 ^ (n ^ 3) - 1) := rfl
  have hlen : T.length * n ^ 3 = k + (T.length * n ^ 3 - k) := by omega
  rw [e, hlen, iter_add, iter_fix _ _ _ _ _ hfix]
  exact hval

def ks : List (List Nat) := [[2], [3, 5], [4, 6, 6, 7, 6, 7, 7, 7], [5, 7, 7, 8, 7, 8, 8, 8, 7, 8, 8, 9, 9, 9, 9, 9, 7, 8, 9, 9, 8, 9, 9, 9, 8, 8, 9, 9, 9, 9, 9, 11, 7, 9, 8, 9, 8, 9, 9, 9, 8, 9, 8, 9, 9, 9, 9, 11, 8, 9, 9, 9, 8, 9, 9, 11, 9, 9, 9, 11, 9, 11, 11, 17]]

def kOf (n m : Nat) : Nat := (ks.getD (n - 1) []).getD m 17

def okRange (n a b : Nat) : Bool := (List.range' a b).all (fun m => chkK n m (kOf n m))

theorem joinRange (n a b c e d : Nat) (h1 : okRange n a b = true) (h2 : okRange n e c = true)
    (he : a + b = e) (hd : b + c = d) : okRange n a d = true := by
  subst he hd
  unfold okRange at *
  rw [List.all_eq_true] at *
  intro m hm
  rw [List.mem_range'_1] at hm
  by_cases h : m < a + b
  · exact h1 m (List.mem_range'_1.mpr ⟨hm.1, h⟩)
  · exact h2 m (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem allRange (p : Nat → Bool) (N : Nat) (h : ∀ m, m < N → p m = true) : (List.range N).all p = true := by
  rw [List.all_eq_true]
  intro m hm
  exact h m (List.mem_range.mp hm)

theorem fin (n N : Nat) (h : okRange n 0 N = true) :
    (List.range N).all (fun m => answer n 3 m T == threeCol n m) = true := by
  apply allRange
  intro m hm
  unfold okRange at h
  rw [List.all_eq_true] at h
  rw [answer_eqK n m (kOf n m) (h m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))]
  exact beq_self_eq_true _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c0 : { _u : Unit // okRange 1 0 1 = true } := ⟨(), by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c1 : { _u : Unit // okRange 2 0 2 = true } := ⟨c0.1, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c2 : { _u : Unit // okRange 3 0 5 = true } := ⟨c1.1, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c3 : { _u : Unit // okRange 3 5 3 = true } := ⟨c2.1, by decide +kernel⟩

theorem j4 : okRange 3 0 8 = true := joinRange 3 0 5 3 5 8 c2.2 c3.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c4 : { _u : Unit // okRange 4 0 4 = true } := ⟨c3.1, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c5 : { _u : Unit // okRange 4 4 4 = true } := ⟨c4.1, by decide +kernel⟩

theorem j6 : okRange 4 0 8 = true := joinRange 4 0 4 4 4 8 c4.2 c5.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c6 : { _u : Unit // okRange 4 8 4 = true } := ⟨c5.1, by decide +kernel⟩

theorem j7 : okRange 4 0 12 = true := joinRange 4 0 8 4 8 12 j6 c6.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c7 : { _u : Unit // okRange 4 12 3 = true } := ⟨c6.1, by decide +kernel⟩

theorem j8 : okRange 4 0 15 = true := joinRange 4 0 12 3 12 15 j7 c7.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c8 : { _u : Unit // okRange 4 15 3 = true } := ⟨c7.1, by decide +kernel⟩

theorem j9 : okRange 4 0 18 = true := joinRange 4 0 15 3 15 18 j8 c8.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c9 : { _u : Unit // okRange 4 18 3 = true } := ⟨c8.1, by decide +kernel⟩

theorem j10 : okRange 4 0 21 = true := joinRange 4 0 18 3 18 21 j9 c9.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c10 : { _u : Unit // okRange 4 21 3 = true } := ⟨c9.1, by decide +kernel⟩

theorem j11 : okRange 4 0 24 = true := joinRange 4 0 21 3 21 24 j10 c10.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c11 : { _u : Unit // okRange 4 24 3 = true } := ⟨c10.1, by decide +kernel⟩

theorem j12 : okRange 4 0 27 = true := joinRange 4 0 24 3 24 27 j11 c11.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c12 : { _u : Unit // okRange 4 27 3 = true } := ⟨c11.1, by decide +kernel⟩

theorem j13 : okRange 4 0 30 = true := joinRange 4 0 27 3 27 30 j12 c12.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c13 : { _u : Unit // okRange 4 30 3 = true } := ⟨c12.1, by decide +kernel⟩

theorem j14 : okRange 4 0 33 = true := joinRange 4 0 30 3 30 33 j13 c13.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c14 : { _u : Unit // okRange 4 33 3 = true } := ⟨c13.1, by decide +kernel⟩

theorem j15 : okRange 4 0 36 = true := joinRange 4 0 33 3 33 36 j14 c14.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c15 : { _u : Unit // okRange 4 36 3 = true } := ⟨c14.1, by decide +kernel⟩

theorem j16 : okRange 4 0 39 = true := joinRange 4 0 36 3 36 39 j15 c15.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c16 : { _u : Unit // okRange 4 39 3 = true } := ⟨c15.1, by decide +kernel⟩

theorem j17 : okRange 4 0 42 = true := joinRange 4 0 39 3 39 42 j16 c16.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c17 : { _u : Unit // okRange 4 42 3 = true } := ⟨c16.1, by decide +kernel⟩

theorem j18 : okRange 4 0 45 = true := joinRange 4 0 42 3 42 45 j17 c17.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c18 : { _u : Unit // okRange 4 45 3 = true } := ⟨c17.1, by decide +kernel⟩

theorem j19 : okRange 4 0 48 = true := joinRange 4 0 45 3 45 48 j18 c18.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c19 : { _u : Unit // okRange 4 48 3 = true } := ⟨c18.1, by decide +kernel⟩

theorem j20 : okRange 4 0 51 = true := joinRange 4 0 48 3 48 51 j19 c19.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c20 : { _u : Unit // okRange 4 51 3 = true } := ⟨c19.1, by decide +kernel⟩

theorem j21 : okRange 4 0 54 = true := joinRange 4 0 51 3 51 54 j20 c20.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c21 : { _u : Unit // okRange 4 54 3 = true } := ⟨c20.1, by decide +kernel⟩

theorem j22 : okRange 4 0 57 = true := joinRange 4 0 54 3 54 57 j21 c21.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c22 : { _u : Unit // okRange 4 57 3 = true } := ⟨c21.1, by decide +kernel⟩

theorem j23 : okRange 4 0 60 = true := joinRange 4 0 57 3 57 60 j22 c22.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c23 : { _u : Unit // okRange 4 60 3 = true } := ⟨c22.1, by decide +kernel⟩

theorem j24 : okRange 4 0 63 = true := joinRange 4 0 60 3 60 63 j23 c23.2 rfl rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c24 : { _u : Unit // okRange 4 63 1 = true } := ⟨c23.1, by decide +kernel⟩

theorem j25 : okRange 4 0 64 = true := joinRange 4 0 63 1 63 64 j24 c24.2 rfl rfl

theorem rt : rightTo 4 3 T = true := by
  unfold rightTo
  apply allRange
  intro k hk
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact fin 1 1 c0.2
  · exact fin 2 2 c1.2
  · exact fin 3 8 j4
  · exact fin 4 64 j25

end PEqualNP.Outside.L_lib_7436_aux

theorem PEqualNP.Outside.L_lib_7436 : (let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 50, PEqualNP.UniformTemplate.Rule.prev 51, PEqualNP.UniformTemplate.Rule.prev 52, PEqualNP.UniformTemplate.Rule.prev 56, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 8, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 6 2, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 6 3, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.and 27 9, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.and 23 29, PEqualNP.UniformTemplate.Rule.and 21 5, PEqualNP.UniformTemplate.Rule.or 2 31, PEqualNP.UniformTemplate.Rule.or 32 30, PEqualNP.UniformTemplate.Rule.and 25 9, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.and 21 23, PEqualNP.UniformTemplate.Rule.and 37 8, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 39 36, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 33 41, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 40 43, PEqualNP.UniformTemplate.Rule.or 42 44, PEqualNP.UniformTemplate.Rule.ex 2 45, PEqualNP.UniformTemplate.Rule.ex 1 46, PEqualNP.UniformTemplate.Rule.not 47, PEqualNP.UniformTemplate.Rule.and 17 48, PEqualNP.UniformTemplate.Rule.or 1 49, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.and 40 47, PEqualNP.UniformTemplate.Rule.and 5 40, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.or 4 55, PEqualNP.UniformTemplate.Rule.not 56]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 4 3 T = true)) := by
  dsimp only
  exact ⟨by decide, PEqualNP.Outside.L_lib_7436_aux.rt⟩
