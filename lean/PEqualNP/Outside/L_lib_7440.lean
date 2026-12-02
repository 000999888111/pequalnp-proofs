import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7440_aux

open PEqualNP.UniformTemplate

private def T : List Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]

private theorem iterAdd (n r m : ℕ) (T : List Rule) (a b : ℕ) (s : List ℕ) :
    iter n r m T (a+b) s = iter n r m T b (iter n r m T a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
      rw [Nat.succ_add, iter, iter, ih]

private theorem iterFixed (n r m : ℕ) (T : List Rule) (s : List ℕ)
    (h : round n r m T s = s) (a : ℕ) :
    iter n r m T a s = s := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iter, h, ih]

private def stateAt (n r m t : ℕ) (T : List Rule) : List ℕ :=
  iter n r m T t (T.map fun _ => 0)

private def outputAt (n r m t : ℕ) (T : List Rule) : Bool :=
  getRel (stateAt n r m t T) T.length == 2^(n^r)-1

private theorem answerAt (n r m t : ℕ) (T : List Rule)
    (h : round n r m T (stateAt n r m t T) = stateAt n r m t T)
    (hle : t ≤ T.length * n^r) :
    answer n r m T = outputAt n r m t T := by
  unfold answer outputAt
  rw [show T.length * n^r = t + (T.length * n^r-t) by omega, iterAdd]
  change (getRel (iter n r m T _ (stateAt n r m t T)) T.length == _) = _
  rw [iterFixed n r m T _ h]

private def graphBound (n : ℕ) : ℕ := 2^(n*(n-1)/2)

private theorem rightToOf (r : ℕ) (T : List Rule)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∀ m : ℕ, m < graphBound n →
      answer n r m T = threeCol n m) :
    rightTo 4 r T = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro m hm
  have hk' := List.mem_range.mp hk
  exact beq_iff_eq.mpr (h (k+1) (by omega) (by omega) m (List.mem_range.mp hm))

private def detZero (n m : ℕ) : Prop :=
  (Matrix.of (fun u v : Fin n => if adj m u.val v.val then (1 : ZMod 2) else 0)).det = 0

private def fastCheck (n m t : ℕ) : Prop :=
  (round n 2 m T (stateAt n 2 m t T) = stateAt n 2 m t T) ∧ outputAt n 2 m t T = threeCol n m

private instance (n m t : ℕ) : Decidable (fastCheck n m t) := by
  unfold fastCheck
  try unfold detZero
  infer_instance

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check1_0 : ∀ j : Fin 1, fastCheck 1 (0+j.val) 5 := by decide +kernel

private theorem all1 (m : ℕ) (hm : m < graphBound 1) : fastCheck 1 m 5 := by
  change m < 1 at hm
  have h := check1_0 ⟨m-0,by omega⟩
  simpa only [show 0 + (m-0) = m by omega] using h

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check2_0 : ∀ j : Fin 2, fastCheck 2 (0+j.val) 5 := by decide +kernel

private theorem all2 (m : ℕ) (hm : m < graphBound 2) : fastCheck 2 m 5 := by
  change m < 2 at hm
  have h := check2_0 ⟨m-0,by omega⟩
  simpa only [show 0 + (m-0) = m by omega] using h

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check3_0 : ∀ j : Fin 8, fastCheck 3 (0+j.val) 5 := by decide +kernel

private theorem all3 (m : ℕ) (hm : m < graphBound 3) : fastCheck 3 m 5 := by
  change m < 8 at hm
  have h := check3_0 ⟨m-0,by omega⟩
  simpa only [show 0 + (m-0) = m by omega] using h

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_0 : ∀ j : Fin 4, fastCheck 4 (0+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_4 : ∀ j : Fin 4, fastCheck 4 (4+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_8 : ∀ j : Fin 4, fastCheck 4 (8+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_12 : ∀ j : Fin 4, fastCheck 4 (12+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_16 : ∀ j : Fin 4, fastCheck 4 (16+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_20 : ∀ j : Fin 4, fastCheck 4 (20+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_24 : ∀ j : Fin 4, fastCheck 4 (24+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_28 : ∀ j : Fin 4, fastCheck 4 (28+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_32 : ∀ j : Fin 4, fastCheck 4 (32+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_36 : ∀ j : Fin 4, fastCheck 4 (36+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_40 : ∀ j : Fin 4, fastCheck 4 (40+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_44 : ∀ j : Fin 4, fastCheck 4 (44+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_48 : ∀ j : Fin 4, fastCheck 4 (48+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_52 : ∀ j : Fin 4, fastCheck 4 (52+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_56 : ∀ j : Fin 4, fastCheck 4 (56+j.val) 5 := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
private theorem check4_60 : ∀ j : Fin 4, fastCheck 4 (60+j.val) 5 := by decide +kernel

private theorem all4 (m : ℕ) (hm : m < graphBound 4) : fastCheck 4 m 5 := by
  change m < 64 at hm
  by_cases hb0 : m < 4
  · have h := check4_0 ⟨m-0,by omega⟩
    simpa only [show 0 + (m-0) = m by omega] using h
  by_cases hb4 : m < 8
  · have h := check4_4 ⟨m-4,by omega⟩
    simpa only [show 4 + (m-4) = m by omega] using h
  by_cases hb8 : m < 12
  · have h := check4_8 ⟨m-8,by omega⟩
    simpa only [show 8 + (m-8) = m by omega] using h
  by_cases hb12 : m < 16
  · have h := check4_12 ⟨m-12,by omega⟩
    simpa only [show 12 + (m-12) = m by omega] using h
  by_cases hb16 : m < 20
  · have h := check4_16 ⟨m-16,by omega⟩
    simpa only [show 16 + (m-16) = m by omega] using h
  by_cases hb20 : m < 24
  · have h := check4_20 ⟨m-20,by omega⟩
    simpa only [show 20 + (m-20) = m by omega] using h
  by_cases hb24 : m < 28
  · have h := check4_24 ⟨m-24,by omega⟩
    simpa only [show 24 + (m-24) = m by omega] using h
  by_cases hb28 : m < 32
  · have h := check4_28 ⟨m-28,by omega⟩
    simpa only [show 28 + (m-28) = m by omega] using h
  by_cases hb32 : m < 36
  · have h := check4_32 ⟨m-32,by omega⟩
    simpa only [show 32 + (m-32) = m by omega] using h
  by_cases hb36 : m < 40
  · have h := check4_36 ⟨m-36,by omega⟩
    simpa only [show 36 + (m-36) = m by omega] using h
  by_cases hb40 : m < 44
  · have h := check4_40 ⟨m-40,by omega⟩
    simpa only [show 40 + (m-40) = m by omega] using h
  by_cases hb44 : m < 48
  · have h := check4_44 ⟨m-44,by omega⟩
    simpa only [show 44 + (m-44) = m by omega] using h
  by_cases hb48 : m < 52
  · have h := check4_48 ⟨m-48,by omega⟩
    simpa only [show 48 + (m-48) = m by omega] using h
  by_cases hb52 : m < 56
  · have h := check4_52 ⟨m-52,by omega⟩
    simpa only [show 52 + (m-52) = m by omega] using h
  by_cases hb56 : m < 60
  · have h := check4_56 ⟨m-56,by omega⟩
    simpa only [show 56 + (m-56) = m by omega] using h
  have h := check4_60 ⟨m-60,by omega⟩
  simpa only [show 60 + (m-60) = m by omega] using h

private theorem correct (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4)
    (m : ℕ) (hm : m < graphBound n) : answer n 2 m T = threeCol n m := by
  interval_cases n
  · obtain ⟨hf,hc⟩ := all1 m hm
    rwa [answerAt 1 2 m 5 T hf (by decide)]
  · obtain ⟨hf,hc⟩ := all2 m hm
    rwa [answerAt 2 2 m 5 T hf (by decide)]
  · obtain ⟨hf,hc⟩ := all3 m hm
    rwa [answerAt 3 2 m 5 T hf (by decide)]
  · obtain ⟨hf,hc⟩ := all4 m hm
    rwa [answerAt 4 2 m 5 T hf (by decide)]

end PEqualNP.Outside.L_lib_7440_aux

open PEqualNP.Outside.L_lib_7440_aux in
theorem PEqualNP.Outside.L_lib_7440 : let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 42, PEqualNP.UniformTemplate.Rule.prev 43, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 1 2, PEqualNP.UniformTemplate.Rule.or 8 3, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 6 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 5 2, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 7 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 5 3, PEqualNP.UniformTemplate.Rule.ex 1 26, PEqualNP.UniformTemplate.Rule.and 7 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 17 30, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 21 32, PEqualNP.UniformTemplate.Rule.and 17 33, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 21 25, PEqualNP.UniformTemplate.Rule.and 36 35, PEqualNP.UniformTemplate.Rule.and 17 37, PEqualNP.UniformTemplate.Rule.and 36 29, PEqualNP.UniformTemplate.Rule.and 17 39, PEqualNP.UniformTemplate.Rule.ex 1 40, PEqualNP.UniformTemplate.Rule.or 1 31, PEqualNP.UniformTemplate.Rule.or 2 34, PEqualNP.UniformTemplate.Rule.or 3 38, PEqualNP.UniformTemplate.Rule.or 4 41, PEqualNP.UniformTemplate.Rule.not 45]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.rightTo 4 2 T = true) := by
  dsimp only
  exact ⟨by decide +kernel, rightToOf 2 T correct⟩
