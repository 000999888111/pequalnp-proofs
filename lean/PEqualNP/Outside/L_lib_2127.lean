import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2127_aux

def Step (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) (u v : Fin 4) (a b : Int) : Prop :=
  (a = 0 ∧ b = bound u v) ∨
    ((u = 0 ∧ v = 1 ∧ a = 1 ∧ b = 0) ∨ (u = 1 ∧ v = 0 ∧ a = -1 ∧ b = 0) ∨
    (u = 2 ∧ v = 3 ∧ a = -1 ∧ b = hi) ∨ (u = 3 ∧ v = 2 ∧ a = 1 ∧ b = -lo))

def Cyc (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) (a b : Int) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
    ∃ (v : Nat → Fin 4) (s c : Nat → Int), v k = v 0 ∧
      (∀ i < k, Step bound lo hi (v i) (v (i+1)) (s i) (c i)) ∧
      a = (∑ i ∈ Finset.range k, s i) ∧ b = (∑ i ∈ Finset.range k, c i)

theorem stB (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) (u v : Fin 4) :
    Step bound lo hi u v 0 (bound u v) := Or.inl ⟨rfl, rfl⟩

theorem st01 (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) : Step bound lo hi 0 1 1 0 :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

theorem st10 (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) : Step bound lo hi 1 0 (-1) 0 :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem st23 (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) : Step bound lo hi 2 3 (-1) hi :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))

theorem st32 (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) : Step bound lo hi 3 2 1 (-lo) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))

theorem cyc1 {bound : Fin 4 → Fin 4 → Int} {lo hi : Int} {u0 : Fin 4} {s0 c0 a b : Int}
    (h0 : Step bound lo hi u0 u0 s0 c0) (ha : a = s0) (hb : b = c0) : Cyc bound lo hi a b := by
  refine ⟨1, le_refl _, by norm_num, fun _ => u0, fun _ => s0, fun _ => c0, rfl, ?_, ?_, ?_⟩
  · intro i _
    exact h0
  · simp [ha]
  · simp [hb]

theorem cyc2 {bound : Fin 4 → Fin 4 → Int} {lo hi : Int} {u0 u1 : Fin 4}
    {s0 s1 c0 c1 a b : Int}
    (h0 : Step bound lo hi u0 u1 s0 c0) (h1 : Step bound lo hi u1 u0 s1 c1)
    (ha : a = s0 + s1) (hb : b = c0 + c1) : Cyc bound lo hi a b := by
  refine ⟨2, by norm_num, by norm_num, fun i => [u0, u1, u0].getD i 0,
    fun i => [s0, s1].getD i 0, fun i => [c0, c1].getD i 0, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact h0
    · exact h1
  · simp [Finset.sum_range_succ, ha]
  · simp [Finset.sum_range_succ, hb]

theorem cyc3 {bound : Fin 4 → Fin 4 → Int} {lo hi : Int} {u0 u1 u2 : Fin 4}
    {s0 s1 s2 c0 c1 c2 a b : Int}
    (h0 : Step bound lo hi u0 u1 s0 c0) (h1 : Step bound lo hi u1 u2 s1 c1)
    (h2 : Step bound lo hi u2 u0 s2 c2)
    (ha : a = s0 + s1 + s2) (hb : b = c0 + c1 + c2) : Cyc bound lo hi a b := by
  refine ⟨3, by norm_num, by norm_num, fun i => [u0, u1, u2, u0].getD i 0,
    fun i => [s0, s1, s2].getD i 0, fun i => [c0, c1, c2].getD i 0, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  · simp [Finset.sum_range_succ, ha, add_assoc]
  · simp [Finset.sum_range_succ, hb, add_assoc]

theorem cyc4 {bound : Fin 4 → Fin 4 → Int} {lo hi : Int} {u0 u1 u2 u3 : Fin 4}
    {s0 s1 s2 s3 c0 c1 c2 c3 a b : Int}
    (h0 : Step bound lo hi u0 u1 s0 c0) (h1 : Step bound lo hi u1 u2 s1 c1)
    (h2 : Step bound lo hi u2 u3 s2 c2) (h3 : Step bound lo hi u3 u0 s3 c3)
    (ha : a = s0 + s1 + s2 + s3) (hb : b = c0 + c1 + c2 + c3) : Cyc bound lo hi a b := by
  refine ⟨4, by norm_num, le_refl _, fun i => [u0, u1, u2, u3, u0].getD i 0,
    fun i => [s0, s1, s2, s3].getD i 0, fun i => [c0, c1, c2, c3].getD i 0, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · simp [Finset.sum_range_succ, ha, add_assoc]
  · simp [Finset.sum_range_succ, hb, add_assoc]

theorem two_var (A1 A2 C1 C2 E1 E2 F1 F2 P1 P2 Q1 Q2 : Int)
    (h1 : A1 ≤ C1) (h2 : A1 ≤ C2) (h3 : A2 ≤ C1) (h4 : A2 ≤ C2)
    (h5 : E1 ≤ F1) (h6 : E1 ≤ F2) (h7 : E2 ≤ F1) (h8 : E2 ≤ F2)
    (h9 : 0 ≤ P1 + Q1) (h10 : 0 ≤ P1 + Q2) (h11 : 0 ≤ P2 + Q1) (h12 : 0 ≤ P2 + Q2)
    (g1 : A1 ≤ F1 + Q1) (g2 : A1 ≤ F1 + Q2) (g3 : A1 ≤ F2 + Q1) (g4 : A1 ≤ F2 + Q2)
    (g5 : A2 ≤ F1 + Q1) (g6 : A2 ≤ F1 + Q2) (g7 : A2 ≤ F2 + Q1) (g8 : A2 ≤ F2 + Q2)
    (f1 : E1 ≤ C1 + P1) (f2 : E1 ≤ C1 + P2) (f3 : E1 ≤ C2 + P1) (f4 : E1 ≤ C2 + P2)
    (f5 : E2 ≤ C1 + P1) (f6 : E2 ≤ C1 + P2) (f7 : E2 ≤ C2 + P1) (f8 : E2 ≤ C2 + P2) :
    ∃ y z : Int, A1 ≤ y ∧ A2 ≤ y ∧ y ≤ C1 ∧ y ≤ C2 ∧ E1 ≤ z ∧ E2 ≤ z ∧ z ≤ F1 ∧ z ≤ F2 ∧
      z - y ≤ P1 ∧ z - y ≤ P2 ∧ y - z ≤ Q1 ∧ y - z ≤ Q2 := by
  obtain ⟨y, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12⟩ :
      ∃ y : Int, A1 ≤ y ∧ A2 ≤ y ∧
      y ≤ C1 ∧ y ≤ C2 ∧ y ≤ F1 + Q1 ∧ y ≤ F1 + Q2 ∧ y ≤ F2 + Q1 ∧ y ≤ F2 + Q2 ∧
      E1 ≤ y + P1 ∧ E1 ≤ y + P2 ∧ E2 ≤ y + P1 ∧ E2 ≤ y + P2 := by
    refine ⟨max (max A1 A2) (max E1 E2 - min P1 P2), ?_⟩
    omega
  refine ⟨y, max (max E1 E2) (y - min Q1 Q2), ?_⟩
  omega

theorem fwd {bound : Fin 4 → Fin 4 → Int} {lo hi : Int} (x : Fin 4 → Int)
    (hx : (∀ u v, x v - x u ≤ bound u v) ∧
      lo ≤ x 1 - x 0 + x 3 - x 2 ∧ x 1 - x 0 + x 3 - x 2 ≤ hi)
    {a b : Int} (hc : Cyc bound lo hi a b) : 0 ≤ a * (x 1 - x 0) + b := by
  obtain ⟨k, -, -, v, s, c, hv, hst, ha, hb⟩ := hc
  have h : ∀ i ∈ Finset.range k, x (v (i+1)) - x (v i) ≤ s i * (x 1 - x 0) + c i := by
    intro i hi
    rcases hst i (Finset.mem_range.mp hi) with
      ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h1, h2]
      have := hx.1 (v i) (v (i+1))
      linarith
    · rw [h1, h2, h3, h4]
      linarith
    · rw [h1, h2, h3, h4]
      linarith
    · rw [h1, h2, h3, h4]
      linarith [hx.2.2]
    · rw [h1, h2, h3, h4]
      linarith [hx.2.1]
  have hs := Finset.sum_le_sum h
  have tel : ∑ i ∈ Finset.range k, (x (v (i+1)) - x (v i)) = x (v k) - x (v 0) :=
    Finset.sum_range_sub (fun i => x (v i)) k
  rw [tel, hv, sub_self, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  rw [ha, hb]
  linarith

set_option maxHeartbeats 4000000 in
theorem bwd (bound : Fin 4 → Fin 4 → Int) (lo hi : Int)
    (H0 : ∀ b : Int, Cyc bound lo hi 0 b → 0 ≤ b)
    (H : ∀ a b d e : Int, 0 < a → d < 0 → Cyc bound lo hi a b → Cyc bound lo hi d e →
      -(b / a) ≤ e / (-d)) :
    ∃ x : Fin 4 → Int, (∀ u v, x v - x u ≤ bound u v) ∧
      lo ≤ x 1 - x 0 + x 3 - x 2 ∧ x 1 - x 0 + x 3 - x 2 ≤ hi := by
  have H' : ∀ a b d e : Int, 0 < a → 0 < d → Cyc bound lo hi a b → Cyc bound lo hi (-d) e →
      -(b / a) ≤ e / d := by
    intro a b d e ha hd h1 h2
    have := H a b (-d) e ha (by omega) h1 h2
    rwa [neg_neg] at this
  have z0 : 0 ≤ bound 0 0 := H0 _ (cyc1 (stB bound lo hi 0 0) (by norm_num) (by ring))
  have z1 : 0 ≤ bound 1 1 := H0 _ (cyc1 (stB bound lo hi 1 1) (by norm_num) (by ring))
  have z2 : 0 ≤ bound 2 2 := H0 _ (cyc1 (stB bound lo hi 2 2) (by norm_num) (by ring))
  have z3 : 0 ≤ bound 3 3 := H0 _ (cyc1 (stB bound lo hi 3 3) (by norm_num) (by ring))
  have z4 : 0 ≤ bound 0 2 + bound 2 0 := H0 _ (cyc2 (stB bound lo hi 0 2) (stB bound lo hi 2 0) (by norm_num) (by ring))
  have z5 : 0 ≤ bound 1 2 + bound 2 1 := H0 _ (cyc2 (stB bound lo hi 1 2) (stB bound lo hi 2 1) (by norm_num) (by ring))
  have z6 : 0 ≤ bound 0 3 + bound 3 0 := H0 _ (cyc2 (stB bound lo hi 0 3) (stB bound lo hi 3 0) (by norm_num) (by ring))
  have z7 : 0 ≤ bound 1 3 + bound 3 1 := H0 _ (cyc2 (stB bound lo hi 1 3) (stB bound lo hi 3 1) (by norm_num) (by ring))
  have z8 : 0 ≤ bound 2 3 + bound 3 2 := H0 _ (cyc2 (stB bound lo hi 2 3) (stB bound lo hi 3 2) (by norm_num) (by ring))
  have z9 : 0 ≤ hi - lo := H0 _ (cyc2 (st23 bound lo hi) (st32 bound lo hi) (by norm_num) (by ring))
  have z10 : 0 ≤ bound 0 3 + bound 3 2 + bound 2 0 := H0 _ (cyc3 (stB bound lo hi 0 3) (stB bound lo hi 3 2) (stB bound lo hi 2 0) (by norm_num) (by ring))
  have z11 : 0 ≤ bound 0 3 - lo + bound 2 1 := H0 _ (cyc4 (st10 bound lo hi) (stB bound lo hi 0 3) (st32 bound lo hi) (stB bound lo hi 2 1) (by norm_num) (by ring))
  have z12 : 0 ≤ bound 1 3 + bound 3 2 + bound 2 1 := H0 _ (cyc3 (stB bound lo hi 1 3) (stB bound lo hi 3 2) (stB bound lo hi 2 1) (by norm_num) (by ring))
  have z13 : 0 ≤ bound 0 2 + bound 2 3 + bound 3 0 := H0 _ (cyc3 (stB bound lo hi 0 2) (stB bound lo hi 2 3) (stB bound lo hi 3 0) (by norm_num) (by ring))
  have z14 : 0 ≤ bound 1 2 + hi + bound 3 0 := H0 _ (cyc4 (st01 bound lo hi) (stB bound lo hi 1 2) (st23 bound lo hi) (stB bound lo hi 3 0) (by norm_num) (by ring))
  have z15 : 0 ≤ bound 1 2 + bound 2 3 + bound 3 1 := H0 _ (cyc3 (stB bound lo hi 1 2) (stB bound lo hi 2 3) (stB bound lo hi 3 1) (by norm_num) (by ring))
  have l0 : Cyc bound lo hi 1 (bound 1 0) := cyc2 (st01 bound lo hi) (stB bound lo hi 1 0) (by norm_num) (by ring)
  have l1 : Cyc bound lo hi 1 (bound 1 2 + bound 2 0) := cyc3 (st01 bound lo hi) (stB bound lo hi 1 2) (stB bound lo hi 2 0) (by norm_num) (by ring)
  have l2 : Cyc bound lo hi 1 (bound 1 3 + bound 3 0) := cyc3 (st01 bound lo hi) (stB bound lo hi 1 3) (stB bound lo hi 3 0) (by norm_num) (by ring)
  have l3 : Cyc bound lo hi 1 (bound 2 3 - lo) := cyc2 (stB bound lo hi 2 3) (st32 bound lo hi) (by norm_num) (by ring)
  have l4 : Cyc bound lo hi 1 (bound 0 3 - lo + bound 2 0) := cyc3 (stB bound lo hi 0 3) (st32 bound lo hi) (stB bound lo hi 2 0) (by norm_num) (by ring)
  have l5 : Cyc bound lo hi 1 (bound 1 3 + bound 3 2 + bound 2 0) := cyc4 (st01 bound lo hi) (stB bound lo hi 1 3) (stB bound lo hi 3 2) (stB bound lo hi 2 0) (by norm_num) (by ring)
  have l6 : Cyc bound lo hi 2 (bound 1 3 - lo + bound 2 0) := cyc4 (st01 bound lo hi) (stB bound lo hi 1 3) (st32 bound lo hi) (stB bound lo hi 2 0) (by norm_num) (by ring)
  have l7 : Cyc bound lo hi 1 (bound 1 3 - lo + bound 2 1) := cyc3 (stB bound lo hi 1 3) (st32 bound lo hi) (stB bound lo hi 2 1) (by norm_num) (by ring)
  have l8 : Cyc bound lo hi 1 (bound 1 2 + bound 2 3 + bound 3 0) := cyc4 (st01 bound lo hi) (stB bound lo hi 1 2) (stB bound lo hi 2 3) (stB bound lo hi 3 0) (by norm_num) (by ring)
  have u0 : Cyc bound lo hi (-1) (bound 0 1) := cyc2 (st10 bound lo hi) (stB bound lo hi 0 1) (by norm_num) (by ring)
  have u1 : Cyc bound lo hi (-1) (bound 0 2 + bound 2 1) := cyc3 (st10 bound lo hi) (stB bound lo hi 0 2) (stB bound lo hi 2 1) (by norm_num) (by ring)
  have u2 : Cyc bound lo hi (-1) (bound 0 3 + bound 3 1) := cyc3 (st10 bound lo hi) (stB bound lo hi 0 3) (stB bound lo hi 3 1) (by norm_num) (by ring)
  have u3 : Cyc bound lo hi (-1) (hi + bound 3 2) := cyc2 (st23 bound lo hi) (stB bound lo hi 3 2) (by norm_num) (by ring)
  have u4 : Cyc bound lo hi (-1) (bound 0 3 + bound 3 2 + bound 2 1) := cyc4 (st10 bound lo hi) (stB bound lo hi 0 3) (stB bound lo hi 3 2) (stB bound lo hi 2 1) (by norm_num) (by ring)
  have u5 : Cyc bound lo hi (-1) (bound 0 2 + hi + bound 3 0) := cyc3 (stB bound lo hi 0 2) (st23 bound lo hi) (stB bound lo hi 3 0) (by norm_num) (by ring)
  have u6 : Cyc bound lo hi (-1) (bound 0 2 + bound 2 3 + bound 3 1) := cyc4 (st10 bound lo hi) (stB bound lo hi 0 2) (stB bound lo hi 2 3) (stB bound lo hi 3 1) (by norm_num) (by ring)
  have u7 : Cyc bound lo hi (-2) (bound 0 2 + hi + bound 3 1) := cyc4 (st10 bound lo hi) (stB bound lo hi 0 2) (st23 bound lo hi) (stB bound lo hi 3 1) (by norm_num) (by ring)
  have u8 : Cyc bound lo hi (-1) (bound 1 2 + hi + bound 3 1) := cyc3 (stB bound lo hi 1 2) (st23 bound lo hi) (stB bound lo hi 3 1) (by norm_num) (by ring)
  obtain ⟨t, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ : ∃ t : Int, (-((bound 1 0) / 1)) ≤ t ∧ (-((bound 1 2 + bound 2 0) / 1)) ≤ t ∧ (-((bound 1 3 + bound 3 0) / 1)) ≤ t ∧ (-((bound 2 3 - lo) / 1)) ≤ t ∧ (-((bound 0 3 - lo + bound 2 0) / 1)) ≤ t ∧ (-((bound 1 3 + bound 3 2 + bound 2 0) / 1)) ≤ t ∧ (-((bound 1 3 - lo + bound 2 0) / 2)) ≤ t ∧ (-((bound 1 3 - lo + bound 2 1) / 1)) ≤ t ∧ (-((bound 1 2 + bound 2 3 + bound 3 0) / 1)) ≤ t ∧ t ≤ ((bound 0 1) / 1) ∧ t ≤ ((bound 0 2 + bound 2 1) / 1) ∧ t ≤ ((bound 0 3 + bound 3 1) / 1) ∧ t ≤ ((hi + bound 3 2) / 1) ∧ t ≤ ((bound 0 3 + bound 3 2 + bound 2 1) / 1) ∧ t ≤ ((bound 0 2 + hi + bound 3 0) / 1) ∧ t ≤ ((bound 0 2 + bound 2 3 + bound 3 1) / 1) ∧ t ≤ ((bound 0 2 + hi + bound 3 1) / 2) ∧ t ≤ ((bound 1 2 + hi + bound 3 1) / 1) := by
    refine ⟨(max (-((bound 1 0) / 1)) (max (-((bound 1 2 + bound 2 0) / 1)) (max (-((bound 1 3 + bound 3 0) / 1)) (max (-((bound 2 3 - lo) / 1)) (max (-((bound 0 3 - lo + bound 2 0) / 1)) (max (-((bound 1 3 + bound 3 2 + bound 2 0) / 1)) (max (-((bound 1 3 - lo + bound 2 0) / 2)) (max (-((bound 1 3 - lo + bound 2 1) / 1)) (-((bound 1 2 + bound 2 3 + bound 3 0) / 1)))))))))), ?_⟩
    refine ⟨by simp only [le_max_iff, le_refl, true_or], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, true_or, or_true], by simp only [le_max_iff, le_refl, or_true], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u0) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u0) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u0)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u1) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u1) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u1)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u2) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u2) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u2)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u3) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u3) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u3)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u4) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u4) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u4)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u5) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u5) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u5)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u6) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u6) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u6)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u7) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u7) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u7)))))))))
    · exact (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l0 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l1 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l2 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l3 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l4 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l5 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l6 u8) (max_le (H' _ _ _ _ (by norm_num) (by norm_num) l7 u8) (H' _ _ _ _ (by norm_num) (by norm_num) l8 u8)))))))))
  obtain ⟨y, z, hy1, hy2, hy3, hy4, hz1, hz2, hz3, hz4, hp1, hp2, hq1, hq2⟩ :=
    two_var (-(bound 2 0)) (t - bound 2 1) (bound 0 2) (t + bound 1 2)
      (-(bound 3 0)) (t - bound 3 1) (bound 0 3) (t + bound 1 3)
      (bound 2 3) (hi - t) (bound 3 2) (t - lo)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨![0, t, y, z], ?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> simp <;> omega
  · simp
    omega
  · simp
    omega

theorem main (bound : Fin 4 → Fin 4 → Int) (lo hi : Int) :
    (∃ x : Fin 4 → Int, (∀ u v, x v - x u ≤ bound u v) ∧
      lo ≤ x 1 - x 0 + x 3 - x 2 ∧ x 1 - x 0 + x 3 - x 2 ≤ hi) ↔
    (∀ b : Int, Cyc bound lo hi 0 b → 0 ≤ b) ∧
    ∀ a b d e : Int, 0 < a → d < 0 → Cyc bound lo hi a b → Cyc bound lo hi d e →
      -(b / a) ≤ e / (-d) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun b hb => ?_, fun a b d e ha hd h1 h2 => ?_⟩
    · have := fwd x hx hb
      simpa using this
    · have k1 := fwd x hx h1
      have k2 := fwd x hx h2
      have e1 : -(x 1 - x 0) ≤ b / a := (Int.le_ediv_iff_mul_le ha).mpr (by nlinarith)
      have e2 : x 1 - x 0 ≤ e / (-d) := (Int.le_ediv_iff_mul_le (by omega)).mpr (by nlinarith)
      linarith
  · rintro ⟨H0, H⟩
    exact bwd bound lo hi H0 H

end PEqualNP.Outside.L_lib_2127_aux

theorem PEqualNP.Outside.L_lib_2127 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (bound : Fin 4 → Fin 4 → Int) (lo hi : Int),
  let fits := fun (x : Fin 4 → Int) => (∀ u v, x v - x u ≤ bound u v) ∧
    lo ≤ x 1 - x 0 + x 3 - x 2 ∧ x 1 - x 0 + x 3 - x 2 ≤ hi
  let extra := fun (u v : Fin 4) (a b : Int) =>
    (u = 0 ∧ v = 1 ∧ a = 1 ∧ b = 0) ∨ (u = 1 ∧ v = 0 ∧ a = -1 ∧ b = 0) ∨
    (u = 2 ∧ v = 3 ∧ a = -1 ∧ b = hi) ∨ (u = 3 ∧ v = 2 ∧ a = 1 ∧ b = -lo)
  let cycle := fun (a b : Int) => ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
    ∃ (v : Nat → Fin 4) (s c : Nat → Int), v k = v 0 ∧
      (∀ i < k, (s i = 0 ∧ c i = bound (v i) (v (i+1))) ∨
        extra (v i) (v (i+1)) (s i) (c i)) ∧
      a = (∑ i ∈ Finset.range k, s i) ∧ b = (∑ i ∈ Finset.range k, c i)
  (∃ x : Fin 4 → Int, fits x) ↔
    (∀ b : Int, cycle 0 b → 0 ≤ b) ∧
    ∀ a b d e : Int, 0 < a → d < 0 → cycle a b → cycle d e →
      -(b / a) ≤ e / (-d)) := by
  intro bound lo hi
  exact PEqualNP.Outside.L_lib_2127_aux.main bound lo hi
