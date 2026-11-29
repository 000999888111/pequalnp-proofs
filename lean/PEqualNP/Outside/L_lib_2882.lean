import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2882_aux

structure Dat (n p q k r : ℕ) where
  G : SimpleGraph (Fin n)
  side : Fin n → Bool
  tip : Fin (p+1) → Fin n
  u : Fin q → Fin (p+1)
  v : Fin q → Fin (p+1)
  A : Fin q → Finset ℤ
  fee : Fin q → ℤ → ℕ
  port : Fin (k+1) → Fin (p+1)
  bit : Fin (k+1) → Bool
  seed : Fin r → Fin (p+1)

def bv (b : Bool) : ℤ := if b then 1 else 0

def Dat.link {n p q k r : ℕ} (d : Dat n p q k r) (i j : Fin (p+1)) : Prop :=
  d.G.dist (d.tip i) (d.tip j) < 6 ∨ ∃ e, ((d.u e = i ∧ d.v e = j) ∨ (d.u e = j ∧ d.v e = i)) ∧
    ∀ x ∈ d.A e, ∀ y ∈ d.A e, x % 2 = y % 2

def Dat.trace {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (z : Fin (k+1) → ℤ)
    (c : ℕ) : Prop :=
  ∃ (h : Fin (p+1) → ℤ) (H : Fin n → ℤ) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    h (d.port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : ℤ)) ∧
    (∀ a b, d.G.Adj a b → |H a - H b| = 1) ∧ (∀ i, H (d.tip i) = 6 * h i) ∧
    (∀ a, h (d.port a) = 2 * z a + (if d.bit a then 1 else 0)) ∧
    (∀ b, h (d.seed b) % 2 = (if g b then 1 else 0)) ∧
    (∀ e, mid e ≠ f (d.tip (d.u e)) ∧ mid e ≠ f (d.tip (d.v e)) ∧
      h (d.v e) - h (d.u e) ∈ d.A e) ∧
    c = ∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e))

def Dat.hsys {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (z : Fin (k+1) → ℤ)
    (h : Fin (p+1) → ℤ) : Prop :=
  h (d.port 0) = 0 ∧ (∀ a, h (d.port a) = 2 * z a + bv (d.bit a)) ∧
  (∀ b, h (d.seed b) % 2 = bv (g b)) ∧ (∀ e, h (d.v e) - h (d.u e) ∈ d.A e) ∧
  ∀ i j, 6 * (h j - h i) ≤ (d.G.dist (d.tip i) (d.tip j) : ℤ)

theorem walk_parity {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) {x y : Fin n} (w : G.Walk x y) :
    (w.length % 2 = 0 ↔ side x = side y) := by
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have h := hside _ _ hadj
    rw [SimpleGraph.Walk.length_cons]
    have hmod : (w.length + 1) % 2 = 0 ↔ ¬ (w.length % 2 = 0) := by omega
    rw [hmod, ih]
    revert h
    cases side u <;> cases side v <;> cases side z <;> simp

theorem dist_parity {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hconn : G.Connected) (hside : ∀ a b, G.Adj a b → side a ≠ side b) (x y : Fin n) :
    (G.dist x y % 2 = 0 ↔ side x = side y) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  rw [← hw]
  exact walk_parity G side hside w

theorem g1_lip_walk {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
    (hH : ∀ a b, G.Adj a b → |H a - H b| = 1) {x y : Fin n} (w : G.Walk x y) :
    H y - H x ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have h := abs_le.mp (le_of_eq (hH _ _ hadj))
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

theorem lip_dist {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (H : Fin n → ℤ)
    (hH : ∀ a b, G.Adj a b → |H a - H b| = 1) (x y : Fin n) :
    H y - H x ≤ (G.dist x y : ℤ) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  rw [← hw]
  exact g1_lip_walk G H hH w

theorem mcshane {n p : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hconn : G.Connected) (hside : ∀ a b, G.Adj a b → side a ≠ side b)
    (tip : Fin (p+1) → Fin n) (htip : ∀ i, side (tip i) = false) (h : Fin (p+1) → ℤ)
    (hh : ∀ i j, 6 * (h j - h i) ≤ (G.dist (tip i) (tip j) : ℤ)) :
    ∃ H : Fin n → ℤ, (∀ a b, G.Adj a b → |H a - H b| = 1) ∧ (∀ i, H (tip i) = 6 * h i) := by
  classical
  let F : Fin n → Fin (p+1) → ℤ := fun a i => 6 * h i + (G.dist (tip i) a : ℤ)
  let H : Fin n → ℤ := fun a => Finset.univ.inf' Finset.univ_nonempty (F a)
  have hle : ∀ a i, H a ≤ F a i := fun a i => Finset.inf'_le _ (Finset.mem_univ i)
  have hatt : ∀ a, ∃ i, H a = F a i := by
    intro a
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (F a)
    exact ⟨i, hi⟩
  have hpar : ∀ a i, F a i % 2 = bv (side a) := by
    intro a i
    have hd := dist_parity G side hconn hside (tip i) a
    rw [htip i] at hd
    show (6 * h i + (G.dist (tip i) a : ℤ)) % 2 = bv (side a)
    generalize G.dist (tip i) a = m at hd ⊢
    rcases Bool.eq_false_or_eq_true (side a) with hs | hs
    · rw [hs] at hd ⊢
      have hm : m % 2 ≠ 0 := fun h0 => Bool.false_ne_true (hd.mp h0)
      simp only [bv, ite_true]
      omega
    · rw [hs] at hd ⊢
      have hm : m % 2 = 0 := hd.mpr rfl
      simp only [bv, Bool.false_eq_true, ite_false]
      omega
  have hHpar : ∀ a, H a % 2 = bv (side a) := by
    intro a
    obtain ⟨i, hi⟩ := hatt a
    rw [hi]
    exact hpar a i
  have hstep : ∀ a c, G.Adj a c → H c ≤ H a + 1 := by
    intro a c hac
    obtain ⟨i, hi⟩ := hatt a
    have h1 : G.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hac
    have h2 : G.dist (tip i) c ≤ G.dist (tip i) a + G.dist a c := hconn.dist_triangle
    have h3 := hle c i
    rw [hi]
    show H c ≤ 6 * h i + (G.dist (tip i) a : ℤ) + 1
    have h3' : H c ≤ 6 * h i + (G.dist (tip i) c : ℤ) := h3
    omega
  refine ⟨H, ?_, ?_⟩
  · intro a c hac
    have e1 := hstep a c hac
    have e2 := hstep c a hac.symm
    have p1 := hHpar a
    have p2 := hHpar c
    have hne := hside a c hac
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    rcases Bool.eq_false_or_eq_true (side a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (side c) with hc | hc
    · exact absurd (ha.trans hc.symm) hne
    · rw [ha] at p1; rw [hc] at p2; simp [bv] at p1 p2; omega
    · rw [ha] at p1; rw [hc] at p2; simp [bv] at p1 p2; omega
    · exact absurd (ha.trans hc.symm) hne
  · intro j
    apply le_antisymm
    · have := hle (tip j) j
      have e : F (tip j) j = 6 * h j := by
        simp only [F, SimpleGraph.dist_self, Nat.cast_zero, add_zero]
      rw [e] at this
      exact this
    · obtain ⟨i, hi⟩ := hatt (tip j)
      rw [hi]
      show 6 * h j ≤ 6 * h i + (G.dist (tip i) (tip j) : ℤ)
      have := hh i j
      omega

theorem g3_fval_lt (x : ℤ) : (x % 3).toNat < 3 := by
  have h1 : 0 ≤ x % 3 := Int.emod_nonneg _ (by norm_num)
  have h2 : x % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have h3 : (((x % 3).toNat : ℕ) : ℤ) = x % 3 := Int.toNat_of_nonneg h1
  omega

theorem g3_mid_ne (x : ℤ) (hx : x % 3 = 0) :
    (1 : Fin 3) ≠ ⟨(x % 3).toNat, g3_fval_lt x⟩ := by
  intro heq
  have h1 : (1 : ℕ) = (x % 3).toNat := congrArg Fin.val heq
  have h3 : (((x % 3).toNat : ℕ) : ℤ) = x % 3 :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0))
  omega

theorem trace_iff {n p q k r : ℕ} (d : Dat n p q k r) (hconn : d.G.Connected)
    (hside : ∀ a b, d.G.Adj a b → d.side a ≠ d.side b) (htip : ∀ i, d.side (d.tip i) = false)
    (g : Fin r → Bool) (z : Fin (k+1) → ℤ) (c : ℕ) :
    d.trace g z c ↔ ∃ h, d.hsys g z h ∧ c = ∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e)) := by
  constructor
  · rintro ⟨h, H, f, mid, h0, _hf, hadj, htipH, hport, hseed, he, hc⟩
    refine ⟨h, ⟨h0, ?_, ?_, fun e => (he e).2.2, ?_⟩, hc⟩
    · intro a
      simp only [bv]
      exact hport a
    · intro b
      simp only [bv]
      exact hseed b
    · intro i j
      have hl := lip_dist d.G hconn H hadj (d.tip i) (d.tip j)
      rw [htipH, htipH] at hl
      linarith
  · rintro ⟨h, ⟨h0, hport, hseed, hA, hdist⟩, hc⟩
    obtain ⟨H, hadj, htipH⟩ := mcshane d.G d.side hconn hside d.tip htip h hdist
    refine ⟨h, H, fun a => ⟨(H a % 3).toNat, g3_fval_lt (H a)⟩, fun _ => 1, h0, ?_, hadj,
      htipH, ?_, ?_, ?_, hc⟩
    · intro a
      simp only
      rw [Int.toNat_of_nonneg (Int.emod_nonneg (H a) (by norm_num : (3 : ℤ) ≠ 0))]
    · intro a
      have := hport a
      simp only [bv] at this
      exact this
    · intro b
      have := hseed b
      simp only [bv] at this
      exact this
    · intro e
      refine ⟨?_, ?_, hA e⟩
      · exact g3_mid_ne _ (by rw [htipH]; omega)
      · exact g3_mid_ne _ (by rw [htipH]; omega)

theorem g4_step {n p q k r : ℕ} (d : Dat n p q k r)
    (g : Fin r → Bool) (z1 z2 : Fin (k+1) → ℤ) (h1 h2 : Fin (p+1) → ℤ)
    (H1 : d.hsys g z1 h1) (H2 : d.hsys g z2 h2) (b c : Fin (p+1))
    (hl : d.link b c) (hb : h1 b % 2 = h2 b % 2) : h1 c % 2 = h2 c % 2 := by
  obtain ⟨-, -, -, H1e, H1d⟩ := H1
  obtain ⟨-, -, -, H2e, H2d⟩ := H2
  rcases hl with hd | ⟨e, he, hA⟩
  · have hc : d.G.dist (d.tip c) (d.tip b) = d.G.dist (d.tip b) (d.tip c) :=
      SimpleGraph.dist_comm
    have hz : ((d.G.dist (d.tip b) (d.tip c) : ℕ) : ℤ) < 6 := by exact_mod_cast hd
    have a1 := H1d b c
    have a2 := H1d c b
    have a3 := H2d b c
    have a4 := H2d c b
    rw [hc] at a2 a4
    omega
  · have m1 := hA _ (H1e e) _ (H2e e)
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv] at m1
      omega
    · rw [hu, hv] at m1
      omega

theorem g4_chain {n p q k r : ℕ} (d : Dat n p q k r)
    (g : Fin r → Bool) (z1 z2 : Fin (k+1) → ℤ) (h1 h2 : Fin (p+1) → ℤ)
    (H1 : d.hsys g z1 h1) (H2 : d.hsys g z2 h2) (i j : Fin (p+1))
    (hr : Relation.ReflTransGen d.link i j) (hi : h1 i % 2 = h2 i % 2) :
    h1 j % 2 = h2 j % 2 := by
  induction hr with
  | refl => exact hi
  | tail _ hl ih => exact g4_step d g z1 z2 h1 h2 H1 H2 _ _ hl ih

theorem parity_agree {n p q k r : ℕ} (d : Dat n p q k r)
    (hreach : ∀ i, (∃ a, Relation.ReflTransGen d.link (d.port a) i) ∨
      (∃ b, Relation.ReflTransGen d.link (d.seed b) i))
    (g : Fin r → Bool) (z1 z2 : Fin (k+1) → ℤ) (h1 h2 : Fin (p+1) → ℤ)
    (H1 : d.hsys g z1 h1) (H2 : d.hsys g z2 h2) (x : Fin (p+1)) :
    h1 x % 2 = h2 x % 2 := by
  rcases hreach x with ⟨a, ha⟩ | ⟨b, hb⟩
  · refine g4_chain d g z1 z2 h1 h2 H1 H2 _ _ ha ?_
    rw [H1.2.1 a, H2.2.1 a]
    unfold bv
    cases d.bit a <;> simp
  · refine g4_chain d g z1 z2 h1 h2 H1 H2 _ _ hb ?_
    rw [H1.2.2.1 b, H2.2.2.1 b]

def p0 (h0 : Fin (p+1) → ℤ) (x : Fin (p+1)) : ℤ := h0 x % 2

def δ {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (e : Fin q) : ℤ :=
  p0 h0 (d.v e) - p0 h0 (d.u e)

noncomputable def L {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (e : Fin q) : ℤ := by
  classical
  exact if 2 * (-1) + δ d h0 e ∈ d.A e then -1
    else if 2 * 0 + δ d h0 e ∈ d.A e then 0 else 1

noncomputable def U {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (e : Fin q) : ℤ := by
  classical
  exact if 2 * 1 + δ d h0 e ∈ d.A e then 1
    else if 2 * 0 + δ d h0 e ∈ d.A e then 0 else -1

theorem LU_spec {n p q k r : ℕ} (d : Dat n p q k r)
    (hA : ∀ e x, x ∈ d.A e → |x| ≤ 1) (h0 : Fin (p+1) → ℤ)
    (hh0A : ∀ e, h0 (d.v e) - h0 (d.u e) ∈ d.A e) (e : Fin q) :
    L d h0 e ≤ U d h0 e ∧ U d h0 e ≤ L d h0 e + 1 ∧
      ∀ ydiff : ℤ, (2 * ydiff + δ d h0 e ∈ d.A e ↔ L d h0 e ≤ ydiff ∧ ydiff ≤ U d h0 e) := by
  classical
  have hmem := hh0A e
  have hpv : 0 ≤ p0 h0 (d.v e) ∧ p0 h0 (d.v e) < 2 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hpu : 0 ≤ p0 h0 (d.u e) ∧ p0 h0 (d.u e) < 2 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hδ1 : -1 ≤ δ d h0 e := by simp only [δ]; omega
  have hδ2 : δ d h0 e ≤ 1 := by simp only [δ]; omega
  let d0 : ℤ := (h0 (d.v e) - p0 h0 (d.v e)) / 2 - (h0 (d.u e) - p0 h0 (d.u e)) / 2
  have hd0 : 2 * d0 + δ d h0 e = h0 (d.v e) - h0 (d.u e) := by
    simp only [d0, δ, p0]; omega
  have hd0A : 2 * d0 + δ d h0 e ∈ d.A e := hd0 ▸ hmem
  have hd0b := abs_le.mp (hA e _ hd0A)
  have hd0_cases : d0 = -1 ∨ d0 = 0 ∨ d0 = 1 := by
    have h1 := hd0b.1; have h2 := hd0b.2; omega
  have hm_abs : 2 * (-1) + δ d h0 e ∈ d.A e → δ d h0 e = 1 := fun h => by
    have hb := abs_le.mp (hA e _ h); have h1 := hb.1; have h2 := hb.2; omega
  have hp_abs : 2 * 1 + δ d h0 e ∈ d.A e → δ d h0 e = -1 := fun h => by
    have hb := abs_le.mp (hA e _ h); have h1 := hb.1; have h2 := hb.2; omega
  have hLU_mem : 2 * (-1) + δ d h0 e ∈ d.A e ∨ 2 * 0 + δ d h0 e ∈ d.A e ∨
      2 * 1 + δ d h0 e ∈ d.A e := by
    rcases hd0_cases with h | h | h
    · left; simpa [h] using hd0A
    · right; left; simpa [h] using hd0A
    · right; right; simpa [h] using hd0A
  by_cases hm : 2 * (-1) + δ d h0 e ∈ d.A e <;>
    by_cases hz : 2 * 0 + δ d h0 e ∈ d.A e <;>
    by_cases hp : 2 * 1 + δ d h0 e ∈ d.A e
  · exfalso; have := hm_abs hm; have := hp_abs hp; omega
  · simp only [L, U, hm, hz, hp, ↓reduceIte]
    refine ⟨by omega, by omega, fun ydiff => ⟨fun hyA => ?_, fun hlu => ?_⟩⟩
    · have hb := abs_le.mp (hA e _ hyA); have h1 := hb.1; have h2 := hb.2
      have hy1 : ydiff = -1 ∨ ydiff = 0 ∨ ydiff = 1 := by omega
      rcases hy1 with rfl | rfl | rfl
      · omega
      · omega
      · exact absurd hyA hp
    · have : ydiff = -1 ∨ ydiff = 0 := by omega
      rcases this with rfl | rfl <;> assumption
  · exfalso; have := hm_abs hm; have := hp_abs hp; omega
  · simp only [L, U, hm, hz, hp, ↓reduceIte]
    refine ⟨by omega, by omega, fun ydiff => ⟨fun hyA => ?_, fun hlu => ?_⟩⟩
    · have hb := abs_le.mp (hA e _ hyA); have h1 := hb.1; have h2 := hb.2
      have hy1 : ydiff = -1 ∨ ydiff = 0 ∨ ydiff = 1 := by omega
      rcases hy1 with rfl | rfl | rfl
      · omega
      · exact absurd hyA hz
      · exact absurd hyA hp
    · have : ydiff = -1 := by omega
      rwa [this]
  · simp only [L, U, hm, hz, hp, ↓reduceIte]
    refine ⟨by omega, by omega, fun ydiff => ⟨fun hyA => ?_, fun hlu => ?_⟩⟩
    · have hb := abs_le.mp (hA e _ hyA); have h1 := hb.1; have h2 := hb.2
      have hy1 : ydiff = -1 ∨ ydiff = 0 ∨ ydiff = 1 := by omega
      rcases hy1 with rfl | rfl | rfl
      · exact absurd hyA hm
      · omega
      · omega
    · have : ydiff = 0 ∨ ydiff = 1 := by omega
      rcases this with rfl | rfl <;> assumption
  · simp only [L, U, hm, hz, hp, ↓reduceIte]
    refine ⟨by omega, by omega, fun ydiff => ⟨fun hyA => ?_, fun hlu => ?_⟩⟩
    · have hb := abs_le.mp (hA e _ hyA); have h1 := hb.1; have h2 := hb.2
      have hy1 : ydiff = -1 ∨ ydiff = 0 ∨ ydiff = 1 := by omega
      rcases hy1 with rfl | rfl | rfl
      · exact absurd hyA hm
      · omega
      · exact absurd hyA hp
    · have : ydiff = 0 := by omega
      rwa [this]
  · simp only [L, U, hm, hz, hp, ↓reduceIte]
    refine ⟨by omega, by omega, fun ydiff => ⟨fun hyA => ?_, fun hlu => ?_⟩⟩
    · have hb := abs_le.mp (hA e _ hyA); have h1 := hb.1; have h2 := hb.2
      have hy1 : ydiff = -1 ∨ ydiff = 0 ∨ ydiff = 1 := by omega
      rcases hy1 with rfl | rfl | rfl
      · exact absurd hyA hm
      · exact absurd hyA hz
      · omega
    · have : ydiff = 1 := by omega
      rwa [this]
  · exfalso; rcases hLU_mem with h | h | h <;> contradiction

noncomputable def cost0 {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (e : Fin q) : ℤ :=
  (d.fee e (2 * L d h0 e + δ d h0 e) : ℤ)

noncomputable def weight {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (e : Fin q) : ℤ :=
  if L d h0 e = U d h0 e then 0
  else (d.fee e (2 * U d h0 e + δ d h0 e) : ℤ) - (d.fee e (2 * L d h0 e + δ d h0 e) : ℤ)

noncomputable def obj {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    (y : Fin (p+1) → ℤ) : ℤ :=
  ∑ e : Fin q, (cost0 d h0 e + weight d h0 e * (y (d.v e) - y (d.u e) - L d h0 e))

theorem obj_eq_fee {n p q k r : ℕ} (d : Dat n p q k r)
    (hA : ∀ e x, x ∈ d.A e → |x| ≤ 1) (h0 : Fin (p+1) → ℤ)
    (hh0A : ∀ e, h0 (d.v e) - h0 (d.u e) ∈ d.A e) (y : Fin (p+1) → ℤ)
    (hy : ∀ e, L d h0 e ≤ y (d.v e) - y (d.u e) ∧ y (d.v e) - y (d.u e) ≤ U d h0 e) :
    obj d h0 y = ((∑ e : Fin q, d.fee e (2 * (y (d.v e) - y (d.u e)) + δ d h0 e) : ℕ) : ℤ) := by
  rw [obj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ⟨h1, h2, _⟩ := LU_spec d hA h0 hh0A e
  have hye := hy e
  simp only [cost0, weight]
  by_cases hEq : L d h0 e = U d h0 e
  · have hde : y (d.v e) - y (d.u e) = L d h0 e := by omega
    simp only [hEq, ↓reduceIte, hde]
    ring
  · have hde : y (d.v e) - y (d.u e) = L d h0 e ∨ y (d.v e) - y (d.u e) = U d h0 e := by omega
    simp only [hEq, ↓reduceIte]
    rcases hde with h | h
    · rw [h]; ring
    · rw [h]
      have hU : U d h0 e - L d h0 e = 1 := by omega
      rw [hU]; ring

theorem obj_add_const {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    (y : Fin (p+1) → ℤ) (c : ℤ) :
    obj d h0 (fun x => y x + c) = obj d h0 y := by
  simp only [obj]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem obj_min_add_max {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    (y1 y2 : Fin (p+1) → ℤ) :
    obj d h0 (fun x => min (y1 x) (y2 x)) + obj d h0 (fun x => max (y1 x) (y2 x)) =
      obj d h0 y1 + obj d h0 y2 := by
  simp only [obj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hv := min_add_max (y1 (d.v e)) (y2 (d.v e))
  have hu := min_add_max (y1 (d.u e)) (y2 (d.u e))
  have hsum : (min (y1 (d.v e)) (y2 (d.v e)) - min (y1 (d.u e)) (y2 (d.u e)) - L d h0 e) +
      (max (y1 (d.v e)) (y2 (d.v e)) - max (y1 (d.u e)) (y2 (d.u e)) - L d h0 e) =
      (y1 (d.v e) - y1 (d.u e) - L d h0 e) + (y2 (d.v e) - y2 (d.u e) - L d h0 e) := by
    omega
  linear_combination weight d h0 e * hsum

theorem sum_Icc_step (a m M' : ℤ) (hm : m ≤ a) (hM : a ≤ M') :
    (∑ t ∈ Finset.Icc (m + 1) M', (if a ≥ t then (1 : ℤ) else 0)) = a - m := by
  have hsub : (Finset.Icc (m + 1) M').filter (fun t => a ≥ t) = Finset.Icc (m + 1) a := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, ge_iff_le]
    omega
  rw [← Finset.sum_filter, hsub, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  omega

theorem obj_telescope {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    (y y_star : Fin (p+1) → ℤ) (m M' : ℤ)
    (hbounds : ∀ x, m ≤ y x - y_star x ∧ y x - y_star x ≤ M') :
    obj d h0 y - obj d h0 y_star =
      ∑ t ∈ Finset.Icc (m + 1) M',
        (obj d h0 (fun x => y_star x + if y x - y_star x ≥ t then 1 else 0) - obj d h0 y_star) := by
  have hdiff : ∀ u w : Fin (p+1) → ℤ,
      obj d h0 (fun x => u x + w x) - obj d h0 u =
        ∑ e : Fin q, weight d h0 e * (w (d.v e) - w (d.u e)) := by
    intro u w
    simp only [obj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hy_eq : y = fun x => y_star x + (y x - y_star x) := by
    ext x; ring
  conv_lhs => rw [hy_eq, hdiff y_star (fun x => y x - y_star x)]
  simp_rw [hdiff y_star (fun x => if y x - y_star x ≥ _ then (1 : ℤ) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hv := sum_Icc_step (y (d.v e) - y_star (d.v e)) m M' (hbounds (d.v e)).1 (hbounds (d.v e)).2
  have hu := sum_Icc_step (y (d.u e) - y_star (d.u e)) m M' (hbounds (d.u e)).1 (hbounds (d.u e)).2
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hv, hu]
  ring

noncomputable def feas {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    (y : Fin (p+1) → ℤ) : Prop :=
  (∀ i j : Fin (p+1),
    12 * (y j - y i) ≤ (d.G.dist (d.tip i) (d.tip j) : ℤ) - 6 * (p0 h0 j - p0 h0 i)) ∧
  (∀ e : Fin q, L d h0 e ≤ y (d.v e) - y (d.u e) ∧ y (d.v e) - y (d.u e) ≤ U d h0 e)

theorem feas_add_const {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    {y : Fin (p+1) → ℤ} (hy : feas d h0 y) (c : ℤ) :
    feas d h0 (fun x => y x + c) := by
  refine ⟨fun i j => ?_, fun e => ?_⟩
  · have := hy.1 i j
    linarith
  · have := hy.2 e
    constructor <;> linarith

theorem feas_min {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    {y1 y2 : Fin (p+1) → ℤ} (h1 : feas d h0 y1) (h2 : feas d h0 y2) :
    feas d h0 (fun x => min (y1 x) (y2 x)) := by
  refine ⟨fun i j => ?_, fun e => ?_⟩
  · dsimp only
    have a1 := h1.1 i j
    have a2 := h2.1 i j
    rcases le_total (y1 i) (y2 i) with h | h <;> omega
  · dsimp only
    have a1 := h1.2 e
    have a2 := h2.2 e
    constructor
    · rcases le_total (y1 (d.v e)) (y2 (d.v e)) with h | h <;> omega
    · rcases le_total (y1 (d.u e)) (y2 (d.u e)) with h | h <;> omega

theorem feas_max {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    {y1 y2 : Fin (p+1) → ℤ} (h1 : feas d h0 y1) (h2 : feas d h0 y2) :
    feas d h0 (fun x => max (y1 x) (y2 x)) := by
  refine ⟨fun i j => ?_, fun e => ?_⟩
  · dsimp only
    have a1 := h1.1 i j
    have a2 := h2.1 i j
    rcases le_total (y1 j) (y2 j) with h | h <;> omega
  · dsimp only
    have a1 := h1.2 e
    have a2 := h2.2 e
    constructor
    · rcases le_total (y1 (d.u e)) (y2 (d.u e)) with h | h <;> omega
    · rcases le_total (y1 (d.v e)) (y2 (d.v e)) with h | h <;> omega

theorem feas_step {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ)
    {y1 y2 : Fin (p+1) → ℤ} (h1 : feas d h0 y1) (h2 : feas d h0 y2) (t : ℤ) :
    feas d h0 (fun x => y1 x + if y2 x - y1 x ≥ t then 1 else 0) := by
  refine ⟨fun i j => ?_, fun e => ?_⟩
  · have a1 := h1.1 i j
    have a2 := h2.1 i j
    by_cases hi : y2 i - y1 i ≥ t <;> by_cases hj : y2 j - y1 j ≥ t <;> simp [hi, hj] <;> omega
  · have a1 := h1.2 e
    have a2 := h2.2 e
    by_cases hu : y2 (d.u e) - y1 (d.u e) ≥ t <;>
      by_cases hv : y2 (d.v e) - y1 (d.v e) ≥ t <;>
      simp [hu, hv] <;> constructor <;> omega

theorem hsys_to_feas {n p q k r : ℕ} (d : Dat n p q k r)
    (hA : ∀ e x, x ∈ d.A e → |x| ≤ 1)
    (hreach : ∀ i, (∃ a, Relation.ReflTransGen d.link (d.port a) i) ∨
      (∃ b, Relation.ReflTransGen d.link (d.seed b) i))
    (g : Fin r → Bool) (z0 z : Fin (k+1) → ℤ) (h0 h : Fin (p+1) → ℤ)
    (hh0 : d.hsys g z0 h0) (hh : d.hsys g z h) :
    let y : Fin (p+1) → ℤ := fun x => (h x - p0 h0 x) / 2
    feas d h0 y ∧ y (d.port 0) = 0 ∧ (∀ a, y (d.port a) = z a) ∧
      ((∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e)) : ℕ) : ℤ) = obj d h0 y := by
  intro y
  have hpar : ∀ x, h x % 2 = p0 h0 x := fun x =>
    parity_agree d hreach g z z0 h h0 hh hh0 x
  have hy_eq : ∀ x, h x = 2 * y x + p0 h0 x := by
    intro x
    have hx := hpar x
    have hp : 0 ≤ p0 h0 x ∧ p0 h0 x < 2 :=
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    simp only [y]
    omega
  have hfeas : feas d h0 y := by
    refine ⟨fun i j => ?_, fun e => ?_⟩
    · have hd := hh.2.2.2.2 i j
      rw [hy_eq i, hy_eq j] at hd
      linarith
    · have he := hh.2.2.2.1 e
      rw [hy_eq (d.v e), hy_eq (d.u e)] at he
      have he' : 2 * (y (d.v e) - y (d.u e)) + δ d h0 e ∈ d.A e := by
        simpa [δ] using (by ring_nf at he ⊢; exact he : _)
      exact (LU_spec d hA h0 hh0.2.2.2.1 e).2.2 _ |>.mp he'
  have hy0 : y (d.port 0) = 0 := by
    have h1 := hh.1
    have h2 := hh0.1
    have h3 : p0 h0 (d.port 0) = 0 := by simp [p0, h2]
    have h4 := hy_eq (d.port 0)
    omega
  have hya : ∀ a, y (d.port a) = z a := by
    intro a
    have h1 := hh.2.1 a
    have h2 := hh0.2.1 a
    have hbp : 0 ≤ bv (d.bit a) ∧ bv (d.bit a) < 2 := by
      unfold bv; split_ifs <;> norm_num
    have h3 : p0 h0 (d.port a) = bv (d.bit a) := by
      simp only [p0, h2]
      omega
    have h4 := hy_eq (d.port a)
    omega
  have hobj : ((∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e)) : ℕ) : ℤ) = obj d h0 y := by
    rw [obj_eq_fee d hA h0 hh0.2.2.2.1 y hfeas.2]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [hy_eq (d.v e), hy_eq (d.u e)]
    simp only [δ]
    ring
  exact ⟨hfeas, hy0, hya, hobj⟩

theorem feas_to_hsys {n p q k r : ℕ} (d : Dat n p q k r)
    (hA : ∀ e x, x ∈ d.A e → |x| ≤ 1)
    (g : Fin r → Bool) (z0 : Fin (k+1) → ℤ) (h0 : Fin (p+1) → ℤ)
    (hh0 : d.hsys g z0 h0) {y : Fin (p+1) → ℤ} (hfeas : feas d h0 y)
    (hy0 : y (d.port 0) = 0) :
    let h : Fin (p+1) → ℤ := fun x => 2 * y x + p0 h0 x
    d.hsys g (fun a => y (d.port a)) h ∧
      ((∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e)) : ℕ) : ℤ) = obj d h0 y := by
  intro h
  have hh : d.hsys g (fun a => y (d.port a)) h := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h2 := hh0.1
      have h3 : p0 h0 (d.port 0) = 0 := by simp [p0, h2]
      simp only [h, hy0, h3]
      ring
    · intro a
      have h2 := hh0.2.1 a
      have hbp : 0 ≤ bv (d.bit a) ∧ bv (d.bit a) < 2 := by
        unfold bv; split_ifs <;> norm_num
      have h3 : p0 h0 (d.port a) = bv (d.bit a) := by
        simp only [p0, h2]
        omega
      simp only [h, h3]
    · intro b
      have h2 := hh0.2.2.1 b
      have hp : p0 h0 (d.seed b) = bv (g b) := by simp [p0, h2]
      have hbp : 0 ≤ bv (g b) ∧ bv (g b) < 2 := by
        unfold bv; split_ifs <;> norm_num
      simp only [h, hp]
      omega
    · intro e
      have he := (LU_spec d hA h0 hh0.2.2.2.1 e).2.2 (y (d.v e) - y (d.u e)) |>.mpr (hfeas.2 e)
      have heq : h (d.v e) - h (d.u e) = 2 * (y (d.v e) - y (d.u e)) + δ d h0 e := by
        simp only [h, δ]; ring
      rwa [heq]
    · intro i j
      have hd := hfeas.1 i j
      simp only [h]
      linarith
  have hobj : ((∑ e : Fin q, d.fee e (h (d.v e) - h (d.u e)) : ℕ) : ℤ) = obj d h0 y := by
    rw [obj_eq_fee d hA h0 hh0.2.2.2.1 y hfeas.2]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [h, δ]
    ring
  exact ⟨hh, hobj⟩

noncomputable def opt {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (y : Fin (p+1) → ℤ) : Prop :=
  feas d h0 y ∧ obj d h0 y = (K : ℤ)

noncomputable def Dh {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (x w : Fin (p+1)) : ℤ :=
  sSup { t : ℤ | ∃ y, opt d h0 K y ∧ t = y w - y x }

noncomputable def Dmat {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (i j : Fin (k+1)) : ℤ :=
  Dh d h0 K (d.port i) (d.port j)

theorem opt_add_const {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    {y : Fin (p+1) → ℤ} (hy : opt d h0 K y) (c : ℤ) :
    opt d h0 K (fun x => y x + c) :=
  ⟨feas_add_const d h0 hy.1 c, by rw [obj_add_const, hy.2]⟩

theorem opt_min_max {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hminK : ∀ y, feas d h0 y → (K : ℤ) ≤ obj d h0 y)
    {y1 y2 : Fin (p+1) → ℤ} (h1 : opt d h0 K y1) (h2 : opt d h0 K y2) :
    opt d h0 K (fun x => min (y1 x) (y2 x)) ∧ opt d h0 K (fun x => max (y1 x) (y2 x)) := by
  have fmin := feas_min d h0 h1.1 h2.1
  have fmax := feas_max d h0 h1.1 h2.1
  have lmin := hminK _ fmin
  have lmax := hminK _ fmax
  have heq := obj_min_add_max d h0 y1 y2
  rw [h1.2, h2.2] at heq
  exact ⟨⟨fmin, by omega⟩, ⟨fmax, by omega⟩⟩

theorem opt_sup' {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hminK : ∀ y, feas d h0 y → (K : ℤ) ≤ obj d h0 y)
    {ι : Type} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) (F : ι → Fin (p+1) → ℤ)
    (hF : ∀ a ∈ S, opt d h0 K (F a)) :
    opt d h0 K (fun x => S.sup' hS (fun a => F a x)) := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : (fun x => (insert a ∅ : Finset ι).sup' hS (fun b => F b x)) = F a := by
        ext x; simp
      rw [this]
      exact hF a (Finset.mem_singleton_self a)
    · have heq : (fun x => (insert a s).sup' hS (fun b => F b x)) =
          fun x => max (F a x) (s.sup' hs (fun b => F b x)) := by
        ext x
        exact Finset.sup'_insert hs (fun b => F b x)
      rw [heq]
      have ha_opt := hF a (Finset.mem_insert_self a s)
      have hs_opt := ih hs (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      exact (opt_min_max d h0 K hminK ha_opt hs_opt).2

theorem opt_inf' {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hminK : ∀ y, feas d h0 y → (K : ℤ) ≤ obj d h0 y)
    {ι : Type} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) (F : ι → Fin (p+1) → ℤ)
    (hF : ∀ a ∈ S, opt d h0 K (F a)) :
    opt d h0 K (fun x => S.inf' hS (fun a => F a x)) := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : (fun x => (insert a ∅ : Finset ι).inf' hS (fun b => F b x)) = F a := by
        ext x; simp
      rw [this]
      exact hF a (Finset.mem_singleton_self a)
    · have heq : (fun x => (insert a s).inf' hS (fun b => F b x)) =
          fun x => min (F a x) (s.inf' hs (fun b => F b x)) := by
        ext x
        exact Finset.inf'_insert hs (fun b => F b x)
      rw [heq]
      have ha_opt := hF a (Finset.mem_insert_self a s)
      have hs_opt := ih hs (fun b hb => hF b (Finset.mem_insert_of_mem hb))
      exact (opt_min_max d h0 K hminK ha_opt hs_opt).1

theorem Dh_bdd {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (x w : Fin (p+1)) : BddAbove { t : ℤ | ∃ y, opt d h0 K y ∧ t = y w - y x } := by
  refine ⟨(d.G.dist (d.tip x) (d.tip w) : ℤ) + 6, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  have h1 := hy.1.1 x w
  have hp1 : 0 ≤ p0 h0 x ∧ p0 h0 x < 2 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hp2 : 0 ≤ p0 h0 w ∧ p0 h0 w < 2 :=
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hdist : (0 : ℤ) ≤ (d.G.dist (d.tip x) (d.tip w) : ℤ) := by positivity
  omega

theorem Dh_ge {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    {y : Fin (p+1) → ℤ} (hy : opt d h0 K y) (x w : Fin (p+1)) :
    y w - y x ≤ Dh d h0 K x w := by
  unfold Dh
  exact le_csSup (Dh_bdd d h0 K x w) ⟨y, hy, rfl⟩

theorem Dh_attain {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hne : ∃ y, opt d h0 K y) (x w : Fin (p+1)) :
    ∃ y, opt d h0 K y ∧ Dh d h0 K x w = y w - y x := by
  unfold Dh
  have hne' : { t : ℤ | ∃ y, opt d h0 K y ∧ t = y w - y x }.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y w - y x, y, hy, rfl⟩
  obtain ⟨y, hy, he⟩ := Int.csSup_mem hne' (Dh_bdd d h0 K x w)
  exact ⟨y, hy, he⟩

theorem Dh_self {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hne : ∃ y, opt d h0 K y) (x : Fin (p+1)) : Dh d h0 K x x = 0 := by
  obtain ⟨y, _, he⟩ := Dh_attain d h0 K hne x x
  rw [he, sub_self]

theorem D_ge {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    {y : Fin (p+1) → ℤ} (hy : opt d h0 K y) (i j : Fin (k+1)) :
    y (d.port j) - y (d.port i) ≤ Dmat d h0 K i j :=
  Dh_ge d h0 K hy (d.port i) (d.port j)

theorem D_attain {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hne : ∃ y, opt d h0 K y) (i j : Fin (k+1)) :
    ∃ y, opt d h0 K y ∧ Dmat d h0 K i j = y (d.port j) - y (d.port i) :=
  Dh_attain d h0 K hne (d.port i) (d.port j)

theorem D_self {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hne : ∃ y, opt d h0 K y) (i : Fin (k+1)) : Dmat d h0 K i i = 0 :=
  Dh_self d h0 K hne (d.port i)

theorem D_tri {n p q k r : ℕ} (d : Dat n p q k r) (h0 : Fin (p+1) → ℤ) (K : ℕ)
    (hne : ∃ y, opt d h0 K y) (i j a : Fin (k+1)) :
    Dmat d h0 K i a ≤ Dmat d h0 K i j + Dmat d h0 K j a := by
  obtain ⟨y, hy, he⟩ := D_attain d h0 K hne i a
  have h1 := D_ge d h0 K hy i j
  have h2 := D_ge d h0 K hy j a
  rw [he]
  linarith

theorem main_core {n p q k r : ℕ} (d : Dat n p q k r) (hconn : d.G.Connected)
    (hside : ∀ a b, d.G.Adj a b → d.side a ≠ d.side b) (htip : ∀ i, d.side (d.tip i) = false)
    (_hbit0 : d.bit 0 = false) (hA : ∀ e x, x ∈ d.A e → |x| ≤ 1)
    (hreach : ∀ i, (∃ a, Relation.ReflTransGen d.link (d.port a) i) ∨
      (∃ b, Relation.ReflTransGen d.link (d.seed b) i))
    (g : Fin r → Bool) (hex : ∃ z c, d.trace g z c) :
    ∃ (K : ℕ) (D : Fin (k+1) → Fin (k+1) → ℤ),
      (∀ i, D i i = 0) ∧ (∀ i j a, D i a ≤ D i j + D j a) ∧
      (∀ z, d.trace g z K ↔ z 0 = 0 ∧ ∀ i j, z j - z i ≤ D i j) ∧
      (∀ i, d.trace g (fun j => D i j - D i 0) K) ∧
      ∀ z c, d.trace g z c → K ≤ c ∧
        ∀ i j, (K : ℤ) - D i j ≤ (c : ℤ) - (z j - z i) := by
  classical
  have hexC : ∃ c, ∃ z, d.trace g z c := let ⟨z, c, h⟩ := hex; ⟨c, z, h⟩
  let K : ℕ := Nat.find hexC
  have hK_spec : ∃ z, d.trace g z K := Nat.find_spec hexC
  have hK_min : ∀ z c, d.trace g z c → K ≤ c := fun z c h => Nat.find_min' hexC ⟨z, h⟩
  obtain ⟨z0, hK_tr⟩ := hK_spec
  obtain ⟨h0, hh0, hcK⟩ := (trace_iff d hconn hside htip g z0 K).mp hK_tr
  have hy0_all := hsys_to_feas d hA hreach g z0 z0 h0 h0 hh0 hh0
  let y0 : Fin (p+1) → ℤ := fun x => (h0 x - p0 h0 x) / 2
  have hopt0 : opt d h0 K y0 := ⟨hy0_all.1, by rw [← hy0_all.2.2.2, ← hcK]⟩
  have hne : ∃ y, opt d h0 K y := ⟨y0, hopt0⟩
  have hminK : ∀ y, feas d h0 y → (K : ℤ) ≤ obj d h0 y := by
    intro y hy
    let y' : Fin (p+1) → ℤ := fun x => y x - y (d.port 0)
    have hy' : feas d h0 y' := feas_add_const d h0 hy (-y (d.port 0))
    have hy'0 : y' (d.port 0) = 0 := by simp [y']
    obtain ⟨hh', hc'⟩ := feas_to_hsys d hA g z0 h0 hh0 hy' hy'0
    let c' : ℕ := ∑ e : Fin q, d.fee e ((2 * y' (d.v e) + p0 h0 (d.v e)) -
      (2 * y' (d.u e) + p0 h0 (d.u e)))
    have htr' : d.trace g (fun a => y' (d.port a)) c' :=
      (trace_iff d hconn hside htip g _ c').mpr ⟨_, hh', rfl⟩
    have hle : K ≤ c' := hK_min _ c' htr'
    have hce : (c' : ℤ) = obj d h0 y' := hc'
    have hoe : obj d h0 y' = obj d h0 y := obj_add_const d h0 y (-y (d.port 0))
    omega
  let D := Dmat d h0 K
  have hD_iff : ∀ z, d.trace g z K ↔ z 0 = 0 ∧ ∀ i j, z j - z i ≤ D i j := by
    intro z
    constructor
    · intro htr
      obtain ⟨h, hh, hc⟩ := (trace_iff d hconn hside htip g z K).mp htr
      have hy_all := hsys_to_feas d hA hreach g z0 z h0 h hh0 hh
      let y : Fin (p+1) → ℤ := fun x => (h x - p0 h0 x) / 2
      have hopt : opt d h0 K y := ⟨hy_all.1, by rw [← hy_all.2.2.2, ← hc]⟩
      refine ⟨?_, fun i j => ?_⟩
      · have := hy_all.2.2.1 0
        have := hy_all.2.1
        linarith
      · have hi := hy_all.2.2.1 i
        have hj := hy_all.2.2.1 j
        have := D_ge d h0 K hopt i j
        linarith
    · rintro ⟨hz0, hzD⟩
      let T : Fin (k+1) → Fin (p+1) → ℤ := fun a x => z a + Dh d h0 K (d.port a) x
      have hT_opt : ∀ a, opt d h0 K (T a) := by
        intro a
        choose yw hyw hew using fun w => Dh_attain d h0 K hne (d.port a) w
        let u : Fin (p+1) → Fin (p+1) → ℤ := fun w x => z a + yw w x - yw w (d.port a)
        have hu_opt : ∀ w ∈ (Finset.univ : Finset (Fin (p+1))), opt d h0 K (u w) := by
          intro w _
          have : u w = fun x => yw w x + (z a - yw w (d.port a)) := by
            ext x; simp [u]; ring
          rw [this]
          exact opt_add_const d h0 K (hyw w) (z a - yw w (d.port a))
        have hT_eq : T a = fun x => Finset.univ.sup' Finset.univ_nonempty (fun w => u w x) := by
          ext x
          apply le_antisymm
          · refine Finset.le_sup' (f := fun w => u w x) (Finset.mem_univ x) |>.trans_eq' ?_
            simp only [T, u, hew x]
            ring
          · refine Finset.sup'_le _ _ fun w _ => ?_
            have := Dh_ge d h0 K (hyw w) (d.port a) x
            simp only [T, u]
            linarith
        rw [hT_eq]
        exact opt_sup' d h0 K hminK Finset.univ Finset.univ_nonempty u hu_opt
      let y : Fin (p+1) → ℤ := fun x => Finset.univ.inf' Finset.univ_nonempty (fun a => T a x)
      have hy_opt : opt d h0 K y :=
        opt_inf' d h0 K hminK Finset.univ Finset.univ_nonempty T (fun a _ => hT_opt a)
      have hyp : ∀ b, y (d.port b) = z b := by
        intro b
        apply le_antisymm
        · have h1 : y (d.port b) ≤ T b (d.port b) :=
            Finset.inf'_le (fun a => T a (d.port b)) (Finset.mem_univ b)
          have h2 : Dh d h0 K (d.port b) (d.port b) = 0 := Dh_self d h0 K hne (d.port b)
          simp only [T, h2, add_zero] at h1
          exact h1
        · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => T a (d.port b))
          have h1 := hzD a b
          change y (d.port b) = T a (d.port b) at ha
          rw [ha]
          simp only [T]
          change z b ≤ z a + D a b
          linarith
      have hy0 : y (d.port 0) = 0 := by rw [hyp 0, hz0]
      obtain ⟨hh, hc⟩ := feas_to_hsys d hA g z0 h0 hh0 hy_opt.1 hy0
      have hzp : (fun a => y (d.port a)) = z := funext hyp
      rw [hzp] at hh
      have hKe : K = ∑ e : Fin q, d.fee e ((2 * y (d.v e) + p0 h0 (d.v e)) -
          (2 * y (d.u e) + p0 h0 (d.u e))) := by
        dsimp only at hc
        exact Int.ofNat.inj (hc.trans hy_opt.2).symm
      exact (trace_iff d hconn hside htip g z K).mpr ⟨_, hh, hKe⟩
  refine ⟨K, D, D_self d h0 K hne, D_tri d h0 K hne, hD_iff, fun i => ?_, fun z c htr => ?_⟩
  · rw [hD_iff]
    refine ⟨sub_self _, fun a b => ?_⟩
    have := D_tri d h0 K hne i a b
    linarith
  · refine ⟨hK_min z c htr, fun i j => ?_⟩
    obtain ⟨h, hh, hc⟩ := (trace_iff d hconn hside htip g z c).mp htr
    have hy_all := hsys_to_feas d hA hreach g z0 z h0 h hh0 hh
    let y : Fin (p+1) → ℤ := fun x => (h x - p0 h0 x) / 2
    have hfeas_y : feas d h0 y := hy_all.1
    have hc_y : (c : ℤ) = obj d h0 y := by rw [hc, hy_all.2.2.2]
    obtain ⟨y_star, hopt_star, hDij⟩ := D_attain d h0 K hne i j
    let M : ℤ := (z j - z i) - D i j
    by_cases hM : M ≤ 0
    · have hKc := hK_min z c htr
      change (z j - z i) - D i j ≤ 0 at hM
      omega
    · have hMpos : 1 ≤ M := by omega
      let y' : Fin (p+1) → ℤ := fun x => y x + (y_star (d.port i) - y (d.port i))
      have hfeas_y' : feas d h0 y' := feas_add_const d h0 hfeas_y (y_star (d.port i) - y (d.port i))
      have hobj_y' : obj d h0 y' = (c : ℤ) := by
        rw [obj_add_const, ← hc_y]
      let Δ : Fin (p+1) → ℤ := fun x => y' x - y_star x
      have hΔi : Δ (d.port i) = 0 := by
        simp only [Δ, y']; ring
      have hΔj : Δ (d.port j) = M := by
        have hi := hy_all.2.2.1 i
        have hj := hy_all.2.2.1 j
        change (y (d.port j) + (y_star (d.port i) - y (d.port i))) - y_star (d.port j) =
          (z j - z i) - Dmat d h0 K i j
        rw [hDij]
        linarith
      let m : ℤ := Finset.univ.inf' Finset.univ_nonempty Δ
      let M' : ℤ := Finset.univ.sup' Finset.univ_nonempty Δ
      have hm_le : m ≤ 0 := by
        have := Finset.inf'_le Δ (Finset.mem_univ (d.port i))
        linarith
      have hM_le : M ≤ M' := by
        have := Finset.le_sup' Δ (Finset.mem_univ (d.port j))
        linarith
      have hbounds : ∀ x, m ≤ y' x - y_star x ∧ y' x - y_star x ≤ M' := fun x =>
        ⟨Finset.inf'_le Δ (Finset.mem_univ x), Finset.le_sup' Δ (Finset.mem_univ x)⟩
      let s : ℤ → Fin (p+1) → ℤ := fun t x => if y' x - y_star x ≥ t then 1 else 0
      have hterm_nn : ∀ t, 0 ≤ obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star := by
        intro t
        have hf := feas_step d h0 hopt_star.1 hfeas_y' t
        have hKle := hminK _ hf
        rw [hopt_star.2]
        exact sub_nonneg.mpr hKle
      have hterm_pos : ∀ t ∈ Finset.Icc 1 M,
          1 ≤ obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have hnn := hterm_nn t
        by_contra hlt
        have heq0 : obj d h0 (fun x => y_star x + s t x) = (K : ℤ) := by
          rw [hopt_star.2] at hnn hlt
          omega
        have hopt_st : opt d h0 K (fun x => y_star x + s t x) :=
          ⟨feas_step d h0 hopt_star.1 hfeas_y' t, heq0⟩
        have hge := D_ge d h0 K hopt_st i j
        have hsi : s t (d.port i) = 0 := by
          simp only [s]
          change (if Δ (d.port i) ≥ t then (1 : ℤ) else 0) = 0
          rw [hΔi]; split_ifs <;> omega
        have hsj : s t (d.port j) = 1 := by
          simp only [s]
          change (if Δ (d.port j) ≥ t then (1 : ℤ) else 0) = 1
          rw [hΔj]; split_ifs <;> omega
        rw [hsi, hsj] at hge
        change (y_star (d.port j) + 1) - (y_star (d.port i) + 0) ≤ Dmat d h0 K i j at hge
        rw [hDij] at hge
        omega
      have hsub : Finset.Icc 1 M ⊆ Finset.Icc (m + 1) M' := by
        intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        omega
      have htel := obj_telescope d h0 y' y_star m M' hbounds
      rw [hobj_y', hopt_star.2] at htel
      have hsum1 : M ≤ ∑ t ∈ Finset.Icc 1 M,
          (obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star) := by
        have h1 : ∑ _t ∈ Finset.Icc 1 M, (1 : ℤ) = M := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
          omega
        calc M = ∑ _t ∈ Finset.Icc 1 M, (1 : ℤ) := h1.symm
          _ ≤ ∑ t ∈ Finset.Icc 1 M, (obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star) :=
            Finset.sum_le_sum hterm_pos
      have hsum2 : ∑ t ∈ Finset.Icc 1 M,
            (obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star) ≤
          ∑ t ∈ Finset.Icc (m + 1) M',
            (obj d h0 (fun x => y_star x + s t x) - obj d h0 y_star) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hterm_nn t)
      dsimp only [s] at hsum1 hsum2
      rw [hopt_star.2] at hsum1 hsum2
      have hres : M ≤ (c : ℤ) - (K : ℤ) := by linarith
      change (z j - z i) - D i j ≤ (c : ℤ) - (K : ℤ) at hres
      omega

end PEqualNP.Outside.L_lib_2882_aux

open PEqualNP.Outside.L_lib_2882_aux in
theorem PEqualNP.Outside.L_lib_2882 : (∀ n p q k r : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (fee : Fin q → Int → Nat)
      (port : T → P) (bit : T → Bool) (seed : Fin r → P),
    G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x, x ∈ A e → |x| ≤ 1) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) (c : Nat) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a b, G.Adj a b → |H a - H b| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        (∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e) ∧
        c = ∑ e : Fin q, fee e (h (v e)-h (u e))
    ∀ g, (∃ z c, trace g z c) → ∃ (K : Nat) (D : T → T → Int),
      (∀ i, D i i = 0) ∧ (∀ i j a, D i a ≤ D i j + D j a) ∧
      (∀ z, trace g z K ↔ z 0 = 0 ∧ ∀ i j, z j-z i ≤ D i j) ∧
      (∀ i, trace g (fun j => D i j-D i 0) K) ∧
      ∀ z c, trace g z c → K ≤ c ∧
        ∀ i j, (K : Int)-D i j ≤ (c : Int)-(z j-z i)) := by
  intro n p q k r P T G side tip u v A fee port bit seed hconn hside htip hbit0 hA link hreach trace g hex
  exact main_core ⟨G, side, tip, u, v, A, fee, port, bit, seed⟩ hconn hside htip hbit0 hA hreach g hex
