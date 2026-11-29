import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2754_aux

structure Dat (n p q k r : ℕ) where
  G : SimpleGraph (Fin n)
  side : Fin n → Bool
  tip : Fin (p+1) → Fin n
  u : Fin q → Fin (p+1)
  v : Fin q → Fin (p+1)
  A : Fin q → Finset ℤ
  port : Fin (k+1) → Fin (p+1)
  bit : Fin (k+1) → Bool
  seed : Fin r → Fin (p+1)

def bv (b : Bool) : ℤ := if b then 1 else 0

def Dat.link {n p q k r : ℕ} (d : Dat n p q k r) (i j : Fin (p+1)) : Prop :=
  d.G.dist (d.tip i) (d.tip j) < 6 ∨ ∃ e, ((d.u e = i ∧ d.v e = j) ∨ (d.u e = j ∧ d.v e = i)) ∧
    ∀ x ∈ d.A e, ∀ y ∈ d.A e, x % 2 = y % 2

def Dat.trace {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (z : Fin (k+1) → Int) : Prop :=
  ∃ (h : Fin (p+1) → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
    h (d.port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
    (∀ a c, d.G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (d.tip i) = 6*h i) ∧
    (∀ a, h (d.port a) = 2*z a+(if d.bit a then 1 else 0)) ∧
    (∀ b, h (d.seed b) % 2 = (if g b then 1 else 0)) ∧
    ∀ e, mid e ≠ f (d.tip (d.u e)) ∧ mid e ≠ f (d.tip (d.v e)) ∧ h (d.v e)-h (d.u e) ∈ d.A e

def Dat.hsys {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (z : Fin (k+1) → ℤ)
    (h : Fin (p+1) → ℤ) : Prop :=
  h (d.port 0) = 0 ∧ (∀ a, h (d.port a) = 2 * z a + bv (d.bit a)) ∧
  (∀ b, h (d.seed b) % 2 = bv (g b)) ∧ (∀ e, h (d.v e) - h (d.u e) ∈ d.A e) ∧
  ∀ i j, 6 * (h j - h i) ≤ (d.G.dist (d.tip i) (d.tip j) : ℤ)

def Dat.live {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) : Prop :=
  ∃ z h, d.hsys g z h

noncomputable def Dat.Dh {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool)
    (x w : Fin (p+1)) : ℤ :=
  sSup {t : ℤ | ∃ z h, d.hsys g z h ∧ t = h w - h x}

noncomputable def Dat.D {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool)
    (i j : Fin (k+1)) : ℤ :=
  sSup {t : ℤ | ∃ z h, d.hsys g z h ∧ t = z j - z i}

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

theorem walk_parity {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hside : ∀ a c, G.Adj a c → side a ≠ side c) {x y : Fin n} (w : G.Walk x y) :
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
    (hconn : G.Connected) (hside : ∀ a c, G.Adj a c → side a ≠ side c) (x y : Fin n) :
    (G.dist x y % 2 = 0 ↔ side x = side y) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  rw [← hw]
  exact walk_parity G side hside w

theorem g1_lip_walk {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ)
    (hH : ∀ a c, G.Adj a c → |H a - H c| = 1) {x y : Fin n} (w : G.Walk x y) :
    H y - H x ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have h := abs_le.mp (le_of_eq (hH _ _ hadj))
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

theorem lip_dist {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected) (H : Fin n → ℤ)
    (hH : ∀ a c, G.Adj a c → |H a - H c| = 1) (x y : Fin n) :
    H y - H x ≤ (G.dist x y : ℤ) := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  rw [← hw]
  exact g1_lip_walk G H hH w

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

theorem mcshane {n p : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hconn : G.Connected) (hside : ∀ a c, G.Adj a c → side a ≠ side c)
    (tip : Fin (p+1) → Fin n) (htip : ∀ i, side (tip i) = false) (h : Fin (p+1) → ℤ)
    (hh : ∀ i j, 6 * (h j - h i) ≤ (G.dist (tip i) (tip j) : ℤ)) :
    ∃ H : Fin n → ℤ, (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6 * h i) := by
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
      simp only [bv]
      simp only [ite_true]
      omega
    · rw [hs] at hd ⊢
      have hm : m % 2 = 0 := hd.mpr rfl
      simp only [bv]
      simp only [Bool.false_eq_true, ite_false]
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
    rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)]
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

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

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
    (hside : ∀ a c, d.G.Adj a c → d.side a ≠ d.side c) (htip : ∀ i, d.side (d.tip i) = false)
    (g : Fin r → Bool) (z : Fin (k+1) → ℤ) :
    d.trace g z ↔ ∃ h, d.hsys g z h := by
  constructor
  · rintro ⟨h, H, f, mid, h0, _hf, hadj, htipH, hport, hseed, he⟩
    refine ⟨h, h0, ?_, ?_, fun e => (he e).2.2, ?_⟩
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
  · rintro ⟨h, ⟨h0, hport, hseed, hA, hdist⟩⟩
    obtain ⟨H, hadj, htipH⟩ := mcshane d.G d.side hconn hside d.tip htip h hdist
    refine ⟨h, H, fun a => ⟨(H a % 3).toNat, g3_fval_lt (H a)⟩, fun _ => 1, h0, ?_, hadj,
      htipH, ?_, ?_, ?_⟩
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

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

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

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

theorem g5_bdd_h {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (x w : Fin (p+1)) :
    BddAbove {t : ℤ | ∃ z h, d.hsys g z h ∧ t = h w - h x} := by
  refine ⟨(d.G.dist (d.tip x) (d.tip w) : ℤ), ?_⟩
  rintro t ⟨z, h, H, rfl⟩
  have h1 := H.2.2.2.2 x w
  have h0 : (0 : ℤ) ≤ (d.G.dist (d.tip x) (d.tip w) : ℤ) := by positivity
  omega

theorem g5_bv01 (b : Bool) : 0 ≤ bv b ∧ bv b ≤ 1 := by
  unfold bv; split_ifs <;> norm_num

theorem g5_bdd_z {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (i j : Fin (k+1)) :
    BddAbove {t : ℤ | ∃ z h, d.hsys g z h ∧ t = z j - z i} := by
  refine ⟨(d.G.dist (d.tip (d.port i)) (d.tip (d.port j)) : ℤ) + 1, ?_⟩
  rintro t ⟨z, h, H, rfl⟩
  have h1 := H.2.2.2.2 (d.port i) (d.port j)
  have h2 := H.2.1 i
  have h3 := H.2.1 j
  have b1 := g5_bv01 (d.bit i)
  have b2 := g5_bv01 (d.bit j)
  have h0 : (0 : ℤ) ≤ (d.G.dist (d.tip (d.port i)) (d.tip (d.port j)) : ℤ) := by positivity
  omega

theorem g5_ne_h {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (x w : Fin (p+1)) : {t : ℤ | ∃ z h, d.hsys g z h ∧ t = h w - h x}.Nonempty := by
  obtain ⟨z, h, H⟩ := hl
  exact ⟨_, z, h, H, rfl⟩

theorem g5_ne_z {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (i j : Fin (k+1)) : {t : ℤ | ∃ z h, d.hsys g z h ∧ t = z j - z i}.Nonempty := by
  obtain ⟨z, h, H⟩ := hl
  exact ⟨_, z, h, H, rfl⟩

theorem Dh_ge {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool)
    {z : Fin (k+1) → ℤ} {h : Fin (p+1) → ℤ} (H : d.hsys g z h) (x w : Fin (p+1)) :
    h w - h x ≤ d.Dh g x w := by
  unfold Dat.Dh
  exact le_csSup (g5_bdd_h d g x w) ⟨z, h, H, rfl⟩

theorem Dh_attain {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (x w : Fin (p+1)) : ∃ z h, d.hsys g z h ∧ d.Dh g x w = h w - h x := by
  unfold Dat.Dh
  obtain ⟨z, h, H, e⟩ := Int.csSup_mem (g5_ne_h d g hl x w) (g5_bdd_h d g x w)
  exact ⟨z, h, H, e⟩

theorem Dh_dist {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (x w : Fin (p+1)) : 6 * d.Dh g x w ≤ (d.G.dist (d.tip x) (d.tip w) : ℤ) := by
  obtain ⟨z, h, H, e⟩ := Dh_attain d g hl x w
  rw [e]
  exact H.2.2.2.2 x w

theorem Dh_self {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (x : Fin (p+1)) : d.Dh g x x = 0 := by
  obtain ⟨z, h, H, e⟩ := Dh_attain d g hl x x
  rw [e, sub_self]

theorem Dh_tri {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (x y w : Fin (p+1)) : d.Dh g x w ≤ d.Dh g x y + d.Dh g y w := by
  obtain ⟨z, h, H, e⟩ := Dh_attain d g hl x w
  have h1 := Dh_ge d g H x y
  have h2 := Dh_ge d g H y w
  rw [e]
  linarith

theorem D_ge {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool)
    {z : Fin (k+1) → ℤ} {h : Fin (p+1) → ℤ} (H : d.hsys g z h) (i j : Fin (k+1)) :
    z j - z i ≤ d.D g i j := by
  unfold Dat.D
  exact le_csSup (g5_bdd_z d g i j) ⟨z, h, H, rfl⟩

theorem D_attain {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (i j : Fin (k+1)) : ∃ z h, d.hsys g z h ∧ d.D g i j = z j - z i := by
  unfold Dat.D
  obtain ⟨z, h, H, e⟩ := Int.csSup_mem (g5_ne_z d g hl i j) (g5_bdd_z d g i j)
  exact ⟨z, h, H, e⟩

theorem D_self {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (i : Fin (k+1)) : d.D g i i = 0 := by
  obtain ⟨z, h, H, e⟩ := D_attain d g hl i i
  rw [e, sub_self]

theorem D_tri {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (i j a : Fin (k+1)) : d.D g i a ≤ d.D g i j + d.D g j a := by
  obtain ⟨z, h, H, e⟩ := D_attain d g hl i a
  have h1 := D_ge d g H i j
  have h2 := D_ge d g H j a
  rw [e]
  linarith

theorem Dh_port {n p q k r : ℕ} (d : Dat n p q k r) (g : Fin r → Bool) (hl : d.live g)
    (a b : Fin (k+1)) :
    d.Dh g (d.port a) (d.port b) = 2 * d.D g a b + bv (d.bit b) - bv (d.bit a) := by
  obtain ⟨z, h, H, e⟩ := Dh_attain d g hl (d.port a) (d.port b)
  have h1 := D_ge d g H a b
  have ha := H.2.1 a
  have hb := H.2.1 b
  obtain ⟨z', h', H', e'⟩ := D_attain d g hl a b
  have h2 := Dh_ge d g H' (d.port a) (d.port b)
  have ha' := H'.2.1 a
  have hb' := H'.2.1 b
  linarith

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

theorem closure_hsys {n p q k r : ℕ} (d : Dat n p q k r) (hbit0 : d.bit 0 = false)
    (hconv : ∀ e x y z, x ∈ d.A e → z ∈ d.A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ d.A e)
    (hreach : ∀ i, (∃ a, Relation.ReflTransGen d.link (d.port a) i) ∨
      (∃ b, Relation.ReflTransGen d.link (d.seed b) i))
    (g : Fin r → Bool) (hl : d.live g) (z : Fin (k+1) → ℤ) (hz0 : z 0 = 0)
    (hz : ∀ i j, z j - z i ≤ d.D g i j) : ∃ h, d.hsys g z h := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Fin (k+1) → Fin (p+1) → ℤ,
      ∀ a x, T a x = 2 * z a + bv (d.bit a) + d.Dh g (d.port a) x :=
    ⟨fun a x => 2 * z a + bv (d.bit a) + d.Dh g (d.port a) x, fun _ _ => rfl⟩
  obtain ⟨h, hle, hatt⟩ : ∃ h : Fin (p+1) → ℤ, (∀ a x, h x ≤ T a x) ∧ ∀ x, ∃ a, h x = T a x := by
    refine ⟨fun x => Finset.univ.inf' Finset.univ_nonempty (fun a => T a x),
      fun a x => Finset.inf'_le _ (Finset.mem_univ a), fun x => ?_⟩
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => T a x)
    exact ⟨a, ha⟩
  obtain ⟨zs, hs, Hs⟩ := id hl
  have Hs' := Hs
  obtain ⟨-, -, Hs3, -, -⟩ := Hs'

  have P2 : ∀ b, h (d.port b) = 2 * z b + bv (d.bit b) := by
    intro b
    apply le_antisymm
    · have := hle b (d.port b)
      rw [hT, Dh_self d g hl] at this
      linarith
    · obtain ⟨a, ha⟩ := hatt (d.port b)
      rw [ha, hT, Dh_port d g hl a b]
      have := hz a b
      linarith
  have P1 : h (d.port 0) = 0 := by
    rw [P2 0, hz0, hbit0]
    simp [bv]

  have key : ∀ x w, h w - h x ≤ d.Dh g x w := by
    intro x w
    obtain ⟨a, ha⟩ := hatt x
    have h1 := hle a w
    have h2 := Dh_tri d g hl (d.port a) x w
    rw [hT] at h1 ha
    linarith

  have tpar : ∀ a x, T a x % 2 = hs x % 2 := by
    intro a x
    obtain ⟨z0, h0, H0, he⟩ := Dh_attain d g hl (d.port a) x
    have H0' := H0
    obtain ⟨-, H02, -, -, -⟩ := H0'
    have hp := parity_agree d hreach g z0 zs h0 hs H0 Hs x
    have hTa : T a x = h0 x + 2 * (z a - z0 a) := by
      rw [hT, he, H02 a]
      ring
    omega
  have hpar : ∀ x, h x % 2 = hs x % 2 := by
    intro x
    obtain ⟨a, ha⟩ := hatt x
    rw [ha]
    exact tpar a x
  have P3 : ∀ b, h (d.seed b) % 2 = bv (g b) := by
    intro b
    rw [hpar]
    exact Hs3 b
  have P4 : ∀ e, h (d.v e) - h (d.u e) ∈ d.A e := by
    intro e
    obtain ⟨z1, h1, H1, e1⟩ := Dh_attain d g hl (d.u e) (d.v e)
    obtain ⟨z2, h2, H2, e2⟩ := Dh_attain d g hl (d.v e) (d.u e)
    have H1' := H1
    have H2' := H2
    obtain ⟨-, -, -, H14, -⟩ := H1'
    obtain ⟨-, -, -, H24, -⟩ := H2'
    have k1 := key (d.u e) (d.v e)
    have k2 := key (d.v e) (d.u e)
    have p1v := parity_agree d hreach g z1 zs h1 hs H1 Hs (d.v e)
    have p1u := parity_agree d hreach g z1 zs h1 hs H1 Hs (d.u e)
    have p2v := parity_agree d hreach g z2 zs h2 hs H2 Hs (d.v e)
    have p2u := parity_agree d hreach g z2 zs h2 hs H2 Hs (d.u e)
    have qv := hpar (d.v e)
    have qu := hpar (d.u e)
    apply hconv e (h2 (d.v e) - h2 (d.u e)) (h (d.v e) - h (d.u e)) (h1 (d.v e) - h1 (d.u e))
      (H24 e) (H14 e)
    · omega
    · omega
    · linarith
    · linarith
  have P5 : ∀ i j, 6 * (h j - h i) ≤ (d.G.dist (d.tip i) (d.tip j) : ℤ) := by
    intro i j
    have := key i j
    have := Dh_dist d g hl i j
    linarith
  refine ⟨h, ?_⟩
  unfold Dat.hsys
  exact ⟨P1, P2, P3, P4, P5⟩

end PEqualNP.Outside.L_lib_2754_aux

namespace PEqualNP.Outside.L_lib_2754_aux

theorem main_core {n p q k r : ℕ} (d : Dat n p q k r) (hconn : d.G.Connected)
    (hside : ∀ a c, d.G.Adj a c → d.side a ≠ d.side c) (htip : ∀ i, d.side (d.tip i) = false)
    (hbit0 : d.bit 0 = false)
    (hconv : ∀ e x y z, x ∈ d.A e → z ∈ d.A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ d.A e)
    (hreach : ∀ i, (∃ a, Relation.ReflTransGen d.link (d.port a) i) ∨
      (∃ b, Relation.ReflTransGen d.link (d.seed b) i)) :
    ∃ (live : (Fin r → Bool) → Bool) (D : (Fin r → Bool) → Fin (k+1) → Fin (k+1) → Int),
      ∀ g, (live g = true ↔ ∃ z, d.trace g z) ∧
        (∀ z, d.trace g z ↔ live g = true ∧ z 0 = 0 ∧ ∀ i j, z j-z i ≤ D g i j) ∧
        (live g = true → (∀ i, D g i i = 0) ∧
          (∀ i j a, D g i a ≤ D g i j+D g j a) ∧
          ∀ i, d.trace g (fun j => D g i j-D g i 0)) := by
  classical
  have hL : ∀ g, d.live g ↔ ∃ z, d.trace g z := fun g =>
    ⟨fun ⟨z, h, hh⟩ => ⟨z, (trace_iff d hconn hside htip g z).2 ⟨h, hh⟩⟩,
     fun ⟨z, hz⟩ => by
       obtain ⟨h, hh⟩ := (trace_iff d hconn hside htip g z).1 hz
       exact ⟨z, h, hh⟩⟩
  refine ⟨fun g => decide (d.live g), d.D, fun g => ?_⟩
  have hdl : decide (d.live g) = true ↔ d.live g := decide_eq_true_iff
  refine ⟨hdl.trans (hL g), fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun hl => ?_⟩
  · obtain ⟨h, hh⟩ := (trace_iff d hconn hside htip g z).1 hz
    refine ⟨hdl.2 ⟨z, h, hh⟩, ?_, fun i j => D_ge d g hh i j⟩
    have h1 := hh.1
    have h2 := hh.2.1 0
    rw [hbit0] at h2
    simp only [bv] at h2
    simp at h2
    omega
  · obtain ⟨hl, hz0, hzD⟩ := hz
    exact (trace_iff d hconn hside htip g z).2
      (closure_hsys d hbit0 hconv hreach g (hdl.1 hl) z hz0 hzD)
  · have hl' := hdl.1 hl
    refine ⟨D_self d g hl', D_tri d g hl', fun i => ?_⟩
    refine (trace_iff d hconn hside htip g _).2
      (closure_hsys d hbit0 hconv hreach g hl' _ (by simp) ?_)
    intro a b
    show d.D g i b - d.D g i 0 - (d.D g i a - d.D g i 0) ≤ d.D g a b
    have := D_tri d g hl' i a b
    linarith

end PEqualNP.Outside.L_lib_2754_aux

open PEqualNP.Outside.L_lib_2754_aux in
theorem PEqualNP.Outside.L_lib_2754 : (∀ n p q k r : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    ∃ (live : (Fin r → Bool) → Bool) (D : (Fin r → Bool) → T → T → Int),
      ∀ g, (live g = true ↔ ∃ z, trace g z) ∧
        (∀ z, trace g z ↔ live g = true ∧ z 0 = 0 ∧ ∀ i j, z j-z i ≤ D g i j) ∧
        (live g = true → (∀ i, D g i i = 0) ∧
          (∀ i j a, D g i a ≤ D g i j+D g j a) ∧
          ∀ i, trace g (fun j => D g i j-D g i 0))) := by
  intro n p q k r P T G side tip u v A port bit seed hconn hside htip hbit0 hconv link hreach trace
  exact main_core ⟨G, side, tip, u, v, A, port, bit, seed⟩ hconn hside htip hbit0 hconv hreach

