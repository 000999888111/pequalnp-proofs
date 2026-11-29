import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2878_aux

theorem walk_side {n : Nat} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) :
    ∀ (a b : Fin n) (p : G.Walk a b),
      (side a = side b → (p.length : Int) % 2 = 0) ∧ (side a ≠ side b → (p.length : Int) % 2 = 1) := by
  intro a b p
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    obtain ⟨i1, i2⟩ := ih
    have h1 := hside x y hxy
    have hl : ((SimpleGraph.Walk.cons hxy q).length : Int) = (q.length : Int) + 1 := by
      simp [SimpleGraph.Walk.length_cons]
    rw [hl]
    refine ⟨?_, ?_⟩
    · intro hs
      have h3 : side y ≠ side z := fun h => h1 (hs.trans h.symm)
      have := i2 h3
      omega
    · intro hs
      have h3 : side y = side z := by
        cases hx : side x <;> cases hy : side y <;> cases hz : side z <;> simp_all
      have := i1 h3
      omega

theorem walk_H {n : Nat} (G : SimpleGraph (Fin n)) (H : Fin n → Int)
    (hH : ∀ a b, G.Adj a b → |H a - H b| = 1) :
    ∀ (a b : Fin n) (p : G.Walk a b),
      (H a - H b - (p.length : Int)) % 2 = 0 ∧ H a - H b ≤ (p.length : Int) ∧ H b - H a ≤ (p.length : Int) := by
  intro a b p
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    obtain ⟨i3, i4, i5⟩ := ih
    have h2 := hH x y hxy
    have hl : ((SimpleGraph.Walk.cons hxy q).length : Int) = (q.length : Int) + 1 := by
      simp [SimpleGraph.Walk.length_cons]
    rw [hl]
    have e2 : H x - H y = 1 ∨ H x - H y = -1 := by
      rcases abs_cases (H x - H y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    rcases e2 with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega

theorem dist_side {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.Connected) (side : Fin n → Bool)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) (a b : Fin n) :
    (side a = side b → (G.dist a b : Int) % 2 = 0) ∧ (side a ≠ side b → (G.dist a b : Int) % 2 = 1) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  rw [← hp]
  exact walk_side G side hside a b p

theorem dist_H {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.Connected) (H : Fin n → Int)
    (hH : ∀ a b, G.Adj a b → |H a - H b| = 1) (a b : Fin n) :
    (H a - H b - (G.dist a b : Int)) % 2 = 0 ∧ H a - H b ≤ (G.dist a b : Int) ∧
      H b - H a ≤ (G.dist a b : Int) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  rw [← hp]
  exact walk_H G H hH a b p

noncomputable def ext {n : Nat} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (hP : P.Nonempty)
    (h : Fin n → Int) (x : Fin n) : Int :=
  P.inf' hP (fun a => h a + (G.dist a x : Int))

theorem ext_le {n : Nat} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (hP : P.Nonempty)
    (h : Fin n → Int) (x a : Fin n) (ha : a ∈ P) : ext G P hP h x ≤ h a + (G.dist a x : Int) :=
  Finset.inf'_le (fun a => h a + (G.dist a x : Int)) ha

theorem ext_eq {n : Nat} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (hP : P.Nonempty)
    (h : Fin n → Int) (x : Fin n) : ∃ a ∈ P, ext G P hP h x = h a + (G.dist a x : Int) :=
  Finset.exists_mem_eq_inf' hP (fun a => h a + (G.dist a x : Int))

theorem ext_adj {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.Connected) (P : Finset (Fin n)) (hP : P.Nonempty)
    (h : Fin n → Int) (x y : Fin n) (hxy : G.Adj x y) : ext G P hP h y ≤ ext G P hP h x + 1 := by
  obtain ⟨a, ha, hax⟩ := ext_eq G P hP h x
  have h1 := ext_le G P hP h y a ha
  have h2 : G.dist a y ≤ G.dist a x + G.dist x y := hG.dist_triangle
  have h3 : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxy
  have h4 : (G.dist a y : Int) ≤ (G.dist a x : Int) + 1 := by
    rw [h3] at h2; exact_mod_cast h2
  omega

theorem ext_par {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.Connected) (side : Fin n → Bool)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) (P : Finset (Fin n)) (hP : P.Nonempty)
    (hPs : ∀ a ∈ P, side a = false) (h : Fin n → Int) (hev : ∀ a, h a % 2 = 0) (x : Fin n) :
    (side x = false → ext G P hP h x % 2 = 0) ∧ (side x = true → ext G P hP h x % 2 = 1) := by
  obtain ⟨a, ha, hax⟩ := ext_eq G P hP h x
  have d := dist_side G hG side hside a x
  have he := hev a
  have hsa := hPs a ha
  constructor
  · intro hx
    have := d.1 (hsa.trans hx.symm)
    omega
  · intro hx
    have := d.2 (by rw [hsa, hx]; decide)
    omega

theorem ext_step {n : Nat} (G : SimpleGraph (Fin n)) (hG : G.Connected) (side : Fin n → Bool)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) (P : Finset (Fin n)) (hP : P.Nonempty)
    (hPs : ∀ a ∈ P, side a = false) (h : Fin n → Int) (hev : ∀ a, h a % 2 = 0) (x y : Fin n)
    (hxy : G.Adj x y) : |ext G P hP h x - ext G P hP h y| = 1 := by
  have a1 := ext_adj G hG P hP h x y hxy
  have a2 := ext_adj G hG P hP h y x hxy.symm
  have px := ext_par G hG side hside P hP hPs h hev x
  have py := ext_par G hG side hside P hP hPs h hev y
  have hs := hside x y hxy
  have hne : ext G P hP h x % 2 ≠ ext G P hP h y % 2 := by
    cases hx : side x <;> cases hy : side y
    · exact absurd (hx.trans hy.symm) hs
    · have := px.1 hx; have := py.2 hy; omega
    · have := px.2 hx; have := py.1 hy; omega
    · exact absurd (hx.trans hy.symm) hs
  rcases abs_cases (ext G P hP h x - ext G P hP h y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega

theorem ext_pin {n : Nat} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (hP : P.Nonempty)
    (h : Fin n → Int) (hc : ∀ a ∈ P, ∀ b ∈ P, h a ≤ h b + (G.dist b a : Int)) (a : Fin n) (ha : a ∈ P) :
    ext G P hP h a = h a := by
  apply le_antisymm
  · have := ext_le G P hP h a a ha
    rw [SimpleGraph.dist_self] at this
    simpa using this
  · exact Finset.le_inf' hP _ (fun b hb => hc a ha b hb)

def col (z : Int) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

theorem col_val (z : Int) : z % 3 = (((col z).val : Nat) : Int) := by
  simp only [col]
  omega

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

abbrev Node (n p : ℕ) := Fin 2 ⊕ (Fin (p+1) × Fin (2*n))

abbrev Edg (n q : ℕ) := Fin q × Option (Fin 2 × Fin (2*n))

def sV {n p : ℕ} : Node n p := Sum.inl 0
def tV {n p : ℕ} : Node n p := Sum.inl 1
def idxV {n p : ℕ} (i : Fin (p+1)) (a : Fin (2*n)) : Node n p := Sum.inr (i, a)

def lev {n p : ℕ} (i : Fin (p+1)) (k : ℤ) : Node n p :=
  if k ≤ -(n:ℤ) then sV else if (n:ℤ) < k then tV else
    if hk : (k + n - 1).toNat < 2*n then idxV i ⟨(k + n - 1).toNat, hk⟩ else tV

def Bnd (n : ℕ) {p : ℕ} (h : Fin (p+1) → ℤ) : Prop := ∀ i, -(n:ℤ) ≤ h i ∧ h i ≤ (n:ℤ)

def ReadsV {n p : ℕ} (x : Node n p → Bool) (h : Fin (p+1) → ℤ) : Prop :=
  Bnd n h ∧ ∀ i (a : Fin (2*n)), x (idxV i a) = decide ((a.val : ℤ) + 1 - (n : ℤ) ≤ h i)

def ArcC {p : ℕ} (i : Fin (p+1)) (k : ℤ) (j : Fin (p+1)) (k' : ℤ) : Prop := j = i ∧ k = k' + 1

def Excl {p : ℕ} (bit : Fin (p+1) → Bool) (i : Fin (p+1)) (m : ℤ) : Prop :=
  m % 2 ≠ (if bit i then 1 else 0) ∨ (i = 0 ∧ m ≠ 0)

def ArcX {p : ℕ} (bit : Fin (p+1) → Bool) (i : Fin (p+1)) (k : ℤ) (j : Fin (p+1)) (k' : ℤ) : Prop :=
  j = i ∧ k' = k + 1 ∧ Excl bit i k

def ArcD {n p : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n)
    (i : Fin (p+1)) (k : ℤ) (j : Fin (p+1)) (k' : ℤ) : Prop :=
  k' = k - (G.dist (tip i) (tip j) : ℤ) / 6

def ArcW {p q : ℕ} (u v : Fin q → Fin (p+1)) (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool)
    (e : Fin q) (i : Fin (p+1)) (k : ℤ) (j : Fin (p+1)) (k' : ℤ) : Prop :=
  (k' = k - 1 ∧ ((i = u e ∧ j = v e) ∨ (i = v e ∧ j = u e))) ∨
  ((1:ℤ) ∉ A e ∧ i = v e ∧ j = u e ∧ k' = k) ∨
  ((-1:ℤ) ∉ A e ∧ i = u e ∧ j = v e ∧ k' = k) ∨
  ((0:ℤ) ∉ A e ∧ bit (u e) = bit (v e) ∧ i = u e ∧ j = u e ∧ k' = k + 1)

def Arc {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool)
    (i : Fin (p+1)) (k : ℤ) (j : Fin (p+1)) (k' : ℤ) : Prop :=
  ArcC i k j k' ∨ ArcX bit i k j k' ∨ ArcD G tip i k j k' ∨ ∃ e, ArcW u v A bit e i k j k'

def SemOK {p : ℕ} (R : Fin (p+1) → ℤ → Fin (p+1) → ℤ → Prop) (h : Fin (p+1) → ℤ) : Prop :=
  ∀ i k j k', R i k j k' → k ≤ h i → k' ≤ h j

def HardV {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (a b : Node n p) : Prop :=
  ∃ i k j k', Arc G tip u v A bit i k j k' ∧ a = lev i k ∧ b = lev j k'

def LiveV {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (x : Node n p → Bool) : Prop :=
  x sV = true ∧ x tV = false ∧ ∀ a b, HardV G tip u v A bit a b → x a = true → x b = true

def Leg {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (h : Fin (p+1) → ℤ) : Prop :=
  h 0 = 0 ∧ (∀ i, h i % 2 = (if bit i then 1 else 0)) ∧
    (∀ i j, 6 * (h i - h j) ≤ (G.dist (tip i) (tip j) : ℤ)) ∧ ∀ e, h (v e) - h (u e) ∈ A e

def encV {n p : ℕ} (h : Fin (p+1) → ℤ) : Node n p → Bool
  | Sum.inl a => decide (a = 0)
  | Sum.inr (i, a) => decide ((a.val : ℤ) + 1 - (n : ℤ) ≤ h i)

def dec {n p : ℕ} (x : Node n p → Bool) (i : Fin (p+1)) : ℤ :=
  -(n:ℤ) + ((Finset.univ.filter (fun a : Fin (2*n) => x (idxV i a) = true)).card : ℤ)

def tailE {n p q : ℕ} (u v : Fin q → Fin (p+1)) (bit : Fin (p+1) → Bool) : Edg n q → Node n p
  | (e, none) => if bit (u e) = bit (v e) then sV else tV
  | (e, some (b, a)) => if b = 0 then idxV (v e) a else idxV (u e) a

def headE {n p q : ℕ} (u v : Fin q → Fin (p+1)) : Edg n q → Node n p
  | (_, none) => tV
  | (e, some (b, a)) => if b = 0 then idxV (u e) a else idxV (v e) a

def tagE {n q : ℕ} : Edg n q → Fin q × ℤ
  | (e, none) => (e, 0)
  | (e, some (b, _)) => (e, if b = 0 then 1 else -1)

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g1_legal {n p q : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : Fin (p+1) → Fin n)
    (u v : Fin q → Fin (p+1)) (A : Fin q → Finset ℤ) (hG : G.Connected)
    (hside : ∀ a b, G.Adj a b → side a ≠ side b) (htip : ∀ i, side (tip i) = false)
    (h : Fin (p+1) → ℤ) :
    (∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        (∀ a, H a % 3 = ((f a).val : Int)) ∧ (∀ a b, G.Adj a b → |H a - H b| = 1) ∧
        (∀ i, H (tip i) = 6*h i) ∧ ∀ e, mid e ≠ f (tip (u e)) ∧
          mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e) ↔
      (∀ i j, 6 * (h i - h j) ≤ (G.dist (tip i) (tip j) : ℤ)) ∧ ∀ e, h (v e) - h (u e) ∈ A e := by
  classical
  constructor
  · rintro ⟨H, f, mid, hf, hH, hpin, hw⟩
    refine ⟨fun i j => ?_, fun e => (hw e).2.2⟩
    have := (dist_H G hG H hH (tip i) (tip j)).2.1
    rw [hpin i, hpin j] at this
    linarith
  · rintro ⟨hd, hw⟩
    let g : Fin n → Fin (p+1) := Function.invFun tip
    have hg : ∀ i, tip (g (tip i)) = tip i := fun i => Function.invFun_eq ⟨i, rfl⟩
    have hgh : ∀ i, h (g (tip i)) = h i := by
      intro i
      have h1 := hd i (g (tip i))
      have h2 := hd (g (tip i)) i
      rw [hg i, SimpleGraph.dist_self] at h1 h2
      push_cast at h1 h2
      omega
    let hv : Fin n → ℤ := fun a => 6 * h (g a)
    let P : Finset (Fin n) := Finset.univ.image tip
    have hmem : ∀ i, tip i ∈ P := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hP : P.Nonempty := ⟨tip 0, hmem 0⟩
    have hPs : ∀ a ∈ P, side a = false := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      exact htip i
    have hev : ∀ a, hv a % 2 = 0 := fun a => by simp only [hv]; omega
    have hc : ∀ a ∈ P, ∀ b ∈ P, hv a ≤ hv b + (G.dist b a : ℤ) := by
      intro a ha b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb
      have := hd i j
      show 6 * h (g (tip i)) ≤ 6 * h (g (tip j)) + (G.dist (tip j) (tip i) : ℤ)
      rw [hgh, hgh, SimpleGraph.dist_comm]
      linarith
    let H := ext G P hP hv
    have hpin : ∀ i, H (tip i) = 6 * h i := by
      intro i
      have := ext_pin G P hP hv hc (tip i) (hmem i)
      show ext G P hP hv (tip i) = _
      rw [this]
      show 6 * h (g (tip i)) = _
      rw [hgh]
    refine ⟨H, fun a => col (H a), fun _ => 1, fun a => col_val (H a), ?_, hpin, ?_⟩
    · intro a b hab
      exact ext_step G hG side hside P hP hPs hv hev a b hab
    · intro e
      have hne : ∀ k, (1 : Fin 3) ≠ col (H (tip k)) := by
        intro k heq
        have := col_val (H (tip k))
        rw [← heq, hpin k] at this
        simp at this
        omega
      exact ⟨hne _, hne _, hw e⟩

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g2_dist_lt {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (a b : Fin n) :
    G.dist a b < n := by
  classical
  obtain ⟨w⟩ := hG.preconnected a b
  have h1 : G.dist a b ≤ w.bypass.length := SimpleGraph.dist_le _
  have h2 : w.bypass.length < Fintype.card (Fin n) := (w.bypass_isPath).length_lt
  simp only [Fintype.card_fin] at h2
  omega

theorem g2_bound {n p : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (tip : Fin (p+1) → Fin n)
    (h : Fin (p+1) → ℤ) (h0 : h 0 = 0)
    (hd : ∀ i j, 6 * (h i - h j) ≤ (G.dist (tip i) (tip j) : ℤ)) : Bnd n h := by
  intro i
  have a1 := hd i 0
  have a2 := hd 0 i
  have b1 := g2_dist_lt G hG (tip i) (tip 0)
  have b2 := g2_dist_lt G hG (tip 0) (tip i)
  rw [h0] at a1 a2
  constructor <;> omega

theorem g2_wall {p q : ℕ} (u v : Fin q → Fin (p+1)) (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool)
    (hA : ∀ e t, t ∈ A e → |t| ≤ 1) (h : Fin (p+1) → ℤ)
    (hpar : ∀ i, h i % 2 = (if bit i then 1 else 0)) (hw : ∀ e, h (v e) - h (u e) ∈ A e) (e : Fin q) :
    |h (v e) - h (u e)| ≤ 1 ∧ (bit (u e) = bit (v e) ↔ h (v e) = h (u e)) := by
  have hb := hA e _ (hw e)
  refine ⟨hb, ?_⟩
  have hu := hpar (u e)
  have hv := hpar (v e)
  rw [abs_le] at hb
  obtain ⟨hb1, hb2⟩ := hb
  cases hbu : bit (u e) <;> cases hbv : bit (v e) <;> simp [hbu, hbv] at hu hv ⊢ <;> omega

theorem g2_cardN (n p : ℕ) : Fintype.card (Node n p) ≤ 2 + 2*n*(p+1) := by
  simp [Node, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem g2_cardM (n q : ℕ) : Fintype.card (Edg n q) ≤ (4*n+1)*q := by
  simp [Edg, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  nlinarith

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g3_lev_idx {n p : ℕ} (i : Fin (p+1)) (a : Fin (2*n)) :
    (lev i ((a.val : ℤ) + 1 - (n : ℤ)) : Node n p) = idxV i a := by
  have ha := a.isLt
  unfold lev
  split_ifs with h1 h2 h3
  · omega
  · omega
  · simp only [idxV, Sum.inr.injEq, Prod.mk.injEq, true_and]
    ext
    simp only
    omega
  · omega

theorem g3_lev {n p : ℕ} (x : Node n p → Bool) (h : Fin (p+1) → ℤ) (hs : x sV = true) (ht : x tV = false)
    (hr : ReadsV x h) (i : Fin (p+1)) (k : ℤ) : x (lev i k) = decide (k ≤ h i) := by
  have hb := hr.1 i
  unfold lev
  split_ifs with h1 h2 h3
  · rw [hs, eq_comm, decide_eq_true_iff]
    omega
  · rw [ht, eq_comm, decide_eq_false_iff_not]
    omega
  · rw [hr.2]
    simp only [decide_eq_decide]
    omega
  · omega

theorem g3_hard {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (x : Node n p → Bool) (h : Fin (p+1) → ℤ)
    (hs : x sV = true) (ht : x tV = false) (hr : ReadsV x h) :
    (∀ a b, HardV G tip u v A bit a b → x a = true → x b = true) ↔ SemOK (Arc G tip u v A bit) h := by
  constructor
  · intro H i k j k' harc hk
    have := H (lev i k) (lev j k') ⟨i, k, j, k', harc, rfl, rfl⟩
    rw [g3_lev x h hs ht hr, g3_lev x h hs ht hr] at this
    simpa using this (decide_eq_true hk)
  · rintro H a b ⟨i, k, j, k', harc, rfl, rfl⟩ hxa
    rw [g3_lev x h hs ht hr] at hxa ⊢
    simp only [decide_eq_true_eq] at hxa ⊢
    exact H i k j k' harc hxa

theorem g3_enc {n p : ℕ} (h : Fin (p+1) → ℤ) (hb : Bnd n h) :
    (encV h : Node n p → Bool) sV = true ∧ (encV h : Node n p → Bool) tV = false ∧ ReadsV (encV h : Node n p → Bool) h := by
  refine ⟨rfl, rfl, hb, fun i a => rfl⟩

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g4_step {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (x : Node n p → Bool)
    (hl : LiveV G tip u v A bit x) (i : Fin (p+1)) (a b : Fin (2*n)) (hab : b.val = a.val + 1)
    (hb : x (idxV i b) = true) : x (idxV i a) = true := by
  refine hl.2.2 (idxV i b) (idxV i a) ⟨i, (b.val : ℤ) + 1 - n, i, (a.val : ℤ) + 1 - n,
    Or.inl ⟨rfl, ?_⟩, (g3_lev_idx i b).symm, (g3_lev_idx i a).symm⟩ hb
  omega

theorem g4_mono {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (x : Node n p → Bool)
    (hl : LiveV G tip u v A bit x) (i : Fin (p+1)) :
    ∀ (d : ℕ) (a b : Fin (2*n)), b.val = a.val + d → x (idxV i b) = true → x (idxV i a) = true := by
  intro d
  induction d with
  | zero =>
    intro a b hab hb
    have : a = b := Fin.ext (by omega)
    subst this
    exact hb
  | succ d ih =>
    intro a b hab hb
    have hlt : a.val + d < 2*n := by have := b.isLt; omega
    exact ih a ⟨a.val + d, hlt⟩ rfl (g4_step G tip u v A bit x hl i ⟨a.val + d, hlt⟩ b (by simp; omega) hb)

theorem g4_dec {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (x : Node n p → Bool)
    (hl : LiveV G tip u v A bit x) : ReadsV x (dec x) := by
  have mono : ∀ i (a b : Fin (2*n)), a ≤ b → x (idxV i b) = true → x (idxV i a) = true := by
    intro i a b hab hb
    have := Fin.le_def.mp hab
    exact g4_mono G tip u v A bit x hl i (b.val - a.val) a b (by omega) hb
  have key : ∀ i (a : Fin (2*n)), x (idxV i a) = true ↔
      a.val < (Finset.univ.filter (fun a : Fin (2*n) => x (idxV i a) = true)).card := by
    intro i a
    constructor
    · intro ha
      have hsub : Finset.Iic a ⊆ Finset.univ.filter (fun a : Fin (2*n) => x (idxV i a) = true) := by
        intro b hb
        simp only [Finset.mem_Iic] at hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mono i b a hb ha
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hc
      by_contra ha
      have hsub : Finset.univ.filter (fun a : Fin (2*n) => x (idxV i a) = true) ⊆ Finset.Iio a := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp only [Finset.mem_Iio]
        by_contra hba
        exact ha (mono i a b (not_lt.mp hba) hb)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  refine ⟨fun i => ⟨?_, ?_⟩, fun i a => ?_⟩
  · simp only [dec]; omega
  · have := Finset.card_le_univ (Finset.univ.filter (fun a : Fin (2*n) => x (idxV i a) = true))
    rw [Fintype.card_fin] at this
    simp only [dec]; omega
  · apply Bool.eq_iff_iff.mpr
    rw [key i a, decide_eq_true_iff]
    simp only [dec]
    constructor <;> intro <;> omega

theorem g4_uniq_x {n p : ℕ} (x y : Node n p → Bool) (h : Fin (p+1) → ℤ)
    (hxs : x sV = true) (hxt : x tV = false) (hys : y sV = true) (hyt : y tV = false)
    (hx : ReadsV x h) (hy : ReadsV y h) : x = y := by
  funext z
  match z with
  | Sum.inl 0 => exact hxs.trans hys.symm
  | Sum.inl 1 => exact hxt.trans hyt.symm
  | Sum.inr (i, a) => exact (hx.2 i a).trans (hy.2 i a).symm

theorem g4_le {n p : ℕ} (x : Node n p → Bool) (h h' : Fin (p+1) → ℤ)
    (hr : ReadsV x h) (hr' : ReadsV x h') (i : Fin (p+1)) : h' i ≤ h i := by
  by_contra hlt
  have b := hr.1 i
  have b' := hr'.1 i
  have ha : (h' i + n - 1).toNat < 2*n := by omega
  have e : (((⟨(h' i + n - 1).toNat, ha⟩ : Fin (2*n)).val : ℤ) + 1 - (n : ℤ)) = h' i := by
    simp only []; omega
  have r := hr.2 i ⟨(h' i + n - 1).toNat, ha⟩
  have r' := hr'.2 i ⟨(h' i + n - 1).toNat, ha⟩
  rw [e] at r r'
  rw [r] at r'
  simp at r'
  omega

theorem g4_uniq_h {n p : ℕ} (x : Node n p → Bool) (h h' : Fin (p+1) → ℤ)
    (hr : ReadsV x h) (hr' : ReadsV x h') : h = h' := by
  funext i
  exact le_antisymm (g4_le x h' h hr' hr i) (g4_le x h h' hr hr' i)

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g5_sem {n p q : ℕ} (G : SimpleGraph (Fin n)) (tip : Fin (p+1) → Fin n) (u v : Fin q → Fin (p+1))
    (A : Fin q → Finset ℤ) (bit : Fin (p+1) → Bool) (hA : ∀ e t, t ∈ A e → |t| ≤ 1)
    (h : Fin (p+1) → ℤ) : SemOK (Arc G tip u v A bit) h ↔ Leg G tip u v A bit h := by
  constructor
  · intro hS
    have hX : ∀ i, ¬ Excl bit i (h i) := by
      intro i hE
      have := hS i (h i) i (h i + 1) (Or.inr (Or.inl ⟨rfl, rfl, hE⟩)) le_rfl
      omega
    have hpar : ∀ i, h i % 2 = (if bit i then 1 else 0) := by
      intro i
      by_contra hc
      exact hX i (Or.inl hc)
    have h0 : h 0 = 0 := by
      by_contra hc
      exact hX 0 (Or.inr ⟨rfl, hc⟩)
    refine ⟨h0, hpar, ?_, ?_⟩
    · intro i j
      have := hS i (h i) j (h i - (G.dist (tip i) (tip j) : ℤ) / 6)
        (Or.inr (Or.inr (Or.inl rfl))) le_rfl
      omega
    · intro e
      have h1 := hS (u e) (h (u e)) (v e) (h (u e) - 1)
        (Or.inr (Or.inr (Or.inr ⟨e, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩))) le_rfl
      have h2 := hS (v e) (h (v e)) (u e) (h (v e) - 1)
        (Or.inr (Or.inr (Or.inr ⟨e, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩))) le_rfl
      by_contra hn
      have hd : h (v e) - h (u e) = 1 ∨ h (v e) - h (u e) = 0 ∨ h (v e) - h (u e) = -1 := by
        omega
      rcases hd with hd | hd | hd
      · have h1A : (1:ℤ) ∉ A e := by rw [← hd]; exact hn
        have := hS (v e) (h (v e)) (u e) (h (v e))
          (Or.inr (Or.inr (Or.inr ⟨e, Or.inr (Or.inl ⟨h1A, rfl, rfl, rfl⟩)⟩))) le_rfl
        omega
      · have h0A : (0:ℤ) ∉ A e := by rw [← hd]; exact hn
        have hb : bit (u e) = bit (v e) := by
          have p1 := hpar (u e)
          have p2 := hpar (v e)
          have hm : h (u e) % 2 = h (v e) % 2 := by omega
          cases hu : bit (u e) <;> cases hv : bit (v e) <;> simp [hu, hv] at p1 p2 ⊢ <;> omega
        have := hS (u e) (h (u e)) (u e) (h (u e) + 1)
          (Or.inr (Or.inr (Or.inr ⟨e, Or.inr (Or.inr (Or.inr ⟨h0A, hb, rfl, rfl, rfl⟩))⟩))) le_rfl
        omega
      · have hmA : (-1:ℤ) ∉ A e := by rw [← hd]; exact hn
        have := hS (u e) (h (u e)) (v e) (h (u e))
          (Or.inr (Or.inr (Or.inr ⟨e, Or.inr (Or.inr (Or.inl ⟨hmA, rfl, rfl, rfl⟩))⟩))) le_rfl
        omega
  · rintro ⟨h0, hpar, hD, hW⟩ i k j k' hR hk
    rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hE⟩ | hD' | ⟨e, hW'⟩
    · omega
    · rcases eq_or_lt_of_le hk with hk' | hk'
      · exfalso
        subst hk'
        rcases hE with hE | ⟨rfl, hE⟩
        · exact hE (hpar _)
        · exact hE h0
      · omega
    · unfold ArcD at hD'
      subst hD'
      have := hD i j
      omega
    · have hmem := hW e
      have hd := hA e _ hmem
      rw [abs_le] at hd
      rcases hW' with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, rfl, rfl, rfl⟩ | ⟨h1, rfl, rfl, rfl⟩ |
          ⟨h0A, hb, rfl, rfl, rfl⟩
      · omega
      · omega
      · have : h (v e) - h (u e) ≠ 1 := by
          intro h'; rw [h'] at hmem; exact h1 hmem
        omega
      · have : h (v e) - h (u e) ≠ -1 := by
          intro h'; rw [h'] at hmem; exact h1 hmem
        omega
      · exfalso
        have hm : h (u e) % 2 = h (v e) % 2 := by rw [hpar, hpar, hb]
        have : h (v e) - h (u e) = 0 := by omega
        rw [this] at hmem
        exact h0A hmem

end PEqualNP.Outside.L_lib_2878_aux

namespace PEqualNP.Outside.L_lib_2878_aux

theorem g6_count {n p q : ℕ} (u v : Fin q → Fin (p+1)) (bit : Fin (p+1) → Bool)
    (x : Node n p → Bool) (h : Fin (p+1) → ℤ) (hs : x sV = true) (ht : x tV = false)
    (hr : ReadsV x h) (e : Fin q) (hd : |h (v e) - h (u e)| ≤ 1)
    (hpar : bit (u e) = bit (v e) ↔ h (v e) = h (u e)) (d : ℤ) :
    (Finset.univ.filter (fun j : Edg n q => tagE j = (e, d) ∧ x (tailE u v bit j) = true ∧
      x (headE u v j) = false)).card = (if h (v e) - h (u e) = d then 1 else 0) := by
  obtain ⟨hB, hx⟩ := hr
  have hBu := hB (u e)
  have hBv := hB (v e)
  rw [abs_le] at hd
  split_ifs with hdd
  · rw [Finset.card_eq_one]
    have hd3 : d = 0 ∨ d = 1 ∨ d = -1 := by omega
    rcases hd3 with rfl | rfl | rfl
    · refine ⟨(e, none), ?_⟩
      ext ⟨e', o⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases o with _ | ⟨b, a⟩
      · have hb : bit (u e) = bit (v e) := hpar.mpr (by omega)
        constructor
        · intro hm
          simp [tagE] at hm
          simp [hm.1]
        · intro hm
          simp at hm
          subst hm
          simp [tagE, tailE, headE, hb, hs, ht]
      · fin_cases b <;> simp [tagE]
    · refine ⟨(e, some (0, ⟨(h (v e) + n - 1).toNat, by omega⟩)), ?_⟩
      ext ⟨e', o⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases o with _ | ⟨b, a⟩
      · simp [tagE]
      · fin_cases b
        · simp [tagE, tailE, headE, hx]
          rintro rfl
          simp only [Fin.ext_iff]
          constructor
          · intro hh
            omega
          · intro hh
            omega
        · simp [tagE]
    · refine ⟨(e, some (1, ⟨(h (u e) + n - 1).toNat, by omega⟩)), ?_⟩
      ext ⟨e', o⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases o with _ | ⟨b, a⟩
      · simp [tagE]
      · fin_cases b
        · simp [tagE]
        · simp [tagE, tailE, headE, hx]
          rintro rfl
          simp only [Fin.ext_iff]
          constructor
          · intro hh
            omega
          · intro hh
            omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨e', o⟩ _ ⟨htag, hT, hH⟩
    rcases o with _ | ⟨b, a⟩
    · simp [tagE] at htag
      obtain ⟨rfl, rfl⟩ := htag
      simp [tailE] at hT
      by_cases hb : bit (u e') = bit (v e')
      · exact hdd (by have := hpar.mp hb; omega)
      · simp [hb, ht] at hT
    · fin_cases b
      · simp [tagE] at htag
        obtain ⟨rfl, rfl⟩ := htag
        simp [tailE, headE, hx] at hT hH
        omega
      · simp [tagE] at htag
        obtain ⟨rfl, rfl⟩ := htag
        simp [tailE, headE, hx] at hT hH
        omega

end PEqualNP.Outside.L_lib_2878_aux

open PEqualNP.Outside.L_lib_2878_aux in
theorem PEqualNP.Outside.L_lib_2878 : (∀ n p q : Nat, let P := Fin (p+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (bit : P → Bool),
    G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
    (∀ i, side (tip i) = false) → bit 0 = false → (∀ e t, t ∈ A e → |t| ≤ 1) →
    let legal := fun h : P → Int =>
      h 0 = 0 ∧ (∀ i, h i % 2 = (if bit i then 1 else 0)) ∧
      ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        (∀ a, H a % 3 = ((f a).val : Int)) ∧ (∀ a b, G.Adj a b → |H a - H b| = 1) ∧
        (∀ i, H (tip i) = 6*h i) ∧ ∀ e, mid e ≠ f (tip (u e)) ∧
          mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    ∃ N M : Nat, N ≤ 2 + 2*n*(p+1) ∧ M ≤ (4*n+1)*q ∧
      ∃ (s t : Fin N) (idx : P → Fin (2*n) → Fin N) (hard : Fin N → Fin N → Prop)
          (tail head : Fin M → Fin N) (tag : Fin M → Fin q × Int),
        let live := fun x : Fin N → Bool =>
          x s = true ∧ x t = false ∧ ∀ i j, hard i j → x i = true → x j = true
        let reads := fun (x : Fin N → Bool) (h : P → Int) =>
          (∀ i, -(n : Int) ≤ h i ∧ h i ≤ (n : Int)) ∧
          ∀ i a, x (idx i a) = decide ((a.val : Int)+1-(n : Int) ≤ h i)
        (∀ h, legal h → ∃! x, live x ∧ reads x h) ∧
        (∀ x, live x → ∃! h, legal h ∧ reads x h) ∧
        ∀ x h, live x → reads x h → ∀ e d,
          (Finset.univ.filter (fun j => tag j = (e,d) ∧ x (tail j) = true ∧
            x (head j) = false)).card = (if h (v e)-h (u e) = d then 1 else 0)) := by
  intro n p q P G side tip u v A bit hG hside htip _hbit hA legal
  have hleg : ∀ h : Fin (p+1) → ℤ, legal h ↔ Leg G tip u v A bit h := by
    intro h
    simp only [legal, Leg]
    rw [g1_legal G side tip u v A hG hside htip h]
  let σ := Fintype.equivFin (Node n p)
  let τ := Fintype.equivFin (Edg n q)
  refine ⟨Fintype.card (Node n p), Fintype.card (Edg n q), g2_cardN n p, g2_cardM n q,
    σ sV, σ tV, fun i a => σ (idxV i a), fun a b => HardV G tip u v A bit (σ.symm a) (σ.symm b),
    fun j => σ (tailE u v bit (τ.symm j)), fun j => σ (headE u v (τ.symm j)),
    fun j => tagE (τ.symm j), ?_⟩
  intro live reads
  have hlive : ∀ x, live x ↔ LiveV G tip u v A bit (fun a => x (σ a)) := by
    intro x
    simp only [live, LiveV]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun a b hab hx => h3 (σ a) (σ b) (by simpa using hab) hx⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun a b hab hx => ?_⟩
      have := h3 (σ.symm a) (σ.symm b) hab (by simpa using hx)
      simpa using this
  have hreads : ∀ x h, reads x h ↔ ReadsV (fun a => x (σ a)) h := fun x h => Iff.rfl

  have hLeg : ∀ (y : Node n p → Bool) (h : Fin (p+1) → ℤ), LiveV G tip u v A bit y → ReadsV y h →
      Leg G tip u v A bit h := fun y h hl hr =>
    (g5_sem G tip u v A bit hA h).1 ((g3_hard G tip u v A bit y h hl.1 hl.2.1 hr).1 hl.2.2)
  refine ⟨fun h hl => ?_, fun x hx => ?_, fun x h hx hr e d => ?_⟩
  ·
    have hL := (hleg h).1 hl
    have hb := g2_bound G hG tip h hL.1 hL.2.2.1
    obtain ⟨es, et, er⟩ := g3_enc (p := p) h hb
    refine ⟨fun b => encV h (σ.symm b), ⟨(hlive (fun b => encV h (σ.symm b))).2 ?_, (hreads (fun b => encV h (σ.symm b)) h).2 ?_⟩, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact ⟨es, et, (g3_hard G tip u v A bit _ h es et er).2 ((g5_sem G tip u v A bit hA h).2 hL)⟩
    · simpa using er
    · rintro y ⟨hyl, hyr⟩
      have hyl' := (hlive y).1 hyl
      have hyr' := (hreads y h).1 hyr
      have hxy := g4_uniq_x (fun a => y (σ a)) (encV h) h hyl'.1 hyl'.2.1 es et hyr' er
      funext b
      have := congrFun hxy (σ.symm b)
      simpa using this
  ·
    have hl := (hlive x).1 hx
    have hr := g4_dec G tip u v A bit _ hl
    refine ⟨dec (fun a => x (σ a)), ⟨(hleg (dec (fun a => x (σ a)))).2 (hLeg _ _ hl hr), (hreads x (dec (fun a => x (σ a)))).2 hr⟩, ?_⟩
    rintro h' ⟨_, hr'⟩
    exact g4_uniq_h _ h' _ ((hreads _ _).1 hr') hr
  ·
    have hl := (hlive x).1 hx
    have hr' := (hreads x h).1 hr
    have hL := hLeg _ _ hl hr'
    obtain ⟨hd, hp⟩ := g2_wall u v A bit hA h hL.2.1 hL.2.2.2 e
    rw [← g6_count u v bit (fun a => x (σ a)) h hl.1 hl.2.1 hr' e hd hp d]
    exact Finset.card_equiv τ.symm (fun j => by simp)

