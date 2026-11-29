import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2406_aux

def meshD (b l x y : ℕ) : Prop :=
  x % (b + l) ≤ b ∨ y % (b + l) ≤ b

def legalD (s b l : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, meshD b l x y →
    (x < s * (b + l) + b → meshD b l (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < s * (b + l) + b → meshD b l x (y + 1) → f x y ≠ f x (y + 1))

def rimD (s b l : ℕ) (f : ℕ → ℕ → Fin 3) : Prop :=
  ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
    x = 0 ∨ x = s * (b + l) + b ∨ y = 0 ∨ y = s * (b + l) + b →
    (f x y).val = (x + y) % 3

def stepD (a c : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = c.val then 1 else -1

def hxD (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, stepD (f (x + i) y) (f (x + i + 1) y)

def vyD (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, stepD (f x (y + i)) (f x (y + i + 1))

def aroundD (l : ℕ) (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hxD l f x y + vyD l f (x + l) y - hxD l f x (y + l) - vyD l f x y

def fitsD (s b l : ℕ) (w : (Fin s × Fin s) → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → Fin 3, legalD s b l f ∧ rimD s b l f ∧
    ∀ i : Fin s × Fin s, aroundD l f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b) = 6 * w i

def beforeD {s : ℕ} (a h : Fin s × Fin s) : Prop :=
  a.1 ≤ h.1 ∧ h.2 ≤ a.2

def hsum (f : ℕ → ℕ → Fin 3) (x0 x1 y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (x1 - x0), stepD (f (x0 + i) y) (f (x0 + i + 1) y)

def vsum (f : ℕ → ℕ → Fin 3) (x y0 y1 : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (y1 - y0), stepD (f x (y0 + i)) (f x (y0 + i + 1))

def circ (f : ℕ → ℕ → Fin 3) (x0 x1 y0 y1 : ℕ) : ℤ :=
  hsum f x0 x1 y0 + vsum f x1 y0 y1 - hsum f x0 x1 y1 - vsum f x0 y0 y1

lemma stepD_bounds (u v : Fin 3) : -1 ≤ stepD u v ∧ stepD u v ≤ 1 := by
  dsimp only [stepD]; split_ifs <;> omega

lemma curl_zero (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : d ≠ c) (h4 : a ≠ d) :
    stepD a b + stepD b c - stepD d c - stepD a d = 0 := by
  revert a b c d h1 h2 h3 h4; decide

lemma stepD_ne_and_val (u v : ℕ) (d : ℕ) (hd : d = 0 ∨ d = 1) (hv : v % 3 = (u + 1 + d) % 3) :
    (⟨u % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠ ⟨v % 3, Nat.mod_lt _ (by omega)⟩ ∧
    stepD ⟨u % 3, Nat.mod_lt _ (by omega)⟩ ⟨v % 3, Nat.mod_lt _ (by omega)⟩ = 1 - 2 * (d : ℤ) := by
  rcases hd with rfl | rfl
  · constructor
    · intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega
    · dsimp only [stepD]; simp only [show (u % 3 + 1) % 3 = v % 3 by omega, ↓reduceIte]; ring
  · constructor
    · intro h; have h1 := congrArg Fin.val h; dsimp only at h1; omega
    · dsimp only [stepD]; simp only [show ¬((u % 3 + 1) % 3 = v % 3) by omega, ↓reduceIte]; ring

lemma hsum_split (f : ℕ → ℕ → Fin 3) {x0 xm x1 : ℕ} (h1 : x0 ≤ xm) (h2 : xm ≤ x1) (y : ℕ) :
    hsum f x0 x1 y = hsum f x0 xm y + hsum f xm x1 y := by
  dsimp only [hsum]
  have hsub : x1 - x0 = (xm - x0) + (x1 - xm) := by omega
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : x0 + (xm - x0 + i) = xm + i := by omega
  rw [ha]

lemma vsum_split (f : ℕ → ℕ → Fin 3) (x : ℕ) {y0 ym y1 : ℕ} (h1 : y0 ≤ ym) (h2 : ym ≤ y1) :
    vsum f x y0 y1 = vsum f x y0 ym + vsum f x ym y1 := by
  dsimp only [vsum]
  have hsub : y1 - y0 = (ym - y0) + (y1 - ym) := by omega
  rw [hsub, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : y0 + (ym - y0 + i) = ym + i := by omega
  rw [ha]

lemma circ_hsplit (f : ℕ → ℕ → Fin 3) {x0 xm x1 : ℕ} (h1 : x0 ≤ xm) (h2 : xm ≤ x1) (y0 y1 : ℕ) :
    circ f x0 x1 y0 y1 = circ f x0 xm y0 y1 + circ f xm x1 y0 y1 := by
  dsimp only [circ]
  rw [hsum_split f h1 h2 y0, hsum_split f h1 h2 y1]
  ring

lemma circ_vsplit (f : ℕ → ℕ → Fin 3) (x0 x1 : ℕ) {y0 ym y1 : ℕ} (h1 : y0 ≤ ym) (h2 : ym ≤ y1) :
    circ f x0 x1 y0 y1 = circ f x0 x1 y0 ym + circ f x0 x1 ym y1 := by
  dsimp only [circ]
  rw [vsum_split f x1 h1 h2, vsum_split f x0 h1 h2]
  ring

lemma circ_self_x (f : ℕ → ℕ → Fin 3) (x y0 y1 : ℕ) : circ f x x y0 y1 = 0 := by
  dsimp only [circ, hsum]; simp

lemma circ_self_y (f : ℕ → ℕ → Fin 3) (x0 x1 y : ℕ) : circ f x0 x1 y y = 0 := by
  dsimp only [circ, vsum]; simp

lemma circ_unit (s b l : ℕ) {f : ℕ → ℕ → Fin 3} (hf : legalD s b l f)
    {x y : ℕ} (hx : x < s * (b + l) + b) (hy : y < s * (b + l) + b)
    (h00 : meshD b l x y) (h10 : meshD b l (x + 1) y)
    (h01 : meshD b l x (y + 1)) (h11 : meshD b l (x + 1) (y + 1)) :
    circ f x (x + 1) y (y + 1) = 0 := by
  dsimp only [circ, hsum, vsum]
  simp only [Nat.add_sub_cancel_left, Finset.sum_range_one, Nat.add_zero]
  exact curl_zero _ _ _ _
    ((hf x (by omega) y (by omega) h00).1 hx h10)
    ((hf (x + 1) (by omega) y (by omega) h10).2 hy h11)
    ((hf x (by omega) (y + 1) (by omega) h01).1 hx h11)
    ((hf x (by omega) y (by omega) h00).2 hy h01)

lemma circ_zero_of_solid_strip (s b l : ℕ) {f : ℕ → ℕ → Fin 3} (hf : legalD s b l f)
    {x y0 y1 : ℕ} (hx : x < s * (b + l) + b)
    (hy : y0 ≤ y1) (hyD : y1 ≤ s * (b + l) + b)
    (hmesh : ∀ y, y0 ≤ y → y ≤ y1 → meshD b l x y ∧ meshD b l (x + 1) y) :
    circ f x (x + 1) y0 y1 = 0 := by
  obtain ⟨dy, rfl⟩ := Nat.exists_eq_add_of_le hy
  clear hy
  induction dy with
  | zero => simp only [Nat.add_zero]; exact circ_self_y f x (x + 1) y0
  | succ dy ihy =>
    rw [circ_vsplit f x (x + 1) (by omega : y0 ≤ y0 + dy) (by omega)]
    have hB : circ f x (x + 1) y0 (y0 + dy) = 0 :=
      ihy (by omega) (fun y h3 h4 => hmesh y h3 (by omega))
    rw [hB, zero_add]
    have hU := circ_unit s b l hf (x := x) (y := y0 + dy) hx (by omega)
      (hmesh (y0 + dy) (by omega) (by omega)).1
      (hmesh (y0 + dy) (by omega) (by omega)).2
      (hmesh (y0 + dy + 1) (by omega) (by omega)).1
      (hmesh (y0 + dy + 1) (by omega) (by omega)).2
    have he2 : y0 + (dy + 1) = y0 + dy + 1 := by omega
    rw [he2]
    exact hU

lemma circ_zero_of_solid (s b l : ℕ) {f : ℕ → ℕ → Fin 3} (hf : legalD s b l f)
    {x0 x1 y0 y1 : ℕ} (hx : x0 ≤ x1) (hxD : x1 ≤ s * (b + l) + b)
    (hy : y0 ≤ y1) (hyD : y1 ≤ s * (b + l) + b)
    (hmesh : ∀ x y, x0 ≤ x → x ≤ x1 → y0 ≤ y → y ≤ y1 → meshD b l x y) :
    circ f x0 x1 y0 y1 = 0 := by
  obtain ⟨dx, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction dx with
  | zero => simp only [Nat.add_zero]; exact circ_self_x f x0 y0 y1
  | succ dx ihx =>
    rw [circ_hsplit f (by omega : x0 ≤ x0 + dx) (by omega : x0 + dx ≤ x0 + (dx + 1)) y0 y1]
    have hL : circ f x0 (x0 + dx) y0 y1 = 0 :=
      ihx (by omega) (fun x y h1 h2 h3 h4 => hmesh x y h1 (by omega) h3 h4)
    rw [hL, zero_add]
    have he1 : x0 + (dx + 1) = x0 + dx + 1 := by omega
    rw [he1]
    exact circ_zero_of_solid_strip s b l hf (by omega) hy hyD
      (fun y h3 h4 => ⟨hmesh (x0 + dx) y (by omega) (by omega) h3 h4,
        hmesh (x0 + dx + 1) y (by omega) (by omega) h3 h4⟩)

lemma hsum_bounds (f : ℕ → ℕ → Fin 3) {x0 x1 : ℕ} (_h : x0 ≤ x1) (y : ℕ) :
    -((x1 - x0 : ℕ) : ℤ) ≤ hsum f x0 x1 y ∧ hsum f x0 x1 y ≤ ((x1 - x0 : ℕ) : ℤ) := by
  dsimp only [hsum]
  constructor
  · have hle : (∑ _i ∈ Finset.range (x1 - x0), (-1 : ℤ)) ≤
        ∑ i ∈ Finset.range (x1 - x0), stepD (f (x0 + i) y) (f (x0 + i + 1) y) :=
      Finset.sum_le_sum (fun i _ => (stepD_bounds _ _).1)
    simpa [Finset.sum_const] using hle
  · have hle : (∑ i ∈ Finset.range (x1 - x0), stepD (f (x0 + i) y) (f (x0 + i + 1) y)) ≤
        ∑ _i ∈ Finset.range (x1 - x0), (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => (stepD_bounds _ _).2)
    simpa [Finset.sum_const] using hle

lemma vsum_bounds (f : ℕ → ℕ → Fin 3) (x : ℕ) {y0 y1 : ℕ} (_h : y0 ≤ y1) :
    -((y1 - y0 : ℕ) : ℤ) ≤ vsum f x y0 y1 ∧ vsum f x y0 y1 ≤ ((y1 - y0 : ℕ) : ℤ) := by
  dsimp only [vsum]
  constructor
  · have hle : (∑ _i ∈ Finset.range (y1 - y0), (-1 : ℤ)) ≤
        ∑ i ∈ Finset.range (y1 - y0), stepD (f x (y0 + i)) (f x (y0 + i + 1)) :=
      Finset.sum_le_sum (fun i _ => (stepD_bounds _ _).1)
    simpa [Finset.sum_const] using hle
  · have hle : (∑ i ∈ Finset.range (y1 - y0), stepD (f x (y0 + i)) (f x (y0 + i + 1))) ≤
        ∑ _i ∈ Finset.range (y1 - y0), (1 : ℤ) :=
      Finset.sum_le_sum (fun i _ => (stepD_bounds _ _).2)
    simpa [Finset.sum_const] using hle

lemma hsum_rim (s b l : ℕ) {f : ℕ → ℕ → Fin 3} (hrim : rimD s b l f)
    {x0 x1 y : ℕ} (hx : x0 ≤ x1) (hxD : x1 ≤ s * (b + l) + b) (hyD : y ≤ s * (b + l) + b)
    (hyrim : y = 0 ∨ y = s * (b + l) + b) :
    hsum f x0 x1 y = ((x1 - x0 : ℕ) : ℤ) := by
  dsimp only [hsum]
  have h1 : ∀ i ∈ Finset.range (x1 - x0), stepD (f (x0 + i) y) (f (x0 + i + 1) y) = 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hr1 := hrim (x0 + i) (by omega) y hyD (by rcases hyrim with rfl | rfl <;> omega)
    have hr2 := hrim (x0 + i + 1) (by omega) y hyD (by rcases hyrim with rfl | rfl <;> omega)
    dsimp only [stepD]
    rw [hr1, hr2]
    simp only [show ((x0 + i + y) % 3 + 1) % 3 = (x0 + i + 1 + y) % 3 by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl h1]
  simp [Finset.sum_const]

lemma vsum_rim (s b l : ℕ) {f : ℕ → ℕ → Fin 3} (hrim : rimD s b l f)
    {x y0 y1 : ℕ} (hy : y0 ≤ y1) (hyD : y1 ≤ s * (b + l) + b) (hxD : x ≤ s * (b + l) + b)
    (hxrim : x = 0 ∨ x = s * (b + l) + b) :
    vsum f x y0 y1 = ((y1 - y0 : ℕ) : ℤ) := by
  dsimp only [vsum]
  have h1 : ∀ i ∈ Finset.range (y1 - y0), stepD (f x (y0 + i)) (f x (y0 + i + 1)) = 1 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hr1 := hrim x hxD (y0 + i) (by omega) (by rcases hxrim with rfl | rfl <;> omega)
    have hr2 := hrim x hxD (y0 + i + 1) (by omega) (by rcases hxrim with rfl | rfl <;> omega)
    dsimp only [stepD]
    rw [hr1, hr2]
    simp only [show ((x + (y0 + i)) % 3 + 1) % 3 = (x + (y0 + i + 1)) % 3 by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl h1]
  simp [Finset.sum_const]

lemma mesh_band_x {b l : ℕ} (_hb : 0 < b) (hl : 2 ≤ l) (k x y : ℕ)
    (h1 : k * (b + l) ≤ x) (h2 : x ≤ k * (b + l) + b) : meshD b l x y := by
  left
  have he : x = (x - k * (b + l)) + k * (b + l) := by omega
  have hlt : x - k * (b + l) < b + l := by omega
  conv_lhs => rw [he]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  omega

lemma mesh_band_y {b l : ℕ} (_hb : 0 < b) (hl : 2 ≤ l) (k x y : ℕ)
    (h1 : k * (b + l) ≤ y) (h2 : y ≤ k * (b + l) + b) : meshD b l x y := by
  right
  have he : y = (y - k * (b + l)) + k * (b + l) := by omega
  have hlt : y - k * (b + l) < b + l := by omega
  conv_lhs => rw [he]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  omega

lemma circ_cell (s b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l) {f : ℕ → ℕ → Fin 3} (hf : legalD s b l f)
    (i j : Fin s) :
    circ f (i.val * (b + l)) ((i.val + 1) * (b + l)) (j.val * (b + l)) ((j.val + 1) * (b + l)) =
      aroundD l f (i.val * (b + l) + b) (j.val * (b + l) + b) := by
  have hxe : (i.val + 1) * (b + l) = i.val * (b + l) + b + l := by ring
  have hye : (j.val + 1) * (b + l) = j.val * (b + l) + b + l := by ring
  have hx0 : i.val * (b + l) ≤ i.val * (b + l) + b := by omega
  have hx1 : i.val * (b + l) + b ≤ (i.val + 1) * (b + l) := by omega
  have hy0 : j.val * (b + l) ≤ j.val * (b + l) + b := by omega
  have hy1 : j.val * (b + l) + b ≤ (j.val + 1) * (b + l) := by omega
  have hxleD : (i.val + 1) * (b + l) ≤ s * (b + l) + b := by
    have : (i.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) i.isLt
    omega
  have hyleD : (j.val + 1) * (b + l) ≤ s * (b + l) + b := by
    have : (j.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) j.isLt
    omega
  rw [circ_hsplit f hx0 hx1]
  have hL : circ f (i.val * (b + l)) (i.val * (b + l) + b) (j.val * (b + l)) ((j.val + 1) * (b + l)) = 0 :=
    circ_zero_of_solid s b l hf hx0 (by omega) (by omega) hyleD
      (fun x y h1 h2 _ _ => mesh_band_x hb hl i.val x y h1 h2)
  rw [hL, zero_add, circ_vsplit f (i.val * (b + l) + b) ((i.val + 1) * (b + l)) hy0 hy1]
  have hB : circ f (i.val * (b + l) + b) ((i.val + 1) * (b + l)) (j.val * (b + l)) (j.val * (b + l) + b) = 0 :=
    circ_zero_of_solid s b l hf hx1 hxleD hy0 (by omega)
      (fun x y _ _ h3 h4 => mesh_band_y hb hl j.val x y h3 h4)
  rw [hB, zero_add, hxe, hye]
  dsimp only [circ, aroundD, hsum, vsum, hxD, vyD]
  simp only [Nat.add_sub_cancel_left]

def gridX (s b l k : ℕ) : ℕ :=
  if k = s then s * (b + l) + b else k * (b + l)

lemma gridX_mono (s b l : ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) (h2 : k2 ≤ s) :
    gridX s b l k1 ≤ gridX s b l k2 := by
  dsimp only [gridX]
  split_ifs with h1e h2e h2e
  · exact le_rfl
  · omega
  · have : k1 * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) (by omega)
    omega
  · exact Nat.mul_le_mul_right (b + l) h

lemma gridX_le_D (s b l k : ℕ) (hk : k ≤ s) : gridX s b l k ≤ s * (b + l) + b := by
  simpa [gridX] using gridX_mono s b l hk le_rfl

lemma circ_box (s b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l) {f : ℕ → ℕ → Fin 3} (hf : legalD s b l f)
    (i j : Fin s) :
    circ f (gridX s b l i.val) (gridX s b l (i.val + 1))
      (gridX s b l j.val) (gridX s b l (j.val + 1)) =
      aroundD l f (i.val * (b + l) + b) (j.val * (b + l) + b) := by
  have hi0 : gridX s b l i.val = i.val * (b + l) := by dsimp only [gridX]; simp [show i.val ≠ s by omega]
  have hj0 : gridX s b l j.val = j.val * (b + l) := by dsimp only [gridX]; simp [show j.val ≠ s by omega]
  rw [hi0, hj0]
  have hx_le : (i.val + 1) * (b + l) ≤ gridX s b l (i.val + 1) := by
    dsimp only [gridX]; split_ifs with h; · rw [h]; omega
    · exact le_rfl
  have hy_le : (j.val + 1) * (b + l) ≤ gridX s b l (j.val + 1) := by
    dsimp only [gridX]; split_ifs with h; · rw [h]; omega
    · exact le_rfl
  have hx1_le : i.val * (b + l) ≤ (i.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega)
  have hy1_le : j.val * (b + l) ≤ (j.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega)
  have hxD : (i.val + 1) * (b + l) ≤ s * (b + l) + b := by
    have : (i.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) i.isLt; omega
  have hyD : gridX s b l (j.val + 1) ≤ s * (b + l) + b := gridX_le_D s b l (j.val + 1) j.isLt
  rw [circ_hsplit f hx1_le hx_le]
  have hR : circ f ((i.val + 1) * (b + l)) (gridX s b l (i.val + 1))
      (j.val * (b + l)) (gridX s b l (j.val + 1)) = 0 := by
    by_cases his : i.val + 1 = s
    · have hgx : gridX s b l (i.val + 1) = s * (b + l) + b := by dsimp only [gridX]; simp [his]
      rw [hgx]
      exact circ_zero_of_solid s b l hf (by rw [his]; omega) le_rfl
        (le_trans hy1_le hy_le) hyD
        (fun x y h1 h2 _ _ => mesh_band_x hb hl s x y (by rw [← his]; exact h1) h2)
    · have hgx : gridX s b l (i.val + 1) = (i.val + 1) * (b + l) := by dsimp only [gridX]; simp [his]
      rw [hgx]; exact circ_self_x f _ _ _
  rw [hR, add_zero]
  rw [circ_vsplit f (i.val * (b + l)) ((i.val + 1) * (b + l)) hy1_le hy_le]
  have hT : circ f (i.val * (b + l)) ((i.val + 1) * (b + l))
      ((j.val + 1) * (b + l)) (gridX s b l (j.val + 1)) = 0 := by
    by_cases hjs : j.val + 1 = s
    · have hgy : gridX s b l (j.val + 1) = s * (b + l) + b := by dsimp only [gridX]; simp [hjs]
      rw [hgy]
      exact circ_zero_of_solid s b l hf hx1_le hxD (by rw [hjs]; omega) le_rfl
        (fun x y _ _ h3 h4 => mesh_band_y hb hl s x y (by rw [← hjs]; exact h3) h4)
    · have hgy : gridX s b l (j.val + 1) = (j.val + 1) * (b + l) := by dsimp only [gridX]; simp [hjs]
      rw [hgy]; exact circ_self_y f _ _ _
  rw [hT, add_zero]
  exact circ_cell s b l hb hl hf i j

lemma telescope_prefix (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℤ)
    (hdown : ∀ a b, a ≤ b → b < n → P b → P a) :
    ∃ k ≤ n, (∀ i < n, P i ↔ i < k) ∧
      (∑ i ∈ Finset.range n, if P i then g (i + 1) - g i else 0) = g k - g 0 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun i hi => by omega, by simp⟩
  | succ m ih =>
    obtain ⟨k, hkm, hPk, hsum⟩ := ih (fun a b hab hbm => hdown a b hab (by omega))
    rw [Finset.sum_range_succ, hsum]
    by_cases hPm : P m
    · have hk_eq : k = m := by
        by_contra hne
        have hlt : k < m := by omega
        have hPk' : P k := hdown k m (by omega) (by omega) hPm
        exact (lt_irrefl k) ((hPk k hlt).1 hPk')
      rw [hk_eq]
      refine ⟨m + 1, le_rfl, fun i hi => ?_, by simp only [hPm, ↓reduceIte]; ring⟩
      constructor
      · intro _; exact hi
      · intro _; by_cases him : i < m
        · exact (hPk i him).2 (by omega)
        · have : i = m := by omega
          subst this; exact hPm
    · refine ⟨k, by omega, fun i hi => ?_, by simp only [hPm, ↓reduceIte]; ring⟩
      by_cases him : i < m
      · exact hPk i him
      · have him' : i = m := by omega
        subst him'
        exact ⟨fun h => (hPm h).elim, fun h => by omega⟩

lemma sum_fin_eq_sum_range {s : ℕ} (F : ℕ → ℤ) :
    (∑ i : Fin s, F i.val) = ∑ i ∈ Finset.range s, F i := by
  rw [← Fin.sum_univ_eq_sum_range]

lemma forward_dir (s b l : ℕ) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : (Fin s × Fin s) → ℤ) (hfit : fitsD s b l w) :
    (∑ h : Fin s × Fin s, w h) = 0 ∧
    (∀ h : Fin s × Fin s, 3 * (w h).natAbs ≤ 2 * l) ∧
    ∀ I : Finset (Fin s × Fin s),
      (∀ h ∈ I, ∀ a : Fin s × Fin s, beforeD a h → a ∈ I) →
      (∑ h ∈ I, w h) ≤ 0 := by
  classical
  obtain ⟨f, hleg, hrim, har⟩ := hfit
  have hcap : ∀ h : Fin s × Fin s, 3 * (w h).natAbs ≤ 2 * l := by
    intro h
    have h6 := har h
    have hxb := hsum_bounds f (x0 := h.1.val * (b + l) + b) (x1 := h.1.val * (b + l) + b + l) (by omega) (h.2.val * (b + l) + b)
    have hxt := hsum_bounds f (x0 := h.1.val * (b + l) + b) (x1 := h.1.val * (b + l) + b + l) (by omega) (h.2.val * (b + l) + b + l)
    have hyl := vsum_bounds f (h.1.val * (b + l) + b) (y0 := h.2.val * (b + l) + b) (y1 := h.2.val * (b + l) + b + l) (by omega)
    have hyr := vsum_bounds f (h.1.val * (b + l) + b + l) (y0 := h.2.val * (b + l) + b) (y1 := h.2.val * (b + l) + b + l) (by omega)
    dsimp only [aroundD, hxD, vyD] at h6
    dsimp only [hsum, vsum] at hxb hxt hyl hyr
    simp only [Nat.add_sub_cancel_left] at hxb hxt hyl hyr
    omega
  have hsum_zero : (∑ h : Fin s × Fin s, w h) = 0 := by
    have h6 : 6 * (∑ h : Fin s × Fin s, w h) = 0 := by
      rw [Finset.mul_sum]
      have hrew : (∑ h : Fin s × Fin s, 6 * w h) =
          ∑ i : Fin s, ∑ j : Fin s,
            circ f (gridX s b l i.val) (gridX s b l (i.val + 1))
              (gridX s b l j.val) (gridX s b l (j.val + 1)) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [circ_box s b l hb hl hleg i j, har (i, j)]
      rw [hrew]
      have hsplit : (∑ i : Fin s, ∑ j : Fin s,
          circ f (gridX s b l i.val) (gridX s b l (i.val + 1))
            (gridX s b l j.val) (gridX s b l (j.val + 1))) =
          (∑ i : Fin s, ∑ j : Fin s,
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1)))) +
          (∑ j : Fin s, ∑ i : Fin s,
            (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1)))) := by
        conv_rhs => rhs; rw [Finset.sum_comm]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        dsimp only [circ]; ring
      rw [hsplit]
      have hH0 : ∀ i : Fin s,
          (∑ j : Fin s,
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1)))) = 0 := by
        intro i
        rw [sum_fin_eq_sum_range (fun j =>
          hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j) -
          hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j + 1)))]
        have htel := telescope_prefix s (fun _ => True)
          (fun k => -hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l k))
          (fun _ _ _ _ _ => trivial)
        obtain ⟨k, hks, hkP, hsum_t⟩ := htel
        have hkeq : k = s := by
          by_contra hne
          have := (hkP k (by omega)).1 trivial
          omega
        rw [hkeq] at hsum_t
        have heq_t : (∑ j ∈ Finset.range s,
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j + 1)))) =
            ∑ j ∈ Finset.range s, if True then
              (-hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j + 1)) -
               -hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j)) else 0 := by
          apply Finset.sum_congr rfl; intro j _; simp; ring
        rw [heq_t, hsum_t]
        have hg0 : gridX s b l 0 = 0 := by dsimp only [gridX]; simp [show (0 : ℕ) ≠ s by omega]
        have hgs : gridX s b l s = s * (b + l) + b := by dsimp only [gridX]; simp
        rw [hg0, hgs,
          hsum_rim s b l hrim (gridX_mono s b l (k1 := i.val) (k2 := i.val + 1) (by omega) i.isLt) (gridX_le_D s b l (i.val + 1) i.isLt) (by omega) (Or.inl rfl),
          hsum_rim s b l hrim (gridX_mono s b l (k1 := i.val) (k2 := i.val + 1) (by omega) i.isLt) (gridX_le_D s b l (i.val + 1) i.isLt) le_rfl (Or.inr rfl)]
        ring
      have hV0 : ∀ j : Fin s,
          (∑ i : Fin s,
            (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1)))) = 0 := by
        intro j
        rw [sum_fin_eq_sum_range (fun i =>
          vsum f (gridX s b l (i + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
          vsum f (gridX s b l i) (gridX s b l j.val) (gridX s b l (j.val + 1)))]
        have htel := telescope_prefix s (fun _ => True)
          (fun k => vsum f (gridX s b l k) (gridX s b l j.val) (gridX s b l (j.val + 1)))
          (fun _ _ _ _ _ => trivial)
        obtain ⟨k, hks, hkP, hsum_t⟩ := htel
        have hkeq : k = s := by
          by_contra hne
          have := (hkP k (by omega)).1 trivial
          omega
        rw [hkeq] at hsum_t
        have heq_t : (∑ i ∈ Finset.range s,
            (vsum f (gridX s b l (i + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i) (gridX s b l j.val) (gridX s b l (j.val + 1)))) =
            ∑ i ∈ Finset.range s, if True then
              (vsum f (gridX s b l (i + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
               vsum f (gridX s b l i) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0 := by
          apply Finset.sum_congr rfl; intro i _; simp
        rw [heq_t, hsum_t]
        have hg0 : gridX s b l 0 = 0 := by dsimp only [gridX]; simp [show (0 : ℕ) ≠ s by omega]
        have hgs : gridX s b l s = s * (b + l) + b := by dsimp only [gridX]; simp
        rw [hg0, hgs,
          vsum_rim s b l hrim (gridX_mono s b l (k1 := j.val) (k2 := j.val + 1) (by omega) j.isLt) (gridX_le_D s b l (j.val + 1) j.isLt) (by omega) (Or.inl rfl),
          vsum_rim s b l hrim (gridX_mono s b l (k1 := j.val) (k2 := j.val + 1) (by omega) j.isLt) (gridX_le_D s b l (j.val + 1) j.isLt) le_rfl (Or.inr rfl)]
        ring
      simp [hH0, hV0]
    omega
  have hideal : ∀ I : Finset (Fin s × Fin s),
      (∀ h ∈ I, ∀ a : Fin s × Fin s, beforeD a h → a ∈ I) →
      (∑ h ∈ I, w h) ≤ 0 := by
    intro I hI
    have h6 : 6 * (∑ h ∈ I, w h) ≤ 0 := by
      rw [Finset.mul_sum]
      have hrew : (∑ h ∈ I, 6 * w h) =
          ∑ h : Fin s × Fin s, if h ∈ I then
            circ f (gridX s b l h.1.val) (gridX s b l (h.1.val + 1))
              (gridX s b l h.2.val) (gridX s b l (h.2.val + 1)) else 0 := by
        rw [← Finset.sum_filter]
        have hfI : Finset.univ.filter (fun h => h ∈ I) = I := by ext h; simp
        rw [hfI]
        apply Finset.sum_congr rfl; intro h _
        rw [circ_box s b l hb hl hleg h.1 h.2, har h]
      rw [hrew, Fintype.sum_prod_type]
      have hsplit : (∑ i : Fin s, ∑ j : Fin s, if (i, j) ∈ I then
          circ f (gridX s b l i.val) (gridX s b l (i.val + 1))
            (gridX s b l j.val) (gridX s b l (j.val + 1)) else 0) =
          (∑ i : Fin s, ∑ j : Fin s, if (i, j) ∈ I then
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1))) else 0) +
          (∑ j : Fin s, ∑ i : Fin s, if (i, j) ∈ I then
            (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) := by
        conv_rhs => rhs; rw [Finset.sum_comm]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs
        · dsimp only [circ]; ring
        · ring
      rw [hsplit]
      have hHle : ∀ i : Fin s,
          (∑ j : Fin s, if (i, j) ∈ I then
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1))) else 0) ≤ 0 := by
        intro i
        let Q : ℕ → Prop := fun t => ∃ h : t < s, (i, ⟨s - 1 - t, by omega⟩) ∈ I
        have hQdown : ∀ a c, a ≤ c → c < s → Q c → Q a := by
          rintro a c hac hcs ⟨_, hmem⟩
          refine ⟨by omega, hI _ hmem (i, ⟨s - 1 - a, by omega⟩) ⟨le_rfl, ?_⟩⟩
          change s - 1 - c ≤ s - 1 - a; omega
        obtain ⟨k, hks, _, htel⟩ := telescope_prefix s Q
          (fun t => hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (s - t))) hQdown
        have hsum_eq : (∑ j : Fin s, if (i, j) ∈ I then
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1))) else 0) =
            ∑ t ∈ Finset.range s, if Q t then
              (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (s - (t + 1))) -
               hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (s - t))) else 0 := by
          have hfin : (∑ j : Fin s, if (i, j) ∈ I then
              (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
               hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1))) else 0) =
              ∑ j : Fin s, (fun t => if h : t < s then (if (i, ⟨t, h⟩) ∈ I then
                (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l t) -
                 hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (t + 1))) else 0) else 0) j.val := by
            apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
          rw [hfin, Fin.sum_univ_eq_sum_range (fun t => if h : t < s then (if (i, ⟨t, h⟩) ∈ I then
            (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l t) -
             hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (t + 1))) else 0) else 0)]
          rw [← Finset.sum_range_reflect (fun j =>
            if h : j < s then (if (i, ⟨j, h⟩) ∈ I then
              (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j) -
               hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j + 1))) else 0) else 0) s]
          refine Finset.sum_congr rfl ?_
          intro t ht
          rw [Finset.mem_range] at ht
          have hst1 : s - 1 - t < s := by omega
          have hst2 : s - (t + 1) = s - 1 - t := by omega
          have hst3 : s - 1 - t + 1 = s - t := by omega
          have hQiff : Q t ↔ (i, ⟨s - 1 - t, hst1⟩) ∈ I := ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨ht, hm⟩⟩
          rw [dif_pos hst1, hst2, hst3]
          by_cases hm : (i, ⟨s - 1 - t, hst1⟩) ∈ I
          · simp only [hm, hQiff.2 hm, ↓reduceIte]
          · simp only [hm, show ¬ Q t from fun hq => hm (hQiff.1 hq), ↓reduceIte]
        rw [hsum_eq, htel]
        have hgs : gridX s b l (s - 0) = s * (b + l) + b := by simp [gridX]
        rw [hgs, hsum_rim s b l hrim (gridX_mono s b l (k1 := i.val) (k2 := i.val + 1) (by omega) i.isLt) (gridX_le_D s b l (i.val + 1) i.isLt) le_rfl (Or.inr rfl)]
        have hbd := (hsum_bounds f (gridX_mono s b l (k1 := i.val) (k2 := i.val + 1) (by omega) i.isLt) (gridX s b l (s - k))).2
        linarith
      have hVle : ∀ j : Fin s,
          (∑ i : Fin s, if (i, j) ∈ I then
            (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) ≤ 0 := by
        intro j
        let P : ℕ → Prop := fun t => ∃ h : t < s, (⟨t, h⟩, j) ∈ I
        have hPdown : ∀ a c, a ≤ c → c < s → P c → P a := by
          rintro a c hac hcs ⟨_, hmem⟩
          refine ⟨by omega, hI _ hmem (⟨a, by omega⟩, j) ⟨?_, le_rfl⟩⟩
          exact hac
        obtain ⟨k, hks, _, htel⟩ := telescope_prefix s P
          (fun t => vsum f (gridX s b l t) (gridX s b l j.val) (gridX s b l (j.val + 1))) hPdown
        have hsum_eq : (∑ i : Fin s, if (i, j) ∈ I then
            (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) =
            ∑ t ∈ Finset.range s, if P t then
              (vsum f (gridX s b l (t + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
               vsum f (gridX s b l t) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0 := by
          have hfin : (∑ i : Fin s, if (i, j) ∈ I then
              (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
               vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) =
              ∑ i : Fin s, (fun t => if P t then
                (vsum f (gridX s b l (t + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
                 vsum f (gridX s b l t) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) i.val := by
            apply Finset.sum_congr rfl; intro i _
            have hPiff : P i.val ↔ (i, j) ∈ I := ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨i.isLt, hm⟩⟩
            by_cases hm : (i, j) ∈ I
            · simp only [hm, hPiff.2 hm, ↓reduceIte]
            · simp only [hm, show ¬ P i.val from fun hp => hm (hPiff.1 hp), ↓reduceIte]
          rw [hfin, Fin.sum_univ_eq_sum_range (fun t => if P t then
            (vsum f (gridX s b l (t + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
             vsum f (gridX s b l t) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0)]
        rw [hsum_eq, htel]
        have hg0 : gridX s b l 0 = 0 := by dsimp only [gridX]; simp [show (0 : ℕ) ≠ s by omega]
        rw [hg0, vsum_rim s b l hrim (gridX_mono s b l (k1 := j.val) (k2 := j.val + 1) (by omega) j.isLt) (gridX_le_D s b l (j.val + 1) j.isLt) (by omega) (Or.inl rfl)]
        have hbd := (vsum_bounds f (gridX s b l k) (gridX_mono s b l (k1 := j.val) (k2 := j.val + 1) (by omega) j.isLt)).2
        linarith
      have h1 : (∑ i : Fin s, ∑ j : Fin s, if (i, j) ∈ I then
          (hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l j.val) -
           hsum f (gridX s b l i.val) (gridX s b l (i.val + 1)) (gridX s b l (j.val + 1))) else 0) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => hHle i)
      have h2 : (∑ j : Fin s, ∑ i : Fin s, if (i, j) ∈ I then
          (vsum f (gridX s b l (i.val + 1)) (gridX s b l j.val) (gridX s b l (j.val + 1)) -
           vsum f (gridX s b l i.val) (gridX s b l j.val) (gridX s b l (j.val + 1))) else 0) ≤ 0 :=
        Finset.sum_nonpos (fun j _ => hVle j)
      linarith
    omega
  exact ⟨hsum_zero, hcap, hideal⟩

def edgeSum {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℕ) : ℕ :=
  ∑ a : α, ∑ b : β, m a b

def degV {α β : Type*} [Fintype α] [Fintype β] (m : α → β → ℕ) : (α ⊕ β) → ℕ
  | Sum.inl a => ∑ b : β, m a b
  | Sum.inr b => ∑ a : α, m a b

def decEdge {α β : Type*} [DecidableEq α] [DecidableEq β] (m : α → β → ℕ) (a0 : α) (b0 : β) : α → β → ℕ :=
  fun a b => if a = a0 ∧ b = b0 then m a b - 1 else m a b

def incEdge {α β : Type*} [DecidableEq α] [DecidableEq β] (m : α → β → ℕ) (a0 : α) (b0 : β) : α → β → ℕ :=
  fun a b => if a = a0 ∧ b = b0 then m a b + 1 else m a b

def isLeftV {α β : Type*} : (α ⊕ β) → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

def sgnB (c : Bool) : ℤ := if c then 1 else -1

lemma edgeSum_dec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m : α → β → ℕ) (a0 : α) (b0 : β) (hpos : 0 < m a0 b0) :
    edgeSum (decEdge m a0 b0) + 1 = edgeSum m := by
  dsimp only [edgeSum, decEdge]
  have ha : ∑ a : α, ∑ b : β, (if a = a0 ∧ b = b0 then m a b - 1 else m a b) =
      (∑ a ∈ Finset.univ.erase a0, ∑ b : β, m a b) + ∑ b : β, (if b = b0 then m a0 b - 1 else m a0 b) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0), add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro a ha
      have hne : a ≠ a0 := Finset.ne_of_mem_erase ha
      apply Finset.sum_congr rfl; intro b _; simp [hne]
    · apply Finset.sum_congr rfl; intro b _; simp
  have hb : ∑ b : β, (if b = b0 then m a0 b - 1 else m a0 b) =
      (∑ b ∈ Finset.univ.erase b0, m a0 b) + (m a0 b0 - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0), add_comm]
    simp only [↓reduceIte]
    congr 1
    apply Finset.sum_congr rfl; intro b hb
    simp [Finset.ne_of_mem_erase hb]
  have hm : ∑ a : α, ∑ b : β, m a b =
      (∑ a ∈ Finset.univ.erase a0, ∑ b : β, m a b) +
      ((∑ b ∈ Finset.univ.erase b0, m a0 b) + m a0 b0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0), add_comm]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0), add_comm]
  rw [ha, hb, hm]; omega

lemma degV_inc {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m : α → β → ℕ) (a0 : α) (b0 : β) (v : α ⊕ β) :
    (degV (incEdge m a0 b0) v : ℤ) =
      (degV m v : ℤ) + (if v = Sum.inl a0 then 1 else 0) + (if v = Sum.inr b0 then 1 else 0) := by
  cases v with
  | inl a =>
    dsimp only [degV, incEdge]
    by_cases ha : a = a0
    · subst ha
      simp only [↓reduceIte, Sum.inl.injEq, reduceCtorEq, add_zero, true_and]
      have h1 : ∑ b : β, (if b = b0 then m a b + 1 else m a b) = (∑ b : β, m a b) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b0),
            ← Finset.add_sum_erase Finset.univ (fun b => m a b) (Finset.mem_univ b0)]
        simp only [↓reduceIte]
        have h2 : ∑ b ∈ Finset.univ.erase b0, (if b = b0 then m a b + 1 else m a b) =
            ∑ b ∈ Finset.univ.erase b0, m a b := by
          apply Finset.sum_congr rfl; intro b hb; simp [Finset.ne_of_mem_erase hb]
        rw [h2]; ring
      rw [h1]; push_cast; ring
    · simp only [Sum.inl.injEq, ha, reduceCtorEq, ↓reduceIte, add_zero, false_and]
  | inr b =>
    dsimp only [degV, incEdge]
    by_cases hb : b = b0
    · subst hb
      simp only [reduceCtorEq, ↓reduceIte, add_zero, Sum.inr.injEq, and_true]
      have h1 : ∑ a : α, (if a = a0 then m a b + 1 else m a b) = (∑ a : α, m a b) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0),
            ← Finset.add_sum_erase Finset.univ (fun a => m a b) (Finset.mem_univ a0)]
        simp only [↓reduceIte]
        have h2 : ∑ a ∈ Finset.univ.erase a0, (if a = a0 then m a b + 1 else m a b) =
            ∑ a ∈ Finset.univ.erase a0, m a b := by
          apply Finset.sum_congr rfl; intro a ha; simp [Finset.ne_of_mem_erase ha]
        rw [h2]; ring
      rw [h1]; push_cast; ring
    · simp only [reduceCtorEq, ↓reduceIte, Sum.inr.injEq, hb, add_zero, and_false]

lemma degV_add {α β : Type*} [Fintype α] [Fintype β] (m1 m2 : α → β → ℕ) (v : α ⊕ β) :
    degV (fun a b => m1 a b + m2 a b) v = degV m1 v + degV m2 v := by
  cases v <;> simp [degV, Finset.sum_add_distrib]

noncomputable def peel {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    ℕ → (α → β → ℕ) → (α ⊕ β) → Bool →
    (α → β → ℕ) × (α → β → ℕ) × (α → β → ℕ) × (α ⊕ β) × Bool
  | 0, m, cur, col => (m, fun _ _ => 0, fun _ _ => 0, cur, col)
  | fuel + 1, m, Sum.inl a, col =>
    if h : ∃ b : β, 0 < m a b then
      let b := Classical.choose h
      let res := peel fuel (decEdge m a b) (Sum.inr b) (!col)
      (res.1,
       if col then incEdge res.2.1 a b else res.2.1,
       if col then res.2.2.1 else incEdge res.2.2.1 a b,
       res.2.2.2.1, res.2.2.2.2)
    else (m, fun _ _ => 0, fun _ _ => 0, Sum.inl a, col)
  | fuel + 1, m, Sum.inr b, col =>
    if h : ∃ a : α, 0 < m a b then
      let a := Classical.choose h
      let res := peel fuel (decEdge m a b) (Sum.inl a) (!col)
      (res.1,
       if col then incEdge res.2.1 a b else res.2.1,
       if col then res.2.2.1 else incEdge res.2.2.1 a b,
       res.2.2.2.1, res.2.2.2.2)
    else (m, fun _ _ => 0, fun _ _ => 0, Sum.inr b, col)

set_option maxHeartbeats 800000 in
lemma peel_spec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (fuel : ℕ) (m : α → β → ℕ) (cur : α ⊕ β) (col : Bool) (hfuel : edgeSum m ≤ fuel) :
    let res := peel fuel m cur col
    (∀ a b, res.1 a b + res.2.1 a b + res.2.2.1 a b = m a b) ∧
    degV res.1 res.2.2.2.1 = 0 ∧
    (isLeftV cur == col) = (isLeftV res.2.2.2.1 == res.2.2.2.2) ∧
    (∀ v : α ⊕ β, (degV res.2.1 v : ℤ) - (degV res.2.2.1 v : ℤ) =
      (if v = cur then sgnB col else 0) + (if v = res.2.2.2.1 then -sgnB res.2.2.2.2 else 0)) ∧
    (0 < degV m cur → edgeSum res.1 < edgeSum m) := by
  induction fuel generalizing m cur col with
  | zero =>
    have hm0 : ∀ a b, m a b = 0 := by
      intro a b
      have h1 : m a b ≤ ∑ b' : β, m a b' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      have h2 : (∑ b' : β, m a b') ≤ edgeSum m := by
        dsimp only [edgeSum]
        exact Finset.single_le_sum (f := fun a' => ∑ b' : β, m a' b') (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hdeg0 : ∀ v, degV m v = 0 := by
      intro v; cases v <;> simp [degV, hm0]
    dsimp only [peel]
    refine ⟨fun a b => by simp, by simp [hdeg0], rfl, ?_, fun h => by rw [hdeg0] at h; omega⟩
    intro v
    have h0 : degV (fun (_ : α) (_ : β) => 0) v = 0 := by cases v <;> simp [degV]
    rw [h0]; split_ifs <;> simp
  | succ k ih =>
    cases cur with
    | inl a =>
      dsimp only [peel]
      by_cases h : ∃ b : β, 0 < m a b
      · rw [dif_pos h]
        set b := Classical.choose h
        have hpos : 0 < m a b := Classical.choose_spec h
        have hdec_sum := edgeSum_dec m a b hpos
        set res := peel k (decEdge m a b) (Sum.inr b) (!col) with hres_def
        have hrec := ih (decEdge m a b) (Sum.inr b) (!col) (by omega)
        dsimp only at hrec
        rw [← hres_def] at hrec
        obtain ⟨hadd, hend0, hpar, hdiff, _⟩ := hrec
        have hsum_eq : ∀ a' b',
            res.1 a' b' + (if col then incEdge res.2.1 a b else res.2.1) a' b' +
              (if col then res.2.2.1 else incEdge res.2.2.1 a b) a' b' = m a' b' := by
          intro a' b'
          have ha' := hadd a' b'
          cases col <;> by_cases hab : a' = a ∧ b' = b <;> simp [decEdge, incEdge, hab] at ha' ⊢
          · rcases hab with ⟨rfl, rfl⟩; omega
          · exact ha'
          · rcases hab with ⟨rfl, rfl⟩; omega
          · exact ha'
        refine ⟨hsum_eq, hend0, ?_, ?_, ?_⟩
        · have : (isLeftV (Sum.inl a : α ⊕ β) == col) = (isLeftV (Sum.inr b : α ⊕ β) == !col) := by
            cases col <;> rfl
          rw [this]; exact hpar
        · intro v
          have hdv := hdiff v
          cases col
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hdv ⊢
            rw [degV_inc res.2.2.1 a b v]
            dsimp only [sgnB] at hdv ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢
            by_cases h1 : v = Sum.inl a <;> by_cases h2 : v = Sum.inr b <;>
              simp [h1, h2] at hdv ⊢ <;> linarith
          · simp only [↓reduceIte, Bool.not_true] at hdv ⊢
            rw [degV_inc res.2.1 a b v]
            dsimp only [sgnB] at hdv ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢
            by_cases h1 : v = Sum.inl a <;> by_cases h2 : v = Sum.inr b <;>
              simp [h1, h2] at hdv ⊢ <;> linarith
        · intro _
          dsimp only
          have hle : edgeSum res.1 ≤ edgeSum (decEdge m a b) := by
            dsimp only [edgeSum]
            apply Finset.sum_le_sum; intro a' _
            apply Finset.sum_le_sum; intro b' _
            have := hadd a' b'; omega
          omega
      · rw [dif_neg h]
        push_neg at h
        have hdeg0 : degV m (Sum.inl a) = 0 := by
          dsimp only [degV]; exact Finset.sum_eq_zero (fun b _ => Nat.eq_zero_of_le_zero (h b))
        refine ⟨fun a' b' => by simp, hdeg0, rfl, ?_, fun hpos => by omega⟩
        intro v
        have h0 : degV (fun (_ : α) (_ : β) => 0) v = 0 := by cases v <;> simp [degV]
        rw [h0]; split_ifs <;> simp
    | inr b =>
      dsimp only [peel]
      by_cases h : ∃ a : α, 0 < m a b
      · rw [dif_pos h]
        set a := Classical.choose h
        have hpos : 0 < m a b := Classical.choose_spec h
        have hdec_sum := edgeSum_dec m a b hpos
        set res := peel k (decEdge m a b) (Sum.inl a) (!col) with hres_def
        have hrec := ih (decEdge m a b) (Sum.inl a) (!col) (by omega)
        dsimp only at hrec
        rw [← hres_def] at hrec
        obtain ⟨hadd, hend0, hpar, hdiff, _⟩ := hrec
        have hsum_eq : ∀ a' b',
            res.1 a' b' + (if col then incEdge res.2.1 a b else res.2.1) a' b' +
              (if col then res.2.2.1 else incEdge res.2.2.1 a b) a' b' = m a' b' := by
          intro a' b'
          have ha' := hadd a' b'
          cases col <;> by_cases hab : a' = a ∧ b' = b <;> simp [decEdge, incEdge, hab] at ha' ⊢
          · rcases hab with ⟨rfl, rfl⟩; omega
          · exact ha'
          · rcases hab with ⟨rfl, rfl⟩; omega
          · exact ha'
        refine ⟨hsum_eq, hend0, ?_, ?_, ?_⟩
        · have : (isLeftV (Sum.inr b : α ⊕ β) == col) = (isLeftV (Sum.inl a : α ⊕ β) == !col) := by
            cases col <;> rfl
          rw [this]; exact hpar
        · intro v
          have hdv := hdiff v
          cases col
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hdv ⊢
            rw [degV_inc res.2.2.1 a b v]
            dsimp only [sgnB] at hdv ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢
            by_cases h1 : v = Sum.inl a <;> by_cases h2 : v = Sum.inr b <;>
              simp [h1, h2] at hdv ⊢ <;> linarith
          · simp only [↓reduceIte, Bool.not_true] at hdv ⊢
            rw [degV_inc res.2.1 a b v]
            dsimp only [sgnB] at hdv ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hdv ⊢
            by_cases h1 : v = Sum.inl a <;> by_cases h2 : v = Sum.inr b <;>
              simp [h1, h2] at hdv ⊢ <;> linarith
        · intro _
          dsimp only
          have hle : edgeSum res.1 ≤ edgeSum (decEdge m a b) := by
            dsimp only [edgeSum]
            apply Finset.sum_le_sum; intro a' _
            apply Finset.sum_le_sum; intro b' _
            have := hadd a' b'; omega
          omega
      · rw [dif_neg h]
        push_neg at h
        have hdeg0 : degV m (Sum.inr b) = 0 := by
          dsimp only [degV]; exact Finset.sum_eq_zero (fun a _ => Nat.eq_zero_of_le_zero (h a))
        refine ⟨fun a' b' => by simp, hdeg0, rfl, ?_, fun hpos => by omega⟩
        intro v
        have h0 : degV (fun (_ : α) (_ : β) => 0) v = 0 := by cases v <;> simp [degV]
        rw [h0]; split_ifs <;> simp

lemma bipartite_two_split_aux {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (N : ℕ) :
    ∀ m : α → β → ℕ, edgeSum m ≤ N →
      ∃ mE mS : α → β → ℕ,
        (∀ a b, mE a b + mS a b = m a b) ∧
        (∀ v : α ⊕ β, -1 ≤ (degV mE v : ℤ) - (degV mS v : ℤ) ∧
          (degV mE v : ℤ) - (degV mS v : ℤ) ≤ 1) := by
  induction N with
  | zero =>
    intro m hm
    have hm0 : ∀ a b, m a b = 0 := by
      intro a b
      have h1 : m a b ≤ ∑ b' : β, m a b' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      have h2 : (∑ b' : β, m a b') ≤ edgeSum m := by
        dsimp only [edgeSum]
        exact Finset.single_le_sum (f := fun a' => ∑ b' : β, m a' b') (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun a b => by simp [hm0], fun v => ?_⟩
    have h0 : degV (fun (_ : α) (_ : β) => 0) v = 0 := by cases v <;> simp [degV]
    rw [h0]; omega
  | succ k ih =>
    intro m hm
    by_cases hE0 : edgeSum m = 0
    · exact ih m (by omega)
    · by_cases hodd : ∃ v : α ⊕ β, degV m v % 2 = 1
      · obtain ⟨cur, hcur_odd⟩ := hodd
        have hcur_pos : 0 < degV m cur := by omega
        set res := peel (edgeSum m) m cur true with hres_def
        have hps := peel_spec (edgeSum m) m cur true le_rfl
        dsimp only at hps
        rw [← hres_def] at hps
        obtain ⟨hadd, hend0, hpar, hdiff, hlt⟩ := hps
        obtain ⟨mE', mS', hadd', hbal'⟩ := ih res.1 (by have := hlt hcur_pos; omega)
        refine ⟨fun a b => mE' a b + res.2.1 a b, fun a b => mS' a b + res.2.2.1 a b, ?_, ?_⟩
        · intro a b; dsimp only; have h1 := hadd' a b; have h2 := hadd a b; omega
        · intro v
          rw [degV_add, degV_add]
          have hv' := hbal' v
          have hdv := hdiff v
          have hdeg_split : degV res.1 v + degV res.2.1 v + degV res.2.2.1 v = degV m v := by
            have h1 : (fun a b => res.1 a b + res.2.1 a b + res.2.2.1 a b) = m := funext (fun a => funext (fun b => hadd a b))
            rw [← h1, degV_add, degV_add]
          have hdeg_rem : degV mE' v + degV mS' v = degV res.1 v := by
            have h1 : (fun a b => mE' a b + mS' a b) = res.1 := funext (fun a => funext (fun b => hadd' a b))
            rw [← h1, degV_add]
          by_cases hveq : res.2.2.2.1 = cur
          · rw [hveq] at hpar hdv
            have hcol_eq : res.2.2.2.2 = true := by
              cases hL : isLeftV cur <;> cases hC : res.2.2.2.2 <;> simp [hL, hC] at hpar ⊢
            rw [hcol_eq] at hdv
            have hdv0 : (degV res.2.1 v : ℤ) - (degV res.2.2.1 v : ℤ) = 0 := by
              rw [hdv]; split_ifs <;> simp [sgnB]
            push_cast; omega
          · by_cases hv1 : v = cur
            · subst hv1
              rw [if_pos rfl, if_neg (Ne.symm hveq)] at hdv
              dsimp only [sgnB] at hdv
              simp only [↓reduceIte, add_zero] at hdv
              have hrem_even : degV res.1 v % 2 = 0 := by omega
              have hbal0 : (degV mE' v : ℤ) - (degV mS' v : ℤ) = 0 := by omega
              push_cast; omega
            · by_cases hv2 : v = res.2.2.2.1
              · subst hv2
                rw [hend0] at hdeg_rem
                rw [if_neg hv1, if_pos rfl] at hdv
                dsimp only [sgnB] at hdv
                cases hC : res.2.2.2.2 <;> simp [hC] at hdv <;> push_cast <;> omega
              · rw [if_neg hv1, if_neg hv2] at hdv
                push_cast; omega
      · push_neg at hodd
        have heven : ∀ v : α ⊕ β, degV m v % 2 = 0 := fun v => by have := hodd v; omega
        have hex : ∃ a : α, 0 < degV m (Sum.inl a) := by
          by_contra hnone; push_neg at hnone
          have h0 : edgeSum m = 0 := Finset.sum_eq_zero (fun a _ => Nat.eq_zero_of_le_zero (hnone a))
          exact hE0 h0
        obtain ⟨a0, ha0_pos⟩ := hex
        set res := peel (edgeSum m) m (Sum.inl a0) true with hres_def
        have hps := peel_spec (edgeSum m) m (Sum.inl a0) true le_rfl
        dsimp only at hps
        rw [← hres_def] at hps
        obtain ⟨hadd, hend0, hpar, hdiff, hlt⟩ := hps
        have hveq : res.2.2.2.1 = Sum.inl a0 := by
          by_contra hne
          have hdv := hdiff res.2.2.2.1
          rw [if_neg hne, if_pos rfl, zero_add] at hdv
          have hdeg_split : degV res.1 res.2.2.2.1 + degV res.2.1 res.2.2.2.1 + degV res.2.2.1 res.2.2.2.1 =
              degV m res.2.2.2.1 := by
            have h1 : (fun a b => res.1 a b + res.2.1 a b + res.2.2.1 a b) = m := funext (fun a => funext (fun b => hadd a b))
            rw [← h1, degV_add, degV_add]
          have hev := heven res.2.2.2.1
          rw [hend0] at hdeg_split
          dsimp only [sgnB] at hdv
          cases hC : res.2.2.2.2 <;> simp [hC] at hdv <;> omega
        rw [hveq] at hpar hdiff
        have hcol_eq : res.2.2.2.2 = true := by
          cases hC : res.2.2.2.2 <;> simp [isLeftV, hC] at hpar ⊢
        rw [hcol_eq] at hdiff
        obtain ⟨mE', mS', hadd', hbal'⟩ := ih res.1 (by have := hlt ha0_pos; omega)
        refine ⟨fun a b => mE' a b + res.2.1 a b, fun a b => mS' a b + res.2.2.1 a b, ?_, ?_⟩
        · intro a b; dsimp only; have h1 := hadd' a b; have h2 := hadd a b; omega
        · intro v
          rw [degV_add, degV_add]
          have hv' := hbal' v
          have hdv := hdiff v
          have hdv0 : (degV res.2.1 v : ℤ) - (degV res.2.2.1 v : ℤ) = 0 := by
            rw [hdv]; split_ifs <;> simp [sgnB]
          push_cast; omega

lemma bipartite_two_split {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (l : ℕ) (m : α → β → ℕ)
    (hL : ∀ a : α, ∑ b : β, m a b ≤ 2 * l) (hR : ∀ b : β, ∑ a : α, m a b ≤ 2 * l) :
    ∃ mE mS : α → β → ℕ,
      (∀ a b, mE a b + mS a b = m a b) ∧
      (∀ a : α, ∑ b : β, mE a b ≤ l) ∧ (∀ a : α, ∑ b : β, mS a b ≤ l) ∧
      (∀ b : β, ∑ a : α, mE a b ≤ l) ∧ (∀ b : β, ∑ a : α, mS a b ≤ l) := by
  obtain ⟨mE, mS, hadd, hbal⟩ := bipartite_two_split_aux (edgeSum m) m le_rfl
  refine ⟨mE, mS, hadd, ?_, ?_, ?_, ?_⟩
  · intro a
    have h1 := hbal (Sum.inl a); have h2 := hL a
    have h3 : ∑ b : β, mE a b + ∑ b : β, mS a b = ∑ b : β, m a b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun b _ => hadd a b)
    dsimp only [degV] at h1; omega
  · intro a
    have h1 := hbal (Sum.inl a); have h2 := hL a
    have h3 : ∑ b : β, mE a b + ∑ b : β, mS a b = ∑ b : β, m a b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun b _ => hadd a b)
    dsimp only [degV] at h1; omega
  · intro b
    have h1 := hbal (Sum.inr b); have h2 := hR b
    have h3 : ∑ a : α, mE a b + ∑ a : α, mS a b = ∑ a : α, m a b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => hadd a b)
    dsimp only [degV] at h1; omega
  · intro b
    have h1 := hbal (Sum.inr b); have h2 := hR b
    have h3 : ∑ a : α, mE a b + ∑ a : α, mS a b = ∑ a : α, m a b := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => hadd a b)
    dsimp only [degV] at h1; omega

def phiE2 {s : ℕ} (b l : ℕ) (a h : Fin s × Fin s) (r c x y : ℕ) : ℕ :=
  let p := b + l
  if (a.1.val + 1) * p ≤ x ∧ x < (h.1.val + 1) * p then
    if x ≤ h.1.val * p + b + c then (if a.2.val * p + b + r < y then 1 else 0)
    else (if (h.2.val + 1) * p ≤ y then 1 else 0)
  else 0

def phiS2 {s : ℕ} (b l : ℕ) (a h : Fin s × Fin s) (c r x y : ℕ) : ℕ :=
  let p := b + l
  if a.1.val * p + b + c < x ∧ x < (h.1.val + 1) * p then
    if x < (a.1.val + 1) * p then (if (h.2.val + 1) * p ≤ y ∧ y ≤ a.2.val * p + b then 1 else 0)
    else (if h.2.val * p + b + r < y then 1 else 0)
  else 0

lemma mod_gt_b_of_between {b l k x : ℕ} (_hb : 0 < b) (_hl : 2 ≤ l)
    (h1 : k * (b + l) + b < x) (h2 : x < (k + 1) * (b + l)) : b < x % (b + l) := by
  have he : x = (x - k * (b + l)) + k * (b + l) := by omega
  have hlt : x - k * (b + l) < b + l := by nlinarith
  conv_rhs => rw [he]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  omega

lemma y_mod_le_b_cases {b l k r y : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (hr : r < l)
    (hym : y % (b + l) ≤ b) :
    (k * (b + l) + b + r < y ↔ (k + 1) * (b + l) ≤ y) ∧
    (y ≤ k * (b + l) + b ∨ (k + 1) * (b + l) ≤ y) := by
  have hor : y ≤ k * (b + l) + b ∨ (k + 1) * (b + l) ≤ y := by
    by_contra h; push_neg at h
    have hgt := mod_gt_b_of_between hb hl h.1 h.2; omega
  refine ⟨⟨fun h => ?_, fun h => by nlinarith⟩, hor⟩
  rcases hor with hle | hge
  · omega
  · exact hge

lemma x_mod_le_b_cases {b l k r x : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (hr : r < l)
    (hxm : x % (b + l) ≤ b) :
    (x ≤ k * (b + l) + b ∨ (k + 1) * (b + l) ≤ x) ∧
    (x < (k + 1) * (b + l) ↔ x ≤ k * (b + l) + b) ∧
    (k * (b + l) + b + r < x ↔ (k + 1) * (b + l) ≤ x) := by
  have hor : x ≤ k * (b + l) + b ∨ (k + 1) * (b + l) ≤ x := by
    by_contra h; push_neg at h
    have hgt := mod_gt_b_of_between hb hl h.1 h.2; omega
  refine ⟨hor, ⟨fun h => ?_, fun h => by nlinarith⟩, ⟨fun h => ?_, fun h => by nlinarith⟩⟩
  · rcases hor with hle | hge
    · exact hle
    · omega
  · rcases hor with hle | hge
    · omega
    · exact hge

lemma y_mod_of_gap_x {b l k c x y : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (hc : c < l)
    (hx : x = k * (b + l) + b + c) (hm1 : meshD b l x y) (hm2 : meshD b l (x + 1) y) :
    y % (b + l) ≤ b := by
  by_cases hc0 : c = 0
  · rcases hm2 with hxm | hym
    · have hgt := mod_gt_b_of_between hb hl (k := k) (x := x + 1) (by omega) (by nlinarith)
      omega
    · exact hym
  · rcases hm1 with hxm | hym
    · have hgt := mod_gt_b_of_between hb hl (k := k) (x := x) (by omega) (by nlinarith)
      omega
    · exact hym

lemma x_mod_of_gap_y {b l k r x y : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (hr : r < l)
    (hy : y = k * (b + l) + b + r) (hm1 : meshD b l x y) (hm2 : meshD b l x (y + 1)) :
    x % (b + l) ≤ b := by
  by_cases hr0 : r = 0
  · rcases hm2 with hxm | hym
    · exact hxm
    · have hgt := mod_gt_b_of_between hb hl (k := k) (x := y + 1) (by omega) (by nlinarith)
      omega
  · rcases hm1 with hxm | hym
    · exact hxm
    · have hgt := mod_gt_b_of_between hb hl (k := k) (x := y) (by omega) (by nlinarith)
      omega

set_option maxHeartbeats 800000 in
lemma phiE2_hdiff {s : ℕ} (b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l)
    (a h : Fin s × Fin s) (h1 : a.1.val < h.1.val) (h2 : h.2.val < a.2.val)
    (r c : ℕ) (hr : r < l) (hc : c < l) (x y : ℕ) (hm1 : meshD b l x y) (hm2 : meshD b l (x + 1) y) :
    (phiE2 b l a h r c (x + 1) y : ℤ) - (phiE2 b l a h r c x y : ℤ) =
      (if x + 1 = (a.1.val + 1) * (b + l) ∧ (a.2.val + 1) * (b + l) ≤ y then 1 else 0) -
      (if x + 1 = (h.1.val + 1) * (b + l) ∧ (h.2.val + 1) * (b + l) ≤ y then 1 else 0) +
      (if x = h.1.val * (b + l) + b + c ∧ (h.2.val + 1) * (b + l) ≤ y ∧ y ≤ a.2.val * (b + l) + b then 1 else 0) := by
  dsimp only [phiE2]
  have hpa1 : (a.1.val + 1) * (b + l) = a.1.val * (b + l) + b + l := by ring
  have hph1 : (h.1.val + 1) * (b + l) = h.1.val * (b + l) + b + l := by ring
  have hpa2 : (a.2.val + 1) * (b + l) = a.2.val * (b + l) + b + l := by ring
  have ha1h1 : (a.1.val + 1) * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) h1
  have ha2h2 : (h.2.val + 1) * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) h2
  by_cases hxL : x + 1 = (a.1.val + 1) * (b + l)
  · have hym : y % (b + l) ≤ b := y_mod_of_gap_x hb hl (k := a.1.val) (c := l - 1) (by omega) (by omega) hm1 hm2
    have hya := (y_mod_le_b_cases hb hl (k := a.2.val) hr hym).1
    simp only [hya]
    split_ifs <;> omega
  · by_cases hxC : x = h.1.val * (b + l) + b + c
    · have hym : y % (b + l) ≤ b := y_mod_of_gap_x hb hl (k := h.1.val) hc hxC hm1 hm2
      have hya := y_mod_le_b_cases hb hl (k := a.2.val) hr hym
      have hya_iff := hya.1
      have hya_or := hya.2
      simp only [hya_iff]
      by_cases hxR : x + 1 = (h.1.val + 1) * (b + l)
      · split_ifs <;> omega
      · split_ifs <;> omega
    · by_cases hxR : x + 1 = (h.1.val + 1) * (b + l)
      · split_ifs <;> omega
      · split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma phiE2_vdiff {s : ℕ} (b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l)
    (a h : Fin s × Fin s) (_h1 : a.1.val < h.1.val) (_h2 : h.2.val < a.2.val)
    (r c : ℕ) (hr : r < l) (hc : c < l) (x y : ℕ) (hm1 : meshD b l x y) (hm2 : meshD b l x (y + 1)) :
    (phiE2 b l a h r c x (y + 1) : ℤ) - (phiE2 b l a h r c x y : ℤ) =
      if (a.1.val + 1) * (b + l) ≤ x ∧ x ≤ h.1.val * (b + l) + b ∧ y = a.2.val * (b + l) + b + r
      then 1 else 0 := by
  dsimp only [phiE2]
  have hph1 : (h.1.val + 1) * (b + l) = h.1.val * (b + l) + b + l := by ring
  by_cases hxr : (a.1.val + 1) * (b + l) ≤ x ∧ x < (h.1.val + 1) * (b + l)
  · by_cases hxc : x ≤ h.1.val * (b + l) + b + c
    · by_cases hyr : y = a.2.val * (b + l) + b + r
      · have hxm : x % (b + l) ≤ b := x_mod_of_gap_y hb hl (k := a.2.val) hr hyr hm1 hm2
        have hxb := (x_mod_le_b_cases hb hl (k := h.1.val) hc hxm).2.1
        have hxle : x ≤ h.1.val * (b + l) + b := hxb.1 hxr.2
        split_ifs <;> omega
      · split_ifs <;> omega
    · have hgt : b < x % (b + l) := mod_gt_b_of_between hb hl (k := h.1.val) (by omega) hxr.2
      have hym1 : y % (b + l) ≤ b := by
        rcases hm1 with hx' | hy'
        · omega
        · exact hy'
      have hym2 : (y + 1) % (b + l) ≤ b := by
        rcases hm2 with hx' | hy'
        · omega
        · exact hy'
      have hy_same : (h.2.val + 1) * (b + l) ≤ y + 1 ↔ (h.2.val + 1) * (b + l) ≤ y := by
        constructor
        · intro hle
          by_cases he : y + 1 = (h.2.val + 1) * (b + l)
          · have hgt' := mod_gt_b_of_between hb hl (k := h.2.val) (x := y)
              (by have : (h.2.val + 1) * (b + l) = h.2.val * (b + l) + b + l := by ring
                  omega) (by omega)
            omega
          · omega
        · intro hle; omega
      simp only [hy_same]
      split_ifs <;> omega
  · split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma phiS2_hdiff {s : ℕ} (b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l)
    (a h : Fin s × Fin s) (h1 : a.1.val < h.1.val) (h2 : h.2.val < a.2.val)
    (c r : ℕ) (hc : c < l) (hr : r < l) (x y : ℕ) (hm1 : meshD b l x y) (hm2 : meshD b l (x + 1) y) :
    (phiS2 b l a h c r (x + 1) y : ℤ) - (phiS2 b l a h c r x y : ℤ) =
      (if x + 1 = (a.1.val + 1) * (b + l) ∧ (a.2.val + 1) * (b + l) ≤ y then 1 else 0) -
      (if x + 1 = (h.1.val + 1) * (b + l) ∧ (h.2.val + 1) * (b + l) ≤ y then 1 else 0) +
      (if x = a.1.val * (b + l) + b + c ∧ (h.2.val + 1) * (b + l) ≤ y ∧ y ≤ a.2.val * (b + l) + b then 1 else 0) := by
  dsimp only [phiS2]
  have hpa1 : (a.1.val + 1) * (b + l) = a.1.val * (b + l) + b + l := by ring
  have hph1 : (h.1.val + 1) * (b + l) = h.1.val * (b + l) + b + l := by ring
  have hpa2 : (a.2.val + 1) * (b + l) = a.2.val * (b + l) + b + l := by ring
  have ha1h1 : (a.1.val + 1) * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) h1
  have ha2h2 : (h.2.val + 1) * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) h2
  by_cases hxC : x = a.1.val * (b + l) + b + c
  · have hym : y % (b + l) ≤ b := y_mod_of_gap_x hb hl (k := a.1.val) hc hxC hm1 hm2
    have hyh := (y_mod_le_b_cases hb hl (k := h.2.val) hr hym).1
    have hya_or := (y_mod_le_b_cases hb hl (k := a.2.val) hr hym).2
    simp only [hyh]
    by_cases hxL : x + 1 = (a.1.val + 1) * (b + l)
    · split_ifs <;> omega
    · split_ifs <;> omega
  · by_cases hxL : x + 1 = (a.1.val + 1) * (b + l)
    · have hym : y % (b + l) ≤ b := y_mod_of_gap_x hb hl (k := a.1.val) (c := l - 1) (by omega) (by omega) hm1 hm2
      have hyh := (y_mod_le_b_cases hb hl (k := h.2.val) hr hym).1
      have hya_or := (y_mod_le_b_cases hb hl (k := a.2.val) hr hym).2
      simp only [hyh]
      split_ifs <;> omega
    · by_cases hxR : x + 1 = (h.1.val + 1) * (b + l)
      · have hym : y % (b + l) ≤ b := y_mod_of_gap_x hb hl (k := h.1.val) (c := l - 1) (by omega) (by omega) hm1 hm2
        have hyh := (y_mod_le_b_cases hb hl (k := h.2.val) hr hym).1
        simp only [hyh]
        split_ifs <;> omega
      · split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma phiS2_vdiff {s : ℕ} (b l : ℕ) (hb : 0 < b) (hl : 2 ≤ l)
    (a h : Fin s × Fin s) (_h1 : a.1.val < h.1.val) (_h2 : h.2.val < a.2.val)
    (c r : ℕ) (hc : c < l) (hr : r < l) (x y : ℕ) (hm1 : meshD b l x y) (hm2 : meshD b l x (y + 1)) :
    (phiS2 b l a h c r x (y + 1) : ℤ) - (phiS2 b l a h c r x y : ℤ) =
      if (a.1.val + 1) * (b + l) ≤ x ∧ x ≤ h.1.val * (b + l) + b ∧ y = h.2.val * (b + l) + b + r
      then 1 else 0 := by
  dsimp only [phiS2]
  have hpa1 : (a.1.val + 1) * (b + l) = a.1.val * (b + l) + b + l := by ring
  have hph1 : (h.1.val + 1) * (b + l) = h.1.val * (b + l) + b + l := by ring
  by_cases hxr : a.1.val * (b + l) + b + c < x ∧ x < (h.1.val + 1) * (b + l)
  · by_cases hxa : x < (a.1.val + 1) * (b + l)
    · have hgt : b < x % (b + l) := mod_gt_b_of_between hb hl (k := a.1.val) (by omega) hxa
      have hym1 : y % (b + l) ≤ b := by
        rcases hm1 with hx' | hy'
        · omega
        · exact hy'
      have hym2 : (y + 1) % (b + l) ≤ b := by
        rcases hm2 with hx' | hy'
        · omega
        · exact hy'
      have hy1 : (h.2.val + 1) * (b + l) ≤ y + 1 ↔ (h.2.val + 1) * (b + l) ≤ y := by
        constructor
        · intro hle
          by_cases he : y + 1 = (h.2.val + 1) * (b + l)
          · have hgt' := mod_gt_b_of_between hb hl (k := h.2.val) (x := y)
              (by have : (h.2.val + 1) * (b + l) = h.2.val * (b + l) + b + l := by ring
                  omega) (by omega)
            omega
          · omega
        · intro hle; omega
      have hy2 : y + 1 ≤ a.2.val * (b + l) + b ↔ y ≤ a.2.val * (b + l) + b := by
        constructor
        · intro hle; omega
        · intro hle
          by_cases he : y = a.2.val * (b + l) + b
          · have hgt' := mod_gt_b_of_between hb hl (k := a.2.val) (x := y + 1)
              (by omega) (by have : (a.2.val + 1) * (b + l) = a.2.val * (b + l) + b + l := by ring
                             omega)
            omega
          · omega
      simp only [hy1, hy2]
      split_ifs <;> omega
    · by_cases hyr : y = h.2.val * (b + l) + b + r
      · have hxm : x % (b + l) ≤ b := x_mod_of_gap_y hb hl (k := h.2.val) hr hyr hm1 hm2
        have hxb := (x_mod_le_b_cases hb hl (k := h.1.val) hc hxm).2.1
        have hxle : x ≤ h.1.val * (b + l) + b := hxb.1 hxr.2
        split_ifs <;> omega
      · split_ifs <;> omega
  · split_ifs <;> omega

lemma sum_le_one_of_unique {α : Type*} [DecidableEq α] (S : Finset α) (P : α → Prop) [DecidablePred P]
    (hu : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x = y) :
    (∑ x ∈ S, if P x then (1 : ℕ) else 0) = 0 ∨ (∑ x ∈ S, if P x then (1 : ℕ) else 0) = 1 := by
  by_cases hex : ∃ x ∈ S, P x
  · obtain ⟨x0, hx0S, hx0P⟩ := hex
    right
    rw [Finset.sum_eq_single x0]
    · simp [hx0P]
    · intro y hyS hyne; simp [show ¬ P y from fun hyP => hyne (hu y hyS x0 hx0S hyP hx0P)]
    · intro hx0'; exact (hx0' hx0S).elim
  · push_neg at hex
    left
    exact Finset.sum_eq_zero (fun x hx => by simp [hex x hx])

lemma sum_range_block_match (b l k1 k2 r : ℕ) (_hb : 0 < b) (hr : r < l) (P : Prop) [Decidable P] :
    (∑ t ∈ Finset.range l, if k1 * (b + l) + b + t = k2 * (b + l) + b + r ∧ P then (1 : ℤ) else 0) =
      if k1 = k2 ∧ P then 1 else 0 := by
  by_cases hk : k1 = k2
  · subst hk
    by_cases hP : P
    · simp only [hP, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [hP]
      · intro t _ htne; exact if_neg (fun h => htne (by omega))
      · intro hr'; exact (hr' (Finset.mem_range.2 hr)).elim
    · simp only [hP, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero (fun t _ => by simp)
  · simp only [hk, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_range] at ht
    have hne : ¬(k1 * (b + l) + b + t = k2 * (b + l) + b + r) := by
      intro heq
      rcases (by omega : k1 < k2 ∨ k2 < k1) with hlt | hlt
      · have : (k1 + 1) * (b + l) ≤ k2 * (b + l) := Nat.mul_le_mul_right (b + l) hlt
        nlinarith
      · have : (k2 + 1) * (b + l) ≤ k1 * (b + l) := Nat.mul_le_mul_right (b + l) hlt
        nlinarith
    exact if_neg (fun h => hne h.1)

lemma contrib_E2 {s : ℕ} (b l : ℕ) (hb : 0 < b) (_hl : 2 ≤ l)
    (a h i : Fin s × Fin s) (h1 : a.1.val < h.1.val) (h2 : h.2.val < a.2.val)
    (r c : ℕ) (hr : r < l) (hc : c < l) :
    let p := b + l
    let x0 := i.1.val * p + b
    let y0 := i.2.val * p + b
    (∑ t ∈ Finset.range l, if x0 + t = h.1.val * p + b + c ∧ (h.2.val + 1) * p ≤ y0 + l ∧ y0 + l ≤ a.2.val * p + b then (1 : ℤ) else 0) +
    (∑ t ∈ Finset.range l, if (a.1.val + 1) * p ≤ x0 ∧ x0 ≤ h.1.val * p + b ∧ y0 + t = a.2.val * p + b + r then (1 : ℤ) else 0) -
    (∑ t ∈ Finset.range l, if x0 + t = h.1.val * p + b + c ∧ (h.2.val + 1) * p ≤ y0 ∧ y0 ≤ a.2.val * p + b then (1 : ℤ) else 0) -
    (∑ t ∈ Finset.range l, if (a.1.val + 1) * p ≤ x0 + l ∧ x0 + l ≤ h.1.val * p + b ∧ y0 + t = a.2.val * p + b + r then (1 : ℤ) else 0) =
      (if h = i then 1 else 0) - (if a = i then 1 else 0) := by
  dsimp only
  have hT := sum_range_block_match b l i.1.val h.1.val c hb hc ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b + l ∧ i.2.val * (b + l) + b + l ≤ a.2.val * (b + l) + b)
  have hB := sum_range_block_match b l i.1.val h.1.val c hb hc ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b ∧ i.2.val * (b + l) + b ≤ a.2.val * (b + l) + b)
  have hL : (∑ t ∈ Finset.range l, if (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b ∧ i.2.val * (b + l) + b + t = a.2.val * (b + l) + b + r then (1 : ℤ) else 0) =
      if i.2.val = a.2.val ∧ ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b) then 1 else 0 := by
    rw [← sum_range_block_match b l i.2.val a.2.val r hb hr ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b)]
    apply Finset.sum_congr rfl; intro t _; by_cases hc1 : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b <;>
      by_cases hc2 : i.2.val * (b + l) + b + t = a.2.val * (b + l) + b + r <;> simp [hc1, hc2]
  have hR : (∑ t ∈ Finset.range l, if (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b ∧ i.2.val * (b + l) + b + t = a.2.val * (b + l) + b + r then (1 : ℤ) else 0) =
      if i.2.val = a.2.val ∧ ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b) then 1 else 0 := by
    rw [← sum_range_block_match b l i.2.val a.2.val r hb hr ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b)]
    apply Finset.sum_congr rfl; intro t _; by_cases hc1 : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b <;>
      by_cases hc2 : i.2.val * (b + l) + b + t = a.2.val * (b + l) + b + r <;> simp [hc1, hc2]
  rw [hT, hB, hL, hR]
  have hy_top : ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b + l ∧ i.2.val * (b + l) + b + l ≤ a.2.val * (b + l) + b) ↔ (h.2.val ≤ i.2.val ∧ i.2.val < a.2.val) := by
    have : i.2.val * (b + l) + b + l = (i.2.val + 1) * (b + l) := by ring
    rw [this]; constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : (i.2.val + 1) * (b + l) ≤ h.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (a.2.val + 1) * (b + l) ≤ (i.2.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · exact Nat.mul_le_mul_right (b + l) (by omega)
      · have : (i.2.val + 1) * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hy_bot : ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b ∧ i.2.val * (b + l) + b ≤ a.2.val * (b + l) + b) ↔ (h.2.val < i.2.val ∧ i.2.val ≤ a.2.val) := by
    constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : i.2.val * (b + l) ≤ h.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (a.2.val + 1) * (b + l) ≤ i.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · have : (h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c1; omega
      · have : i.2.val * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hx_left : ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b) ↔ (a.1.val < i.1.val ∧ i.1.val ≤ h.1.val) := by
    constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : i.1.val * (b + l) ≤ a.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (h.1.val + 1) * (b + l) ≤ i.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · have : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c1; omega
      · have : i.1.val * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hx_right : ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b) ↔ (a.1.val ≤ i.1.val ∧ i.1.val < h.1.val) := by
    have : i.1.val * (b + l) + b + l = (i.1.val + 1) * (b + l) := by ring
    rw [this]; constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : (i.1.val + 1) * (b + l) ≤ a.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (h.1.val + 1) * (b + l) ≤ (i.1.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · exact Nat.mul_le_mul_right (b + l) (by omega)
      · have : (i.1.val + 1) * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hhi : h = i ↔ i.1.val = h.1.val ∧ i.2.val = h.2.val := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩; exact Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm)
  have hai : a = i ↔ i.1.val = a.1.val ∧ i.2.val = a.2.val := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩; exact Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm)
  simp_rw [hy_top, hy_bot, hx_left, hx_right, hhi, hai]
  split_ifs <;> omega

lemma contrib_S2 {s : ℕ} (b l : ℕ) (hb : 0 < b) (_hl : 2 ≤ l)
    (a h i : Fin s × Fin s) (h1 : a.1.val < h.1.val) (h2 : h.2.val < a.2.val)
    (c r : ℕ) (hc : c < l) (hr : r < l) :
    let p := b + l
    let x0 := i.1.val * p + b
    let y0 := i.2.val * p + b
    (∑ t ∈ Finset.range l, if x0 + t = a.1.val * p + b + c ∧ (h.2.val + 1) * p ≤ y0 + l ∧ y0 + l ≤ a.2.val * p + b then (1 : ℤ) else 0) +
    (∑ t ∈ Finset.range l, if (a.1.val + 1) * p ≤ x0 ∧ x0 ≤ h.1.val * p + b ∧ y0 + t = h.2.val * p + b + r then (1 : ℤ) else 0) -
    (∑ t ∈ Finset.range l, if x0 + t = a.1.val * p + b + c ∧ (h.2.val + 1) * p ≤ y0 ∧ y0 ≤ a.2.val * p + b then (1 : ℤ) else 0) -
    (∑ t ∈ Finset.range l, if (a.1.val + 1) * p ≤ x0 + l ∧ x0 + l ≤ h.1.val * p + b ∧ y0 + t = h.2.val * p + b + r then (1 : ℤ) else 0) =
      (if h = i then 1 else 0) - (if a = i then 1 else 0) := by
  dsimp only
  have hT := sum_range_block_match b l i.1.val a.1.val c hb hc ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b + l ∧ i.2.val * (b + l) + b + l ≤ a.2.val * (b + l) + b)
  have hB := sum_range_block_match b l i.1.val a.1.val c hb hc ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b ∧ i.2.val * (b + l) + b ≤ a.2.val * (b + l) + b)
  have hL : (∑ t ∈ Finset.range l, if (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b ∧ i.2.val * (b + l) + b + t = h.2.val * (b + l) + b + r then (1 : ℤ) else 0) =
      if i.2.val = h.2.val ∧ ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b) then 1 else 0 := by
    rw [← sum_range_block_match b l i.2.val h.2.val r hb hr ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b)]
    apply Finset.sum_congr rfl; intro t _; by_cases hc1 : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b <;>
      by_cases hc2 : i.2.val * (b + l) + b + t = h.2.val * (b + l) + b + r <;> simp [hc1, hc2]
  have hR : (∑ t ∈ Finset.range l, if (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b ∧ i.2.val * (b + l) + b + t = h.2.val * (b + l) + b + r then (1 : ℤ) else 0) =
      if i.2.val = h.2.val ∧ ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b) then 1 else 0 := by
    rw [← sum_range_block_match b l i.2.val h.2.val r hb hr ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b)]
    apply Finset.sum_congr rfl; intro t _; by_cases hc1 : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b <;>
      by_cases hc2 : i.2.val * (b + l) + b + t = h.2.val * (b + l) + b + r <;> simp [hc1, hc2]
  rw [hT, hB, hL, hR]
  have hy_top : ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b + l ∧ i.2.val * (b + l) + b + l ≤ a.2.val * (b + l) + b) ↔ (h.2.val ≤ i.2.val ∧ i.2.val < a.2.val) := by
    have : i.2.val * (b + l) + b + l = (i.2.val + 1) * (b + l) := by ring
    rw [this]; constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : (i.2.val + 1) * (b + l) ≤ h.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (a.2.val + 1) * (b + l) ≤ (i.2.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · exact Nat.mul_le_mul_right (b + l) (by omega)
      · have : (i.2.val + 1) * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hy_bot : ((h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) + b ∧ i.2.val * (b + l) + b ≤ a.2.val * (b + l) + b) ↔ (h.2.val < i.2.val ∧ i.2.val ≤ a.2.val) := by
    constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : i.2.val * (b + l) ≤ h.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (a.2.val + 1) * (b + l) ≤ i.2.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · have : (h.2.val + 1) * (b + l) ≤ i.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c1; omega
      · have : i.2.val * (b + l) ≤ a.2.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hx_left : ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b ∧ i.1.val * (b + l) + b ≤ h.1.val * (b + l) + b) ↔ (a.1.val < i.1.val ∧ i.1.val ≤ h.1.val) := by
    constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : i.1.val * (b + l) ≤ a.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (h.1.val + 1) * (b + l) ≤ i.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · have : (a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c1; omega
      · have : i.1.val * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hx_right : ((a.1.val + 1) * (b + l) ≤ i.1.val * (b + l) + b + l ∧ i.1.val * (b + l) + b + l ≤ h.1.val * (b + l) + b) ↔ (a.1.val ≤ i.1.val ∧ i.1.val < h.1.val) := by
    have : i.1.val * (b + l) + b + l = (i.1.val + 1) * (b + l) := by ring
    rw [this]; constructor
    · rintro ⟨c1, c2⟩; constructor
      · by_contra hn; have : (i.1.val + 1) * (b + l) ≤ a.1.val * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
      · by_contra hn; have : (h.1.val + 1) * (b + l) ≤ (i.1.val + 1) * (b + l) := Nat.mul_le_mul_right (b + l) (by omega); nlinarith
    · rintro ⟨c1, c2⟩; constructor
      · exact Nat.mul_le_mul_right (b + l) (by omega)
      · have : (i.1.val + 1) * (b + l) ≤ h.1.val * (b + l) := Nat.mul_le_mul_right (b + l) c2; omega
  have hhi : h = i ↔ i.1.val = h.1.val ∧ i.2.val = h.2.val := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩; exact Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm)
  have hai : a = i ↔ i.1.val = a.1.val ∧ i.2.val = a.2.val := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩; exact Prod.ext (Fin.ext e1.symm) (Fin.ext e2.symm)
  simp_rw [hy_top, hy_bot, hx_left, hx_right, hhi, hai]
  split_ifs <;> omega

lemma hall_transport {s : ℕ} (w : (Fin s × Fin s) → ℤ)
    (hdist : ∀ a h : Fin s × Fin s, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2)
    (hsum0 : (∑ h : Fin s × Fin s, w h) = 0)
    (hideal : ∀ I : Finset (Fin s × Fin s),
      (∀ h ∈ I, ∀ a : Fin s × Fin s, beforeD a h → a ∈ I) →
      (∑ h ∈ I, w h) ≤ 0) :
    ∃ m0 : (Fin s × Fin s) → (Fin s × Fin s) → ℕ,
      (∀ a h, 0 < m0 a h → w a < 0 ∧ 0 < w h ∧ a.1.val < h.1.val ∧ h.2.val < a.2.val) ∧
      (∀ a, (∑ h : Fin s × Fin s, m0 a h) = (-w a).toNat) ∧
      (∀ h, (∑ a : Fin s × Fin s, m0 a h) = (w h).toNat) := by
  classical
  let F := Fin s × Fin s
  let sup : F → ℕ := fun a => (-w a).toNat
  let dem : F → ℕ := fun h => (w h).toNat
  have hws : ∀ x : F, (dem x : ℤ) - (sup x : ℤ) = w x := by
    intro x; dsimp only [dem, sup]
    by_cases h0 : 0 ≤ w x
    · rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonpos (by omega)]; ring
    · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have hsup_pos : ∀ a : F, 0 < sup a → w a < 0 := by
    intro a ha; dsimp only [sup] at ha; omega
  have hdem_pos : ∀ h : F, 0 < dem h → 0 < w h := by
    intro h hh; dsimp only [dem] at hh; omega
  have htot_eq : (∑ h : F, dem h) = ∑ a : F, sup a := by
    have h1 : (∑ x : F, ((dem x : ℤ) - (sup x : ℤ))) = 0 := by
      simp_rw [hws]; exact hsum0
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h1
    omega
  let Dem := Σ h : F, Fin (dem h)
  let Sup := Σ a : F, Fin (sup a)
  let R : Dem → Sup → Prop := fun u v => beforeD v.1 u.1
  have hHall : ∀ A : Finset Dem, A.card ≤ (Finset.univ.filter (fun v : Sup => ∃ u ∈ A, R u v)).card := by
    intro A
    let T : Finset F := A.image Sigma.fst
    let I : Finset F := Finset.univ.filter (fun a : F => ∃ h ∈ T, beforeD a h)
    have hI_closed : ∀ h ∈ I, ∀ a : F, beforeD a h → a ∈ I := by
      intro h hh a hah
      rw [Finset.mem_filter] at hh ⊢
      obtain ⟨_, h0, hh0T, hhh0⟩ := hh
      exact ⟨Finset.mem_univ a, h0, hh0T, le_trans hah.1 hhh0.1, le_trans hhh0.2 hah.2⟩
    have hI_le := hideal I hI_closed
    have hT_sub_I : T ⊆ I := by
      intro h hh
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ h, h, hh, le_rfl, le_rfl⟩
    have hA_le : A.card ≤ ∑ h ∈ T, dem h := by
      have hsub : A ⊆ T.sigma (fun h => (Finset.univ : Finset (Fin (dem h)))) := by
        intro u hu
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_image_of_mem Sigma.fst hu, Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sigma] at hc
      simpa using hc
    have hI_sum : ∑ h ∈ I, dem h ≤ ∑ a ∈ I, sup a := by
      have h1 : (∑ x ∈ I, ((dem x : ℤ) - (sup x : ℤ))) ≤ 0 := by
        simp_rw [hws]; exact hI_le
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h1
      omega
    have hT_le_I : ∑ h ∈ T, dem h ≤ ∑ h ∈ I, dem h :=
      Finset.sum_le_sum_of_subset hT_sub_I
    have hN_eq : (Finset.univ.filter (fun v : Sup => ∃ u ∈ A, R u v)) =
        I.sigma (fun a => (Finset.univ : Finset (Fin (sup a)))) := by
      dsimp only [Sup]
      ext ⟨a, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, and_true, I, T, R]
      constructor
      · rintro ⟨u, huA, hrel⟩
        exact ⟨u.1, Finset.mem_image_of_mem Sigma.fst huA, hrel⟩
      · rintro ⟨h, hhT, hrel⟩
        rw [Finset.mem_image] at hhT
        obtain ⟨u, huA, rfl⟩ := hhT
        exact ⟨u, huA, hrel⟩
    rw [hN_eq, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨φ, hφ_inj, hφ_rel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).1 hHall
  have hcard_eq : Fintype.card Dem = Fintype.card Sup := by
    simp only [Dem, Sup, Fintype.card_sigma, Fintype.card_fin]
    exact htot_eq
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_eq⟩
  let m0 : F → F → ℕ := fun a h => (Finset.univ.filter (fun u : Dem => (φ u).1 = a ∧ u.1 = h)).card
  refine ⟨m0, ?_, ?_, ?_⟩
  · intro a h hpos
    rw [Finset.card_pos] at hpos
    obtain ⟨u, hu⟩ := hpos
    rw [Finset.mem_filter] at hu
    obtain ⟨_, hφa, huh⟩ := hu
    have hdem_p : 0 < dem h := by
      have : 0 < dem u.1 := Nat.pos_of_ne_zero (fun hz => by have := u.2.isLt; omega)
      rwa [huh] at this
    have hsup_p : 0 < sup a := by
      have : 0 < sup (φ u).1 := Nat.pos_of_ne_zero (fun hz => by have := (φ u).2.isLt; omega)
      rwa [hφa] at this
    have hwa : w a < 0 := hsup_pos a hsup_p
    have hwh : 0 < w h := hdem_pos h hdem_p
    have hne : a ≠ h := fun he => by subst he; omega
    have hbef : beforeD a h := by have := hφ_rel u; dsimp only [R] at this; rwa [hφa, huh] at this
    have hd := hdist a h (by omega) (by omega) hne
    have h1ne : a.1.val ≠ h.1.val := fun he => hd.1 (Fin.ext he)
    have h2ne : a.2.val ≠ h.2.val := fun he => hd.2 (Fin.ext he)
    exact ⟨hwa, hwh, Nat.lt_of_le_of_ne hbef.1 h1ne, Nat.lt_of_le_of_ne hbef.2 (Ne.symm h2ne)⟩
  · intro a
    dsimp only [m0]
    have h1 : (∑ h : F, (Finset.univ.filter (fun u : Dem => (φ u).1 = a ∧ u.1 = h)).card) =
        (Finset.univ.filter (fun u : Dem => (φ u).1 = a)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro h1 _ h2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_filter] at hu1 hu2
        exact hne (hu1.2.2.symm.trans hu2.2.2)
    rw [h1]
    let e := Equiv.ofBijective φ hφ_bij
    have h2 : (Finset.univ.filter (fun u : Dem => (φ u).1 = a)).card =
        (Finset.univ.filter (fun v : Sup => v.1 = a)).card := by
      refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, hu.2⟩
      · intro u1 _ u2 _ heq; exact hφ_inj heq
      · intro v hv
        rw [Finset.mem_filter] at hv
        have hφe : φ (e.symm v) = v := e.apply_symm_apply v
        refine ⟨e.symm v, ?_, hφe⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hφe]; exact hv.2⟩
    rw [h2]
    have h3 : (Finset.univ.filter (fun v : Sup => v.1 = a)) =
        ({a} : Finset F).sigma (fun x => (Finset.univ : Finset (Fin (sup x)))) := by
      dsimp only [Sup]; ext ⟨x, j⟩; simp [Finset.mem_sigma]
    rw [h3, Finset.card_sigma]
    simp [sup]
  · intro h
    dsimp only [m0]
    have h1 : (∑ a : F, (Finset.univ.filter (fun u : Dem => (φ u).1 = a ∧ u.1 = h)).card) =
        (Finset.univ.filter (fun u : Dem => u.1 = h)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro a1 _ a2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_filter] at hu1 hu2
        exact hne (hu1.2.1.symm.trans hu2.2.1)
    rw [h1]
    have h3 : (Finset.univ.filter (fun u : Dem => u.1 = h)) =
        ({h} : Finset F).sigma (fun x => (Finset.univ : Finset (Fin (dem x)))) := by
      dsimp only [Dem]; ext ⟨x, j⟩; simp [Finset.mem_sigma]
    rw [h3, Finset.card_sigma]
    simp [dem]

lemma div_mod_unique_coord {b l k1 k2 r1 r2 : ℕ} (_hb : 0 < b) (hr1 : r1 < l) (hr2 : r2 < l)
    (heq : k1 * (b + l) + b + r1 = k2 * (b + l) + b + r2) :
    k1 = k2 ∧ r1 = r2 := by
  have hk : k1 = k2 := by
    by_contra hne
    rcases (by omega : k1 < k2 ∨ k2 < k1) with hlt | hlt
    · have : (k1 + 1) * (b + l) ≤ k2 * (b + l) := Nat.mul_le_mul_right (b + l) hlt
      nlinarith
    · have : (k2 + 1) * (b + l) ≤ k1 * (b + l) := Nat.mul_le_mul_right (b + l) hlt
      nlinarith
  exact ⟨hk, by rw [hk] at heq; omega⟩

set_option maxHeartbeats 1600000 in
lemma backward_dir (s b l : ℕ) (_hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l)
    (w : (Fin s × Fin s) → ℤ)
    (hdist : ∀ a h : Fin s × Fin s, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2)
    (hsum0 : (∑ h : Fin s × Fin s, w h) = 0)
    (hcap : ∀ h : Fin s × Fin s, 3 * (w h).natAbs ≤ 2 * l)
    (hideal : ∀ I : Finset (Fin s × Fin s),
      (∀ h ∈ I, ∀ a : Fin s × Fin s, beforeD a h → a ∈ I) →
      (∑ h ∈ I, w h) ≤ 0) :
    fitsD s b l w := by
  classical
  let F := Fin s × Fin s
  obtain ⟨m0, hm0_prop, hm0_src, hm0_sink⟩ := hall_transport w hdist hsum0 hideal
  let m : F → F → ℕ := fun a h => 3 * m0 a h
  have hm_L : ∀ a : F, ∑ h : F, m a h ≤ 2 * l := by
    intro a; dsimp only [m]; rw [← Finset.mul_sum, hm0_src a]
    have hc := hcap a; omega
  have hm_R : ∀ h : F, ∑ a : F, m a h ≤ 2 * l := by
    intro h; dsimp only [m]; rw [← Finset.mul_sum, hm0_sink h]
    have hc := hcap h; omega
  obtain ⟨mE, mS, hmES, hmE_L, hmS_L, hmE_R, hmS_R⟩ := bipartite_two_split l m hm_L hm_R
  have hmE_prop : ∀ a h, 0 < mE a h → w a < 0 ∧ 0 < w h ∧ a.1.val < h.1.val ∧ h.2.val < a.2.val := by
    intro a h hp
    have : 0 < m0 a h := by have := hmES a h; dsimp only [m] at this; omega
    exact hm0_prop a h this
  have hmS_prop : ∀ a h, 0 < mS a h → w a < 0 ∧ 0 < w h ∧ a.1.val < h.1.val ∧ h.2.val < a.2.val := by
    intro a h hp
    have : 0 < m0 a h := by have := hmES a h; dsimp only [m] at this; omega
    exact hm0_prop a h this
  let EIdx := Σ q : F × F, Fin (mE q.1 q.2)
  let SIdx := Σ q : F × F, Fin (mS q.1 q.2)
  have hE_prop : ∀ e : EIdx, w e.1.1 < 0 ∧ 0 < w e.1.2 ∧ e.1.1.1.val < e.1.2.1.val ∧ e.1.2.2.val < e.1.1.2.val :=
    fun e => hmE_prop e.1.1 e.1.2 (Nat.pos_of_ne_zero (fun hz => by have := e.2.isLt; omega))
  have hS_prop : ∀ e : SIdx, w e.1.1 < 0 ∧ 0 < w e.1.2 ∧ e.1.1.1.val < e.1.2.1.val ∧ e.1.2.2.val < e.1.1.2.val :=
    fun e => hmS_prop e.1.1 e.1.2 (Nat.pos_of_ne_zero (fun hz => by have := e.2.isLt; omega))
  let Esrc : F → Finset EIdx := fun a => Finset.univ.filter (fun e => e.1.1 = a)
  let Esink : F → Finset EIdx := fun h => Finset.univ.filter (fun e => e.1.2 = h)
  let Ssrc : F → Finset SIdx := fun a => Finset.univ.filter (fun e => e.1.1 = a)
  let Ssink : F → Finset SIdx := fun h => Finset.univ.filter (fun e => e.1.2 = h)
  have hEsrc_card : ∀ a, (Esrc a).card = ∑ h : F, mE a h := by
    intro a; dsimp only [Esrc]
    have h1 : Finset.univ.filter (fun e : EIdx => e.1.1 = a) =
        (Finset.univ.filter (fun q : F × F => q.1 = a)).sigma (fun q => (Finset.univ : Finset (Fin (mE q.1 q.2)))) := by
      dsimp only [EIdx]; ext ⟨q, k⟩; simp [Finset.mem_sigma]
    rw [h1, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun q : F × F => q.1 = a)) = Finset.univ.image (fun h : F => (a, h)) := by
      ext q; simp [Prod.ext_iff, eq_comm]
    rw [h2, Finset.sum_image (fun x _ y _ he => (Prod.mk.inj he).2)]
  have hEsink_card : ∀ h, (Esink h).card = ∑ a : F, mE a h := by
    intro h; dsimp only [Esink]
    have h1 : Finset.univ.filter (fun e : EIdx => e.1.2 = h) =
        (Finset.univ.filter (fun q : F × F => q.2 = h)).sigma (fun q => (Finset.univ : Finset (Fin (mE q.1 q.2)))) := by
      dsimp only [EIdx]; ext ⟨q, k⟩; simp [Finset.mem_sigma]
    rw [h1, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun q : F × F => q.2 = h)) = Finset.univ.image (fun a : F => (a, h)) := by
      ext q; simp [Prod.ext_iff, eq_comm]
    rw [h2, Finset.sum_image (fun x _ y _ he => (Prod.mk.inj he).1)]
  have hSsrc_card : ∀ a, (Ssrc a).card = ∑ h : F, mS a h := by
    intro a; dsimp only [Ssrc]
    have h1 : Finset.univ.filter (fun e : SIdx => e.1.1 = a) =
        (Finset.univ.filter (fun q : F × F => q.1 = a)).sigma (fun q => (Finset.univ : Finset (Fin (mS q.1 q.2)))) := by
      dsimp only [SIdx]; ext ⟨q, k⟩; simp [Finset.mem_sigma]
    rw [h1, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun q : F × F => q.1 = a)) = Finset.univ.image (fun h : F => (a, h)) := by
      ext q; simp [Prod.ext_iff, eq_comm]
    rw [h2, Finset.sum_image (fun x _ y _ he => (Prod.mk.inj he).2)]
  have hSsink_card : ∀ h, (Ssink h).card = ∑ a : F, mS a h := by
    intro h; dsimp only [Ssink]
    have h1 : Finset.univ.filter (fun e : SIdx => e.1.2 = h) =
        (Finset.univ.filter (fun q : F × F => q.2 = h)).sigma (fun q => (Finset.univ : Finset (Fin (mS q.1 q.2)))) := by
      dsimp only [SIdx]; ext ⟨q, k⟩; simp [Finset.mem_sigma]
    rw [h1, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun q : F × F => q.2 = h)) = Finset.univ.image (fun a : F => (a, h)) := by
      ext q; simp [Prod.ext_iff, eq_comm]
    rw [h2, Finset.sum_image (fun x _ y _ he => (Prod.mk.inj he).1)]
  let rE : EIdx → ℕ := fun e => ((Esrc e.1.1).equivFin ⟨e, by simp [Esrc]⟩).val
  let cE : EIdx → ℕ := fun e => ((Esink e.1.2).equivFin ⟨e, by simp [Esink]⟩).val
  let cS : SIdx → ℕ := fun e => ((Ssrc e.1.1).equivFin ⟨e, by simp [Ssrc]⟩).val
  let rS : SIdx → ℕ := fun e => ((Ssink e.1.2).equivFin ⟨e, by simp [Ssink]⟩).val
  have hrE_lt : ∀ e, rE e < l := fun e => lt_of_lt_of_le ((Esrc e.1.1).equivFin _).isLt (by rw [hEsrc_card]; exact hmE_L e.1.1)
  have hcE_lt : ∀ e, cE e < l := fun e => lt_of_lt_of_le ((Esink e.1.2).equivFin _).isLt (by rw [hEsink_card]; exact hmE_R e.1.2)
  have hcS_lt : ∀ e, cS e < l := fun e => lt_of_lt_of_le ((Ssrc e.1.1).equivFin _).isLt (by rw [hSsrc_card]; exact hmS_L e.1.1)
  have hrS_lt : ∀ e, rS e < l := fun e => lt_of_lt_of_le ((Ssink e.1.2).equivFin _).isLt (by rw [hSsink_card]; exact hmS_R e.1.2)
  have hsub_inj : ∀ {α : Type} [DecidableEq α] (G : F → Finset α) {a1 a2 : F}
      (h : a1 = a2) (e1 e2 : α) (he1 : e1 ∈ G a1) (he2 : e2 ∈ G a2),
      ((G a1).equivFin ⟨e1, he1⟩).val = ((G a2).equivFin ⟨e2, he2⟩).val → e1 = e2 := by
    rintro α _ G a _ rfl e1 e2 he1 he2 hv
    exact congrArg Subtype.val ((G a).equivFin.injective (Fin.ext hv))
  have hrE_inj : ∀ e1 e2 : EIdx, e1.1.1 = e2.1.1 → rE e1 = rE e2 → e1 = e2 :=
    fun e1 e2 ha hreq => hsub_inj Esrc ha e1 e2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) hreq
  have hcE_inj : ∀ e1 e2 : EIdx, e1.1.2 = e2.1.2 → cE e1 = cE e2 → e1 = e2 :=
    fun e1 e2 hh hceq => hsub_inj Esink hh e1 e2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) hceq
  have hcS_inj : ∀ e1 e2 : SIdx, e1.1.1 = e2.1.1 → cS e1 = cS e2 → e1 = e2 :=
    fun e1 e2 ha hceq => hsub_inj Ssrc ha e1 e2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) hceq
  have hrS_inj : ∀ e1 e2 : SIdx, e1.1.2 = e2.1.2 → rS e1 = rS e2 → e1 = e2 :=
    fun e1 e2 hh hreq => hsub_inj Ssink hh e1 e2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) hreq
  let pot : ℕ → ℕ → ℕ := fun x y =>
    (∑ e : EIdx, phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x y) +
    (∑ e : SIdx, phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x y)
  let f : ℕ → ℕ → Fin 3 := fun x y => ⟨(x + y + pot x y) % 3, Nat.mod_lt _ (by omega)⟩
  let dH : ℕ → ℕ → ℕ := fun x y =>
    (∑ e : EIdx,
      if x = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b
      then 1 else 0) +
    (∑ e : SIdx,
      if x = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b
      then 1 else 0)
  let dV : ℕ → ℕ → ℕ := fun x y =>
    (∑ e : EIdx,
      if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.1.2.val * (b + l) + b + rE e
      then 1 else 0) +
    (∑ e : SIdx,
      if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.2.2.val * (b + l) + b + rS e
      then 1 else 0)
  have hdH_bin : ∀ x y, dH x y = 0 ∨ dH x y = 1 := by
    intro x y
    have hEu := sum_le_one_of_unique (Finset.univ : Finset EIdx)
      (fun e => x = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b)
      (fun e1 _ e2 _ h1 h2 => by
        have ⟨hk, hc⟩ := div_mod_unique_coord hb (hcE_lt e1) (hcE_lt e2) (h1.1.symm.trans h2.1)
        have hheq : e1.1.2 = e2.1.2 := by
          by_contra hne
          have := hdist e1.1.2 e2.1.2 (by have := (hE_prop e1).2.1; omega) (by have := (hE_prop e2).2.1; omega) hne
          exact this.1 (Fin.ext hk)
        exact hcE_inj e1 e2 hheq hc)
    have hSu := sum_le_one_of_unique (Finset.univ : Finset SIdx)
      (fun e => x = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b)
      (fun e1 _ e2 _ h1 h2 => by
        have ⟨hk, hc⟩ := div_mod_unique_coord hb (hcS_lt e1) (hcS_lt e2) (h1.1.symm.trans h2.1)
        have haeq : e1.1.1 = e2.1.1 := by
          by_contra hne
          have := hdist e1.1.1 e2.1.1 (by have := (hS_prop e1).1; omega) (by have := (hS_prop e2).1; omega) hne
          exact this.1 (Fin.ext hk)
        exact hcS_inj e1 e2 haeq hc)
    dsimp only [dH]
    rcases hEu with hE0 | hE1
    · rcases hSu with hS0 | hS1
      · left; omega
      · right; omega
    · rcases hSu with hS0 | hS1
      · right; omega
      · exfalso
        have hexE : ∃ e : EIdx, x = e.1.2.1.val * (b + l) + b + cE e := by
          by_contra hnone; push_neg at hnone
          have h0 : (∑ e : EIdx, if x = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun e _ => by simp [hnone e])
          omega
        have hexS : ∃ e : SIdx, x = e.1.1.1.val * (b + l) + b + cS e := by
          by_contra hnone; push_neg at hnone
          have h0 : (∑ e : SIdx, if x = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun e _ => by simp [hnone e])
          omega
        obtain ⟨eE, heE⟩ := hexE
        obtain ⟨eS, heS⟩ := hexS
        have ⟨hk, _⟩ := div_mod_unique_coord hb (hcE_lt eE) (hcS_lt eS) (heE.symm.trans heS)
        have hne : eE.1.2 ≠ eS.1.1 := fun he => by
          have h1 := (hE_prop eE).2.1; have h2 := (hS_prop eS).1; rw [he] at h1; omega
        have hd := hdist eE.1.2 eS.1.1 (by have := (hE_prop eE).2.1; omega) (by have := (hS_prop eS).1; omega) hne
        exact hd.1 (Fin.ext hk)
  have hdV_bin : ∀ x y, dV x y = 0 ∨ dV x y = 1 := by
    intro x y
    have hEu := sum_le_one_of_unique (Finset.univ : Finset EIdx)
      (fun e => (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.1.2.val * (b + l) + b + rE e)
      (fun e1 _ e2 _ h1 h2 => by
        have ⟨hk, hr⟩ := div_mod_unique_coord hb (hrE_lt e1) (hrE_lt e2) (h1.2.2.symm.trans h2.2.2)
        have haeq : e1.1.1 = e2.1.1 := by
          by_contra hne
          have := hdist e1.1.1 e2.1.1 (by have := (hE_prop e1).1; omega) (by have := (hE_prop e2).1; omega) hne
          exact this.2 (Fin.ext hk)
        exact hrE_inj e1 e2 haeq hr)
    have hSu := sum_le_one_of_unique (Finset.univ : Finset SIdx)
      (fun e => (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.2.2.val * (b + l) + b + rS e)
      (fun e1 _ e2 _ h1 h2 => by
        have ⟨hk, hr⟩ := div_mod_unique_coord hb (hrS_lt e1) (hrS_lt e2) (h1.2.2.symm.trans h2.2.2)
        have hheq : e1.1.2 = e2.1.2 := by
          by_contra hne
          have := hdist e1.1.2 e2.1.2 (by have := (hS_prop e1).2.1; omega) (by have := (hS_prop e2).2.1; omega) hne
          exact this.2 (Fin.ext hk)
        exact hrS_inj e1 e2 hheq hr)
    dsimp only [dV]
    rcases hEu with hE0 | hE1
    · rcases hSu with hS0 | hS1
      · left; omega
      · right; omega
    · rcases hSu with hS0 | hS1
      · right; omega
      · exfalso
        have hexE : ∃ e : EIdx, y = e.1.1.2.val * (b + l) + b + rE e := by
          by_contra hnone; push_neg at hnone
          have h0 : (∑ e : EIdx, if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.1.2.val * (b + l) + b + rE e then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun e _ => by simp [hnone e])
          omega
        have hexS : ∃ e : SIdx, y = e.1.2.2.val * (b + l) + b + rS e := by
          by_contra hnone; push_neg at hnone
          have h0 : (∑ e : SIdx, if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.2.2.val * (b + l) + b + rS e then 1 else 0) = 0 :=
            Finset.sum_eq_zero (fun e _ => by simp [hnone e])
          omega
        obtain ⟨eE, heE⟩ := hexE
        obtain ⟨eS, heS⟩ := hexS
        have ⟨hk, _⟩ := div_mod_unique_coord hb (hrE_lt eE) (hrS_lt eS) (heE.symm.trans heS)
        have hne : eE.1.1 ≠ eS.1.2 := fun he => by
          have h1 := (hE_prop eE).1; have h2 := (hS_prop eS).2.1; rw [he] at h1; omega
        have hd := hdist eE.1.1 eS.1.2 (by have := (hE_prop eE).1; omega) (by have := (hS_prop eS).2.1; omega) hne
        exact hd.2 (Fin.ext hk)
  have hsum_pair : ∀ (g : F × F → ℤ),
      (∑ e : EIdx, g e.1) + (∑ e : SIdx, g e.1) =
        ∑ q : F × F, (3 * (m0 q.1 q.2 : ℤ)) * g q := by
    intro g
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    have hq := hmES q.1 q.2
    dsimp only [m] at hq
    have hqz : (mE q.1 q.2 : ℤ) + (mS q.1 q.2 : ℤ) = 3 * (m0 q.1 q.2 : ℤ) := by exact_mod_cast hq
    rw [← add_mul, hqz]
  have hpot_hdiff : ∀ x y, meshD b l x y → meshD b l (x + 1) y →
      (x + 1 + y + pot (x + 1) y) % 3 = (x + y + pot x y + 1 + dH x y) % 3 := by
    intro x y hm1 hm2
    have hdiff : (pot (x + 1) y : ℤ) - (pot x y : ℤ) =
        3 * (∑ q : F × F, (m0 q.1 q.2 : ℤ) *
          ((if x + 1 = (q.1.1.val + 1) * (b + l) ∧ (q.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
           (if x + 1 = (q.2.1.val + 1) * (b + l) ∧ (q.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0))) +
        (dH x y : ℤ) := by
      dsimp only [pot, dH]
      push_cast
      have h1 : (∑ e : EIdx, (phiE2 b l e.1.1 e.1.2 (rE e) (cE e) (x + 1) y : ℤ)) -
          (∑ e : EIdx, (phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x y : ℤ)) =
          (∑ e : EIdx, ((if x + 1 = (e.1.1.1.val + 1) * (b + l) ∧ (e.1.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
            (if x + 1 = (e.1.2.1.val + 1) * (b + l) ∧ (e.1.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0))) +
          (∑ e : EIdx, if x = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        exact phiE2_hdiff b l hb hl e.1.1 e.1.2 (hE_prop e).2.2.1 (hE_prop e).2.2.2 (rE e) (cE e) (hrE_lt e) (hcE_lt e) x y hm1 hm2
      have h2 : (∑ e : SIdx, (phiS2 b l e.1.1 e.1.2 (cS e) (rS e) (x + 1) y : ℤ)) -
          (∑ e : SIdx, (phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x y : ℤ)) =
          (∑ e : SIdx, ((if x + 1 = (e.1.1.1.val + 1) * (b + l) ∧ (e.1.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
            (if x + 1 = (e.1.2.1.val + 1) * (b + l) ∧ (e.1.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0))) +
          (∑ e : SIdx, if x = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y ∧ y ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _
        exact phiS2_hdiff b l hb hl e.1.1 e.1.2 (hS_prop e).2.2.1 (hS_prop e).2.2.2 (cS e) (rS e) (hcS_lt e) (hrS_lt e) x y hm1 hm2
      have h3 := hsum_pair (fun q =>
        (if x + 1 = (q.1.1.val + 1) * (b + l) ∧ (q.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
        (if x + 1 = (q.2.1.val + 1) * (b + l) ∧ (q.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0))
      have h4 : (∑ q : F × F, (3 * (m0 q.1 q.2 : ℤ)) *
          ((if x + 1 = (q.1.1.val + 1) * (b + l) ∧ (q.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
           (if x + 1 = (q.2.1.val + 1) * (b + l) ∧ (q.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0))) =
          3 * ∑ q : F × F, (m0 q.1 q.2 : ℤ) *
          ((if x + 1 = (q.1.1.val + 1) * (b + l) ∧ (q.1.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0) -
           (if x + 1 = (q.2.1.val + 1) * (b + l) ∧ (q.2.2.val + 1) * (b + l) ≤ y then (1 : ℤ) else 0)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      linarith
    omega
  have hpot_vdiff : ∀ x y, meshD b l x y → meshD b l x (y + 1) →
      (x + (y + 1) + pot x (y + 1)) % 3 = (x + y + pot x y + 1 + dV x y) % 3 := by
    intro x y hm1 hm2
    have hdiff : (pot x (y + 1) : ℤ) - (pot x y : ℤ) = (dV x y : ℤ) := by
      dsimp only [pot, dV]
      push_cast
      have h1 : (∑ e : EIdx, (phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x (y + 1) : ℤ)) -
          (∑ e : EIdx, (phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x y : ℤ)) =
          ∑ e : EIdx, if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.1.2.val * (b + l) + b + rE e then (1 : ℤ) else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro e _
        exact phiE2_vdiff b l hb hl e.1.1 e.1.2 (hE_prop e).2.2.1 (hE_prop e).2.2.2 (rE e) (cE e) (hrE_lt e) (hcE_lt e) x y hm1 hm2
      have h2 : (∑ e : SIdx, (phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x (y + 1) : ℤ)) -
          (∑ e : SIdx, (phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x y : ℤ)) =
          ∑ e : SIdx, if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x ≤ e.1.2.1.val * (b + l) + b ∧ y = e.1.2.2.val * (b + l) + b + rS e then (1 : ℤ) else 0 := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro e _
        exact phiS2_vdiff b l hb hl e.1.1 e.1.2 (hS_prop e).2.2.1 (hS_prop e).2.2.2 (cS e) (rS e) (hcS_lt e) (hrS_lt e) x y hm1 hm2
      linarith
    omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hxD y hyD hm
    constructor
    · intro hlt hm2
      exact (stepD_ne_and_val (x + y + pot x y) (x + 1 + y + pot (x + 1) y) (dH x y)
        (hdH_bin x y) (hpot_hdiff x y hm hm2)).1
    · intro hlt hm2
      exact (stepD_ne_and_val (x + y + pot x y) (x + (y + 1) + pot x (y + 1)) (dV x y)
        (hdV_bin x y) (hpot_vdiff x y hm hm2)).1
  · intro x hxD y hyD hrim
    dsimp only [f]
    have hpot_mod : pot x y % 3 = 0 := by
      rcases hrim with rfl | rfl | rfl | rfl
      · have hE0 : ∀ e : EIdx, phiE2 b l e.1.1 e.1.2 (rE e) (cE e) 0 y = 0 := fun e => by
          dsimp only [phiE2]; simp [show ¬((e.1.1.1.val + 1) * (b + l) ≤ 0) by nlinarith]
        have hS0 : ∀ e : SIdx, phiS2 b l e.1.1 e.1.2 (cS e) (rS e) 0 y = 0 := fun e => by
          dsimp only [phiS2]; simp
        simp [pot, hE0, hS0]
      · have hE0 : ∀ e : EIdx, phiE2 b l e.1.1 e.1.2 (rE e) (cE e) (s * (b + l) + b) y = 0 := fun e => by
          dsimp only [phiE2]
          have : (e.1.2.1.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.2.1.isLt
          simp [show ¬(s * (b + l) + b < (e.1.2.1.val + 1) * (b + l)) by omega]
        have hS0 : ∀ e : SIdx, phiS2 b l e.1.1 e.1.2 (cS e) (rS e) (s * (b + l) + b) y = 0 := fun e => by
          dsimp only [phiS2]
          have : (e.1.2.1.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.2.1.isLt
          simp [show ¬(s * (b + l) + b < (e.1.2.1.val + 1) * (b + l)) by omega]
        simp [pot, hE0, hS0]
      · have hE0 : ∀ e : EIdx, phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x 0 = 0 := fun e => by
          dsimp only [phiE2]; split_ifs <;> first | rfl | (exfalso; nlinarith)
        have hS0 : ∀ e : SIdx, phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x 0 = 0 := fun e => by
          dsimp only [phiS2]; split_ifs <;> first | rfl | (exfalso; nlinarith)
        simp [pot, hE0, hS0]
      · have hEval : ∀ e : EIdx, (phiE2 b l e.1.1 e.1.2 (rE e) (cE e) x (s * (b + l) + b) : ℤ) =
            if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x < (e.1.2.1.val + 1) * (b + l) then 1 else 0 := fun e => by
          dsimp only [phiE2]
          have h1 : (e.1.1.2.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.1.2.isLt
          have h2 : (e.1.2.2.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.2.2.isLt
          have hr := hrE_lt e
          have hpa : (e.1.1.2.val + 1) * (b + l) = e.1.1.2.val * (b + l) + b + l := by ring
          split_ifs <;> first | rfl | omega
        have hSval : ∀ e : SIdx, (phiS2 b l e.1.1 e.1.2 (cS e) (rS e) x (s * (b + l) + b) : ℤ) =
            if (e.1.1.1.val + 1) * (b + l) ≤ x ∧ x < (e.1.2.1.val + 1) * (b + l) then 1 else 0 := fun e => by
          dsimp only [phiS2]
          have h1 : (e.1.1.2.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.1.2.isLt
          have h2 : (e.1.2.2.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) e.1.2.2.isLt
          have hc := hcS_lt e
          have hr := hrS_lt e
          have hpa1 : (e.1.1.1.val + 1) * (b + l) = e.1.1.1.val * (b + l) + b + l := by ring
          have hpa2 : (e.1.1.2.val + 1) * (b + l) = e.1.1.2.val * (b + l) + b + l := by ring
          have hph2 : (e.1.2.2.val + 1) * (b + l) = e.1.2.2.val * (b + l) + b + l := by ring
          split_ifs <;> first | rfl | omega
        have hpotz : (pot x (s * (b + l) + b) : ℤ) = 3 * ∑ q : F × F, (m0 q.1 q.2 : ℤ) *
            (if (q.1.1.val + 1) * (b + l) ≤ x ∧ x < (q.2.1.val + 1) * (b + l) then (1 : ℤ) else 0) := by
          dsimp only [pot]
          push_cast
          simp_rw [hEval, hSval]
          rw [hsum_pair (fun q => if (q.1.1.val + 1) * (b + l) ≤ x ∧ x < (q.2.1.val + 1) * (b + l) then (1 : ℤ) else 0),
            Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _; ring
        omega
    omega
  · intro i
    let x0 := i.1.val * (b + l) + b
    let y0 := i.2.val * (b + l) + b
    have hstepH : ∀ t ∈ Finset.range l, ∀ y', y' = y0 ∨ y' = y0 + l →
        stepD (f (x0 + t) y') (f (x0 + t + 1) y') = 1 - 2 * (dH (x0 + t) y' : ℤ) := by
      intro t _ y' hy'
      have hym : ∀ x', meshD b l x' y' := fun x' => by
        rcases hy' with rfl | rfl
        · exact mesh_band_y hb hl i.2.val x' y0 (by omega) le_rfl
        · have : y0 + l = (i.2.val + 1) * (b + l) := by dsimp only [y0]; ring
          exact mesh_band_y hb hl (i.2.val + 1) x' (y0 + l) (by omega) (by omega)
      exact (stepD_ne_and_val _ _ (dH (x0 + t) y') (hdH_bin _ _)
        (hpot_hdiff (x0 + t) y' (hym _) (hym _))).2
    have hstepV : ∀ t ∈ Finset.range l, ∀ x', x' = x0 ∨ x' = x0 + l →
        stepD (f x' (y0 + t)) (f x' (y0 + t + 1)) = 1 - 2 * (dV x' (y0 + t) : ℤ) := by
      intro t _ x' hx'
      have hxm : ∀ y', meshD b l x' y' := fun y' => by
        rcases hx' with rfl | rfl
        · exact mesh_band_x hb hl i.1.val x0 y' (by omega) le_rfl
        · have : x0 + l = (i.1.val + 1) * (b + l) := by dsimp only [x0]; ring
          exact mesh_band_x hb hl (i.1.val + 1) (x0 + l) y' (by omega) (by omega)
      exact (stepD_ne_and_val _ _ (dV x' (y0 + t)) (hdV_bin _ _)
        (hpot_vdiff x' (y0 + t) (hxm _) (hxm _))).2
    have har_eq : aroundD l f x0 y0 =
        2 * ((∑ t ∈ Finset.range l, (dH (x0 + t) (y0 + l) : ℤ)) +
             (∑ t ∈ Finset.range l, (dV x0 (y0 + t) : ℤ)) -
             (∑ t ∈ Finset.range l, (dH (x0 + t) y0 : ℤ)) -
             (∑ t ∈ Finset.range l, (dV (x0 + l) (y0 + t) : ℤ))) := by
      dsimp only [aroundD, hxD, vyD]
      rw [Finset.sum_congr rfl (fun t ht => hstepH t ht y0 (Or.inl rfl)),
          Finset.sum_congr rfl (fun t ht => hstepV t ht (x0 + l) (Or.inr rfl)),
          Finset.sum_congr rfl (fun t ht => hstepH t ht (y0 + l) (Or.inr rfl)),
          Finset.sum_congr rfl (fun t ht => hstepV t ht x0 (Or.inl rfl))]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    change aroundD l f x0 y0 = 6 * w i
    rw [har_eq]
    have hcast_dH : ∀ y', (∑ t ∈ Finset.range l, (dH (x0 + t) y' : ℤ)) =
        (∑ e : EIdx, ∑ t ∈ Finset.range l,
          if x0 + t = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y' ∧ y' ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) +
        (∑ e : SIdx, ∑ t ∈ Finset.range l,
          if x0 + t = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y' ∧ y' ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) := by
      intro y'; dsimp only [dH]
      simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum]
      congr 1
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
    have hcast_dV : ∀ x', (∑ t ∈ Finset.range l, (dV x' (y0 + t) : ℤ)) =
        (∑ e : EIdx, ∑ t ∈ Finset.range l,
          if (e.1.1.1.val + 1) * (b + l) ≤ x' ∧ x' ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.1.2.val * (b + l) + b + rE e then (1 : ℤ) else 0) +
        (∑ e : SIdx, ∑ t ∈ Finset.range l,
          if (e.1.1.1.val + 1) * (b + l) ≤ x' ∧ x' ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.2.2.val * (b + l) + b + rS e then (1 : ℤ) else 0) := by
      intro x'; dsimp only [dV]
      simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum]
      congr 1
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
    rw [hcast_dH (y0 + l), hcast_dH y0, hcast_dV x0, hcast_dV (x0 + l)]
    have hE_tot : (∑ e : EIdx,
        ((∑ t ∈ Finset.range l, if x0 + t = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y0 + l ∧ y0 + l ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) +
         (∑ t ∈ Finset.range l, if (e.1.1.1.val + 1) * (b + l) ≤ x0 ∧ x0 ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.1.2.val * (b + l) + b + rE e then (1 : ℤ) else 0) -
         (∑ t ∈ Finset.range l, if x0 + t = e.1.2.1.val * (b + l) + b + cE e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y0 ∧ y0 ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) -
         (∑ t ∈ Finset.range l, if (e.1.1.1.val + 1) * (b + l) ≤ x0 + l ∧ x0 + l ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.1.2.val * (b + l) + b + rE e then (1 : ℤ) else 0))) =
        ∑ e : EIdx, ((if e.1.2 = i then (1 : ℤ) else 0) - (if e.1.1 = i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl; intro e _
      exact contrib_E2 b l hb hl e.1.1 e.1.2 i (hE_prop e).2.2.1 (hE_prop e).2.2.2 (rE e) (cE e) (hrE_lt e) (hcE_lt e)
    have hS_tot : (∑ e : SIdx,
        ((∑ t ∈ Finset.range l, if x0 + t = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y0 + l ∧ y0 + l ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) +
         (∑ t ∈ Finset.range l, if (e.1.1.1.val + 1) * (b + l) ≤ x0 ∧ x0 ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.2.2.val * (b + l) + b + rS e then (1 : ℤ) else 0) -
         (∑ t ∈ Finset.range l, if x0 + t = e.1.1.1.val * (b + l) + b + cS e ∧ (e.1.2.2.val + 1) * (b + l) ≤ y0 ∧ y0 ≤ e.1.1.2.val * (b + l) + b then (1 : ℤ) else 0) -
         (∑ t ∈ Finset.range l, if (e.1.1.1.val + 1) * (b + l) ≤ x0 + l ∧ x0 + l ≤ e.1.2.1.val * (b + l) + b ∧ y0 + t = e.1.2.2.val * (b + l) + b + rS e then (1 : ℤ) else 0))) =
        ∑ e : SIdx, ((if e.1.2 = i then (1 : ℤ) else 0) - (if e.1.1 = i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl; intro e _
      exact contrib_S2 b l hb hl e.1.1 e.1.2 i (hS_prop e).2.2.1 (hS_prop e).2.2.2 (cS e) (rS e) (hcS_lt e) (hrS_lt e)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hE_tot hS_tot
    have hcomb : (∑ e : EIdx, ((if e.1.2 = i then (1 : ℤ) else 0) - (if e.1.1 = i then (1 : ℤ) else 0))) +
        (∑ e : SIdx, ((if e.1.2 = i then (1 : ℤ) else 0) - (if e.1.1 = i then (1 : ℤ) else 0))) =
        3 * w i := by
      rw [hsum_pair (fun q => (if q.2 = i then (1 : ℤ) else 0) - (if q.1 = i then (1 : ℤ) else 0))]
      simp only [mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type]
      have h1 : (∑ a : F, ∑ h : F, (3 * (m0 a h : ℤ)) * (if h = i then 1 else 0)) = 3 * ((w i).toNat : ℤ) := by
        have : ∀ a : F, (∑ h : F, (3 * (m0 a h : ℤ)) * (if h = i then 1 else 0)) = 3 * (m0 a i : ℤ) := fun a => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro h _ hne; simp [hne]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simp_rw [this]
        rw [← Finset.mul_sum, ← Nat.cast_sum, hm0_sink i]
      have h2 : (∑ a : F, ∑ h : F, (3 * (m0 a h : ℤ)) * (if a = i then 1 else 0)) = 3 * ((-w i).toNat : ℤ) := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one]
          rw [← Finset.mul_sum, ← Nat.cast_sum, hm0_src i]
        · intro a _ hne; exact Finset.sum_eq_zero (fun h _ => by simp [hne])
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [h1, h2]
      by_cases h0 : 0 ≤ w i
      · rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonpos (by omega)]; ring
      · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; ring
    simp only [Finset.sum_sub_distrib] at hcomb
    linarith

def swapNat (a b k : ℕ) : ℕ :=
  if k = a then b else if k = b then a else k

lemma swapNat_invol (a b k : ℕ) : swapNat a b (swapNat a b k) = k := by
  dsimp only [swapNat]; split_ifs <;> omega

lemma swapNat_inj (a b : ℕ) {k1 k2 : ℕ} (h : swapNat a b k1 = swapNat a b k2) : k1 = k2 := by
  have := congrArg (swapNat a b) h
  rwa [swapNat_invol, swapNat_invol] at this

lemma swapNat_lt {n a b k : ℕ} (ha : a < n) (hb : b < n) (hk : k < n) : swapNat a b k < n := by
  dsimp only [swapNat]; split_ifs <;> omega

def goodD (m n : ℕ) (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) : Prop :=
  ∀ d : Option (Fin m × Fin n),
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : Fin (m + n), ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : Fin m × Fin n, d = some e →
        (i.val, j.val) ≠ (e.1.val, m + e.2.val)

lemma exists_good (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n), goodD m n p := by
  let p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n) := fun d i =>
    match d with
    | none =>
      if h : i.val < m then
        (⟨i.val, by omega⟩, ⟨n + i.val, by omega⟩)
      else
        (⟨i.val, by omega⟩, ⟨i.val - m, by omega⟩)
    | some e =>
      if h : i.val < m then
        let rx := swapNat e.1.val (m - 1) i.val
        have hrx : rx < m := swapNat_lt e.1.isLt (by omega) h
        (⟨if rx = m - 1 then m else rx, by split_ifs <;> omega⟩, ⟨n + rx, by omega⟩)
      else
        let ry := swapNat e.2.val 0 (i.val - m)
        have hry : ry < n := swapNat_lt e.2.isLt (by omega) (by omega)
        (⟨if ry = 0 then m - 1 else m + ry, by split_ifs <;> omega⟩, ⟨ry, by omega⟩)
  refine ⟨p, fun d => ?_⟩
  cases d with
  | none =>
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [p] at hij
      have hval := congrArg Fin.val hij
      split_ifs at hval <;> exact Fin.ext hval
    · intro i j hij
      dsimp only [p] at hij
      have hval := congrArg Fin.val hij
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
        simp only [hi, hj, ↓reduceDIte] at hval <;> exact Fin.ext (by omega)
    · intro i j
      dsimp only [p]
      split_ifs with hi hj hj
      · constructor
        · rintro ⟨h1, h2⟩; change i.val < j.val at h1; change n + j.val < n + i.val at h2; omega
        · rintro ⟨_, h2, _⟩; omega
      · constructor
        · intro _; exact ⟨hi, by omega, fun e he => by cases he⟩
        · intro _; exact ⟨by change i.val < j.val; omega, by change j.val - m < n + i.val; omega⟩
      · constructor
        · rintro ⟨h1, _⟩; change i.val < j.val at h1; omega
        · rintro ⟨h1, _, _⟩; omega
      · constructor
        · rintro ⟨h1, h2⟩; change i.val < j.val at h1; change j.val - m < i.val - m at h2; omega
        · rintro ⟨h1, _, _⟩; omega
  | some e =>
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [p] at hij
      have hval := congrArg Fin.val hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h1 : swapNat e.1.val (m - 1) i.val < m := swapNat_lt e.1.isLt (by omega) hi
        have h2 : swapNat e.1.val (m - 1) j.val < m := swapNat_lt e.1.isLt (by omega) hj
        have hsw : swapNat e.1.val (m - 1) i.val = swapNat e.1.val (m - 1) j.val := by
          split_ifs at hval <;> omega
        exact Fin.ext (swapNat_inj e.1.val (m - 1) hsw)
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h1 : swapNat e.1.val (m - 1) i.val < m := swapNat_lt e.1.isLt (by omega) hi
        have h2 : swapNat e.2.val 0 (j.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        split_ifs at hval <;> omega
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h1 : swapNat e.2.val 0 (i.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        have h2 : swapNat e.1.val (m - 1) j.val < m := swapNat_lt e.1.isLt (by omega) hj
        split_ifs at hval <;> omega
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h1 : swapNat e.2.val 0 (i.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        have h2 : swapNat e.2.val 0 (j.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        have hsw : swapNat e.2.val 0 (i.val - m) = swapNat e.2.val 0 (j.val - m) := by
          split_ifs at hval <;> omega
        have heq := swapNat_inj e.2.val 0 hsw
        exact Fin.ext (by omega)
    · intro i j hij
      dsimp only [p] at hij
      have hval := congrArg Fin.val hij
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte] at hval
        exact Fin.ext (swapNat_inj e.1.val (m - 1) (by omega))
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h2 : swapNat e.2.val 0 (j.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        omega
      · simp only [hi, hj, ↓reduceDIte] at hval
        have h1 : swapNat e.2.val 0 (i.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        omega
      · simp only [hi, hj, ↓reduceDIte] at hval
        have heq := swapNat_inj e.2.val 0 hval
        exact Fin.ext (by omega)
    · intro i j
      dsimp only [p]
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : swapNat e.1.val (m - 1) i.val < m := swapNat_lt e.1.isLt (by omega) hi
        have h2 : swapNat e.1.val (m - 1) j.val < m := swapNat_lt e.1.isLt (by omega) hj
        constructor
        · rintro ⟨hx, hy⟩
          change (if swapNat e.1.val (m - 1) i.val = m - 1 then m else swapNat e.1.val (m - 1) i.val) <
            (if swapNat e.1.val (m - 1) j.val = m - 1 then m else swapNat e.1.val (m - 1) j.val) at hx
          change n + swapNat e.1.val (m - 1) j.val < n + swapNat e.1.val (m - 1) i.val at hy
          split_ifs at hx <;> omega
        · rintro ⟨_, hjm, _⟩; omega
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : swapNat e.1.val (m - 1) i.val < m := swapNat_lt e.1.isLt (by omega) hi
        have h2 : swapNat e.2.val 0 (j.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        have he1 : swapNat e.1.val (m - 1) i.val = m - 1 ↔ i.val = e.1.val := by
          constructor
          · intro h; have := swapNat_inj e.1.val (m - 1) (h.trans (by dsimp only [swapNat]; simp : m - 1 = swapNat e.1.val (m - 1) e.1.val)); exact this
          · intro h; rw [h]; dsimp only [swapNat]; simp
        have he2 : swapNat e.2.val 0 (j.val - m) = 0 ↔ j.val = m + e.2.val := by
          constructor
          · intro h; have := swapNat_inj e.2.val 0 (h.trans (by dsimp only [swapNat]; simp : 0 = swapNat e.2.val 0 e.2.val)); omega
          · intro h; have : j.val - m = e.2.val := by omega
            rw [this]; dsimp only [swapNat]; simp
        constructor
        · rintro ⟨hx, _⟩
          change (if swapNat e.1.val (m - 1) i.val = m - 1 then m else swapNat e.1.val (m - 1) i.val) <
            (if swapNat e.2.val 0 (j.val - m) = 0 then m - 1 else m + swapNat e.2.val 0 (j.val - m)) at hx
          refine ⟨trivial, by omega, fun e' he' hpair => ?_⟩
          cases he'
          have hi_eq : i.val = e.1.val := (Prod.mk.inj hpair).1
          have hj_eq : j.val = m + e.2.val := (Prod.mk.inj hpair).2
          rw [he1.2 hi_eq, he2.2 hj_eq] at hx
          simp at hx; omega
        · rintro ⟨_, _, hne⟩
          have hne' : (i.val, j.val) ≠ (e.1.val, m + e.2.val) := hne e rfl
          constructor
          · change (if swapNat e.1.val (m - 1) i.val = m - 1 then m else swapNat e.1.val (m - 1) i.val) <
              (if swapNat e.2.val 0 (j.val - m) = 0 then m - 1 else m + swapNat e.2.val 0 (j.val - m))
            split_ifs with h1e h2e
            · exfalso; exact hne' (Prod.ext (he1.1 h1e) (he2.1 h2e))
            · omega
            · omega
            · omega
          · change swapNat e.2.val 0 (j.val - m) < n + swapNat e.1.val (m - 1) i.val
            omega
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : swapNat e.2.val 0 (i.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        constructor
        · rintro ⟨_, hy⟩
          change n + swapNat e.1.val (m - 1) j.val < swapNat e.2.val 0 (i.val - m) at hy
          omega
        · rintro ⟨h1', _, _⟩; omega
      · simp only [hi, hj, ↓reduceDIte]
        have h1 : swapNat e.2.val 0 (i.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        have h2 : swapNat e.2.val 0 (j.val - m) < n := swapNat_lt e.2.isLt (by omega) (by omega)
        constructor
        · rintro ⟨hx, hy⟩
          change (if swapNat e.2.val 0 (i.val - m) = 0 then m - 1 else m + swapNat e.2.val 0 (i.val - m)) <
            (if swapNat e.2.val 0 (j.val - m) = 0 then m - 1 else m + swapNat e.2.val 0 (j.val - m)) at hx
          change swapNat e.2.val 0 (j.val - m) < swapNat e.2.val 0 (i.val - m) at hy
          split_ifs at hx <;> omega
        · rintro ⟨h1', _, _⟩; exact h1'.elim

def bipCond (m n l : ℕ) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) : Prop :=
  let K : ℤ := ((2 * l / 3 : ℕ) : ℤ)
  (∀ i : Fin m, 0 ≤ -z ⟨i.val, by omega⟩ ∧ -z ⟨i.val, by omega⟩ ≤ K) ∧
  (∀ j : Fin n, 0 ≤ z ⟨m + j.val, by omega⟩ ∧ z ⟨m + j.val, by omega⟩ ≤ K) ∧
  (∑ i : Fin m, -z ⟨i.val, by omega⟩) = (∑ j : Fin n, z ⟨m + j.val, by omega⟩) ∧
  (∀ e : Fin m × Fin n, d = some e →
    -z ⟨e.1.val, by omega⟩ + z ⟨m + e.2.val, by omega⟩ ≤ ∑ i : Fin m, -z ⟨i.val, by omega⟩)

lemma sum_fin_add {m n : ℕ} (g : Fin (m + n) → ℤ) :
    (∑ k : Fin (m + n), g k) =
      (∑ i : Fin m, g ⟨i.val, by omega⟩) + (∑ j : Fin n, g ⟨m + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

set_option maxHeartbeats 800000 in
lemma fits_iff_bipCond (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n))
    (hp : goodD m n p) (d : Option (Fin m × Fin n)) (z : Fin (m + n) → ℤ) :
    fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0) ↔
      bipCond m n l d z := by
  classical
  let s := m + n
  let F := Fin s × Fin s
  let w : F → ℤ := fun h => ∑ i : Fin s, if p d i = h then z i else 0
  have hpinj1 := (hp d).1
  have hpinj2 := (hp d).2.1
  have hpcmp := (hp d).2.2
  have hpinj : Function.Injective (p d) := fun i j hij => hpinj1 (congrArg Prod.fst hij)
  have hw_at : ∀ i : Fin s, w (p d i) = z i := fun i => by
    dsimp only [w]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne; simp [show p d k ≠ p d i from fun h => hne (hpinj h)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hw_out : ∀ h : F, (∀ i : Fin s, p d i ≠ h) → w h = 0 := fun h hout => by
    dsimp only [w]; exact Finset.sum_eq_zero (fun i _ => by simp [hout i])
  have hdist : ∀ a h : F, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2 := by
    intro a h hwa hwh hne
    have hex_a : ∃ i : Fin s, p d i = a := by
      by_contra hn; push_neg at hn; exact hwa (hw_out a hn)
    have hex_h : ∃ j : Fin s, p d j = h := by
      by_contra hn; push_neg at hn; exact hwh (hw_out h hn)
    obtain ⟨i, rfl⟩ := hex_a
    obtain ⟨j, rfl⟩ := hex_h
    have hij : i ≠ j := fun h => hne (by rw [h])
    exact ⟨fun h1 => hij (hpinj1 h1), fun h2 => hij (hpinj2 h2)⟩
  have hsum_I : ∀ I : Finset F, (∑ h ∈ I, w h) = ∑ k : Fin s, if p d k ∈ I then z k else 0 := by
    intro I
    dsimp only [w]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : p d k ∈ I
    · rw [Finset.sum_eq_single (p d k)]
      · simp [hk]
      · intro h _ hne; simp [Ne.symm hne]
      · intro hni; exact (hni hk).elim
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero (fun h hh => by simp [show p d k ≠ h from fun he => hk (he ▸ hh)])
  have hbef_strict : ∀ i j : Fin s, beforeD (p d i) (p d j) ↔
      i = j ∨ (i.val < m ∧ m ≤ j.val ∧ ∀ e : Fin m × Fin n, d = some e → (i.val, j.val) ≠ (e.1.val, m + e.2.val)) := by
    intro i j
    constructor
    · intro hbef
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        have h1ne : (p d i).1 ≠ (p d j).1 := fun h => hij (hpinj1 h)
        have h2ne : (p d j).2 ≠ (p d i).2 := fun h => hij (hpinj2 h.symm)
        exact (hpcmp i j).1 ⟨lt_of_le_of_ne hbef.1 h1ne, lt_of_le_of_ne hbef.2 h2ne⟩
    · rintro (rfl | hcond)
      · exact ⟨le_rfl, le_rfl⟩
      · have hlt := (hpcmp i j).2 hcond
        exact ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
  constructor
  · intro hfit
    obtain ⟨hsum0, hcap, hideal⟩ := forward_dir s b l (by omega) hb hl w hfit
    have hsum_z : (∑ k : Fin s, z k) = 0 := by
      have := hsum_I Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte] at this
      rw [hsum0] at this; exact this.symm
    have hbal : (∑ i : Fin m, -z ⟨i.val, by omega⟩) = ∑ j : Fin n, z ⟨m + j.val, by omega⟩ := by
      rw [sum_fin_add] at hsum_z
      simp only [Finset.sum_neg_distrib]
      linarith
    have hx_nonneg : ∀ i : Fin m, 0 ≤ -z ⟨i.val, by omega⟩ := by
      intro i
      let ii : Fin s := ⟨i.val, by omega⟩
      let I : Finset F := Finset.univ.filter (fun a : F => beforeD a (p d ii))
      have hIc : ∀ h ∈ I, ∀ a : F, beforeD a h → a ∈ I := by
        intro h hh a hah
        rw [Finset.mem_filter] at hh ⊢
        exact ⟨Finset.mem_univ a, le_trans hah.1 hh.2.1, le_trans hh.2.2 hah.2⟩
      have hle := hideal I hIc
      rw [hsum_I I] at hle
      have hIeq : (∑ k : Fin s, if p d k ∈ I then z k else 0) = z ii := by
        rw [Finset.sum_eq_single ii]
        · have hmem : p d ii ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, le_rfl⟩
          simp [hmem]
        · intro k _ hne
          have hni : p d k ∉ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hbef_strict k ii]
            rintro (rfl | ⟨_, h2, _⟩)
            · exact hne rfl
            · exact absurd h2 (by dsimp only [ii]; omega)
          simp [hni]
        · intro hi; exact (hi (Finset.mem_univ ii)).elim
      rw [hIeq] at hle; dsimp only [ii] at hle; omega
    have hy_nonneg : ∀ j : Fin n, 0 ≤ z ⟨m + j.val, by omega⟩ := by
      intro j
      let jj : Fin s := ⟨m + j.val, by omega⟩
      let I : Finset F := Finset.univ.filter (fun a : F => ¬ beforeD (p d jj) a)
      have hIc : ∀ h ∈ I, ∀ a : F, beforeD a h → a ∈ I := by
        intro h hh a hah
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨Finset.mem_univ a, fun hja => hh.2 ⟨le_trans hja.1 hah.1, le_trans hah.2 hja.2⟩⟩
      have hle := hideal I hIc
      rw [hsum_I I] at hle
      have hIeq : (∑ k : Fin s, if p d k ∈ I then z k else 0) = (∑ k : Fin s, z k) - z jj := by
        have hadd : (∑ k : Fin s, if p d k ∈ I then z k else 0) + z jj = ∑ k : Fin s, z k := by
          rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ jj), add_comm]
          have hsplit : (∑ k : Fin s, if p d k ∈ I then z k else 0) =
              (if p d jj ∈ I then z jj else 0) + ∑ k ∈ Finset.univ.erase jj, if p d k ∈ I then z k else 0 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jj)).symm
          rw [hsplit]
          have hjj_ni : p d jj ∉ I := by simp [I, beforeD]
          rw [if_neg hjj_ni, zero_add]
          congr 1
          apply Finset.sum_congr rfl; intro k hk
          have hkne : k ≠ jj := Finset.ne_of_mem_erase hk
          have hki : p d k ∈ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hbef_strict jj k]
            rintro (he | ⟨h1, _, _⟩)
            · exact hkne he.symm
            · dsimp only [jj] at h1; omega
          simp [hki]
        linarith
      rw [hIeq, hsum_z] at hle; dsimp only [jj] at hle; omega
    refine ⟨fun i => ⟨hx_nonneg i, ?_⟩, fun j => ⟨hy_nonneg j, ?_⟩, hbal, ?_⟩
    · have hc := hcap (p d ⟨i.val, by omega⟩)
      rw [hw_at] at hc
      have hnn := hx_nonneg i
      omega
    · have hc := hcap (p d ⟨m + j.val, by omega⟩)
      rw [hw_at] at hc
      have hnn := hy_nonneg j
      omega
    · intro e hde
      let jj : Fin s := ⟨m + e.2.val, by omega⟩
      let ii : Fin s := ⟨e.1.val, by omega⟩
      let I : Finset F := Finset.univ.filter (fun a : F => beforeD a (p d jj))
      have hIc : ∀ h ∈ I, ∀ a : F, beforeD a h → a ∈ I := by
        intro h hh a hah
        rw [Finset.mem_filter] at hh ⊢
        exact ⟨Finset.mem_univ a, le_trans hah.1 hh.2.1, le_trans hh.2.2 hah.2⟩
      have hle := hideal I hIc
      rw [hsum_I I, sum_fin_add] at hle
      have h1 : (∑ i : Fin m, if p d ⟨i.val, by omega⟩ ∈ I then z ⟨i.val, by omega⟩ else 0) =
          -(∑ i : Fin m, -z ⟨i.val, by omega⟩) + (-z ii) := by
        have hmem_src : ∀ i : Fin m, p d ⟨i.val, by omega⟩ ∈ I ↔ i ≠ e.1 := fun i => by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hbef_strict]
          constructor
          · rintro (he | ⟨_, _, hne⟩)
            · have := congrArg Fin.val he; dsimp only [jj] at this; omega
            · intro hi; subst hi; exact hne e hde rfl
          · intro hne
            right; refine ⟨i.isLt, by dsimp only [jj]; omega, fun e' he' hp => ?_⟩
            rw [hde] at he'; cases he'
            exact hne (Fin.ext (Prod.mk.inj hp).1)
        have hrew : (∑ i : Fin m, if p d ⟨i.val, by omega⟩ ∈ I then z ⟨i.val, by omega⟩ else 0) =
            ∑ i : Fin m, if i ≠ e.1 then z ⟨i.val, by omega⟩ else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hi : i ≠ e.1
          · simp [hi, (hmem_src i).2 hi]
          · simp [hi, show p d ⟨i.val, by omega⟩ ∉ I from fun h => hi ((hmem_src i).1 h)]
        rw [hrew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e.1)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hsum_er : (∑ i ∈ Finset.univ.erase e.1, if i ≠ e.1 then z ⟨i.val, by omega⟩ else 0) =
            ∑ i ∈ Finset.univ.erase e.1, z ⟨i.val, by omega⟩ := by
          apply Finset.sum_congr rfl; intro i hi; simp [Finset.ne_of_mem_erase hi]
        rw [hsum_er]
        have htot := Finset.add_sum_erase Finset.univ (fun i : Fin m => z ⟨i.val, by omega⟩) (Finset.mem_univ e.1)
        simp only [Finset.sum_neg_distrib]
        dsimp only [ii]
        linarith
      have h2 : (∑ j : Fin n, if p d ⟨m + j.val, by omega⟩ ∈ I then z ⟨m + j.val, by omega⟩ else 0) = z jj := by
        rw [Finset.sum_eq_single e.2]
        · have hmem : p d jj ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, le_rfl⟩
          exact if_pos hmem
        · intro j _ hne
          have hni : p d ⟨m + j.val, by omega⟩ ∉ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, hbef_strict]
            rintro (he | ⟨h1', _, _⟩)
            · exact hne (Fin.ext (by have := congrArg Fin.val he; dsimp only [jj] at this; omega))
            · omega
          simp [hni]
        · intro he2; exact (he2 (Finset.mem_univ e.2)).elim
      rw [h1, h2] at hle
      dsimp only [ii, jj] at hle
      linarith
  · rintro ⟨hx_bd, hy_bd, hbal, hcut⟩
    apply backward_dir s b l (by omega) hb hl w hdist
    · rw [hsum_I Finset.univ]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [sum_fin_add]
      simp only [Finset.sum_neg_distrib] at hbal
      linarith
    · intro h
      by_cases hex : ∃ k : Fin s, p d k = h
      · obtain ⟨k, rfl⟩ := hex
        rw [hw_at k]
        by_cases hkm : k.val < m
        · have hb' := hx_bd ⟨k.val, hkm⟩
          have heq : (⟨k.val, by omega⟩ : Fin s) = k := Fin.ext rfl
          rw [heq] at hb'
          omega
        · have hklt : k.val < m + n := k.isLt
          have hb' := hy_bd ⟨k.val - m, by omega⟩
          have heq : (⟨m + (k.val - m), by dsimp only [s]; omega⟩ : Fin s) = k := Fin.ext (by dsimp only; omega)
          rw [heq] at hb'
          omega
      · push_neg at hex
        rw [hw_out h hex]; simp
    · intro I hIc
      rw [hsum_I I, sum_fin_add]
      let Ssink : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => p d ⟨m + j.val, by omega⟩ ∈ I)
      let Ssrc : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => p d ⟨i.val, by omega⟩ ∈ I)
      have hsum_src : (∑ i : Fin m, if p d ⟨i.val, by omega⟩ ∈ I then z ⟨i.val, by omega⟩ else 0) =
          -∑ i ∈ Ssrc, (-z ⟨i.val, by omega⟩) := by
        rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
        congr 1; ext i; simp [Ssrc]
      have hsum_sink : (∑ j : Fin n, if p d ⟨m + j.val, by omega⟩ ∈ I then z ⟨m + j.val, by omega⟩ else 0) =
          ∑ j ∈ Ssink, z ⟨m + j.val, by omega⟩ := by
        rw [← Finset.sum_filter]
      rw [hsum_src, hsum_sink]
      by_cases hcard0 : Ssink.card = 0
      · rw [Finset.card_eq_zero] at hcard0
        rw [hcard0, Finset.sum_empty]
        have hnn : 0 ≤ ∑ i ∈ Ssrc, (-z ⟨i.val, by omega⟩) :=
          Finset.sum_nonneg (fun i _ => (hx_bd i).1)
        linarith
      · by_cases hcard1 : Ssink.card = 1
        · rw [Finset.card_eq_one] at hcard1
          obtain ⟨j0, hj0_eq⟩ := hcard1
          have hj0_mem : p d ⟨m + j0.val, by omega⟩ ∈ I := by
            have : j0 ∈ Ssink := by rw [hj0_eq]; simp
            exact (Finset.mem_filter.1 this).2
          rw [hj0_eq, Finset.sum_singleton]
          cases d with
          | none =>
            have hall : Ssrc = Finset.univ := by
              ext i; simp only [Ssrc, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              apply hIc _ hj0_mem
              rw [hbef_strict]
              right; exact ⟨i.isLt, by dsimp only; omega, fun e he => by cases he⟩
            rw [hall, hbal]
            have hle : z ⟨m + j0.val, by omega⟩ ≤ ∑ j : Fin n, z ⟨m + j.val, by omega⟩ :=
              Finset.single_le_sum (fun j _ => (hy_bd j).1) (Finset.mem_univ j0)
            linarith
          | some e =>
            by_cases hj0e : j0 = e.2
            · subst hj0e
              have hall : Finset.univ.erase e.1 ⊆ Ssrc := by
                intro i hi
                have hne : i ≠ e.1 := Finset.ne_of_mem_erase hi
                simp only [Ssrc, Finset.mem_filter, Finset.mem_univ, true_and]
                apply hIc _ hj0_mem
                rw [hbef_strict]
                right; refine ⟨i.isLt, by dsimp only; omega, fun e' he' hp => ?_⟩
                cases he'; exact hne (Fin.ext (Prod.mk.inj hp).1)
              have hle : ∑ i ∈ Finset.univ.erase e.1, (-z ⟨i.val, by omega⟩) ≤
                  ∑ i ∈ Ssrc, (-z ⟨i.val, by omega⟩) :=
                Finset.sum_le_sum_of_subset_of_nonneg hall (fun i _ _ => (hx_bd i).1)
              have htot := Finset.add_sum_erase Finset.univ (fun i : Fin m => -z ⟨i.val, by omega⟩) (Finset.mem_univ e.1)
              have hc := hcut e rfl
              linarith
            · have hall : Ssrc = Finset.univ := by
                ext i; simp only [Ssrc, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                apply hIc _ hj0_mem
                rw [hbef_strict]
                right; refine ⟨i.isLt, by dsimp only; omega, fun e' he' hp => ?_⟩
                cases he'; exact hj0e (Fin.ext (by have := (Prod.mk.inj hp).2; dsimp only at this; omega))
              rw [hall, hbal]
              have hle : z ⟨m + j0.val, by omega⟩ ≤ ∑ j : Fin n, z ⟨m + j.val, by omega⟩ :=
                Finset.single_le_sum (fun j _ => (hy_bd j).1) (Finset.mem_univ j0)
              linarith
        · have hge2 : 1 < Ssink.card := by omega
          rw [Finset.one_lt_card] at hge2
          obtain ⟨j1, hj1, j2, hj2, hne⟩ := hge2
          have hj1_mem : p d ⟨m + j1.val, by omega⟩ ∈ I := (Finset.mem_filter.1 hj1).2
          have hj2_mem : p d ⟨m + j2.val, by omega⟩ ∈ I := (Finset.mem_filter.1 hj2).2
          have hall : Ssrc = Finset.univ := by
            ext i; simp only [Ssrc, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases hbad : ∃ e : Fin m × Fin n, d = some e ∧ i = e.1 ∧ j1 = e.2
            · obtain ⟨e, rfl, rfl, rfl⟩ := hbad
              apply hIc _ hj2_mem
              rw [hbef_strict]
              right; refine ⟨e.1.isLt, by dsimp only; omega, fun e' he' hp => ?_⟩
              cases he'; exact hne (Fin.ext (by have := (Prod.mk.inj hp).2; dsimp only at this; omega))
            · apply hIc _ hj1_mem
              rw [hbef_strict]
              right; refine ⟨i.isLt, by dsimp only; omega, fun e' he' hp => ?_⟩
              exact hbad ⟨e', he', Fin.ext (Prod.mk.inj hp).1, Fin.ext (by have := (Prod.mk.inj hp).2; dsimp only at this; omega)⟩
          rw [hall, hbal]
          have hle : ∑ j ∈ Ssink, z ⟨m + j.val, by omega⟩ ≤ ∑ j : Fin n, z ⟨m + j.val, by omega⟩ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ssink) (fun j _ _ => (hy_bd j).1)
          linarith

lemma bipartite_star_of_no_disjoint {m n : ℕ} (hm : 0 < m) (S : Finset (Fin m × Fin n))
    (hnd : ∀ e1 ∈ S, ∀ e2 ∈ S, e1.1 = e2.1 ∨ e1.2 = e2.2) :
    (∃ i : Fin m, ∀ e ∈ S, e.1 = i) ∨ (∃ j : Fin n, ∀ e ∈ S, e.2 = j) := by
  by_cases hne : S.Nonempty
  · obtain ⟨e0, he0⟩ := hne
    by_cases hrow : ∀ e ∈ S, e.1 = e0.1
    · exact Or.inl ⟨e0.1, hrow⟩
    · push_neg at hrow
      obtain ⟨e1, he1, he1_ne⟩ := hrow
      have he1_2 : e1.2 = e0.2 := by
        rcases hnd e1 he1 e0 he0 with h1 | h2
        · exact (he1_ne h1).elim
        · exact h2
      right; refine ⟨e0.2, fun e he => ?_⟩
      by_cases h1 : e.1 = e0.1
      · rcases hnd e he e1 he1 with h1' | h2'
        · exact (he1_ne (h1'.symm.trans h1)).elim
        · exact h2'.trans he1_2
      · rcases hnd e he e0 he0 with h1' | h2'
        · exact (h1 h1').elim
        · exact h2'
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Or.inl ⟨⟨0, hm⟩, fun e he => by simp [hne] at he⟩

set_option maxHeartbeats 800000 in
lemma main_star_char_core (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodD m n p)
    (S : Finset (Fin m × Fin n)) :
    let accepts := fun (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) =>
      ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)
    let K := 2 * l / 3
    let star := fun (T : Finset (Fin m × Fin n)) => T.card ≤ K ∧
      ((∃ i : Fin m, ∀ e ∈ T, e.1 = i) ∨ (∃ j : Fin n, ∀ e ∈ T, e.2 = j))
    ((∃ A : Fin (m + n) → Set ℤ, ∀ e : Fin m × Fin n, e ∈ S ↔ ¬ (accepts none A ↔ accepts (some e) A)) → star S) ∧
    (star S → ∃ z : Fin (m + n) → ℤ, ∀ e : Fin m × Fin n, e ∈ S ↔ ¬ (accepts none (fun i => {z i}) ↔ accepts (some e) (fun i => {z i}))) := by
  dsimp only
  have hacc_iff : ∀ (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ),
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)) ↔
      ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧ bipCond m n l d z := fun d A => by
    constructor
    · rintro ⟨z, hzA, hfit⟩
      exact ⟨z, hzA, (fits_iff_bipCond m n b l hm hmn hb hl p hp d z).1 hfit⟩
    · rintro ⟨z, hzA, hbip⟩
      exact ⟨z, hzA, (fits_iff_bipCond m n b l hm hmn hb hl p hp d z).2 hbip⟩
  have hacc_mono : ∀ (e : Fin m × Fin n) (A : Fin (m + n) → Set ℤ),
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧ bipCond m n l (some e) z) →
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧ bipCond m n l none z) := by
    rintro e A ⟨z, hzA, h1, h2, h3, _⟩
    exact ⟨z, hzA, h1, h2, h3, fun _ h => by cases h⟩
  constructor
  · rintro ⟨A, hAS⟩
    by_cases hne : S.Nonempty
    · obtain ⟨e0, he0⟩ := hne
      have h0 := (hAS e0).1 he0
      simp only [hacc_iff] at h0
      have hacc_none : ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧ bipCond m n l none z := by
        by_contra hno
        exact h0 ⟨fun h => (hno h).elim, fun h => (hno (hacc_mono e0 A h)).elim⟩
      obtain ⟨z, hzA, hx_bd, hy_bd, hbal, _⟩ := hacc_none
      let x : Fin m → ℤ := fun i => -z ⟨i.val, by omega⟩
      let y : Fin n → ℤ := fun j => z ⟨m + j.val, by omega⟩
      let M : ℤ := ∑ i : Fin m, x i
      have hbal' : M = ∑ j : Fin n, y j := hbal
      have hviol : ∀ e ∈ S, M < x e.1 + y e.2 := by
        intro e he
        have hne' := (hAS e).1 he
        simp only [hacc_iff] at hne'
        by_contra hle; push_neg at hle
        have hse : ∃ z' : Fin (m + n) → ℤ, (∀ i, z' i ∈ A i) ∧ bipCond m n l (some e) z' := by
          refine ⟨z, hzA, hx_bd, hy_bd, hbal, fun e' he' => ?_⟩
          cases he'; exact hle
        exact hne' ⟨fun _ => hse, fun _ => ⟨z, hzA, hx_bd, hy_bd, hbal, fun _ h => by cases h⟩⟩
      have hnd : ∀ e1 ∈ S, ∀ e2 ∈ S, e1.1 = e2.1 ∨ e1.2 = e2.2 := by
        intro e1 he1 e2 he2
        by_contra hboth; push_neg at hboth
        have hv1 := hviol e1 he1
        have hv2 := hviol e2 he2
        have hx2 : x e1.1 + x e2.1 ≤ M := by
          have hsub : ({e1.1, e2.1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hx_bd i).1)
          rw [Finset.sum_pair hboth.1] at hle; exact hle
        have hy2 : y e1.2 + y e2.2 ≤ M := by
          have hsub : ({e1.2, e2.2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hy_bd j).1)
          rw [Finset.sum_pair hboth.2] at hle; linarith
        linarith
      have hstar := bipartite_star_of_no_disjoint hm S hnd
      refine ⟨?_, hstar⟩
      rcases hstar with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
      · have hinj : Set.InjOn Prod.snd (S : Set (Fin m × Fin n)) := by
          intro e1 he1 e2 he2 h2
          exact Prod.ext ((hi0 e1 he1).trans (hi0 e2 he2).symm) h2
        have hsum_y : (S.card : ℤ) * (M - x i0 + 1) ≤ M := by
          have h1 : ∑ e ∈ S, (M - x i0 + 1) ≤ ∑ e ∈ S, y e.2 := by
            apply Finset.sum_le_sum; intro e he
            have hv := hviol e he; rw [hi0 e he] at hv; linarith
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : ∑ e ∈ S, y e.2 = ∑ j ∈ S.image Prod.snd, y j := (Finset.sum_image hinj).symm
          have h3 : ∑ j ∈ S.image Prod.snd, y j ≤ ∑ j : Fin n, y j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hy_bd j).1)
          linarith
        have hxi_le_M : x i0 ≤ M := Finset.single_le_sum (fun i _ => (hx_bd i).1) (Finset.mem_univ i0)
        have hxi_bd := hx_bd i0
        have hcard_le : (S.card : ℤ) ≤ x i0 := by
          by_contra hgt; push_neg at hgt
          have hge : x i0 + 1 ≤ (S.card : ℤ) := by omega
          have hmul : (x i0 + 1) * (M - x i0 + 1) ≤ (S.card : ℤ) * (M - x i0 + 1) :=
            mul_le_mul_of_nonneg_right hge (by omega)
          have hprod : 0 ≤ x i0 * (M - x i0) := mul_nonneg hxi_bd.1 (by omega)
          nlinarith
        have hcle : (S.card : ℤ) ≤ ((2 * l / 3 : ℕ) : ℤ) := le_trans hcard_le hxi_bd.2
        exact_mod_cast hcle
      · have hinj : Set.InjOn Prod.fst (S : Set (Fin m × Fin n)) := by
          intro e1 he1 e2 he2 h1
          exact Prod.ext h1 ((hj0 e1 he1).trans (hj0 e2 he2).symm)
        have hsum_x : (S.card : ℤ) * (M - y j0 + 1) ≤ M := by
          have h1 : ∑ e ∈ S, (M - y j0 + 1) ≤ ∑ e ∈ S, x e.1 := by
            apply Finset.sum_le_sum; intro e he
            have hv := hviol e he; rw [hj0 e he] at hv; linarith
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : ∑ e ∈ S, x e.1 = ∑ i ∈ S.image Prod.fst, x i := (Finset.sum_image hinj).symm
          have h3 : ∑ i ∈ S.image Prod.fst, x i ≤ ∑ i : Fin m, x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hx_bd i).1)
          linarith
        have hyj_le_M : y j0 ≤ M := by
          have := Finset.single_le_sum (fun j _ => (hy_bd j).1) (Finset.mem_univ j0); linarith
        have hyj_bd := hy_bd j0
        have hcard_le : (S.card : ℤ) ≤ y j0 := by
          by_contra hgt; push_neg at hgt
          have hge : y j0 + 1 ≤ (S.card : ℤ) := by omega
          have hmul : (y j0 + 1) * (M - y j0 + 1) ≤ (S.card : ℤ) * (M - y j0 + 1) :=
            mul_le_mul_of_nonneg_right hge (by omega)
          have hprod : 0 ≤ y j0 * (M - y j0) := mul_nonneg hyj_bd.1 (by omega)
          nlinarith
        have hcle : (S.card : ℤ) ≤ ((2 * l / 3 : ℕ) : ℤ) := le_trans hcard_le hyj_bd.2
        exact_mod_cast hcle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨Nat.zero_le _, Or.inl ⟨⟨0, hm⟩, fun e he => by simp at he⟩⟩
  · rintro ⟨hcard, hstar⟩
    have hsing : ∀ (z : Fin (m + n) → ℤ) (d : Option (Fin m × Fin n)),
        (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i ∈ ({z i} : Set ℤ)) ∧
          fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z' i else 0)) ↔
          bipCond m n l d z := by
      intro z d
      rw [hacc_iff]
      constructor
      · rintro ⟨z', hz', hbip⟩
        have heq : z' = z := funext (fun i => Set.mem_singleton_iff.1 (hz' i))
        rwa [heq] at hbip
      · intro hbip
        exact ⟨z, fun i => Set.mem_singleton (z i), hbip⟩
    by_cases hS0 : S = ∅
    · subst hS0
      refine ⟨fun _ => 0, fun e => ?_⟩
      simp only [Finset.notMem_empty, false_iff, not_not, hsing]
      have h0 : ∀ d, bipCond m n l d (fun _ => 0) := fun d => by
        refine ⟨fun _ => ⟨by simp, by simp; omega⟩, fun _ => ⟨by simp, by simp; omega⟩, by simp, fun _ _ => by simp⟩
      exact ⟨fun _ => h0 (some e), fun _ => h0 none⟩
    · have hSpos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.2 (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hS0))
      rcases hstar with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
      · let z : Fin (m + n) → ℤ := fun k =>
          if h : k.val < m then
            if k.val = i0.val then -(S.card : ℤ) else 0
          else
            if (i0, ⟨k.val - m, by omega⟩) ∈ S then 1 else 0
        have hzx : ∀ i : Fin m, -z ⟨i.val, by omega⟩ = if i = i0 then (S.card : ℤ) else 0 := fun i => by
          dsimp only [z]
          simp only [i.isLt, ↓reduceDIte]
          by_cases hi : i = i0
          · subst hi; simp
          · have hne : i.val ≠ i0.val := fun h => hi (Fin.ext h)
            simp [hi, hne]
        have hzy : ∀ j : Fin n, z ⟨m + j.val, by omega⟩ = if (i0, j) ∈ S then 1 else 0 := fun j => by
          dsimp only [z]
          have hnm : ¬(m + j.val < m) := by omega
          have hsub : (⟨m + j.val - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          simp only [hnm, ↓reduceDIte, hsub]
        have hsumx : (∑ i : Fin m, -z ⟨i.val, by omega⟩) = (S.card : ℤ) := by
          simp_rw [hzx]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro i _ hne; simp [hne]
          · intro hi; exact (hi (Finset.mem_univ i0)).elim
        have hsumy : (∑ j : Fin n, z ⟨m + j.val, by omega⟩) = (S.card : ℤ) := by
          simp_rw [hzy]
          have hbij : (Finset.univ.filter (fun j : Fin n => (i0, j) ∈ S)).card = S.card := by
            refine Finset.card_bij (fun j _ => (i0, j)) ?_ ?_ ?_
            · intro j hj; exact (Finset.mem_filter.1 hj).2
            · intro j1 _ j2 _ he; exact (Prod.mk.inj he).2
            · intro e he; refine ⟨e.2, ?_, Prod.ext (hi0 e he).symm rfl⟩
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hi0 e he]; exact he⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
        have hbip_none : bipCond m n l none z := by
          refine ⟨fun i => ?_, fun j => ?_, by rw [hsumx, hsumy], fun _ h => by cases h⟩
          · rw [hzx i]; split_ifs <;> omega
          · rw [hzy j]; split_ifs <;> omega
        refine ⟨z, fun e => ?_⟩
        simp only [hsing]
        constructor
        · intro heS hiff
          have hbip_some := hiff.1 hbip_none
          have hcut := hbip_some.2.2.2 e rfl
          rw [hzx e.1, hzy e.2, hsumx, hi0 e heS] at hcut
          have heS' : (i0, e.2) ∈ S := by rw [← hi0 e heS]; exact heS
          simp only [↓reduceIte, heS'] at hcut
          omega
        · intro hne
          by_contra hns
          have hbip_some : bipCond m n l (some e) z := by
            refine ⟨hbip_none.1, hbip_none.2.1, hbip_none.2.2.1, fun e' he' => ?_⟩
            cases he'
            rw [hzx e.1, hzy e.2, hsumx]
            by_cases he1 : e.1 = i0
            · subst he1
              have hne' : (e.1, e.2) ∉ S := hns
              simp [hne']
            · simp only [he1, ↓reduceIte, zero_add]
              split_ifs <;> omega
          exact hne ⟨fun _ => hbip_some, fun _ => hbip_none⟩
      · let z : Fin (m + n) → ℤ := fun k =>
          if h : k.val < m then
            if (⟨k.val, h⟩, j0) ∈ S then -1 else 0
          else
            if k.val - m = j0.val then (S.card : ℤ) else 0
        have hzx : ∀ i : Fin m, -z ⟨i.val, by omega⟩ = if (i, j0) ∈ S then 1 else 0 := fun i => by
          dsimp only [z]
          simp only [i.isLt, ↓reduceDIte]
          split_ifs <;> ring
        have hzy : ∀ j : Fin n, z ⟨m + j.val, by omega⟩ = if j = j0 then (S.card : ℤ) else 0 := fun j => by
          dsimp only [z]
          have hnm : ¬(m + j.val < m) := by omega
          simp only [hnm, ↓reduceDIte]
          by_cases hj : j = j0
          · subst hj; simp
          · have hne : m + j.val - m ≠ j0.val := fun h => hj (Fin.ext (by omega))
            simp only [hj, hne, ↓reduceIte]
        have hsumx : (∑ i : Fin m, -z ⟨i.val, by omega⟩) = (S.card : ℤ) := by
          simp_rw [hzx]
          have hbij : (Finset.univ.filter (fun i : Fin m => (i, j0) ∈ S)).card = S.card := by
            refine Finset.card_bij (fun i _ => (i, j0)) ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.1 hi).2
            · intro i1 _ i2 _ he; exact (Prod.mk.inj he).1
            · intro e he; refine ⟨e.1, ?_, Prod.ext rfl (hj0 e he).symm⟩
              rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hj0 e he]; exact he⟩
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
        have hsumy : (∑ j : Fin n, z ⟨m + j.val, by omega⟩) = (S.card : ℤ) := by
          simp_rw [hzy]
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hne; simp [hne]
          · intro hj; exact (hj (Finset.mem_univ j0)).elim
        have hbip_none : bipCond m n l none z := by
          refine ⟨fun i => ?_, fun j => ?_, by rw [hsumx, hsumy], fun _ h => by cases h⟩
          · rw [hzx i]; split_ifs <;> omega
          · rw [hzy j]; split_ifs <;> omega
        refine ⟨z, fun e => ?_⟩
        simp only [hsing]
        constructor
        · intro heS hiff
          have hbip_some := hiff.1 hbip_none
          have hcut := hbip_some.2.2.2 e rfl
          rw [hzx e.1, hzy e.2, hsumx, hj0 e heS] at hcut
          have heS' : (e.1, j0) ∈ S := by rw [← hj0 e heS]; exact heS
          simp only [↓reduceIte, heS'] at hcut
          omega
        · intro hne
          by_contra hns
          have hbip_some : bipCond m n l (some e) z := by
            refine ⟨hbip_none.1, hbip_none.2.1, hbip_none.2.2.1, fun e' he' => ?_⟩
            cases he'
            rw [hzx e.1, hzy e.2, hsumx]
            by_cases he2 : e.2 = j0
            · subst he2
              have hne' : (e.1, e.2) ∉ S := hns
              simp [hne']
            · simp only [he2, ↓reduceIte, add_zero]
              split_ifs <;> omega
          exact hne ⟨fun _ => hbip_some, fun _ => hbip_none⟩

lemma main_star_char (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodD m n p)
    (S : Finset (Fin m × Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let accepts := fun (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) =>
      ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)
    let changed := fun (A : Fin (m + n) → Set ℤ) =>
      (Finset.univ : Finset (Fin m × Fin n)).filter (fun e => ¬ (accepts none A ↔ accepts (some e) A))
    let K := 2 * l / 3
    let star := fun (T : Finset (Fin m × Fin n)) => T.card ≤ K ∧
      ((∃ i : Fin m, ∀ e ∈ T, e.1 = i) ∨ (∃ j : Fin n, ∀ e ∈ T, e.2 = j))
    ((∃ A : Fin (m + n) → Set ℤ, changed A = S) → star S) ∧
    (star S → ∃ z : Fin (m + n) → ℤ, changed (fun i => {z i}) = S) := by
  have hcore := main_star_char_core m n b l hm hmn hb hl p hp S
  dsimp only at hcore ⊢
  have hacc_eq : ∀ (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ),
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p d i = h) (Classical.propDecidable _) (z i) 0)) ↔
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)) := by
    intro d A
    have hfun : ∀ z : Fin (m + n) → ℤ,
        (fun h => ∑ i : Fin (m + n), @ite ℤ (p d i = h) (Classical.propDecidable _) (z i) 0) =
        (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0) := by
      intro z; funext h; apply Finset.sum_congr rfl; intro i _; by_cases hc : p d i = h <;> simp [hc]
    exact exists_congr (fun z => and_congr_right (fun _ => by rw [hfun z]))
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  constructor
  · rintro ⟨A, hA⟩
    refine hcore.1 ⟨A, fun e => ?_⟩
    have hm' := Finset.ext_iff.1 hA e
    rw [Finset.mem_filter] at hm'
    simp only [Finset.mem_univ, true_and] at hm'
    exact hm'.symm.trans (not_congr (iff_congr (hacc_eq none A) (hacc_eq (some e) A)))
  · intro hS
    obtain ⟨z, hz⟩ := hcore.2 hS
    refine ⟨z, ?_⟩
    ext e
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact (not_congr (iff_congr (hacc_eq none (fun i => {z i})) (hacc_eq (some e) (fun i => {z i})))).trans (hz e).symm


def isStar (m n K : ℕ) (S : Finset (Fin m × Fin n)) : Prop :=
  S.card ≤ K ∧ ((∃ i : Fin m, ∀ e ∈ S, e.1 = i) ∨ (∃ j : Fin n, ∀ e ∈ S, e.2 = j))

def starSep (m n K q d : ℕ) (S : Fin q → Finset (Fin m × Fin n)) : Prop :=
  (∀ j : Fin q, isStar m n K (S j)) ∧
  (∀ e : Fin m × Fin n, d ≤ (Finset.univ.filter (fun j : Fin q => e ∈ S j)).card) ∧
  (∀ e1 e2 : Fin m × Fin n, e1 ≠ e2 →
    d ≤ (Finset.univ.filter (fun j : Fin q => decide (e1 ∈ S j) ≠ decide (e2 ∈ S j))).card)

lemma star_card_le_L (m n K : ℕ) (hmn : m ≤ n) (T : Finset (Fin m × Fin n))
    (hstar : isStar m n K T) : T.card ≤ min K n := by
  refine le_min hstar.1 ?_
  rcases hstar.2 with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
  · have hsub : T ⊆ (Finset.univ : Finset (Fin n)).image (fun c => (i0, c)) := by
      intro e he
      exact Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, Prod.ext (hi0 e he).symm rfl⟩
    calc T.card ≤ ((Finset.univ : Finset (Fin n)).image (fun c => (i0, c))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · have hsub : T ⊆ (Finset.univ : Finset (Fin m)).image (fun i => (i, j0)) := by
      intro e he
      exact Finset.mem_image.2 ⟨e.1, Finset.mem_univ _, Prod.ext rfl (hj0 e he).symm⟩
    calc T.card ≤ ((Finset.univ : Finset (Fin m)).image (fun i => (i, j0))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ ≤ n := hmn

lemma star_hits_sum (m n q : ℕ) (S : Fin q → Finset (Fin m × Fin n)) :
    (∑ e : Fin m × Fin n, (Finset.univ.filter (fun j : Fin q => e ∈ S j)).card) =
      ∑ j : Fin q, (S j).card := by
  have h1 : ∀ e : Fin m × Fin n,
      (Finset.univ.filter (fun j : Fin q => e ∈ S j)).card =
        ∑ j : Fin q, if e ∈ S j then 1 else 0 := fun e => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.card_filter]
  have hfeq : Finset.univ.filter (fun e : Fin m × Fin n => e ∈ S j) = S j := by
    ext e; simp
  rw [hfeq]

lemma sep_rate_lb (m n K q d : ℕ) (hmn : m ≤ n)
    (S : Fin q → Finset (Fin m × Fin n)) (hsep : starSep m n K q d S) :
    m * n * d ≤ q * min K n := by
  have hsum : m * n * d ≤ ∑ j : Fin q, (S j).card := by
    calc m * n * d = ∑ _e : Fin m × Fin n, d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ e : Fin m × Fin n, (Finset.univ.filter (fun j : Fin q => e ∈ S j)).card :=
          Finset.sum_le_sum (fun e _ => hsep.2.1 e)
      _ = ∑ j : Fin q, (S j).card := star_hits_sum m n q S
  have hub : ∑ j : Fin q, (S j).card ≤ q * min K n := by
    calc ∑ j : Fin q, (S j).card ≤ ∑ _j : Fin q, min K n :=
          Finset.sum_le_sum (fun j _ => star_card_le_L m n K hmn (S j) (hsep.1 j))
      _ = q * min K n := by simp
  exact le_trans hsum hub

def sepRow (m n : ℕ) (T : Finset (Fin m × Fin n)) : ℕ :=
  ∑ i : Fin m, ∑ c1 : Fin n, ∑ c2 : Fin n,
    if c1 ≠ c2 ∧ (decide ((i, c1) ∈ T) ≠ decide ((i, c2) ∈ T)) then 1 else 0

lemma sepRow_row_star (m n : ℕ) (T : Finset (Fin m × Fin n)) (i0 : Fin m)
    (hi0 : ∀ e ∈ T, e.1 = i0) :
    sepRow m n T = 2 * T.card * (n - T.card) := by
  dsimp only [sepRow]
  let A : Finset (Fin n) := Finset.univ.filter (fun c => (i0, c) ∈ T)
  have hAcard : A.card = T.card := by
    refine Finset.card_bij (fun c _ => (i0, c)) ?_ ?_ ?_
    · intro c hc; exact (Finset.mem_filter.1 hc).2
    · intro c1 _ c2 _ h; exact (Prod.mk.inj h).2
    · intro e he; refine ⟨e.2, ?_, Prod.ext (hi0 e he).symm rfl⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hi0 e he]; exact he⟩
  have hA_le : A.card ≤ n := by
    calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hother : ∀ i : Fin m, i ≠ i0 →
      (∑ c1 : Fin n, ∑ c2 : Fin n,
        if c1 ≠ c2 ∧ (decide ((i, c1) ∈ T) ≠ decide ((i, c2) ∈ T)) then 1 else 0) = 0 := by
    intro i hne
    apply Finset.sum_eq_zero; intro c1 _
    apply Finset.sum_eq_zero; intro c2 _
    have h1 : (i, c1) ∉ T := fun h => hne (hi0 (i, c1) h)
    have h2 : (i, c2) ∉ T := fun h => hne (hi0 (i, c2) h)
    simp [h1, h2]
  rw [Finset.sum_eq_single i0 (fun i _ hne => hother i hne) (fun h => (h (Finset.mem_univ i0)).elim)]
  have hterm : ∀ c1 c2 : Fin n,
      (if c1 ≠ c2 ∧ (decide ((i0, c1) ∈ T) ≠ decide ((i0, c2) ∈ T)) then (1 : ℕ) else 0) =
      (if c1 ∈ A ∧ c2 ∉ A then 1 else 0) + (if c1 ∉ A ∧ c2 ∈ A then 1 else 0) := by
    intro c1 c2
    by_cases h1 : (i0, c1) ∈ T <;> by_cases h2 : (i0, c2) ∈ T
    · simp [A, h1, h2]
    · have hne : c1 ≠ c2 := fun heq => h2 (heq ▸ h1)
      simp [A, h1, h2, hne]
    · have hne : c1 ≠ c2 := fun heq => h1 (heq ▸ h2)
      simp [A, h1, h2, hne]
    · simp [A, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcomp : (Finset.univ.filter (fun c : Fin n => c ∉ A)).card = n - A.card := by
    have hfeq : Finset.univ.filter (fun c : Fin n => c ∉ A) = Finset.univ \ A := by
      ext c; simp
    rw [hfeq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hs1 : (∑ c1 : Fin n, ∑ c2 : Fin n, if c1 ∈ A ∧ c2 ∉ A then (1 : ℕ) else 0) = A.card * (n - A.card) := by
    have hinner : ∀ c1 : Fin n,
        (∑ c2 : Fin n, if c1 ∈ A ∧ c2 ∉ A then (1 : ℕ) else 0) = if c1 ∈ A then n - A.card else 0 := by
      intro c1
      by_cases hc1 : c1 ∈ A
      · simp only [hc1, true_and, ↓reduceIte]
        rw [← Finset.card_filter, hcomp]
      · simp [hc1]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfeq : Finset.univ.filter (fun c1 : Fin n => c1 ∈ A) = A := by ext c; simp
    rw [hfeq]
  have hs2 : (∑ c1 : Fin n, ∑ c2 : Fin n, if c1 ∉ A ∧ c2 ∈ A then (1 : ℕ) else 0) = (n - A.card) * A.card := by
    have hinner : ∀ c1 : Fin n,
        (∑ c2 : Fin n, if c1 ∉ A ∧ c2 ∈ A then (1 : ℕ) else 0) = if c1 ∉ A then A.card else 0 := by
      intro c1
      by_cases hc1 : c1 ∈ A
      · simp [hc1]
      · simp only [hc1, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.card_filter]
        have hfeq : Finset.univ.filter (fun c2 : Fin n => c2 ∈ A) = A := by ext c; simp
        rw [hfeq]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcomp]
  rw [hs1, hs2, hAcard]; ring

lemma sepRow_col_star (m n : ℕ) (hn : 0 < n) (T : Finset (Fin m × Fin n)) (j0 : Fin n)
    (hj0 : ∀ e ∈ T, e.2 = j0) :
    sepRow m n T = 2 * T.card * (n - 1) ∧ T.card ≤ m := by
  let B : Finset (Fin m) := Finset.univ.filter (fun i => (i, j0) ∈ T)
  have hBcard : B.card = T.card := by
    refine Finset.card_bij (fun i _ => (i, j0)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.1 hi).2
    · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    · intro e he; refine ⟨e.1, ?_, Prod.ext rfl (hj0 e he).symm⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hj0 e he]; exact he⟩
  have hBle : T.card ≤ m := by
    rw [← hBcard]
    calc B.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  refine ⟨?_, hBle⟩
  dsimp only [sepRow]
  have hrow : ∀ i : Fin m,
      (∑ c1 : Fin n, ∑ c2 : Fin n,
        if c1 ≠ c2 ∧ (decide ((i, c1) ∈ T) ≠ decide ((i, c2) ∈ T)) then (1 : ℕ) else 0) =
      if i ∈ B then 2 * (n - 1) else 0 := by
    intro i
    by_cases hiB : i ∈ B
    · simp only [hiB, ↓reduceIte]
      have hij : (i, j0) ∈ T := (Finset.mem_filter.1 hiB).2
      have hiff : ∀ c : Fin n, (i, c) ∈ T ↔ c = j0 := fun c =>
        ⟨fun h => hj0 (i, c) h, fun h => h ▸ hij⟩
      have hterm : ∀ c1 c2 : Fin n,
          (if c1 ≠ c2 ∧ (decide ((i, c1) ∈ T) ≠ decide ((i, c2) ∈ T)) then (1 : ℕ) else 0) =
          (if c1 = j0 ∧ c2 ≠ j0 then 1 else 0) + (if c1 ≠ j0 ∧ c2 = j0 then 1 else 0) := by
        intro c1 c2
        by_cases h1 : c1 = j0 <;> by_cases h2 : c2 = j0
        · simp [hiff, h1, h2]
        · have hne : c1 ≠ c2 := by rw [h1]; exact Ne.symm h2
          simp [hiff, h1, h2, hne, Ne.symm h2]
        · have hne : c1 ≠ c2 := by rw [h2]; exact h1
          simp [hiff, h1, h2, hne, Ne.symm h1]
        · simp [hiff, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hne_card : (Finset.univ.filter (fun c : Fin n => c ≠ j0)).card = n - 1 := by
        have hfeq : Finset.univ.filter (fun c : Fin n => c ≠ j0) = Finset.univ.erase j0 := by
          ext c; simp
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      have hs1 : (∑ c1 : Fin n, ∑ c2 : Fin n, if c1 = j0 ∧ c2 ≠ j0 then (1 : ℕ) else 0) = n - 1 := by
        rw [Finset.sum_eq_single j0]
        · simp only [true_and]; rw [← Finset.card_filter, hne_card]
        · intro c1 _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      have hs2 : (∑ c1 : Fin n, ∑ c2 : Fin n, if c1 ≠ j0 ∧ c2 = j0 then (1 : ℕ) else 0) = n - 1 := by
        rw [Finset.sum_comm, Finset.sum_eq_single j0]
        · simp only [and_true]; rw [← Finset.card_filter, hne_card]
        · intro c2 _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      rw [hs1, hs2]; omega
    · simp only [hiB, ↓reduceIte]
      have hij : (i, j0) ∉ T := fun h => hiB (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      apply Finset.sum_eq_zero; intro c1 _
      apply Finset.sum_eq_zero; intro c2 _
      have h1 : (i, c1) ∉ T := fun h => hij (hj0 (i, c1) h ▸ h)
      have h2 : (i, c2) ∉ T := fun h => hij (hj0 (i, c2) h ▸ h)
      simp [h1, h2]
  simp_rw [hrow]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hfeq : Finset.univ.filter (fun i : Fin m => i ∈ B) = B := by ext i; simp
  rw [hfeq, hBcard]; ring

lemma sepRow_per_query_bound (m n K : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hmL : m < min K n) (T : Finset (Fin m × Fin n)) (hstar : isStar m n K T) :
    let L := min K n
    sepRow m n T + 2 * L * (L - 1) * T.card ≤ 2 * L * (n - L) + 2 * L * L * (L - 1) := by
  dsimp only
  set L := min K n
  have hLn : L ≤ n := min_le_right K n
  have hLpos : 1 ≤ L := by omega
  have hn : 0 < n := by omega
  have hTle : T.card ≤ L := star_card_le_L m n K hmn T hstar
  by_cases hfull : T.card = L
  · rcases hstar.2 with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
    · rw [sepRow_row_star m n T i0 hi0, hfull]
      ring_nf; exact le_rfl
    · have hcol := (sepRow_col_star m n hn T j0 hj0).2
      omega
  · have hTlt : T.card ≤ L - 1 := by omega
    have hsep_le : sepRow m n T ≤ 2 * T.card * (n - 1) := by
      rcases hstar.2 with ⟨i0, hi0⟩ | ⟨j0, hj0⟩
      · rw [sepRow_row_star m n T i0 hi0]
        by_cases h0 : T.card = 0
        · simp [h0]
        · exact Nat.mul_le_mul_left _ (by omega)
      · rw [(sepRow_col_star m n hn T j0 hj0).1]
    have h1 : 2 * T.card * (n - 1) ≤ 2 * L * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) (Nat.mul_le_mul_left 2 hTle)
    have h2 : 2 * L * (L - 1) * T.card ≤ 2 * L * (L - 1) * (L - 1) :=
      Nat.mul_le_mul_left _ hTlt
    have hid : 2 * L * (n - 1) + 2 * L * (L - 1) * (L - 1) = 2 * L * (n - L) + 2 * L * L * (L - 1) := by
      obtain ⟨a, ha⟩ : ∃ a, L = a + 1 := ⟨L - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, n = a + 1 + b := ⟨n - (a + 1), by omega⟩
      rw [ha, hb]
      have h1 : a + 1 + b - 1 = a + b := by omega
      have h2 : a + 1 - 1 = a := by omega
      have h3 : a + 1 + b - (a + 1) = b := by omega
      rw [h1, h2, h3]; ring
    omega

lemma sep_rate_loss_lb (m n K q d : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hmL : m < min K n) (S : Fin q → Finset (Fin m × Fin n)) (hsep : starSep m n K q d S) :
    let L := min K n
    ((n - 1) + 2 * L * (L - 1)) * (m * n * d) ≤ (2 * L * (n - L) + 2 * L * L * (L - 1)) * q := by
  dsimp only
  set L := min K n
  have hrow_sum : m * n * (n - 1) * d ≤ ∑ j : Fin q, sepRow m n (S j) := by
    have hswap : (∑ j : Fin q, sepRow m n (S j)) =
        ∑ i : Fin m, ∑ c1 : Fin n, ∑ c2 : Fin n,
          if c1 ≠ c2 then (Finset.univ.filter (fun j : Fin q => decide ((i, c1) ∈ S j) ≠ decide ((i, c2) ∈ S j))).card
          else 0 := by
      dsimp only [sepRow]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c2 _
      by_cases hne : c1 ≠ c2
      · simp [hne, Finset.card_filter]
      · simp [hne]
    rw [hswap]
    have hge : ∀ i : Fin m, ∀ c1 : Fin n, ∀ c2 : Fin n,
        (if c1 ≠ c2 then d else 0) ≤
        (if c1 ≠ c2 then (Finset.univ.filter (fun j : Fin q => decide ((i, c1) ∈ S j) ≠ decide ((i, c2) ∈ S j))).card else 0) := by
      intro i c1 c2
      split_ifs with hne
      · exact hsep.2.2 (i, c1) (i, c2) (fun h => hne (Prod.mk.inj h).2)
      · exact le_rfl
    have htot : (∑ i : Fin m, ∑ c1 : Fin n, ∑ c2 : Fin n, if c1 ≠ c2 then d else 0) = m * n * (n - 1) * d := by
      have hinner : ∀ c1 : Fin n, (∑ c2 : Fin n, if c1 ≠ c2 then d else 0) = (n - 1) * d := by
        intro c1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hfeq : Finset.univ.filter (fun c2 : Fin n => c1 ≠ c2) = Finset.univ.erase c1 := by
          ext c2; simp [ne_comm]
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ c1), Finset.card_univ, Fintype.card_fin]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [← htot]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun c1 _ => Finset.sum_le_sum (fun c2 _ => hge i c1 c2)))
  have hhits : m * n * d ≤ ∑ j : Fin q, (S j).card := by
    calc m * n * d = ∑ _e : Fin m × Fin n, d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ e : Fin m × Fin n, (Finset.univ.filter (fun j : Fin q => e ∈ S j)).card :=
          Finset.sum_le_sum (fun e _ => hsep.2.1 e)
      _ = ∑ j : Fin q, (S j).card := star_hits_sum m n q S
  have hcomb : ((n - 1) + 2 * L * (L - 1)) * (m * n * d) ≤
      ∑ j : Fin q, (sepRow m n (S j) + 2 * L * (L - 1) * (S j).card) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (n - 1) * (m * n * d) = m * n * (n - 1) * d := by ring
    have h2 : ((n - 1) + 2 * L * (L - 1)) * (m * n * d) = (n - 1) * (m * n * d) + 2 * L * (L - 1) * (m * n * d) := by ring
    have h3 : 2 * L * (L - 1) * (m * n * d) ≤ 2 * L * (L - 1) * ∑ j : Fin q, (S j).card :=
      Nat.mul_le_mul_left _ hhits
    omega
  have hub : (∑ j : Fin q, (sepRow m n (S j) + 2 * L * (L - 1) * (S j).card)) ≤
      (2 * L * (n - L) + 2 * L * L * (L - 1)) * q := by
    calc (∑ j : Fin q, (sepRow m n (S j) + 2 * L * (L - 1) * (S j).card))
        ≤ ∑ _j : Fin q, (2 * L * (n - L) + 2 * L * L * (L - 1)) :=
          Finset.sum_le_sum (fun j _ => sepRow_per_query_bound m n K hm hmn hmL (S j) (hsep.1 j))
      _ = (2 * L * (n - L) + 2 * L * L * (L - 1)) * q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  exact le_trans hcomb hub

set_option maxHeartbeats 400000 in
lemma sharp_constr_case1 (m n K : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hK : 0 < K)
    (hLm : min K n ≤ m) :
    let L := min K n
    ∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧ ∃ S : Fin q → Finset (Fin m × Fin n), starSep m n K q d S := by
  dsimp only
  set L := min K n
  have hn : 0 < n := by omega
  have hLpos : 0 < L := lt_min hK hn
  have hLK : L ≤ K := min_le_left K n
  have hLn : L ≤ n := min_le_right K n
  have h2mn : 2 * m * n = m * n + m * n := by ring
  refine ⟨2 * m * n, 2 * L, by omega, by ring, ?_⟩
  let Rstar : Fin m → Fin n → Finset (Fin m × Fin n) := fun i s =>
    (Finset.univ : Finset (Fin L)).image (fun t => (i, ⟨(s.val + t.val) % n, Nat.mod_lt _ hn⟩))
  let Cstar : Fin n → Fin m → Finset (Fin m × Fin n) := fun c r =>
    (Finset.univ : Finset (Fin L)).image (fun t => (⟨(r.val + t.val) % m, Nat.mod_lt _ hm⟩, c))
  let S : Fin (2 * m * n) → Finset (Fin m × Fin n) := fun idx =>
    if hlt : idx.val < m * n then
      have hi : idx.val / n < m := by
        have hcomm : n * m = m * n := Nat.mul_comm n m
        exact Nat.div_lt_of_lt_mul (by omega)
      Rstar ⟨idx.val / n, hi⟩ ⟨idx.val % n, Nat.mod_lt _ hn⟩
    else
      have hc : (idx.val - m * n) / m < n := by
        have hlt2 : idx.val - m * n < m * n := by omega
        exact Nat.div_lt_of_lt_mul hlt2
      Cstar ⟨(idx.val - m * n) / m, hc⟩ ⟨(idx.val - m * n) % m, Nat.mod_lt _ hm⟩
  have hR_hits : ∀ (i : Fin m) (c : Fin n),
      L ≤ (Finset.univ.filter (fun j : Fin (2 * m * n) => j.val < m * n ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.1 = i)).card := by
    intro i c
    let f : Fin L → Fin (2 * m * n) := fun t =>
      let s := (c.val + n - t.val) % n
      ⟨i.val * n + s, by
        have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (i.val + 1) * n = i.val * n + n := by ring
        have hs : s < n := Nat.mod_lt _ hn
        omega⟩
    have hfinj : Function.Injective f := by
      intro t1 t2 heq
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      have hmod : (c.val + n - t1.val) % n = (c.val + n - t2.val) % n := by omega
      have h1 : (c.val + n - t1.val) % n = if t1.val ≤ c.val then c.val - t1.val else c.val + n - t1.val := by
        split_ifs with hle
        · have : c.val + n - t1.val = (c.val - t1.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : (c.val + n - t2.val) % n = if t2.val ≤ c.val then c.val - t2.val else c.val + n - t2.val := by
        split_ifs with hle
        · have : c.val + n - t2.val = (c.val - t2.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hmod
      apply Fin.ext
      split_ifs at hmod <;> omega
    have hfmem : ∀ t : Fin L, f t ∈ Finset.univ.filter (fun j : Fin (2 * m * n) => j.val < m * n ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.1 = i) := by
      intro t
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      set s := (c.val + n - t.val) % n
      have hslt : s < n := Nat.mod_lt _ hn
      have hlt : i.val * n + s < m * n := by
        have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (i.val + 1) * n = i.val * n + n := by ring
        omega
      have hdiv : (i.val * n + s) / n = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hslt, Nat.zero_add]
      have hmod : (i.val * n + s) % n = s := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hslt]
      have hSeq : S (f t) = Rstar i ⟨s, hslt⟩ := by
        dsimp only [S, f]
        rw [dif_pos hlt]
        have hi_eq : (⟨(i.val * n + s) / n, by rw [hdiv]; exact i.isLt⟩ : Fin m) = i := Fin.ext hdiv
        have hs_eq : (⟨(i.val * n + s) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨s, hslt⟩ := Fin.ext hmod
        rw [hi_eq, hs_eq]
      refine ⟨hlt, ?_, ?_⟩
      · rw [hSeq]
        refine Finset.mem_image.2 ⟨t, Finset.mem_univ t, ?_⟩
        refine Prod.ext rfl ?_
        apply Fin.ext; dsimp only
        have hadd : (s + t.val) % n = c.val := by
          dsimp only [s]
          rw [Nat.mod_add_mod]
          have heq : c.val + n - t.val + t.val = c.val + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
        exact hadd
      · intro e he
        rw [hSeq] at he
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he; rfl
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.2 (fun t _ => hfmem t))
  have hC_hits : ∀ (i : Fin m) (c : Fin n),
      L ≤ (Finset.univ.filter (fun j : Fin (2 * m * n) => m * n ≤ j.val ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.2 = c)).card := by
    intro i c
    let f : Fin L → Fin (2 * m * n) := fun t =>
      let r := (i.val + m - t.val) % m
      ⟨m * n + (c.val * m + r), by
        have h1 : (c.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
        have h2 : (c.val + 1) * m = c.val * m + m := by ring
        have h3 : n * m = m * n := Nat.mul_comm n m
        have hr : r < m := Nat.mod_lt _ hm
        omega⟩
    have hfinj : Function.Injective f := by
      intro t1 t2 heq
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      have hmod : (i.val + m - t1.val) % m = (i.val + m - t2.val) % m := by omega
      have h1 : (i.val + m - t1.val) % m = if t1.val ≤ i.val then i.val - t1.val else i.val + m - t1.val := by
        split_ifs with hle
        · have : i.val + m - t1.val = (i.val - t1.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : (i.val + m - t2.val) % m = if t2.val ≤ i.val then i.val - t2.val else i.val + m - t2.val := by
        split_ifs with hle
        · have : i.val + m - t2.val = (i.val - t2.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hmod
      apply Fin.ext
      split_ifs at hmod <;> omega
    have hfmem : ∀ t : Fin L, f t ∈ Finset.univ.filter (fun j : Fin (2 * m * n) => m * n ≤ j.val ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.2 = c) := by
      intro t
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      set r := (i.val + m - t.val) % m
      have hrlt : r < m := Nat.mod_lt _ hm
      have hge : m * n ≤ m * n + (c.val * m + r) := Nat.le_add_right _ _
      have hnot : ¬ (m * n + (c.val * m + r) < m * n) := Nat.not_lt.2 hge
      have hsub : m * n + (c.val * m + r) - m * n = c.val * m + r := Nat.add_sub_cancel_left _ _
      have hdiv : (m * n + (c.val * m + r) - m * n) / m = c.val := by
        rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hrlt, Nat.zero_add]
      have hmod : (m * n + (c.val * m + r) - m * n) % m = r := by
        rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
      have hSeq : S (f t) = Cstar c ⟨r, hrlt⟩ := by
        dsimp only [S, f]
        rw [dif_neg hnot]
        have hc_eq : (⟨(m * n + (c.val * m + r) - m * n) / m, by rw [hdiv]; exact c.isLt⟩ : Fin n) = c := Fin.ext hdiv
        have hr_eq : (⟨(m * n + (c.val * m + r) - m * n) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨r, hrlt⟩ := Fin.ext hmod
        rw [hc_eq, hr_eq]
      refine ⟨hge, ?_, ?_⟩
      · rw [hSeq]
        refine Finset.mem_image.2 ⟨t, Finset.mem_univ t, ?_⟩
        refine Prod.ext ?_ rfl
        apply Fin.ext; dsimp only
        have hadd : (r + t.val) % m = i.val := by
          dsimp only [r]
          rw [Nat.mod_add_mod]
          have heq : i.val + m - t.val + t.val = i.val + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        exact hadd
      · intro e he
        rw [hSeq] at he
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he; rfl
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.2 (fun t _ => hfmem t))
  refine ⟨S, fun j => ?_, fun e => ?_, fun e1 e2 hne => ?_⟩
  · dsimp only [S]
    split_ifs with hlt
    · refine ⟨le_trans Finset.card_image_le (by simp [hLK]), Or.inl ⟨⟨j.val / n, ?_⟩, fun e he => ?_⟩⟩
      · have hcomm : n * m = m * n := Nat.mul_comm n m
        exact Nat.div_lt_of_lt_mul (by omega)
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he; rfl
    · refine ⟨le_trans Finset.card_image_le (by simp [hLK]), Or.inr ⟨⟨(j.val - m * n) / m, ?_⟩, fun e he => ?_⟩⟩
      · exact Nat.div_lt_of_lt_mul (by omega)
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he; rfl
  · rcases e with ⟨i, c⟩
    let A1 := Finset.univ.filter (fun j : Fin (2 * m * n) => j.val < m * n ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.1 = i)
    let A2 := Finset.univ.filter (fun j : Fin (2 * m * n) => m * n ≤ j.val ∧ (i, c) ∈ S j ∧ ∀ e ∈ S j, e.2 = c)
    have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by omega)
    have hsub : A1 ∪ A2 ⊆ Finset.univ.filter (fun j : Fin (2 * m * n) => (i, c) ∈ S j) := by
      intro j hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hj with h1 | h2
      · exact (Finset.mem_filter.1 h1).2.2.1
      · exact (Finset.mem_filter.1 h2).2.2.1
    have h1 := hR_hits i c
    have h2 := hC_hits i c
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [A1, A2] at hcard
    omega
  · rcases e1 with ⟨i1, c1⟩; rcases e2 with ⟨i2, c2⟩
    by_cases hi : i1 ≠ i2
    · let A1 := Finset.univ.filter (fun j : Fin (2 * m * n) => j.val < m * n ∧ (i1, c1) ∈ S j ∧ ∀ e ∈ S j, e.1 = i1)
      let A2 := Finset.univ.filter (fun j : Fin (2 * m * n) => j.val < m * n ∧ (i2, c2) ∈ S j ∧ ∀ e ∈ S j, e.1 = i2)
      have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.2 (fun j _ h1 h2 => hi (h1.2.2 (i2, c2) h2.2.1).symm)
      have hsub : A1 ∪ A2 ⊆ Finset.univ.filter (fun j : Fin (2 * m * n) => decide ((i1, c1) ∈ S j) ≠ decide ((i2, c2) ∈ S j)) := by
        intro j hj
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.1 hj with h1 | h2
        · have hm1 := (Finset.mem_filter.1 h1).2
          have hnot : (i2, c2) ∉ S j := fun h => hi (hm1.2.2 (i2, c2) h).symm
          simp [hm1.2.1, hnot]
        · have hm2 := (Finset.mem_filter.1 h2).2
          have hnot : (i1, c1) ∉ S j := fun h => hi (hm2.2.2 (i1, c1) h)
          simp [hm2.2.1, hnot]
      have h1 := hR_hits i1 c1
      have h2 := hR_hits i2 c2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      dsimp only [A1, A2] at hcard
      omega
    · have hc : c1 ≠ c2 := fun h => hne (Prod.ext (by tauto) h)
      let A1 := Finset.univ.filter (fun j : Fin (2 * m * n) => m * n ≤ j.val ∧ (i1, c1) ∈ S j ∧ ∀ e ∈ S j, e.2 = c1)
      let A2 := Finset.univ.filter (fun j : Fin (2 * m * n) => m * n ≤ j.val ∧ (i2, c2) ∈ S j ∧ ∀ e ∈ S j, e.2 = c2)
      have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.2 (fun j _ h1 h2 => hc (h1.2.2 (i2, c2) h2.2.1).symm)
      have hsub : A1 ∪ A2 ⊆ Finset.univ.filter (fun j : Fin (2 * m * n) => decide ((i1, c1) ∈ S j) ≠ decide ((i2, c2) ∈ S j)) := by
        intro j hj
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.1 hj with h1 | h2
        · have hm1 := (Finset.mem_filter.1 h1).2
          have hnot : (i2, c2) ∉ S j := fun h => hc (hm1.2.2 (i2, c2) h).symm
          simp [hm1.2.1, hnot]
        · have hm2 := (Finset.mem_filter.1 h2).2
          have hnot : (i1, c1) ∉ S j := fun h => hc (hm2.2.2 (i1, c1) h)
          simp [hm2.2.1, hnot]
      have h1 := hC_hits i1 c1
      have h2 := hC_hits i2 c2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      dsimp only [A1, A2] at hcard
      omega

def swapFn {n : ℕ} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

lemma swapFn_invol {n : ℕ} (a b x : Fin n) : swapFn a b (swapFn a b x) = x := by
  dsimp only [swapFn]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]

lemma swapFn_inj {n : ℕ} (a b : Fin n) : Function.Injective (swapFn a b) := fun x y h => by
  have := congrArg (swapFn a b) h
  rwa [swapFn_invol, swapFn_invol] at this

lemma swapFn_image_invol {n : ℕ} (a b : Fin n) (A : Finset (Fin n)) :
    (A.image (swapFn a b)).image (swapFn a b) = A := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rwa [swapFn_invol]
  · intro hx
    exact ⟨swapFn a b x, ⟨x, hx, rfl⟩, swapFn_invol a b x⟩

set_option maxHeartbeats 600000 in
lemma sharp_constr_case2 (m n K : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hK : 0 < K)
    (h2L : 2 * min K n ≤ n + 1) :
    let L := min K n
    ∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧ ∃ S : Fin q → Finset (Fin m × Fin n), starSep m n K q d S := by
  dsimp only
  set L := min K n
  have hn : 0 < n := by omega
  have hLpos : 0 < L := lt_min hK hn
  have hLK : L ≤ K := min_le_left K n
  have hLn : L ≤ n := min_le_right K n
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard L
  let pcard := P.card
  let c0 : Fin n := ⟨0, hn⟩
  let d := (P.filter (fun A => c0 ∈ A)).card
  have hswap_P : ∀ (a b : Fin n) (A : Finset (Fin n)), A ∈ P → A.image (swapFn a b) ∈ P := by
    intro a b A hA
    rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ (swapFn_inj a b)]; exact hA.2⟩
  have hmem_swap : ∀ (a b x : Fin n) (A : Finset (Fin n)),
      x ∈ A.image (swapFn a b) ↔ swapFn a b x ∈ A := by
    intro a b x A
    constructor
    · intro hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
      rw [← hyx, swapFn_invol]; exact hy
    · intro hx; exact Finset.mem_image.2 ⟨swapFn a b x, hx, swapFn_invol a b x⟩
  have hhit_eq : ∀ c : Fin n, (P.filter (fun A => c ∈ A)).card = d := by
    intro c
    refine Finset.card_bij (fun A _ => A.image (swapFn c c0)) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter] at hA ⊢
      refine ⟨hswap_P c c0 A hA.1, ?_⟩
      rw [hmem_swap]
      have hsc : swapFn c c0 c0 = c := by dsimp only [swapFn]; by_cases h : c0 = c <;> simp [h]
      rw [hsc]; exact hA.2
    · intro A1 _ A2 _ heq
      have := congrArg (fun B => B.image (swapFn c c0)) heq
      rwa [swapFn_image_invol, swapFn_image_invol] at this
    · intro B hB
      rw [Finset.mem_filter] at hB
      refine ⟨B.image (swapFn c c0), ?_, swapFn_image_invol c c0 B⟩
      rw [Finset.mem_filter]
      refine ⟨hswap_P c c0 B hB.1, ?_⟩
      rw [hmem_swap]
      have hsc : swapFn c c0 c = c0 := by simp [swapFn]
      rw [hsc]; exact hB.2
  have hd_pos : 0 < d := by
    let A0 : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val < L)
    have hA0_card : A0.card = L := by
      rw [← Fintype.card_fin L, ← Finset.card_univ]
      refine Finset.card_bij (fun (c : Fin n) (hc : c ∈ A0) => (⟨c.val, (Finset.mem_filter.1 hc).2⟩ : Fin L)) ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c1 _ c2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t _; refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hLn⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, t.isLt⟩
    have hA0_mem : A0 ∈ P.filter (fun A => c0 ∈ A) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hA0_card⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hLpos⟩⟩
    exact Finset.card_pos.2 ⟨A0, hA0_mem⟩
  have hpcard_pos : 0 < pcard := by
    have hle : d ≤ pcard := Finset.card_filter_le _ _
    omega
  have hnd : n * d = pcard * L := by
    have h1 : n * d = ∑ c : Fin n, (P.filter (fun A => c ∈ A)).card := by
      simp_rw [hhit_eq]; simp
    have h2 : (∑ c : Fin n, (P.filter (fun A => c ∈ A)).card) = ∑ A ∈ P, A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [← Finset.card_filter]
      have hfeq : Finset.univ.filter (fun c : Fin n => c ∈ A) = A := by ext c; simp
      rw [hfeq]
    have h3 : (∑ A ∈ P, A.card) = pcard * L := by
      have hcard : ∀ A ∈ P, A.card = L := fun A hA => (Finset.mem_powersetCard.1 hA).2
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    rw [h1, h2, h3]
  have hqL : (m * pcard) * L = m * n * d := by
    calc (m * pcard) * L = m * (pcard * L) := by ring
      _ = m * (n * d) := by rw [← hnd]
      _ = m * n * d := by ring
  let eP : Fin pcard ≃ {A : Finset (Fin n) // A ∈ P} := P.equivFin.symm
  let S : Fin (m * pcard) → Finset (Fin m × Fin n) := fun idx =>
    have hi : idx.val / pcard < m := by
      have hcomm : pcard * m = m * pcard := Nat.mul_comm pcard m
      exact Nat.div_lt_of_lt_mul (by omega)
    let A := (eP ⟨idx.val % pcard, Nat.mod_lt _ hpcard_pos⟩).val
    A.image (fun c => (⟨idx.val / pcard, hi⟩, c))
  have hrow_map : ∀ (i : Fin m) (F : Finset (Finset (Fin n))), F ⊆ P →
      F.card ≤ (Finset.univ.filter (fun j : Fin (m * pcard) =>
        ∃ A ∈ F, S j = A.image (fun c => (i, c)))).card := by
    intro i F hFP
    let g : {A : Finset (Fin n) // A ∈ F} → Fin (m * pcard) := fun A =>
      let idxP := (eP.symm ⟨A.val, hFP A.property⟩).val
      ⟨i.val * pcard + idxP, by
        have h1 : (i.val + 1) * pcard ≤ m * pcard := Nat.mul_le_mul_right pcard (by omega)
        have h2 : (i.val + 1) * pcard = i.val * pcard + pcard := by ring
        have hlt : idxP < pcard := (eP.symm ⟨A.val, hFP A.property⟩).isLt
        omega⟩
    have hginj : Function.Injective g := by
      intro A1 A2 heq
      have hv := congrArg Fin.val heq
      dsimp only [g] at hv
      have hp : (eP.symm ⟨A1.val, hFP A1.property⟩) = (eP.symm ⟨A2.val, hFP A2.property⟩) :=
        Fin.ext (by omega)
      have hsub := eP.symm.injective hp
      exact Subtype.ext (Subtype.mk.inj hsub)
    have hgmem : ∀ A : {A : Finset (Fin n) // A ∈ F},
        g A ∈ Finset.univ.filter (fun j : Fin (m * pcard) => ∃ B ∈ F, S j = B.image (fun c => (i, c))) := by
      intro A
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, A.val, A.property, ?_⟩
      set idxP := (eP.symm ⟨A.val, hFP A.property⟩).val
      have hidxlt : idxP < pcard := (eP.symm ⟨A.val, hFP A.property⟩).isLt
      have hdiv : (i.val * pcard + idxP) / pcard = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpcard_pos, Nat.div_eq_of_lt hidxlt, Nat.zero_add]
      have hmod : (i.val * pcard + idxP) % pcard = idxP := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidxlt]
      dsimp only [S, g]
      have hi_eq : (⟨(i.val * pcard + idxP) / pcard, by rw [hdiv]; exact i.isLt⟩ : Fin m) = i := Fin.ext hdiv
      have hp_eq : (⟨(i.val * pcard + idxP) % pcard, Nat.mod_lt _ hpcard_pos⟩ : Fin pcard) =
          eP.symm ⟨A.val, hFP A.property⟩ := Fin.ext hmod
      rw [hi_eq, hp_eq, Equiv.apply_symm_apply]
    calc F.card = Fintype.card {A : Finset (Fin n) // A ∈ F} := (Fintype.card_coe F).symm
      _ = (Finset.univ : Finset {A : Finset (Fin n) // A ∈ F}).card := by simp
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.2 (fun A _ => hgmem A))
  refine ⟨m * pcard, d, hd_pos, hqL, S, fun j => ?_, fun e => ?_, fun e1 e2 hne => ?_⟩
  · dsimp only [S]
    have hA_mem : (eP ⟨j.val % pcard, Nat.mod_lt _ hpcard_pos⟩).val ∈ P := (eP _).property
    have hA_card : (eP ⟨j.val % pcard, Nat.mod_lt _ hpcard_pos⟩).val.card = L :=
      (Finset.mem_powersetCard.1 hA_mem).2
    refine ⟨?_, Or.inl ⟨⟨j.val / pcard, ?_⟩, fun e he => ?_⟩⟩
    · calc ((eP _).val.image _).card ≤ (eP _).val.card := Finset.card_image_le
        _ = L := hA_card
        _ ≤ K := hLK
    · have hcomm : pcard * m = m * pcard := Nat.mul_comm pcard m
      exact Nat.div_lt_of_lt_mul (by omega)
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he; rfl
  · rcases e with ⟨i, c⟩
    let F := P.filter (fun A => c ∈ A)
    have hFcard : F.card = d := hhit_eq c
    have hle := hrow_map i F (Finset.filter_subset _ P)
    rw [hFcard] at hle
    refine le_trans hle (Finset.card_le_card (fun j hj => ?_))
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨A, hAF, hSj⟩ := hj.2
    rw [hSj]
    exact Finset.mem_image.2 ⟨c, (Finset.mem_filter.1 hAF).2, rfl⟩
  · rcases e1 with ⟨i1, c1⟩; rcases e2 with ⟨i2, c2⟩
    by_cases hi : i1 ≠ i2
    · let F := P.filter (fun A => c1 ∈ A)
      have hFcard : F.card = d := hhit_eq c1
      have hle := hrow_map i1 F (Finset.filter_subset _ P)
      rw [hFcard] at hle
      refine le_trans hle (Finset.card_le_card (fun j hj => ?_))
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨A, hAF, hSj⟩ := hj.2
      have hm1 : (i1, c1) ∈ S j := by
        rw [hSj]; exact Finset.mem_image.2 ⟨c1, (Finset.mem_filter.1 hAF).2, rfl⟩
      have hm2 : (i2, c2) ∉ S j := by
        rw [hSj]; intro h
        obtain ⟨_, _, heq⟩ := Finset.mem_image.1 h
        exact hi (Prod.mk.inj heq).1
      simp [hm1, hm2]
    · have hi_eq : i1 = i2 := by tauto
      subst hi_eq
      have hc : c1 ≠ c2 := fun h => hne (Prod.ext rfl h)
      let F1 := P.filter (fun A => c1 ∈ A ∧ c2 ∉ A)
      let F2 := P.filter (fun A => c2 ∈ A ∧ c1 ∉ A)
      have hsep_sym : ∀ c2' : Fin n, c1 ≠ c2' →
          (P.filter (fun A => c1 ∈ A ∧ c2' ∉ A)).card = F1.card := by
        intro c2' hc2'
        refine Finset.card_bij (fun A _ => A.image (swapFn c2' c2)) ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_filter] at hA ⊢
          refine ⟨hswap_P c2' c2 A hA.1, ?_, ?_⟩
          · rw [hmem_swap]
            have hs1 : swapFn c2' c2 c1 = c1 := by
              dsimp only [swapFn]; simp [hc2', hc]
            rw [hs1]; exact hA.2.1
          · rw [hmem_swap]
            have hs2 : swapFn c2' c2 c2 = c2' := by
              dsimp only [swapFn]; by_cases h : c2 = c2' <;> simp [h]
            rw [hs2]; exact hA.2.2
        · intro A1 _ A2 _ heq
          have := congrArg (fun B => B.image (swapFn c2' c2)) heq
          rwa [swapFn_image_invol, swapFn_image_invol] at this
        · intro B hB
          rw [Finset.mem_filter] at hB
          refine ⟨B.image (swapFn c2' c2), ?_, swapFn_image_invol c2' c2 B⟩
          rw [Finset.mem_filter]
          refine ⟨hswap_P c2' c2 B hB.1, ?_, ?_⟩
          · rw [hmem_swap]
            have hs1 : swapFn c2' c2 c1 = c1 := by
              dsimp only [swapFn]; simp [hc2', hc]
            rw [hs1]; exact hB.2.1
          · rw [hmem_swap]
            have hs2 : swapFn c2' c2 c2' = c2 := by simp [swapFn]
            rw [hs2]; exact hB.2.2
      have hF2_eq : F2.card = F1.card := by
        refine Finset.card_bij (fun A _ => A.image (swapFn c1 c2)) ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_filter] at hA ⊢
          refine ⟨hswap_P c1 c2 A hA.1, ?_, ?_⟩
          · rw [hmem_swap]; simp [swapFn, hA.2.1]
          · rw [hmem_swap]; have : swapFn c1 c2 c2 = c1 := by simp [swapFn, hc.symm]
            rw [this]; exact hA.2.2
        · intro A1 _ A2 _ heq
          have := congrArg (fun B => B.image (swapFn c1 c2)) heq
          rwa [swapFn_image_invol, swapFn_image_invol] at this
        · intro B hB
          rw [Finset.mem_filter] at hB
          refine ⟨B.image (swapFn c1 c2), ?_, swapFn_image_invol c1 c2 B⟩
          rw [Finset.mem_filter]
          refine ⟨hswap_P c1 c2 B hB.1, ?_, ?_⟩
          · rw [hmem_swap]; have : swapFn c1 c2 c2 = c1 := by simp [swapFn, hc.symm]
            rw [this]; exact hB.2.1
          · rw [hmem_swap]; simp [swapFn, hB.2.2]
      have hdouble : (n - 1) * F1.card = d * (n - L) := by
        have h1 : (n - 1) * F1.card = ∑ c2' ∈ Finset.univ.erase c1, (P.filter (fun A => c1 ∈ A ∧ c2' ∉ A)).card := by
          have hcongr : ∀ c2' ∈ Finset.univ.erase c1, (P.filter (fun A => c1 ∈ A ∧ c2' ∉ A)).card = F1.card :=
            fun c2' hc2' => hsep_sym c2' (Finset.ne_of_mem_erase hc2').symm
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c1),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have h2 : (∑ c2' ∈ Finset.univ.erase c1, (P.filter (fun A => c1 ∈ A ∧ c2' ∉ A)).card) =
            ∑ A ∈ P.filter (fun A => c1 ∈ A), (Finset.univ \ A).card := by
          have hrew : ∀ c2' ∈ Finset.univ.erase c1,
              (P.filter (fun A => c1 ∈ A ∧ c2' ∉ A)).card =
                ∑ A ∈ P.filter (fun A => c1 ∈ A), if c2' ∉ A then 1 else 0 := fun c2' _ => by
            rw [← Finset.card_filter]
            congr 1; ext A; simp [and_assoc]
          rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro A hA
          have hc1A : c1 ∈ A := (Finset.mem_filter.1 hA).2
          rw [← Finset.card_filter]
          congr 1; ext c2'
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => h (heq ▸ hc1A), h⟩⟩
        have h3 : (∑ A ∈ P.filter (fun A => c1 ∈ A), (Finset.univ \ A).card) = d * (n - L) := by
          have hcard : ∀ A ∈ P.filter (fun A => c1 ∈ A), (Finset.univ \ A).card = n - L := fun A hA => by
            have hAL : A.card = L := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAL]
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, hhit_eq c1]
        rw [h1, h2, h3]
      have hn2 : 2 ≤ n := by
        have hsub : ({c1, c2} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hc, Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      have hd_le_2F1 : d ≤ 2 * F1.card := by
        have hmul1 : (n - 1) * d ≤ 2 * (n - L) * d := Nat.mul_le_mul_right d (by omega)
        have hmul2 : 2 * (n - L) * d = (n - 1) * (2 * F1.card) := by
          calc 2 * (n - L) * d = 2 * (d * (n - L)) := by ring
            _ = 2 * ((n - 1) * F1.card) := by rw [← hdouble]
            _ = (n - 1) * (2 * F1.card) := by ring
        rw [hmul2] at hmul1
        exact Nat.le_of_mul_le_mul_left hmul1 (by omega)
      have hdisj : Disjoint F1 F2 := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h1.2 h2.1)
      have hF12_sub : F1 ∪ F2 ⊆ P := Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P)
      have hF12_card : (F1 ∪ F2).card = 2 * F1.card := by
        rw [Finset.card_union_of_disjoint hdisj, hF2_eq]; omega
      have hle := hrow_map i1 (F1 ∪ F2) hF12_sub
      rw [hF12_card] at hle
      refine le_trans hd_le_2F1 (le_trans hle (Finset.card_le_card (fun j hj => ?_)))
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨A, hAF, hSj⟩ := hj.2
      have hmem_iff : ∀ c : Fin n, (i1, c) ∈ S j ↔ c ∈ A := fun c => by
        rw [hSj]; constructor
        · intro h; obtain ⟨c', hc', heq⟩ := Finset.mem_image.1 h
          exact (Prod.mk.inj heq).2 ▸ hc'
        · intro hc'; exact Finset.mem_image.2 ⟨c, hc', rfl⟩
      rcases Finset.mem_union.1 hAF with h1 | h2
      · have hm := (Finset.mem_filter.1 h1).2
        simp [hmem_iff, hm.1, hm.2]
      · have hm := (Finset.mem_filter.1 h2).2
        simp [hmem_iff, hm.1, hm.2]

set_option maxHeartbeats 400000 in
lemma main_2406_core (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodD m n p) :
    let accepts := fun (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) =>
      ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)
    let K := 2 * l / 3
    let singleton := fun (A : Fin (m + n) → Set ℤ) => ∀ i, ∃ z : ℤ, A i = {z}
    let L := min K n
    let separates := fun (Q : (Fin (m + n) → Set ℤ) → Prop) (q d : ℕ) =>
      ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j, Q (ask j)) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.filter (fun j : Fin q =>
            @decide (accepts u (ask j)) (Classical.propDecidable _) ≠
            @decide (accepts v (ask j)) (Classical.propDecidable _))
            Finset.univ).card
    let sharp := fun (Q : (Fin (m + n) → Set ℤ) → Prop) => ∃ q d : ℕ,
      0 < d ∧ q * L = m * n * d ∧ separates Q q d
    let criterion := L ≤ m ∨ 2 * L ≤ n + 1
    (sharp (fun _ => True) ↔ criterion) ∧ (sharp singleton ↔ criterion) ∧
    (∀ q d : ℕ, separates (fun _ => True) q d → m * n * d ≤ q * L ∧
      (m < L → n + 1 < 2 * L →
        ((n - 1) + 2 * L * (L - 1)) * (m * n * d) ≤
          (2 * L * (n - L) + 2 * L * L * (L - 1)) * q)) := by
  dsimp only
  set K := 2 * l / 3
  set L := min K n
  have hK : 0 < K := by omega
  have hn : 0 < n := by omega
  have hLpos : 0 < L := lt_min hK hn
  have hsep_to_star : ∀ q d : ℕ,
      (∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ _j : Fin q, True) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.filter (fun j : Fin q =>
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
            Finset.univ).card) →
      ∃ S : Fin q → Finset (Fin m × Fin n), starSep m n K q d S := by
    rintro q d ⟨ask, _, hsep⟩
    let S : Fin q → Finset (Fin m × Fin n) := fun j =>
      @Finset.filter (Fin m × Fin n)
        (fun e => ¬ ((∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z i else 0)) ↔
          (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e) i = h then z i else 0))))
        (Classical.decPred _) Finset.univ
    have hSstar : ∀ j : Fin q, isStar m n K (S j) := fun j =>
      (main_star_char_core m n b l hm hmn hb hl p hp (S j)).1 ⟨ask j, fun e => by simp [S]⟩
    refine ⟨S, hSstar, fun e => ?_, fun e1 e2 hne => ?_⟩
    · have h0 := hsep none (some e) (by simp)
      refine le_trans h0 (Finset.card_le_card (fun j hj => ?_))
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hiff
      apply hj.2
      congr 1; exact propext hiff
    · have h0 := hsep (some e1) (some e2) (fun h => hne (Option.some.inj h))
      refine le_trans h0 (Finset.card_le_card (fun j hj => ?_))
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h0' : (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
          fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z i else 0)) <;>
      by_cases h1' : (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
          fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e1) i = h then z i else 0)) <;>
      by_cases h2' : (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
          fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e2) i = h then z i else 0)) <;>
      simp [S, h0', h1', h2'] at hj ⊢
  have hstar_to_sing : ∀ q d : ℕ,
      (∃ S : Fin q → Finset (Fin m × Fin n), starSep m n K q d S) →
      ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j i, ∃ z : ℤ, ask j i = {z}) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.filter (fun j : Fin q =>
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
            Finset.univ).card := by
    rintro q d ⟨S, hsep⟩
    have hex : ∀ j : Fin q, ∃ zj : Fin (m + n) → ℤ,
        ∀ e : Fin m × Fin n, e ∈ S j ↔
          ¬ ((∃ z' : Fin (m + n) → ℤ, (∀ i, z' i ∈ ({zj i} : Set ℤ)) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z' i else 0)) ↔
            (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i ∈ ({zj i} : Set ℤ)) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e) i = h then z' i else 0))) :=
      fun j => (main_star_char_core m n b l hm hmn hb hl p hp (S j)).2 (hsep.1 j)
    let zf : Fin q → Fin (m + n) → ℤ := fun j => Classical.choose (hex j)
    have hzf : ∀ (j : Fin q) (e : Fin m × Fin n), e ∈ S j ↔
        ¬ ((∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z' i else 0)) ↔
          (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e) i = h then z' i else 0))) := by
      intro j e
      simpa only [Set.mem_singleton_iff] using Classical.choose_spec (hex j) e
    refine ⟨fun j i => {zf j i}, fun j i => ⟨zf j i, rfl⟩, fun u v huv => ?_⟩
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some e =>
        refine le_trans (hsep.2.1 e) (Finset.card_le_card (fun j hj => ?_))
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hne := (hzf j e).1 hj.2
        intro hdec
        apply hne
        simp only [Set.mem_singleton_iff] at hdec
        by_cases h0' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z' i else 0)) <;>
        by_cases h1' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e) i = h then z' i else 0)) <;>
        simp [h0', h1'] at hdec ⊢
    | some e1 =>
      cases v with
      | none =>
        refine le_trans (hsep.2.1 e1) (Finset.card_le_card (fun j hj => ?_))
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hne := (hzf j e1).1 hj.2
        intro hdec
        apply hne
        simp only [Set.mem_singleton_iff] at hdec
        by_cases h0' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z' i else 0)) <;>
        by_cases h1' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e1) i = h then z' i else 0)) <;>
        simp [h0', h1'] at hdec ⊢
      | some e2 =>
        have hne12 : e1 ≠ e2 := fun h => huv (congrArg some h)
        refine le_trans (hsep.2.2 e1 e2 hne12) (Finset.card_le_card (fun j hj => ?_))
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Set.mem_singleton_iff]
        have h1 := hzf j e1
        have h2 := hzf j e2
        by_cases h0' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p none i = h then z' i else 0)) <;>
        by_cases h1' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e1) i = h then z' i else 0)) <;>
        by_cases h2' : (∃ z' : Fin (m + n) → ℤ, (∀ i, z' i = zf j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p (some e2) i = h then z' i else 0)) <;>
        (simp [h0', h1', h2'] at h1 h2 hj ⊢; try tauto)
  have hineq : ∀ q d : ℕ,
      (∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ _j : Fin q, True) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.filter (fun j : Fin q =>
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
            Finset.univ).card) →
      m * n * d ≤ q * L ∧
      (m < L → n + 1 < 2 * L →
        ((n - 1) + 2 * L * (L - 1)) * (m * n * d) ≤
          (2 * L * (n - L) + 2 * L * L * (L - 1)) * q) := by
    intro q d hsep
    obtain ⟨S, hS⟩ := hsep_to_star q d hsep
    exact ⟨sep_rate_lb m n K q d hmn S hS, fun hmL _ => sep_rate_loss_lb m n K q d hm hmn hmL S hS⟩
  have hsharp_to_crit :
      (∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧
        ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ _j : Fin q, True) ∧
          ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
            (Finset.filter (fun j : Fin q =>
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
              Finset.univ).card) →
      L ≤ m ∨ 2 * L ≤ n + 1 := by
    rintro ⟨q, d, hdpos, hqL, hsep⟩
    by_contra hnot
    push_neg at hnot
    have hloss := (hineq q d hsep).2 hnot.1 hnot.2
    rw [← hqL] at hloss
    have hqpos : 0 < q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      rw [hqeq, Nat.zero_mul] at hqL
      have hpos : 0 < m * n * d := Nat.mul_pos (Nat.mul_pos hm hn) hdpos
      omega
    have h1 : ((n - 1) + 2 * L * (L - 1)) * L * q ≤ (2 * L * (n - L) + 2 * L * L * (L - 1)) * q := by
      have heq : ((n - 1) + 2 * L * (L - 1)) * (q * L) = ((n - 1) + 2 * L * (L - 1)) * L * q := by ring
      rwa [← heq]
    have h2 : ((n - 1) + 2 * L * (L - 1)) * L ≤ 2 * L * (n - L) + 2 * L * L * (L - 1) :=
      Nat.le_of_mul_le_mul_right h1 hqpos
    have h3 : (n - 1) * L ≤ 2 * (n - L) * L := by
      have heq1 : ((n - 1) + 2 * L * (L - 1)) * L = (n - 1) * L + 2 * L * L * (L - 1) := by ring
      have heq2 : 2 * L * (n - L) = 2 * (n - L) * L := by ring
      omega
    have h4 : n - 1 ≤ 2 * (n - L) := Nat.le_of_mul_le_mul_right h3 hLpos
    have hLn : L ≤ n := min_le_right K n
    omega
  have hcrit_to_sing :
      (L ≤ m ∨ 2 * L ≤ n + 1) →
      ∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧
        ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j i, ∃ z : ℤ, ask j i = {z}) ∧
          ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
            (Finset.filter (fun j : Fin q =>
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
              Finset.univ).card := by
    rintro (hLm | h2L)
    · obtain ⟨q, d, hdpos, hqL, S, hS⟩ := sharp_constr_case1 m n K hm hmn hK hLm
      exact ⟨q, d, hdpos, hqL, hstar_to_sing q d ⟨S, hS⟩⟩
    · obtain ⟨q, d, hdpos, hqL, S, hS⟩ := sharp_constr_case2 m n K hm hmn hK h2L
      exact ⟨q, d, hdpos, hqL, hstar_to_sing q d ⟨S, hS⟩⟩
  have hsing_to_true :
      (∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧
        ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j i, ∃ z : ℤ, ask j i = {z}) ∧
          ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
            (Finset.filter (fun j : Fin q =>
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
              Finset.univ).card) →
      (∃ q d : ℕ, 0 < d ∧ q * L = m * n * d ∧
        ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ _j : Fin q, True) ∧
          ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
            (Finset.filter (fun j : Fin q =>
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0)) (Classical.propDecidable _) ≠
              @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
                fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0)) (Classical.propDecidable _))
              Finset.univ).card) := by
    rintro ⟨q, d, hdpos, hqL, ask, _, hsep⟩
    exact ⟨q, d, hdpos, hqL, ask, fun _ => trivial, hsep⟩
  exact ⟨⟨hsharp_to_crit, fun h => hsing_to_true (hcrit_to_sing h)⟩,
    ⟨fun h => hsharp_to_crit (hsing_to_true h), hcrit_to_sing⟩, hineq⟩

lemma main_2406 (m n b l : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hb : 0 < b) (hl : 2 ≤ l)
    (p : Option (Fin m × Fin n) → Fin (m + n) → Fin (m + n) × Fin (m + n)) (hp : goodD m n p) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let accepts := fun (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ) =>
      ∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)
    let K := 2 * l / 3
    let singleton := fun (A : Fin (m + n) → Set ℤ) => ∀ i, ∃ z : ℤ, A i = {z}
    let L := min K n
    let separates := fun (Q : (Fin (m + n) → Set ℤ) → Prop) (q d : ℕ) =>
      ∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j, Q (ask j)) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.univ.filter (fun j : Fin q =>
            decide (accepts u (ask j)) ≠ decide (accepts v (ask j)))).card
    let sharp := fun (Q : (Fin (m + n) → Set ℤ) → Prop) => ∃ q d : ℕ,
      0 < d ∧ q * L = m * n * d ∧ separates Q q d
    let criterion := L ≤ m ∨ 2 * L ≤ n + 1
    (sharp (fun _ => True) ↔ criterion) ∧ (sharp singleton ↔ criterion) ∧
    (∀ q d : ℕ, separates (fun _ => True) q d → m * n * d ≤ q * L ∧
      (m < L → n + 1 < 2 * L →
        ((n - 1) + 2 * L * (L - 1)) * (m * n * d) ≤
          (2 * L * (n - L) + 2 * L * L * (L - 1)) * q)) := by
  have hcore := main_2406_core m n b l hm hmn hb hl p hp
  dsimp only at hcore ⊢
  have hacc_eq : ∀ (d : Option (Fin m × Fin n)) (A : Fin (m + n) → Set ℤ),
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p d i = h) (Classical.propDecidable _) (z i) 0)) ↔
      (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ A i) ∧
        fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0)) := by
    intro d A
    have hfun : ∀ z : Fin (m + n) → ℤ,
        (fun h => ∑ i : Fin (m + n), @ite ℤ (p d i = h) (Classical.propDecidable _) (z i) 0) =
        (fun h => ∑ i : Fin (m + n), if p d i = h then z i else 0) := by
      intro z; funext h; apply Finset.sum_congr rfl; intro i _; by_cases hc : p d i = h <;> simp [hc]
    exact exists_congr (fun z => and_congr_right (fun _ => by rw [hfun z]))
  have hcard_eq : ∀ (q : ℕ) (ask : Fin q → Fin (m + n) → Set ℤ) (u v : Option (Fin m × Fin n)),
      (@Finset.filter (Fin q) (fun j : Fin q =>
          @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p u i = h) (Classical.propDecidable _) (z i) 0))
            (Classical.propDecidable _) ≠
          @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p v i = h) (Classical.propDecidable _) (z i) 0))
            (Classical.propDecidable _))
        (fun j => Classical.propDecidable _) Finset.univ).card =
      (Finset.filter (fun j : Fin q =>
          @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0))
            (Classical.propDecidable _) ≠
          @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
            fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0))
            (Classical.propDecidable _))
        Finset.univ).card := by
    intro q ask u v
    have hdec_eq : ∀ {P Q : Prop}, (P ↔ Q) →
        @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) := by
      intro P Q h
      by_cases hp' : P
      · have hq' := h.1 hp'; simp [hp', hq']
      · have hq' : ¬ Q := fun q => hp' (h.2 q); simp [hp', hq']
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdec_eq (hacc_eq u (ask j)), hdec_eq (hacc_eq v (ask j))]
  have hsep_eq : ∀ (Q : (Fin (m + n) → Set ℤ) → Prop) (q d : ℕ),
      (∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j, Q (ask j)) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (@Finset.filter (Fin q) (fun j : Fin q =>
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p u i = h) (Classical.propDecidable _) (z i) 0))
              (Classical.propDecidable _) ≠
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), @ite ℤ (p v i = h) (Classical.propDecidable _) (z i) 0))
              (Classical.propDecidable _))
          (fun j => Classical.propDecidable _) Finset.univ).card) ↔
      (∃ ask : Fin q → Fin (m + n) → Set ℤ, (∀ j, Q (ask j)) ∧
        ∀ u v : Option (Fin m × Fin n), u ≠ v → d ≤
          (Finset.filter (fun j : Fin q =>
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p u i = h then z i else 0))
              (Classical.propDecidable _) ≠
            @decide (∃ z : Fin (m + n) → ℤ, (∀ i, z i ∈ ask j i) ∧
              fitsD (m + n) b l (fun h => ∑ i : Fin (m + n), if p v i = h then z i else 0))
              (Classical.propDecidable _))
          Finset.univ).card) := by
    intro Q q d
    exact exists_congr (fun ask => and_congr_right (fun _ =>
      forall_congr' (fun u => forall_congr' (fun v => imp_congr_right (fun _ => by rw [hcard_eq q ask u v])))))
  refine ⟨?_, ?_, ?_⟩
  · exact (exists_congr (fun q => exists_congr (fun d => and_congr_right (fun _ => and_congr_right (fun _ => hsep_eq (fun _ => True) q d))))).trans hcore.1
  · exact (exists_congr (fun q => exists_congr (fun d => and_congr_right (fun _ => and_congr_right (fun _ => hsep_eq (fun A => ∀ i, ∃ z : ℤ, A i = {z}) q d))))).trans hcore.2.1
  · intro q d hsep
    exact hcore.2.2 q d ((hsep_eq (fun _ => True) q d).1 hsep)

end PEqualNP.Outside.L_lib_2406_aux

theorem PEqualNP.Outside.L_lib_2406 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → m ≤ n → 0 < b → 2 ≤ l →
  let s := m+n
  let pitch := b+l
  let D := s*pitch+b
  let mesh := fun (x y : ℕ) => x % pitch ≤ b ∨ y % pitch ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*pitch+b) (i.2.val*pitch+b) = 6*w i
  let J := Fin s
  let E := Fin m × Fin n
  let Family := Option E → J → F
  let good := fun (p : Family) => ∀ d : Option E,
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : J, ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : E, d = some e →
        (i.val,j.val) ≠ (e.1.val,m+e.2.val)
  let Menu := J → Set ℤ
  let accepts := fun (p : Family) (d : Option E) (A : Menu) => ∃ z : J → ℤ,
    (∀ i, z i ∈ A i) ∧ fits (fun h => ∑ i : J, if p d i = h then z i else 0)
  let K := 2*l/3
  let singleton := fun (A : Menu) => ∀ i, ∃ z : ℤ, A i = {z}
  let L := min K n
  let separates := fun (p : Family) (Q : Menu → Prop) (q d : ℕ) =>
    ∃ ask : Fin q → Menu, (∀ j, Q (ask j)) ∧
      ∀ u v : Option E, u ≠ v → d ≤
        (Finset.univ.filter (fun j : Fin q =>
          decide (accepts p u (ask j)) ≠ decide (accepts p v (ask j)))).card
  ∀ (p : Family), good p →
    let sharp := fun (Q : Menu → Prop) => ∃ q d : ℕ,
      0 < d ∧ q*L = m*n*d ∧ separates p Q q d
    let criterion := L ≤ m ∨ 2*L ≤ n+1
    (sharp (fun _ => True) ↔ criterion) ∧ (sharp singleton ↔ criterion) ∧
    (∀ q d : ℕ, separates p (fun _ => True) q d → m*n*d ≤ q*L ∧
      (m < L → n+1 < 2*L →
        ((n-1) + 2*L*(L-1))*(m*n*d) ≤
          (2*L*(n-L) + 2*L*L*(L-1))*q))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro m n b l hm hmn hb hl s pitch D mesh C legal rim step hx vy around F V fits J E Family good Menu accepts K singleton L separates p hp
  dsimp only [s, pitch, D, mesh, C, legal, rim, step, hx, vy, around, F, V, fits, J, E, Family, good, Menu, accepts, K, singleton, L, separates]
  have heq_step : ∀ u v : Fin 3,
      @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) =
        PEqualNP.Outside.L_lib_2406_aux.stepD u v := by
    intro u v; dsimp only [PEqualNP.Outside.L_lib_2406_aux.stepD]; congr 1
  simp_rw [heq_step]
  have hmain := PEqualNP.Outside.L_lib_2406_aux.main_2406 m n b l hm hmn hb hl p hp
  dsimp only [PEqualNP.Outside.L_lib_2406_aux.fitsD, PEqualNP.Outside.L_lib_2406_aux.legalD,
    PEqualNP.Outside.L_lib_2406_aux.meshD, PEqualNP.Outside.L_lib_2406_aux.rimD,
    PEqualNP.Outside.L_lib_2406_aux.aroundD, PEqualNP.Outside.L_lib_2406_aux.hxD,
    PEqualNP.Outside.L_lib_2406_aux.vyD] at hmain
  exact hmain
