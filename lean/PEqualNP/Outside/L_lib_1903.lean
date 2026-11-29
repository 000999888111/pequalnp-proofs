import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1903

def col (h : Int) : Fin 3 := ⟨(h % 3).toNat, by omega⟩

theorem col_ne {h h' : Int} (H : h - h' = 1 ∨ h' - h = 1) : col h ≠ col h' := by
  intro e
  simp only [col, Fin.mk.injEq] at e
  omega

def st (a b : Fin 3) : Int := if b = a + 1 then 1 else -1

theorem st_pm (a b : Fin 3) : st a b = 1 ∨ st a b = -1 := by
  unfold st; split_ifs <;> simp

theorem col_st (h : Int) (a b : Fin 3) (ha : col h = a) (hab : a ≠ b) :
    col (h + st a b) = b := by
  have e1 : (b = a + 1) ↔ (b.val = (a.val + 1) % 3) := by rw [Fin.ext_iff, Fin.val_add]; simp
  have e2 : a.val ≠ b.val := fun q => hab (Fin.ext q)
  have e3 : a.val = (h % 3).toNat := by rw [← ha]; rfl
  have e4 := b.isLt
  unfold st
  rw [Fin.ext_iff]
  split_ifs with h1
  · rw [e1] at h1; simp only [col]; omega
  · rw [e1] at h1; simp only [col]; omega

def hl (w : Nat → Fin 3) : Nat → Int
  | 0 => (w 0).val
  | n+1 => hl w n + st (w n) (w (n+1))

theorem col_hl (w : Nat → Fin 3) (b : Nat) (hw : ∀ j < b, w j ≠ w (j+1)) :
    ∀ j ≤ b, col (hl w j) = w j := by
  intro j
  induction j with
  | zero => intro _; simp [hl, col, Fin.ext_iff]; omega
  | succ n ih => intro h; exact col_st _ _ _ (ih (by omega)) (hw n (by omega))

theorem hl_lip (w : Nat → Fin 3) (j : Nat) : ∀ k, j ≤ k →
    hl w k - hl w j ≤ k - j ∧ hl w j - hl w k ≤ k - j ∧ (hl w k - hl w j + k - j) % 2 = 0 := by
  intro k
  induction k with
  | zero => intro h; simp_all
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge j (n+1) with h1 | h1
    · have := ih (by omega); have := st_pm (w n) (w (n+1)); simp only [hl]; push_cast; omega
    · have : j = n + 1 := by omega
      subst this; simp

def dd (w : Nat → Fin 3) (e j : Nat) : Int := hl w j - ((e + j) % 2 : Nat)

def mx (w : Nat → Fin 3) (e : Nat) : Nat → Int
  | 0 => dd w e 0
  | n+1 => max (mx w e n) (dd w e (n+1))

theorem mx_ge (w : Nat → Fin 3) (e n : Nat) : ∀ j ≤ n, dd w e j ≤ mx w e n := by
  induction n with
  | zero => intro j h; have : j = 0 := by omega
            subst this; simp [mx]
  | succ n ih => intro j h; simp only [mx]
                 rcases Nat.lt_or_ge j (n+1) with h1 | h1
                 · have := ih j (by omega); omega
                 · have : j = n + 1 := by omega
                   subst this; omega

theorem mx_eq (w : Nat → Fin 3) (e n : Nat) : ∃ j ≤ n, mx w e n = dd w e j := by
  induction n with
  | zero => exact ⟨0, le_refl _, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, h⟩ := ih
    simp only [mx]
    rcases le_total (mx w e n) (dd w e (n+1)) with h1 | h1
    · exact ⟨n+1, le_refl _, by omega⟩
    · exact ⟨j, by omega, by omega⟩

def KK (w : Nat → Fin 3) (e b l : Nat) : Int := mx w e b - l + 2 * ((mx w e b - l) % 3)

def hr (w : Nat → Fin 3) (e b l j : Nat) : Int := KK w e b l + ((e + j) % 2 : Nat)

def corr (w : Nat → Fin 3) (e b l i j : Nat) : Fin 3 :=
  col (max (hl w j - i) (hr w e b l j - ((l : Int) - i)))

theorem key (w : Nat → Fin 3) (e b l j : Nat) (hl2 : (b+1)/2 + 2 ≤ l) (hj : j ≤ b) :
    hr w e b l j - hl w j ≤ l ∧ hl w j - hr w e b l j ≤ l ∧
    (hr w e b l j - hl w j + l) % 2 = 0 ∧ KK w e b l % 3 = 0 := by
  obtain ⟨k, hk, h⟩ := mx_eq w e b
  have h1 := mx_ge w e b j hj
  have h2 : ∀ a c, a ≤ c → c ≤ b → dd w e c - dd w e a ≤ b + 1 ∧ dd w e a - dd w e c ≤ b + 1 ∧
      (dd w e c - dd w e a) % 2 = 0 := by
    intro a c hac hc
    have := hl_lip w a c hac
    simp only [dd]
    omega
  simp only [hr, KK, dd] at *
  rcases le_total j k with h3 | h3
  · have := h2 j k h3 hk; omega
  · have := h2 k j h3 hj; omega

theorem corr0 (w : Nat → Fin 3) (e b l j : Nat) (hl2 : (b+1)/2 + 2 ≤ l) (hj : j ≤ b)
    (hw : ∀ j < b, w j ≠ w (j+1)) : corr w e b l 0 j = w j := by
  have := key w e b l j hl2 hj
  rw [← col_hl w b hw j hj]
  unfold corr; congr 1; omega

theorem corrl (w : Nat → Fin 3) (e b l j : Nat) (hl2 : (b+1)/2 + 2 ≤ l) (hj : j ≤ b) :
    corr w e b l l j = Fin.ofNat 3 ((e + j) % 2) := by
  have := key w e b l j hl2 hj
  unfold corr
  rw [Fin.ext_iff]
  simp only [col, Fin.val_ofNat]
  have : max (hl w j - l) (hr w e b l j - ((l:Int) - l)) = hr w e b l j := by omega
  rw [this]
  simp only [hr]
  omega

theorem corr_i (w : Nat → Fin 3) (e b l i j : Nat) (hl2 : (b+1)/2 + 2 ≤ l) (hj : j ≤ b)
    (_ : i < l) : corr w e b l i j ≠ corr w e b l (i+1) j := by
  have := key w e b l j hl2 hj
  unfold corr
  apply col_ne
  push_cast
  omega

theorem corr_j (w : Nat → Fin 3) (e b l i j : Nat) (hl2 : (b+1)/2 + 2 ≤ l) (hj : j < b) :
    corr w e b l i j ≠ corr w e b l i (j+1) := by
  have h1 := key w e b l j hl2 (by omega)
  have h2 := key w e b l (j+1) hl2 (by omega)
  have h3 := st_pm (w j) (w (j+1))
  unfold corr
  apply col_ne
  simp only [hr, hl] at *
  omega

theorem sq (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ c) (h4 : c ≠ d) :
    st a b + st b d = st a c + st c d := by
  revert h1 h2 h3 h4; unfold st
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem st_col (h σ : Int) (hσ : σ = 1 ∨ σ = -1) : st (col h) (col (h + σ)) = σ := by
  unfold st
  split_ifs with h1 <;> simp [Fin.ext_iff, Fin.val_add, col] at h1 <;> omega

theorem col_val (a : Fin 3) : col a.val = a := by
  rw [Fin.ext_iff]; simp only [col]; omega

def rs (f : Nat → Nat → Fin 3) (x0 y n : Nat) : Int :=
  ∑ i ∈ Finset.range n, st (f (x0+i) y) (f (x0+i+1) y)

theorem rs_bd (f : Nat → Nat → Fin 3) (x0 y n : Nat) :
    rs f x0 y n ≤ n ∧ -(n:Int) ≤ rs f x0 y n ∧ (rs f x0 y n + n) % 2 = 0 := by
  induction n with
  | zero => simp [rs]
  | succ n ih =>
    simp only [rs, Finset.sum_range_succ] at *
    have := st_pm (f (x0+n) y) (f (x0+n+1) y)
    push_cast; omega

theorem rs_col (f : Nat → Nat → Fin 3) (x0 y n : Nat) (h : Int) (h0 : col h = f x0 y)
    (hh : ∀ i < n, f (x0+i) y ≠ f (x0+i+1) y) : col (h + rs f x0 y n) = f (x0+n) y := by
  induction n with
  | zero => simpa [rs] using h0
  | succ n ih =>
    simp only [rs, Finset.sum_range_succ] at *
    rw [← add_assoc, show x0 + (n+1) = x0 + n + 1 by omega]
    exact col_st _ _ _ (ih (fun i hi => hh i (by omega))) (hh n (by omega))

theorem rs_sq (f : Nat → Nat → Fin 3) (x0 y n : Nat)
    (hh : ∀ i < n, f (x0+i) y ≠ f (x0+i+1) y ∧ f (x0+i) (y+1) ≠ f (x0+i+1) (y+1))
    (hv : ∀ i ≤ n, f (x0+i) y ≠ f (x0+i) (y+1)) :
    rs f x0 y n + st (f (x0+n) y) (f (x0+n) (y+1)) = st (f x0 y) (f x0 (y+1)) + rs f x0 (y+1) n := by
  induction n with
  | zero => simp [rs]
  | succ n ih =>
    simp only [rs, Finset.sum_range_succ] at *
    have e := ih (fun i hi => hh i (by omega)) (fun i hi => hv i (by omega))
    have := sq (f (x0+n) y) (f (x0+n+1) y) (f (x0+n) (y+1)) (f (x0+n+1) (y+1))
      (hh n (by omega)).1 (hv (n+1) (le_refl _)) (hv n (by omega)) (hh n (by omega)).2
    rw [show x0 + (n+1) = x0 + n + 1 by omega]
    linarith

theorem nec_core (b l y0 : Nat) (f : Nat → Nat → Fin 3) (σ c : Int) (hσ : σ = 1 ∨ σ = -1)
    (hlt : l < (b+1)/2 + 2)
    (hh : ∀ i < l, ∀ j ≤ b, f (b+i) (y0+j) ≠ f (b+i+1) (y0+j))
    (hv : ∀ i ≤ l, ∀ j < b, f (b+i) (y0+j) ≠ f (b+i) (y0+j+1))
    (hL : ∀ j ≤ b, f b (y0+j) = col (c + σ * ((b:Int) + (y0+j))))
    (hT : σ * (∑ k ∈ Finset.range b, st (f (b+l) (y0+k)) (f (b+l) (y0+k+1))) ≤ 0)
    (hc : c + σ * ((b:Int) + y0) = (f (b+l) y0).val - σ * ((l:Int) - 1)) : False := by
  have A : ∀ j ≤ b, rs f b (y0+j) l = rs f b y0 l +
      (∑ k ∈ Finset.range j, st (f (b+l) (y0+k)) (f (b+l) (y0+k+1))) - σ * j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := rs_sq f b (y0+j) l (fun i hi => ⟨hh i hi j (by omega), hh i hi (j+1) (by omega)⟩)
        (fun i hi => hv i hi j (by omega))
      have e2 : st (f b (y0+j)) (f b (y0+j+1)) = σ := by
        have h1 := hL (j+1) hj
        rw [show y0 + (j+1) = y0+j+1 by omega] at h1
        rw [hL j (by omega), h1]
        push_cast
        rw [show c + σ * ((b:Int) + (y0 + (j + 1))) = c + σ * ((b:Int) + (y0 + j)) + σ by ring]
        exact st_col _ _ hσ
      rw [show y0 + (j+1) = y0 + j + 1 by omega, Finset.sum_range_succ]
      have := ih (by omega)
      rw [e2] at e
      push_cast
      have e3 : f (b + l) (y0 + j + 1) = f (b+l) (y0+j+1) := rfl
      linarith
  have A1 := A b (le_refl _)
  have B0 := rs_bd f b y0 l
  have Bb := rs_bd f b (y0+b) l
  have C := rs_col f b y0 l _ (col_val _) (fun i hi => by simpa using hh i hi 0 (by omega))
  have hb0 := hL 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at hb0
  rw [hb0, hc] at C
  have V := (f (b+l) y0).isLt
  rw [Fin.ext_iff] at C
  simp only [col] at C
  rcases hσ with h | h <;> subst h <;> omega

def wv (B : Nat → Nat → Fin 3) (X y0 : Nat) : Nat → Fin 3 := fun j => B X (y0 + j)

def H (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) : Fin 3 :=
  if x < b + l then corr (wv B b (y - y % (b+l))) (b + l + (y - y % (b+l))) b l (x - b) (y % (b+l))
  else if Q < x then corr (wv B (Q + (b+l)) (y - y % (b+l))) (Q + b + (y - y % (b+l))) b l
    (Q + (b+l) - x) (y % (b+l))
  else Fin.ofNat 3 ((x+y)%2)

def fr (Q b l x y : Nat) : Prop := (x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y)

def F (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) : Fin 3 :=
  if (x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y) then B x y
  else if x % (b+l) ≤ b ∧ y % (b+l) ≤ b then Fin.ofNat 3 ((x+y)%2)
  else if y % (b+l) ≤ b then H Q b l B x y else H Q b l (fun u v => B v u) y x

theorem Fsymm (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) (hm : x % (b+l) ≤ b ∨ y % (b+l) ≤ b) :
    F Q b l B x y = F Q b l (fun u v => B v u) y x := by
  unfold F
  split_ifs <;> first | rfl | (exfalso; tauto) | rw [Nat.add_comm]

def LG (Q b l : Nat) (B : Nat → Nat → Fin 3) : Prop :=
  ∀ x ≤ Q + (b+l) + b, ∀ y ≤ Q + (b+l) + b, fr Q b l x y →
    (x < Q + (b+l) + b → fr Q b l (x+1) y → B x y ≠ B (x+1) y) ∧
    (y < Q + (b+l) + b → fr Q b l x (y+1) → B x y ≠ B x (y+1))

theorem LGT (Q b l : Nat) (B : Nat → Nat → Fin 3) (h : LG Q b l B) : LG Q b l (fun u v => B v u) := by
  intro x hx y hy f
  have := h y hy x hx (by unfold fr at *; tauto)
  exact ⟨fun a c => this.2 a (by unfold fr at *; tauto), fun a c => this.1 a (by unfold fr at *; tauto)⟩

theorem pw (Q b l : Nat) (B : Nat → Nat → Fin 3) (h : LG Q b l B) (X y0 : Nat)
    (hX : X = b ∨ X = Q + (b+l)) (hy : y0 + b ≤ Q + (b+l) + b) :
    ∀ j < b, wv B X y0 j ≠ wv B X y0 (j+1) := by
  intro j hj
  exact (h X (by omega) (y0+j) (by omega) (by unfold fr; omega)).2 (by omega) (by unfold fr; omega)

theorem chk_ne (x y : Nat) : (Fin.ofNat 3 ((x+y)%2) : Fin 3) ≠ Fin.ofNat 3 ((x+1+y)%2) := by
  rw [Ne, Fin.ext_iff]; simp only [Fin.val_ofNat]; omega

theorem chk_ne' (x y : Nat) : (Fin.ofNat 3 ((x+y)%2) : Fin 3) ≠ Fin.ofNat 3 ((x+(y+1))%2) := by
  rw [Ne, Fin.ext_iff]; simp only [Fin.val_ofNat]; omega

theorem smod (x p : Nat) (hp : 1 < p) : (x+1) % p = x % p + 1 ∨ ((x+1) % p = 0 ∧ x % p = p - 1) := by
  rcases Nat.lt_or_ge (x % p + 1) p with h | h
  · left; rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega)]; exact Nat.mod_eq_of_lt h
  · right
    have := Nat.mod_lt x (show 0 < p by omega)
    have e : x % p + 1 = p := by omega
    rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), e, Nat.mod_self]; omega

theorem qmod (Q p x : Nat) (hQ : Q % p = 0) (h1 : Q ≤ x) (h2 : x < Q + p) : x % p = x - Q := by
  obtain ⟨r, rfl⟩ : ∃ r, x = Q + r := ⟨x - Q, by omega⟩
  rw [Nat.add_mod, hQ, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show r < p by omega)]; omega

theorem vF (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat)
    (h : (x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y)) : F Q b l B x y = B x y := by
  unfold F; rw [if_pos h]

theorem vI (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat)
    (h : ¬((x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y))) (h1 : x % (b+l) ≤ b)
    (h2 : y % (b+l) ≤ b) : F Q b l B x y = Fin.ofNat 3 ((x+y)%2) := by
  unfold F; split_ifs <;> first | rfl | omega

theorem vH (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat)
    (h : ¬((x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y))) (h1 : ¬x % (b+l) ≤ b)
    (h2 : y % (b+l) ≤ b) : F Q b l B x y = H Q b l B x y := by
  unfold F; split_ifs <;> first | rfl | omega

theorem vV (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat)
    (h : ¬((x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y)))
    (h2 : ¬y % (b+l) ≤ b) : F Q b l B x y = H Q b l (fun u v => B v u) y x := by
  unfold F; split_ifs <;> first | rfl | omega

theorem vL (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) (h : x < b + l) :
    H Q b l B x y = corr (wv B b (y - y % (b+l))) (b + l + (y - y % (b+l))) b l (x - b) (y % (b+l)) := by
  unfold H; rw [if_pos h]

theorem vR (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) (h : ¬x < b + l) (h1 : Q < x) :
    H Q b l B x y = corr (wv B (Q + (b+l)) (y - y % (b+l))) (Q + b + (y - y % (b+l))) b l
    (Q + (b+l) - x) (y % (b+l)) := by
  unfold H; rw [if_neg h, if_pos h1]

theorem vM (Q b l : Nat) (B : Nat → Nat → Fin 3) (x y : Nat) (h : ¬x < b + l) (h1 : ¬Q < x) :
    H Q b l B x y = Fin.ofNat 3 ((x+y)%2) := by
  unfold H; rw [if_neg h, if_neg h1]

theorem hor (Q b l : Nat) (B : Nat → Nat → Fin 3) (hB : LG Q b l B) (hb : 0 < b)
    (hl2 : (b+1)/2+2 ≤ l) (hQ : Q % (b+l) = 0) (hQp : b + l ≤ Q) (x y : Nat)
    (hx : x < Q+(b+l)+b) (hy : y ≤ Q+(b+l)+b) (m1 : x%(b+l) ≤ b ∨ y%(b+l) ≤ b)
    (m2 : (x+1)%(b+l) ≤ b ∨ y%(b+l) ≤ b) : F Q b l B x y ≠ F Q b l B (x+1) y := by
  have m0 : (b+1)%(b+l) = b+1 := Nat.mod_eq_of_lt (by omega)
  have mp : (b+l)%(b+l) = 0 := Nat.mod_self _
  have sx := smod x (b+l) (by omega)
  have lx : x < b+l → x%(b+l) = x := Nat.mod_eq_of_lt
  have lx1 : x+1 < b+l → (x+1)%(b+l) = x+1 := Nat.mod_eq_of_lt
  have qx : Q ≤ x → x < Q+(b+l) → x%(b+l) = x - Q := qmod Q _ x hQ
  have qx1 : Q ≤ x+1 → x+1 < Q+(b+l) → (x+1)%(b+l) = x+1 - Q := qmod Q _ (x+1) hQ
  have ly := Nat.mod_lt y (show 0 < b+l by omega)
  have lxx := Nat.mod_lt x (show 0 < b+l by omega)
  have ly' : y%(b+l) ≤ y := Nat.mod_le _ _
  have lx' : x%(b+l) ≤ x := Nat.mod_le _ _
  by_cases f1 : (x ≤ b ∨ Q + (b+l) ≤ x) ∨ (y ≤ b ∨ Q + (b+l) ≤ y) <;>
  by_cases f2 : (x + 1 ≤ b ∨ Q + (b+l) ≤ x + 1) ∨ (y ≤ b ∨ Q + (b+l) ≤ y)
  · rw [vF Q b l B x y f1, vF Q b l B (x+1) y f2]
    exact (hB x (by omega) y hy f1).1 hx f2
  · have hj : y%(b+l) ≤ b := by omega
    obtain rfl : x = b := by omega
    rw [vF Q x l B x y f1, vH Q x l B (x+1) y f2 (by omega) hj, vL Q x l B (x+1) y (by omega),
      show x + 1 - x = 0 + 1 by omega]
    have e := corr0 (wv B x (y - y % (x+l))) (x + l + (y - y % (x+l))) x l (y % (x+l)) hl2 hj
      (pw Q x l B hB x _ (Or.inl rfl) (by omega))
    simp only [wv] at e
    rw [show y - y % (x+l) + y % (x+l) = y by omega] at e
    rw [← e]
    exact corr_i _ _ _ _ _ _ hl2 hj (by omega)
  · have hj : y%(b+l) ≤ b := by omega
    rw [vH Q b l B x y f1 (by omega) hj, vR Q b l B x y (by omega) (by omega), vF Q b l B (x+1) y f2,
      show Q + (b + l) - x = 0 + 1 by omega]
    have e := corr0 (wv B (Q+(b+l)) (y - y % (b+l))) (Q + b + (y - y % (b+l))) b l (y % (b+l)) hl2 hj
      (pw Q b l B hB _ _ (Or.inr rfl) (by omega))
    simp only [wv] at e
    rw [show y - y % (b+l) + y % (b+l) = y by omega] at e
    rw [show x + 1 = Q + (b+l) by omega, ← e]
    exact (corr_i _ _ _ _ _ _ hl2 hj (by omega)).symm
  · by_cases hj : y%(b+l) ≤ b
    · by_cases bx : x%(b+l) ≤ b <;> by_cases bx1 : (x+1)%(b+l) ≤ b
      · rw [vI Q b l B x y f1 bx hj, vI Q b l B (x+1) y f2 bx1 hj]; exact chk_ne x y
      · rw [vI Q b l B x y f1 bx hj, vH Q b l B (x+1) y f2 bx1 hj]
        by_cases r : Q < x + 1
        · rw [vR Q b l B (x+1) y (by omega) r, show Q + (b + l) - (x+1) = l - 1 by omega,
            show (x+y)%2 = (Q + b + (y - y % (b+l)) + y % (b+l)) % 2 by omega,
            ← corrl _ _ b l _ hl2 hj]
          have := corr_i (wv B (Q + (b+l)) (y - y % (b+l))) (Q + b + (y - y % (b+l))) b l (l-1)
            (y % (b+l)) hl2 hj (by omega)
          rw [show l - 1 + 1 = l by omega] at this
          exact this.symm
        · rw [vM Q b l B (x+1) y (by omega) r]; exact chk_ne x y
      · rw [vH Q b l B x y f1 bx hj, vI Q b l B (x+1) y f2 bx1 hj]
        by_cases L : x < b + l
        · rw [vL Q b l B x y L, show (x+1+y)%2 = (b + l + (y - y % (b+l)) + y % (b+l)) % 2 by omega,
            ← corrl _ _ b l _ hl2 hj]
          have := corr_i (wv B b (y - y % (b+l))) (b + l + (y - y % (b+l))) b l (l-1)
            (y % (b+l)) hl2 hj (by omega)
          rw [show l - 1 + 1 = l by omega] at this
          rw [show x - b = l - 1 by omega]
          exact this
        · by_cases r : Q < x
          · exfalso; omega
          · rw [vM Q b l B x y L r]; exact chk_ne x y
      · rw [vH Q b l B x y f1 bx hj, vH Q b l B (x+1) y f2 bx1 hj]
        by_cases L : x + 1 < b + l
        · rw [vL Q b l B x y (by omega), vL Q b l B (x+1) y L, show x + 1 - b = x - b + 1 by omega]
          exact corr_i _ _ _ _ _ _ hl2 hj (by omega)
        · have L' : ¬ x < b + l := by
            intro hlt
            rw [show x + 1 = b + l by omega, mp] at bx1
            omega
          by_cases r : Q < x
          · rw [vR Q b l B x y L' r, vR Q b l B (x+1) y L (by omega),
              show Q + (b+l) - x = Q + (b+l) - (x+1) + 1 by omega]
            exact (corr_i _ _ _ _ _ _ hl2 hj (by omega)).symm
          · by_cases r1 : Q < x + 1
            · exfalso; omega
            · rw [vM Q b l B x y L' r, vM Q b l B (x+1) y L r1]; exact chk_ne x y
    · have bx : x%(b+l) < b := by omega
      have bx1 : (x+1)%(b+l) = x%(b+l) + 1 := by omega
      rw [vV Q b l B x y f1 hj, vV Q b l B (x+1) y f2 hj]
      by_cases L : y < b + l
      · rw [vL Q b l _ y x L, vL Q b l _ y (x+1) L, show x + 1 - (x+1) % (b+l) = x - x % (b+l) by omega,
          bx1]
        exact corr_j _ _ _ _ _ _ hl2 bx
      · by_cases r : Q < y
        · rw [vR Q b l _ y x L r, vR Q b l _ y (x+1) L r,
            show x + 1 - (x+1) % (b+l) = x - x % (b+l) by omega, bx1]
          exact corr_j _ _ _ _ _ _ hl2 bx
        · rw [vM Q b l _ y x L r, vM Q b l _ y (x+1) L r]; exact chk_ne' y x

end PEqualNP.Outside.L_lib_1903

open PEqualNP.Outside.L_lib_1903 in
theorem PEqualNP.Outside.L_lib_1903 :
  ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let mesh := fun (x y : Nat) => band x ∨ band y
  let frame := fun (x y : Nat) => border x ∨ border y
  let inner := fun (x y : Nat) => ¬frame x y ∧ band x ∧ band y
  let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let agrees := fun (T : Nat → Nat → Prop) (f g : C) =>
    ∀ x ≤ D, ∀ y ≤ D, T x y → f x y = g x y
  let works := fun (g : C) => ∀ B : C, legal frame B →
    ∃ f : C, legal mesh f ∧ agrees frame f B ∧ agrees inner f g
  let checkers := fun (x y : Nat) => Fin.ofNat 3 ((x+y)%2)
  ((∃ g, works g) ↔ (b+1)/2+2 ≤ l) ∧
    ((b+1)/2+2 ≤ l → works checkers) := by
  intro s b l hs hb hl
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hQ : k * (b+l) % (b+l) = 0 := Nat.mul_mod_left _ _
  have hQp : b + l ≤ k * (b+l) := Nat.le_mul_of_pos_left _ (by omega)
  rw [show (k+1)*(b+l) = k*(b+l) + (b+l) by ring]
  generalize k * (b+l) = Q at hQ hQp ⊢
  have mp : (b+l)%(b+l) = 0 := Nat.mod_self _
  have mj : ∀ j ≤ b, (b+l+j)%(b+l) = j := fun j hj => by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have suff : (b+1)/2+2 ≤ l → ∀ B : Nat → Nat → Fin 3, LG Q b l B → ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ Q + (b+l) + b, ∀ y ≤ Q + (b+l) + b, (x % (b+l) ≤ b ∨ y % (b+l) ≤ b) →
        (x < Q + (b+l) + b → ((x+1) % (b+l) ≤ b ∨ y % (b+l) ≤ b) → f x y ≠ f (x+1) y) ∧
        (y < Q + (b+l) + b → (x % (b+l) ≤ b ∨ (y+1) % (b+l) ≤ b) → f x y ≠ f x (y+1))) ∧
      (∀ x ≤ Q + (b+l) + b, ∀ y ≤ Q + (b+l) + b, fr Q b l x y → f x y = B x y) ∧
      (∀ x ≤ Q + (b+l) + b, ∀ y ≤ Q + (b+l) + b, ¬fr Q b l x y ∧ x % (b+l) ≤ b ∧ y % (b+l) ≤ b →
        f x y = Fin.ofNat 3 ((x+y)%2)) := by
    intro hT B hB
    refine ⟨F Q b l B, ?_, ?_, ?_⟩
    · intro x hx y hy hm
      constructor
      · intro hx' hm'
        exact hor Q b l B hB hb hT hQ hQp x y hx' hy hm hm'
      · intro hy' hm'
        rw [Fsymm Q b l B x y hm, Fsymm Q b l B x (y+1) hm']
        exact hor Q b l _ (LGT _ _ _ _ hB) hb hT hQ hQp y x hy' hx (by tauto) (by tauto)
    · intro x _ y _ hf
      exact vF Q b l B x y hf
    · intro x _ y _ h
      exact vI Q b l B x y h.1 h.2.1 h.2.2
  refine ⟨⟨fun ⟨g, hg⟩ => ?_, fun h => ⟨_, suff h⟩⟩, suff⟩
  by_contra hlt
  obtain ⟨σ, hσ, hσT⟩ : ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧
      σ * (∑ k ∈ Finset.range b, st (g (b+l) (b+l+k)) (g (b+l) (b+l+k+1))) ≤ 0 := by
    by_cases h : (∑ k ∈ Finset.range b, st (g (b+l) (b+l+k)) (g (b+l) (b+l+k+1))) ≤ 0
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by linarith⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := hg (fun x y => col ((g (b+l) (b+l)).val - σ * ((l:Int) - 1) -
      σ * ((b:Int) + (b+l : Nat)) + σ * ((x:Int) + y))) (by
    intro x _ y _ _
    constructor <;> intro _ _ <;> apply col_ne <;> push_cast <;> rcases hσ with h | h <;> subst h <;> omega)
  have hin : ∀ j ≤ b, f (b+l) (b+l+j) = g (b+l) (b+l+j) := fun j hj =>
    hf3 (b+l) (by omega) (b+l+j) (by omega) ⟨by omega, by rw [mp]; omega, by rw [mj j hj]; omega⟩
  apply nec_core b l (b+l) f σ ((g (b+l) (b+l)).val - σ * ((l:Int) - 1) - σ * ((b:Int) + (b+l : Nat)))
    hσ (by omega)
  · intro i hi j hj
    exact (hf1 (b+i) (by omega) (b+l+j) (by omega) (Or.inr (by rw [mj j hj]; omega))).1 (by omega)
      (Or.inr (by rw [mj j hj]; omega))
  · intro i hi j hj
    exact (hf1 (b+i) (by omega) (b+l+j) (by omega) (Or.inr (by rw [mj j (by omega)]; omega))).2
      (by omega) (Or.inr (by rw [show b+l+j+1 = b+l+(j+1) by omega, mj (j+1) (by omega)]; omega))
  · intro j hj
    rw [hf2 b (by omega) (b+l+j) (by omega) (by omega)]
    congr 1
  · rw [Finset.sum_congr rfl (fun k hk => by
      rw [hin k (by simp at hk; omega), show b+l+k+1 = b+l+(k+1) by omega, hin (k+1) (by simp at hk; omega)])]
    exact hσT
  · have := hin 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]
    ring
